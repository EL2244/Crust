import Sylvanite.Proof.Math.Final.PoprfLocal
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-!
Handlers that answer the queries in `D` from a table, last queries that must parse, cost bounds that avoid `twin`, and
lifting lemmas for runs under such tables.
-/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Model Q R} {α β γ σ G : Type} {RG : G → Type}

/-- `Model.apart` for honest programs. -/
noncomputable def loc (D : Q → Bool) (q : Q) (T : Log Q R) : Comp Q R (R q × Log Q R) :=
  if D q then coin (ro (unif R) q T) else (·, T) <$> ask q

/-- The table for `D`, and `H` elsewhere. -/
noncomputable def tab (D : Q → Bool) (H : ∀ q, R q) (q : Q) (T : Log Q R) : PMF (R q × Log Q R) :=
  if D q then ro (unif R) q T else PMF.pure (H q, T)

theorem eval_loc (D : Q → Bool) (H : ∀ q, R q) (c : Comp Q R α) (T : Log Q R) :
    (c.sim (loc D) T).eval H = c.run (tab D H) T := by
  rw [eval_sim]; congr 1; funext q T
  unfold loc tab; split_ifs <;> simp [PMF.pure_map]

theorem run_tab {D : Q → Bool} (H : ∀ q, R q) {w : Q → ℕ} (hw : ∀ q, D q → w q ≠ 0)
    {c : Comp Q R α} (hc : c.Cost w 0) (T : Log Q R) :
    c.run (tab D H) T = (c.eval H).map (·, T) := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    have : D q = false := by by_contra e; exact hw q (by simpa using e) (by omega)
    simp [tab, this, ih _ ((h2 _).mono (by omega))]
  | sample p k ih => simp [PMF.map_bind, ih _ (hc.of_sample _)]

theorem hon_sim_apart (D : Q → Bool) (c : Comp Q R α) (T : Log Q R) :
    (hon c : M.Prog α).sim (M.apart D) T = hon (c.sim (loc D) T) := by
  rw [hon, sim_subst, hon, subst_sim]; congr 1; funext q T
  rw [sim_ask]; simp only [apart, loc]; split_ifs <;> rfl

/-- The handler `h` with the table in its state. -/
noncomputable def tabled (D : Q → Bool) (h : ∀ q : Q ⊕ G, σ → Comp Q R (SumR R RG q × σ))
    (q : Q ⊕ G) (s : σ × Log Q R) : Comp Q R (SumR R RG q × σ × Log Q R) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (h q s.1).sim (loc D) s.2

theorem serve_sim_apart (D : Q → Bool) (h : ∀ q : Q ⊕ G, σ → Comp Q R (SumR R RG q × σ))
    (A : M.Adv G RG α) (s : σ) (T : Log Q R) :
    (serve h (expose A) s).sim (M.apart D) T =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (tabled D h) (expose A) (s, T) := by
  induction A generalizing s T with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s T)
  | query q k ih =>
    simp only [expose] at ih ⊢
    rw [subst_query]
    rcases q with (e | q) | g
    · exact congrArg (Comp.query (R := SumR M.RE R) (.inl e)) (funext fun r => ih r s T)
    all_goals
      erw [serve_bind, serve_bind]
      simp only [serve_call, sim_bind, hon_sim_apart, tabled, hon_map, map_bind, bind_map_left, ih]

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem cost_expose {w : (M.E ⊕ Q) ⊕ G → ℕ} {v : Q ⊕ G → ℕ} (hq : ∀ q, v (.inl q) ≤ w (.inl (.inr q)))
    (hg : ∀ g, v (.inr g) ≤ w (.inr g)) {A : M.Adv G RG α} {n} (h : A.Cost w n) :
    Calls (expose A) v n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | g)
  · exact (Calls.alone _ v).mono (Nat.zero_le _)
  · exact (Calls.call v _).mono (hq q)
  · exact (Calls.call v _).mono (hg g)

/-- The weight of the queries in `twin`. -/
abbrev wTwin (twin : Q → Bool) (q : Q) : ℕ := if twin q then 1 else 0

/-- The adversary asks nothing in `twin`. -/
def Model.Avoids (A : M.Adv G RG α) (twin : Q → Bool) : Prop :=
  A.Cost (Sum.elim (Sum.elim (fun _ => 0) (wTwin twin)) fun _ => 0) 0

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem twin_hon {w : Q → ℕ} {c : Comp Q R α} {n} (h : c.Cost w n) :
    (hon c : M.Prog α).Cost (Sum.elim (fun _ => 0) w) n := Cost.subst (fun _ => Cost.ask ..) h

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem twin_serve {G : Type} {RG : G → Type} {w : Q → ℕ} {v : G → ℕ}
    {h : ∀ q, σ → Comp Q R (RG q × σ)} (hk : ∀ q s, (h q s).Cost w (v q))
    {A : M.Adv G RG α} {n}
    (hA : A.Cost (Sum.elim (Sum.elim (fun _ => 0) w) v) n) (s : σ) :
    (serve h A s).Cost (Sum.elim (fun _ => 0) w) n := by
  refine Cost.sim ?_ hA s
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact twin_hon (hk q s)

namespace Scheme
variable (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim)

/-- Last queries that do not parse are dropped. -/
def strict : S.Last :=
  { L with point := fun k t x => Option.filter (L.parse · |>.isSome) <$> L.point k t x }

variable {S L X} {twin : Q → Bool} {H : ∀ q, R q}

section cost
omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem Apart.strict (h : S.Apart L X twin) : S.Apart (S.strict L) X twin :=
  { h with point := fun k t x => (h.point k t x).map _ }

theorem twin_of {c : Comp Q R α} (h : c.Cost (S.touch L twin) 0) : c.Cost (wTwin twin) 0 :=
  h.mono_weight fun q => by unfold touch wTwin; split_ifs <;> simp_all

theorem cost0_bind {w : Q → ℕ} {c : Comp Q R α} {f : α → Comp Q R β} (h : c.Cost w 0)
    (hf : ∀ a, (f a).Cost w 0) : (c >>= f).Cost w 0 := h.bind hf

theorem cost_ite {w : Q → ℕ} {p : Prop} {_ : Decidable p} {c d : Comp Q R α} {n} (h : c.Cost w n)
    (h' : d.Cost w n) : (if p then c else d).Cost w n := by split_ifs; exacts [h, h']

theorem cost_point (h : S.Apart L X twin) (k t x) {f : Option Q → Comp Q R β}
    (h0 : (f none).Cost (wTwin twin) 0) (h1 : ∀ q, twin q = false → (f (some q)).Cost (wTwin twin) 0) :
    ((S.strict L).point k t x >>= f).Cost (wTwin twin) 0 := by
  show ((_ <$> L.point k t x) >>= f).Cost _ 0
  rw [bind_map_left]
  refine cost0_bind (twin_of (h.point k t x)) fun o => ?_
  cases e : o.filter (L.parse · |>.isSome) with
  | none => exact h0
  | some q => exact h1 q (h.parse q (Option.filter_eq_some_iff.1 e).2)

theorem cost_ask {q : Q} (h : twin q = false) : (ask q : Comp Q R _).Cost (wTwin twin) 0 :=
  (Cost.ask q).mono (by simp [wTwin, h])

theorem cost_valW (h : S.Apart L X twin) (c K p f) :
    (S.valW (S.strict L) c K p f).Cost (wTwin twin) 0 := by
  unfold valW; split
  · refine cost_point h _ _ _ (Cost.coin ..) fun q hq => cost0_bind (cost_ask hq) fun r => ?_
    split_ifs; exacts [.pure .., Cost.coin ..]
  · exact Cost.coin ..

theorem cost_valsW (h : S.Apart L X twin) (c K i t xs f) :
    (S.valsW (S.strict L) c K i t xs f).Cost (wTwin twin) 0 := by
  induction xs generalizing f with
  | nil => exact .pure ..
  | cons x xs ih => exact cost0_bind (cost_valW h ..) fun o => (ih _).map _

theorem cost_onW {w : Q → ℕ} {s : S.World X} {i} {d : β} {k} (h : ∀ a, (k a).Cost w 0) :
    (S.onW s i d k).Cost w 0 := by
  unfold onW; cases s.keys.getD i none; exacts [.pure .., h _]

theorem touch_requestW (h : S.Apart L X twin) (k t l) :
    (S.requestW X k t l).Cost (S.touch L twin) 0 := by
  refine cost0_bind (h.validate ..) fun o => ?_
  split; split; exacts [(h.start ..).map _, .pure ..]

theorem cost_callW (h : S.Apart L X twin) (m w all q s) :
    (S.callW (S.strict L) X (S.ahead m w all) q s).Cost (wTwin twin) 0 := by
  cases q <;> simp only [callW]
  · split_ifs; exacts [.pure .., .pure ..]
  · exact cost_onW fun _ => .pure ..
  · exact cost_onW fun _ => (twin_of (h.upkeep _)).map _
  · exact cost_onW fun _ => (twin_of (h.blindEval ..)).map _
  · refine cost_onW fun _ => cost0_bind (twin_of (h.permit ..)) fun o => ?_
    split_ifs; exacts [.pure .., (cost_valW h ..).map _]
  · refine cost0_bind (cost_valW h ..) fun o => ?_
    exact cost_onW fun _ => cost0_bind (twin_of (h.permit ..)) fun o => (twin_of (h.verdict ..)).map _
  · refine cost_onW fun _ => cost0_bind (twin_of (touch_requestW h ..)) fun o => ?_
    split
    · refine cost0_bind (twin_of (h.blindEval ..)) fun o => ?_
      split
      · refine cost0_bind (twin_of (h.finish ..)) fun o => ?_
        split_ifs; exacts [.pure .., (cost_valsW h ..).map _]
      · exact .pure ..
    · exact .pure ..
  · exact (cost_onW fun _ => (twin_of (touch_requestW h ..)).map _).map _
  · split; exacts [(twin_of (h.finish ..)).map _, .pure ..]

theorem cost_hashW (h : S.Apart L X twin) (c q s) :
    (S.hashW (S.strict L) X c q s).Cost (wTwin twin) (wTwin twin q) := by
  have a : ((·, s) <$> ask q : Comp Q R _).Cost (wTwin twin) (wTwin twin q) := (Cost.ask q).map _
  unfold hashW; split
  · rename_i e
    have hq : twin q = false := h.parse q (by rw [show L.parse q = _ from e]; rfl)
    split
    · refine (cost_point h _ _ _ ((cost_ask hq).map _) fun q' hq' => ?_).mono (Nat.zero_le _)
      dsimp only
      cases c.watch <;> simp only [Bool.false_eq_true, ↓reduceIte]
      case' false => refine cost0_bind (.pure ..) fun y' => cost0_bind (cost_ask hq) fun r => ?_
      case' true =>
        refine cost0_bind ((cost_ask hq').map _) fun y' => cost0_bind (cost_ask hq) fun r => ?_
      all_goals exact cost_ite (.pure ..) (cost_ite (.pure ..) ((Cost.coin ..).map _))
    · exact a
  · exact a

theorem touch_tape (h : S.Apart L X twin) (u) : (S.tape L u).Cost (S.touch L twin) 0 := by
  induction u with
  | zero => exact .pure ..
  | succ u ih =>
    refine cost0_bind ih fun ks => Cost.map (cost0_bind (cost0_bind (Cost.coin ..) h.keyGen) ?_) _
    rintro ⟨l, _ | k⟩; exacts [.pure .., (h.name _).map _]

theorem cost_guarded (h : S.Apart L X twin) (m w u) {A : M.Adv Srv (Srv.Ans Leak) α}
    (hA : Avoids A twin) : (S.guarded (S.strict L) X u (S.ahead m w) A).Cost
      (Sum.elim (fun _ => 0) (wTwin twin)) 0 := by
  refine Cost.bind (m := 0) (twin_hon (twin_of (touch_tape h.strict u))) fun all => ?_
  split_ifs
  · refine Cost.map (twin_serve (v := Sum.elim (wTwin twin) fun _ => 0) ?_ ?_ _) _
    · rintro (q | q) s
      exacts [cost_hashW h .., (cost_callW h ..).map _]
    · refine Cost.subst ?_ hA
      rintro ((e | q) | g) <;> exact Cost.ask ..
  · exact .pure ..
end cost

section lift
omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
variable {τ : Type} {h : ∀ q, τ → PMF (R q × τ)} {w : Q → ℕ}

/-- Programs of weight 0 run under `h` as under `H`. -/
def RunsAs (h : ∀ q, τ → PMF (R q × τ)) (H : ∀ q, R q) (w : Q → ℕ) : Prop :=
  ∀ {α : Type} {c : Comp Q R α}, c.Cost w 0 → ∀ T, c.run h T = (c.eval H).map (·, T)

theorem RunsAs.bind (hp : RunsAs h H w) {c : Comp Q R α} (hc : c.Cost w 0) {Ψ : β × τ → γ × τ → Prop}
    {k : α → Comp Q R β} {k' : α → Comp Q R γ} {T T'}
    (hk : ∀ a, Lift Ψ 0 ((k a).run h T) ((k' a).run h T')) :
    Lift Ψ 0 ((c >>= k).run h T) ((c >>= k').run h T') := by
  rw [run_bind, run_bind, hp hc, hp hc, PMF.bind_map, PMF.bind_map]
  exact Lift.bind_same _ fun a _ => hk a

theorem RunsAs.map (hp : RunsAs h H w) {c : Comp Q R α} (hc : c.Cost w 0) {Ψ : β × τ → γ × τ → Prop}
    {k : α → β} {k' : α → γ} {T T'} (hk : ∀ a, Ψ (k a, T) (k' a, T')) :
    Lift Ψ 0 ((k <$> c).run h T) ((k' <$> c).run h T') :=
  hp.bind hc fun a => Lift.pure (hk a)

theorem lift_map {Φ : α × τ → β × τ → Prop} {δ} {Ψ : γ × τ → δ × τ → Prop} {c : Comp Q R α}
    {c' : Comp Q R β} {T T'} (hc : Lift Φ 0 (c.run h T) (c'.run h T')) {k : α → γ} {k' : β → δ}
    (hk : ∀ o o', Φ o o' → Ψ (k o.1, o.2) (k' o'.1, o'.2)) :
    Lift Ψ 0 ((k <$> c).run h T) ((k' <$> c').run h T') := by
  rw [run_map, run_map]; exact Lift.map_iff (hc.mono hk le_rfl)

theorem lift_bind {Φ : α × τ → β × τ → Prop} {δ} {Ψ : γ × τ → δ × τ → Prop} {c : Comp Q R α}
    {c' : Comp Q R β} {T T'} (hc : Lift Φ 0 (c.run h T) (c'.run h T')) {k : α → Comp Q R γ}
    {k' : β → Comp Q R δ}
    (hk : ∀ o o', Φ o o' → Lift Ψ 0 ((k o.1).run h o.2) ((k' o'.1).run h o'.2)) :
    Lift Ψ 0 ((c >>= k).run h T) ((c' >>= k').run h T') := by
  rw [run_bind, run_bind]; simpa using hc.bind fun o _ o' _ x => hk o o' x

theorem lift_onW {s : S.World X} {f' i} {d : β} {k k'} {T T'}
    {Ψ : (β × S.World X) × τ → (β × S.World X) × τ → Prop}
    (h0 : Ψ ((d, s), T) ((d, { s with fn := f' }), T'))
    (h1 : ∀ a, Lift Ψ 0 ((k a).run h T) ((k' a).run h T')) :
    Lift Ψ 0 ((S.onW s i d k).run h T) ((S.onW { s with fn := f' } i d k').run h T') := by
  unfold onW; dsimp only; cases s.keys.getD i none; exacts [Lift.pure h0, h1 _]

variable (P : Fn → τ → Fn → τ → Prop)

/-- Equal values and related tables. -/
abbrev SameVal (o o' : (α × Fn) × τ) : Prop := o.1.1 = o'.1.1 ∧ P o.1.2 o.2 o'.1.2 o'.2

/-- Equal answers, states that differ in `fn` only, related tables, and the flag `b`. -/
abbrev SameW (b : Bool) (o o' : (α × S.World X) × τ) : Prop :=
  o.1.1 = o'.1.1 ∧ o'.1.2 = { o.1.2 with fn := o'.1.2.fn } ∧ o.1.2.fp = b ∧
    P o.1.2.fn o.2 o'.1.2.fn o'.2

variable {P} {pt : S.SK → Bytes → Bytes → Comp Q R (Option Q)} {m m' : Mode} {b b' : Bool}
  {all : List S.Drawn}

theorem valsW_lift {L' : S.Last} {c c' K}
    (hv : ∀ p f T f' T', P f T f' T' → Lift (SameVal P) 0
      ((S.valW L c K p f).run h T) ((S.valW L' c' K p f').run h T')) (i t xs f T f' T')
    (hP : P f T f' T') : Lift (SameVal P) 0
      ((S.valsW L c K i t xs f).run h T) ((S.valsW L' c' K i t xs f').run h T') := by
  induction xs generalizing f T f' T' with
  | nil => exact Lift.pure ⟨rfl, hP⟩
  | cons x xs ih =>
    refine lift_bind (hv _ _ _ _ _ hP) fun o o' x => lift_map (ih _ _ _ _ x.2) fun a a' y => ?_
    exact ⟨congrArg₂ _ x.1 y.1, y.2⟩

theorem callW_tab (hA : S.Apart L X twin) (hp : RunsAs h H (S.touch L twin))
    (hv : ∀ p f T f' T', P f T f' T' → Lift (SameVal P) 0
      ((S.valW L (S.ahead m b all) (all.map Prod.snd) p f).run h T)
      ((S.valW { L with point := pt } (S.ahead m' b' all) (all.map Prod.snd) p f').run h T'))
    (q s f' T T') (hP : P s.fn T f' T') : Lift (SameW P s.fp) 0
      ((S.callW L X (S.ahead m b all) q s).run h T)
      ((S.callW { L with point := pt } X (S.ahead m' b' all) q { s with fn := f' }).run h T') := by
  have p0 : ∀ {α : Type} (d : α), SameW P s.fp ((d, s), T) ((d, { s with fn := f' }), T') :=
    fun _ => ⟨rfl, rfl, rfl, hP⟩
  cases q <;> simp only [callW]
  · split_ifs <;> exact Lift.pure ⟨rfl, rfl, rfl, hP⟩
  · exact lift_onW (p0 _) fun _ => Lift.pure (p0 _)
  · exact lift_onW (p0 _) fun _ => hp.map (hA.upkeep _) fun _ => p0 _
  · exact lift_onW (p0 _) fun _ => hp.map (hA.blindEval ..) fun _ => p0 _
  · refine lift_onW (p0 _) fun _ => hp.bind (hA.permit ..) fun o => ?_
    split_ifs
    · exact Lift.pure (p0 _)
    · exact lift_map (hv _ _ _ _ _ hP) fun o o' x => ⟨by rw [x.1], rfl, rfl, x.2⟩
  · refine lift_bind (hv _ _ _ _ _ hP) fun o o' x => ?_
    refine lift_onW (s := { s with fn := o.1.2 }) (f' := o'.1.2) ⟨rfl, rfl, rfl, x.2⟩ fun _ =>
      hp.bind (hA.permit ..) fun a => ?_
    rw [← x.1]
    exact hp.map (hA.verdict ..) fun _ => ⟨rfl, rfl, rfl, x.2⟩
  · refine lift_onW (p0 _) fun _ => hp.bind (touch_requestW hA ..) fun o => ?_
    split
    · refine hp.bind (hA.blindEval ..) fun o => ?_
      split
      · refine hp.bind (hA.finish ..) fun o => ?_
        split_ifs
        · exact Lift.pure (p0 _)
        · exact lift_map (valsW_lift hv _ _ _ _ _ _ _ hP) fun o o' x => ⟨by rw [x.1], rfl, rfl, x.2⟩
      · exact Lift.pure (p0 _)
    · exact Lift.pure (p0 _)
  · refine lift_map (Φ := fun o o' => o.1.1 = o'.1.1 ∧ o.2 = T ∧ o'.2 = T')
      (lift_onW ⟨rfl, rfl, rfl⟩ fun _ => hp.map (touch_requestW hA ..) fun _ => ⟨rfl, rfl, rfl⟩) ?_
    rintro o o' ⟨a, b, c⟩
    exact ⟨by rw [a], by rw [a], rfl, b ▸ c ▸ hP⟩
  · split
    · exact hp.map (hA.finish ..) fun _ => ⟨rfl, rfl, rfl, hP⟩
    · exact Lift.pure (p0 _)
end lift

end Scheme
end Sylvanite.Final
