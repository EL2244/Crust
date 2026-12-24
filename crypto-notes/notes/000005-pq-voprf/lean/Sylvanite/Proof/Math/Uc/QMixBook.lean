import Sylvanite.Proof.Math.Uc.QMixBookSess
/-! The middle game is the ideal world with the simulator in front of the engine, until a flag. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak α β γ δ : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S}
  {Y : Engine M W Leak} {τ : Type} {h h' : Handler W τ} {Nm : Point → Prop}
  {Len : D.St → ℕ → Prop} {Used : D.St → Prop} {made : List (Scheme.Given Leak)} {u : ℕ}
  {v : Bool} {lim : ℕ∞} {out : Y.σ → Site → W.M.Prog (Option O)}

theorem Flags.Any.mono {g g' : Flags} (e : g.Any) (h₁ : g.early → g'.early := by exact id)
    (h₂ : g.odd → g'.odd := by first | exact id | exact .inl) (h₃ : g.bind → g'.bind := by first | exact id | exact .inl)
    (h₄ : g.reused → g'.reused := by first | exact id | exact .inl)
    (h₅ : g.dev → g'.dev := by first | exact id | exact .inl)
    (h₆ : g.zero → g'.zero := by first | exact id | exact .inl) : g'.Any :=
  e.imp h₁ (.imp h₂ (.imp h₃ (.imp h₄ (.imp h₅ h₆))))

theorem step_flags (q) (s : Mid D × Low Y) (e : s.1.flags.Any) :
    (step D Y v out made lim q s).Ends fun o => o.2.1.flags.Any := by
  obtain ⟨s, t⟩ := s
  have live : ∀ q i d, (onLive D Y v q i d (s, t)).Ends fun o => o.2.1.flags.Any := fun q i d => by
    unfold onLive; split
    exacts [.of_map _ fun _ => e, .pure _ e]
  rcases q with ((I | q) | q) | q
  iterate 3 exact .of_map _ fun _ => e
  cases q with
  | hash _ x => exact x.elim
  | key => exact .pure _ e.mono
  | cli q =>
    rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩ <;> dsimp only [step, answer]
    · refine .bind' _ fun ⟨⟨_, ck⟩, _⟩ => ?_
      cases ck
      · exact .pure _ e
      dsimp only; split
      · exact .of_map _ fun _ => e.mono
      split
      exacts [.of_map _ fun _ => e.mono, .pure _ (.inl trivial)]
    · split
      · exact .of_map _ fun _ => e.mono
      split
      · exact .pure _ e
      refine .of_map _ fun ⟨⟨_, ck⟩, _⟩ => ?_
      cases ck
      exacts [e, e.mono]
    · split
      exacts [.pure _ e, .of_map _ fun _ => e, .of_map _ fun _ => e.mono]
    · split
      · exact .pure _ e
      split
      · exact .pure _ e
      refine Ends.map' (P := fun o => o.2.1.flags.Any) ?_ fun _ => id
      split
      · exact .of_map _ fun _ => e
      refine .bind' _ fun ⟨⟨⟨_, ls⟩, _⟩, _⟩ => ?_
      cases ls
      exacts [.pure _ e, .bind' _ fun _ => .pure _ e.mono]
  | corrupt i => exact live (.corrupt i) _ _
  | upkeep i => exact live (.upkeep i) _ _
  | eval i t r => exact live (.eval i t r) _ _
  | value i t x => exact live (.value i t x) _ _
  | check i t x y => exact live (.check i t x y) _ _

variable (A : Apart Y Nm h h') (hD : Dummy.Sound D Len Used) (ho : OutReads h h' out)
include A

section
include hD ho
theorem step_joint (q) {l r} (m : Match Len Used made l r) :
    Joint h h' Eq (step D Y v out made lim q l) (idealStep S (simulator D Y u) v lim q r)
      (After Len Used made) := by
  obtain ⟨s, t, a⟩ := l
  obtain ⟨⟨⟨_, b⟩, t'⟩, f⟩ := r
  obtain ⟨rfl, e, r⟩ := m
  obtain rfl : t = t' := e
  replace r : Rel Len Used made s a b f := r
  obtain ⟨bs, bn, rfl⟩ := r.shape
  have op : ∀ (o : Op R M) {b}, Rel Len Used made s a b f →
      Joint h h' Eq (Prod.map id (s, ·) <$> sim Y.toSimulator (.inl (.inl o)) (t, a))
      ((fun o => (o.1.1, o.1.2, o.2)) <$> (Prod.map id ((some made, b), ·) <$> Y.step (.inl (.inl o)) t).sim access f)
      (After Len Used made) := fun o b r => by
    rw [sim, sim_map, Functor.map_map, Functor.map_map, map_eq_pure_bind, map_eq_pure_bind]
    exact A.frame (Ends.triv _) (A.step _ _) r.corrupt r.tickets fun x tk _ =>
      done (x := x.1) (t := x.2) (r.tk tk)
  rcases q with ((I | q) | q) | q
  · exact op _ r
  · exact op (.query (overQuery s.patch q)) r
  · dsimp only [idealStep, sim]
    erw [sim_simulator Y u made (.inl q)]
    simp only [step, front, low_map, Functor.map_map, ← low_hashed]
    rw [map_eq_pure_bind, map_eq_pure_bind]
    exact A.low (Ends.triv _) t r.corrupt r.tickets fun _ _ tk _ => done (r.tk tk)
  by_cases c : ∃ c, q = .cli c
  · obtain ⟨c, rfl⟩ := c
    cases c
    exacts [step_load A r _, step_start (lim := lim) (out := out) r A hD _ _ _, step_finish r A hD ho _ _]
  by_cases d : ∃ c, q = .key c
  · obtain ⟨c, rfl⟩ := d
    exact step_key (v := v) (lim := lim) (out := out) r _
  exact step_server (v := v) (lim := lim) (out := out) A r q (fun _ e => c ⟨_, e⟩) fun _ e => d ⟨_, e⟩

theorem run_joint (Z : Env (qrom R M) (fun _ => False) Leak α) {l r} (m : Match Len Used made l r) :
    Joint h h' Eq (Z.sim (step D Y v out made lim) l) (Z.sim (idealStep S (simulator D Y u) v lim) r)
      fun o o' _ _ => o.2.1.flags.Any ∨ o.1 = o'.1 := by
  induction Z generalizing l r with
  | pure a => exact .pure fun _ _ _ => .inr rfl
  | sample p k ih => rintro w _ rfl; exact Lift.bind_same _ fun b _ => ih b m w w rfl
  | query q k ih =>
    refine (step_joint A hD ho q m).bind ?_
    rintro ⟨x, l⟩ ⟨y, r⟩ w w' (e | ⟨rfl, m, rfl⟩)
    · refine .of_forall fun o ho _ _ => .inl ?_
      have : ∀ (c : Env (qrom R M) (fun _ => False) Leak α) l, l.1.flags.Any →
          (c.sim (step D Y v out made lim) l).Ends fun o => o.2.1.flags.Any := fun c => by
        induction c with
        | pure a => exact fun _ e => .pure _ e
        | sample p k ih => exact fun l e => .sample _ _ fun b => ih b l e
        | query q k ih => exact fun l e => (step_flags q l e).bind fun o => ih _ _
      exact (this _ _ e).holds _ _ o ho
    · exact ih x m w w rfl
end

/-- The books after the first keys. -/
structure Keyed (ks : List (Scheme.Given Leak)) (a : Fn) : Prop where
  eq : a = { keys := ks.map (·.2.map Prod.snd), named := (ks.filterMap Prod.snd).reverse }
  distinct : ∀ (i j : ℕ) r, a.keys[i]? = some (some r) → a.keys[j]? = some (some r) → i = j

/-- Nothing can be bought yet. -/
def Blank (f : Fn) : Prop := f.corrupt = [] ∧ f.tickets = fun _ _ => 0

omit A in
theorem blank_frame (c : W.M.Adv Triple (fun _ => Option O) β) {f : Fn} (e : Blank f) :
    (c.sim access f).Ends fun o => o.2 = f := by
  induction c with
  | pure a => exact .pure _ rfl
  | sample p k ih => exact .sample _ _ ih
  | query q k ih =>
    refine Ends.bind (P := fun o => o.2 = f) ?_ fun o ho => ho ▸ ih o.1
    rcases q with (x | q | p) | ⟨i, t, x⟩
    iterate 2 exact .of_map _ fun _ => rfl
    · simp only [access]; split
      exacts [.pure _ rfl, .of_map _ fun _ => rfl]
    · simp only [access, Fn.spend, e.1, e.2, List.not_mem_nil, if_false, Nat.zero_lt_one, if_true]
      exact .pure _ rfl

theorem blank_joint {c : Front R Leak β} (t) {a f : Fn} (e₁ : Blank a) (e₂ : Blank f)
    {k : β × Low Y → W.M.Prog γ} {k' : β × Low Y → W.M.Prog δ} {Θ}
    (e : ∀ x t, Joint h h' Eq (k (x, t, a)) (k' (x, t, f)) Θ) :
    Joint h h' Eq (low Y c t a >>= k) (low Y c t f >>= k') Θ := by
  have fix : ∀ {g : Fn} {ε} (k : β × Low Y → W.M.Prog ε), Blank g → low Y c t g >>= k =
      low Y c t g >>= fun o => k (o.1, o.2.1, g) := fun {g ε} k hg => by
    have := blank_frame (c.sim Y.serve t) hg
    simp only [low, bind_map_left]
    generalize (c.sim Y.serve t).sim access g = p at this
    induction this with
    | pure a ha => rw [← ha]; rfl
    | query q k _ ih => exact congrArg (Comp.query q) (funext ih)
    | sample p k _ ih => exact congrArg (Comp.sample p) (funext ih)
  rw [fix k e₁, fix k' e₂]
  exact A.low (Ends.triv _) t (e₁.1.trans e₂.1.symm) (e₁.2.trans e₂.2.symm) fun x t _ _ => e x t

theorem keys_joint (u) {f : Fn} (e : Blank f) : Joint h h' Eq (firstKeys (S := S) Y v u (Y.init, {}))
    (low Y (keys u) Y.init f) fun o o' w w' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Keyed o.1 o.2.2 ∧ o'.2.2 = f ∧ w = w' := by
  induction u with
  | zero => exact .pure fun _ _ e => ⟨rfl, rfl, ⟨rfl, by simp⟩, rfl, e⟩
  | succ u ih =>
    rw [firstKeys, keys, low_bind]
    refine ih.bind ?_
    rintro ⟨ks, t, a⟩ ⟨_, _, _⟩ w _ p
    dsimp only at p
    obtain ⟨rfl, rfl, ⟨rfl, d⟩, rfl, rfl⟩ := p
    simp only [fn, functionality, low_map, ← low_inner, map_bind, map_pure]
    rw [map_eq_pure_bind]
    rename Fn => f
    refine blank_joint A t (Θ := fun (o o' : List (Scheme.Given Leak) × Low Y) w w' =>
      o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Keyed o.1 o.2.2 ∧ o'.2.2 = f ∧ w = w')
      (by exact ⟨rfl, rfl⟩) e (fun ⟨l, k⟩ t => .pure fun _ _ e => ?_) w w rfl
    dsimp only [Prod.map, id]
    have this' : ∀ k : Bytes × Bytes, decide (some k.2 ∉ ks.map (·.2.map Prod.snd) ∧ some k.2 ∉ ([] : List _) ∧
        (ks.filterMap Prod.snd).reverse.lookup k.1 = none) =
        ks.all fun g => g.2.all fun k' => k'.1 ≠ k.1 ∧ k'.2 ≠ k.2 := fun k => by
      rw [Bool.eq_iff_iff]
      simp only [List.lookup_eq_none_iff, List.mem_map, List.mem_reverse, List.mem_filterMap, List.all_eq_true,
        Option.all_eq_true, decide_eq_true_eq, Option.map_eq_some_iff, bne_iff_ne]
      exact ⟨fun ⟨a, _, c⟩ g m y e => ⟨fun x => c y ⟨g, m, e⟩ x.symm, fun x => a ⟨g, m, y, e, x⟩⟩,
        fun a => ⟨fun ⟨g, m, y, e, x⟩ => (a g m y e).2 x, List.not_mem_nil,
          fun y ⟨g, m, e⟩ x => (a g m y e).1 x.symm⟩⟩
    simp only [this']
    generalize hk : k.filter _ = k'
    refine ⟨trivial, trivial, ⟨by cases k' <;> simp, fun i j r ei ej => ?_⟩, trivial, e⟩
    have new : ∀ i : ℕ, (ks.map (·.2.map Prod.snd))[i]? = some (some r) → some r ≠ k'.map Prod.snd := by
      intro i ei c
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 c.symm
      have := (Option.filter_eq_some_iff.1 (hk.trans hx)).2
      rw [← this'] at this
      exact (of_decide_eq_true this).1 (List.mem_of_getElem? ei)
    rcases getElem?_snoc ei with c | ⟨p, c⟩ <;> rcases getElem?_snoc ej with c' | ⟨p', c'⟩
    exacts [d _ _ _ c c', absurd c' (new _ c), absurd c (new _ c'), p.trans p'.symm]

/-- Before the first call of the simulator only empty sessions are recorded. -/
def early (n : ℕ) : Fn := { sessions := List.replicate n none }

variable (D Y v out u lim) in
/-- The middle game after `n` empty sessions. -/
noncomputable def midFrom (n : ℕ) (Z : Env (qrom R M) (fun _ => False) Leak α) : W.M.Prog (α × Mid D × Low Y) := do
  let (made, t) ← firstKeys (S := S) Y v u (Y.init, {})
  let t ← tell Y (.names (Inside.refs made)) t
  Z.sim (step D Y v out made lim) ({ sessions := List.replicate n none }, t)

theorem boot_joint (n) {k : _ → _ → W.M.Prog γ} {k' : _ → W.M.Prog δ} {Θ}
    (e : ∀ made t a, Rel Len Used made { sessions := List.replicate n none } a {} (early n) →
      Joint h h' Eq (k made (t, a)) (k' (made, t, early n)) Θ) :
    Joint h h' Eq (firstKeys (S := S) Y v u (Y.init, {}) >>= fun o => tell Y (.names (Inside.refs o.1)) o.2 >>= k o.1)
      (low Y (boot u none) Y.init (early n) >>= k') Θ := by
  simp only [boot, Option.elim, low_bind, bind_assoc]
  refine (keys_joint A (f := early n) u ⟨rfl, rfl⟩).bind ?_
  rintro ⟨ks, t, a⟩ ⟨_, _, _⟩ w _ p
  dsimp only at p
  obtain ⟨rfl, rfl, ⟨rfl, d⟩, rfl, rfl⟩ := p
  have : ∀ {a} (k : Low Y → W.M.Prog γ), tell Y (.names (Inside.refs ks)) (t, a) >>= k =
      low Y (note (.names (Inside.refs ks))) t a >>= fun o => k o.2 := fun k => by rw [low_note, bind_map_left]
  simp only [this, low_map, bind_map_left]
  refine blank_joint A t ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ t => e ks t _ ?_) w w rfl
  have no : ∀ {ι : Type} (j : ℕ) (x : Option ι), (List.replicate n none)[j]? = some x → x = none :=
    fun _ _ e => List.eq_of_mem_replicate (List.mem_of_getElem? e)
  refine ⟨rfl, rfl, rfl, rfl, d, rfl, nofun, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, .nil,
    by simp [early], fun j x e => ?_, fun _ _ _ e => (nomatch no _ _ e), nofun⟩
  obtain rfl := no j x e
  exact ⟨none, List.getElem?_replicate_of_lt (by simpa using (List.getElem?_eq_some_iff.1 e).1), rfl⟩

include hD ho
theorem from_joint (Z : Env (qrom R M) (fun _ => False) Leak α) (n) :
    Joint h h' Eq (midFrom D Y u v lim out n Z)
      (Z.sim (idealStep S (simulator D Y u) v lim) (((none, {}), Y.init), early n))
      fun o o' _ _ => o.2.1.flags.Any ∨ o.1 = o'.1 := by
  induction Z generalizing n with
  | pure a =>
    intro w _ _
    exact .of_forall fun o ho _ e => .inr (by
      rw [Ends.holds (P := fun o => o.1 = a) (.bind' _ fun _ => .bind' _ fun _ => .pure _ rfl) _ _ o ho,
        Ends.holds (P := fun o => o.1 = a) (.pure _ rfl) _ _ _ e])
  | sample p k ih =>
    rintro w _ rfl
    have : (midFrom D Y u v lim out n (.sample p k)).run h w =
        p.bind fun b => (midFrom D Y u v lim out n (k b)).run h w := by
      simp only [midFrom, run_bind]
      rw [PMF.bind_comm]; congr 1; funext o; exact PMF.bind_comm ..
    rw [this]
    exact Lift.bind_same _ fun b _ => ih b n w w rfl
  | query q k ih =>
    have late : (∀ n, idealStep S (simulator D Y u) v lim q (((none, {}), Y.init), early n) =
        low Y (boot u none) Y.init (early n) >>= fun o =>
          idealStep S (simulator D Y u) v lim q (((some o.1, {}), o.2.1), o.2.2)) →
        Joint h h' Eq (midFrom D Y u v lim out n (.query q k))
          (Comp.sim (idealStep S (simulator D Y u) v lim) (.query q k) (((none, {}), Y.init), early n))
          fun o o' _ _ => o.2.1.flags.Any ∨ o.1 = o'.1 := fun e => by
      rw [sim_query, e, bind_assoc]
      exact boot_joint A n (k := fun made t => Comp.sim (step D Y v out made lim) (.query q k)
        ({ sessions := List.replicate n none }, t)) fun made t a r =>
        run_joint A hD ho (.query q k) (r := (((some made, {}), t), early n)) ⟨rfl, rfl, r⟩
    have call : ∀ (x : SimQ) (f : Fn), sim (simulator D Y u) (.inr x) (((none, {}), Y.init), f) =
        low Y (boot u none) Y.init f >>= fun o => sim (simulator D Y u) (.inr x) (((some o.1, {}), o.2.1), o.2.2) := by
      intro x f
      simp only [sim, fronted, low, sim_bind, sim_map, map_bind, bind_map_left]; rfl
    rcases q with ((I | q) | q) | q
    iterate 3
      refine late fun n => ?_
      simp only [idealStep, sim, fronted, low, sim_bind, sim_map, map_bind, bind_map_left]; rfl
    cases q with
    | hash _ x => exact x.elim
    | key => exact late fun n => by simp only [idealStep, functionality, call, bind_assoc]
    | cli q =>
      cases q with
      | load => exact late fun n => by simp only [idealStep, functionality, call, bind_assoc]
      | start =>
        have := ih ([], none) (n + 1)
        simp only [midFrom, early, List.replicate_succ'] at this
        exact this
      | finish j r =>
        have := ih ([], none) n
        have e : ∀ {ι : Type}, (List.replicate n (none : Option ι))[j]?.join = none := by
          intro ι; rw [List.getElem?_replicate]; split <;> rfl
        have e' : ∀ made t, Comp.sim (step D Y v out made lim) (.query (.inr (.cli (.finish j r))) k)
            ({ sessions := List.replicate n none }, t) = Comp.sim (step D Y v out made lim) (k ([], none))
            ({ sessions := List.replicate n none }, t) := fun made t => by
          erw [sim_query]; simp only [step, answer, e]; rfl
        have e₁ : midFrom D Y u v lim out n (.query (.inr (.cli (.finish j r))) k) =
            midFrom D Y u v lim out n (k ([], none)) :=
          congrArg (_ >>= ·) (funext fun o => congrArg (_ >>= ·) (funext (e' o.1)))
        rw [e₁]
        simp only [sim_query, idealStep, functionality, early, e]
        exact this
    | _ => exact ih _ n

/-- **Bookkeeping.** -/
theorem book (Z : Env (qrom R M) (fun _ => False) Leak α) (E : α → Prop) (w : τ) :
    Pr ((mid D Y v out u lim Z).run h w) (fun o => E o.1.1 ∧ ¬ o.1.2.flags.Any) ≤
      Pr ((Prod.fst <$> Z.sim (idealStep S (simulator D Y u) v lim) ((simulator D Y u).init, {})).run h' w)
        fun o => E o.1 := by
  have e : mid D Y v out u lim Z = Prod.map id Prod.fst <$> midFrom D Y u v lim out 0 Z := by
    simp only [mid, midFrom, map_bind]; rfl
  rw [e]
  have := ((from_joint (u := u) (v := v) (lim := lim) A hD ho Z 0).map (k := Prod.map id Prod.fst) (k' := Prod.fst)
    (Θ := fun o o' _ _ => o.2.flags.Any ∨ o.1 = o') fun _ _ _ _ => id) w w rfl
  exact (this.pr_le fun a b p ha => (p.resolve_left ha.2) ▸ ha.1).trans (add_zero _).le

end Sylvanite.Final.Uc.Mix
