import Nunatak.Engine.Keygen.Proof.Coupling.HopTie
/-! # The random functions of a run beside the points of the run

`Mirror` relates the points of one run to the tables of the random functions that the simulator's honest parties read.
`ans` is the host of an honest party in the simulator's mode, as a program that calls the oracles alone. A read of a random
function is coupled to the draw of its points. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

/-- The points of run `k` hold what the tables `tb` of its random functions hold. -/
structure Mirror (T : Table G κ Yb) (k : ℕ) (tb : Tables G Yb) : Prop where
  pair : ∀ s, T (.pair k s) = (tb.1 (.inr s)).map (·.2.pair)
  vals : ∀ s, T (.vals k s) = (tb.2 s (.inr s)).map (plainOf ·.2)
  keys : ∀ s, T (.keys k s) = (tb.2 s (.inr s)).map (keysOf ·.2)
  batch : ∀ s x, T (.batch k s x) = (tb.2 s (.inl x)).map (·.1)

/-- The run whose random functions or ideal functionality a point stands for. -/
def Pt.run : Pt G κ → Option ℕ
  | .pair k _ => some k | .vals k _ => some k | .keys k _ => some k | .batch k _ _ => some k | .idealBatch k _ => some k
  | .key k _ => some k | _ => none
/-- The points of the ideal functionality. -/
def Pt.ideal : Pt G κ → Prop
  | .idealBatch .. => True | .key .. => True | _ => False
theorem Mirror.congr {T T' : Table G κ Yb} {k : ℕ} {tb : Tables G Yb} (m : Mirror T k tb)
    (e : ∀ z, Pt.run z = some k → ¬ z.ideal → T' z = T z) : Mirror T' k tb :=
  ⟨fun s => (e _ rfl id).trans (m.pair s), fun s => (e _ rfl id).trans (m.vals s), fun s => (e _ rfl id).trans (m.keys s),
    fun s x => (e _ rfl id).trans (m.batch s x)⟩

/-! ## Uniform records -/

/-- A record with the values of the batches, as its values, its keys, the values of the batches and its pair key. -/
def recEquiv : Yb × KRec G ≃ (Plain G × Keys) × (Yb × Str32) where
  toFun w := ((plainOf w.2, keysOf w.2), (w.1, w.2.pair))
  invFun x := (x.2.1, ⟨x.2.2, x.1.1.digit, x.1.1.dealt, x.1.1.piece, x.1.1.rho, x.1.1.proof, fun q => x.1.2 (.salt q),
    x.1.2 .held, fun j => x.1.2 (.opening j), fun i => x.1.2 (.echo i), x.1.2 .hashSalt⟩)
  left_inv _ := rfl
  right_inv x := by
    refine Prod.ext (Prod.ext rfl (funext fun l => ?_)) rfl
    cases l <;> rfl
theorem unif_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
theorem unif_snd [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  exact (congrArg _ (funext fun a => PMF.map_id _)).trans (PMF.bind_const _ _)

variable [Fintype Yb] [Nonempty Yb]
theorem unif_pair : (unif (Yb × KRec G)).map (·.2.pair) = unif Str32 := by
  rw [← unif_snd (α := Yb) (β := Str32), ← unif_snd (α := Plain G × Keys) (β := Yb × Str32), ← unif_map_equiv recEquiv,
    PMF.map_comp, PMF.map_comp]; rfl
theorem unif_record : (unif (Yb × KRec G)).map (fun w => (plainOf w.2, keysOf w.2)) = unif (Plain G × Keys) := by
  rw [← unif_fst (α := Plain G × Keys) (β := Yb × Str32), ← unif_map_equiv recEquiv, PMF.map_comp]; rfl

/-! ## Points that a program leaves alone -/

/-- The program changes no point of `S`. -/
def Fixes (S : Pt G κ → Prop) (p : TProg G κ Yb α) : Prop :=
  ∀ T, ∀ r ∈ (lawWith table p T).support, ∀ z, S z → r.2 z = T z
namespace Fixes
variable {S : Pt G κ → Prop}
theorem pure (a : α) : Fixes (Yb := Yb) S (pure a) := fun T r hr z _ => by rw [mem_lawWith_pure.1 hr]
theorem bind {p : TProg G κ Yb α} {f : α → TProg G κ Yb β} (h : Fixes S p) (h' : ∀ a, Fixes S (f a)) :
    Fixes S (p >>= f) := fun T r hr z hz => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [h' _ _ r hr z hz, h _ x hx z hz]
theorem map {p : TProg G κ Yb α} (f : α → β) (h : Fixes S p) : Fixes S (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem point {z : Pt G κ} (h : ¬ S z) : Fixes (Yb := Yb) S (at' z) := fun T r hr y hy => by
  rw [at', lawWith_call] at hr
  obtain ⟨v, rfl, -⟩ := mem_seen _ _ hr
  exact update_of_ne (fun e : y = z => h (e ▸ hy)) _ _
theorem ite {b : Prop} [Decidable b] {p p' : TProg G κ Yb α} (h : Fixes S p) (h' : Fixes S p') :
    Fixes S (if b then p else p') := by split_ifs <;> assumption
theorem via {Q : Type} {R : Q → Type} {g : (x : Q) → TProg G κ Yb (R x)} (h : ∀ x, Fixes S (g x)) (p : Prog Q R α) :
    Fixes S (p.via g) := fun T r hr => by
  rw [lawWith_via] at hr
  exact lawWith_inv (Inv := fun T' => ∀ z, S z → T' z = T z)
    (fun x T' i r hr z hz => (h x T' r hr z hz).trans (i z hz)) p (fun _ _ => rfl) r hr
end Fixes

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

theorem fixes_resolve (k : ℕ) (s : Str64) (kf : Party → Keys) (x : ACall G) :
    Fixes (κ := κ) (Yb := Yb) (fun z => z.run ≠ none) (resolve c k s kf x) := by
  have p : ∀ z : Pt G κ, z.run = none → Fixes (Yb := Yb) (fun z => z.run ≠ none) (at' z) := fun z h => .point (by simp [h])
  rcases x with _ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> simp only [resolve]
  · exact p _ rfl
  · exact .ite (p _ rfl) (.map _ (p _ rfl))
  · exact .ite (p _ rfl) (p _ rfl)
  · exact .ite (p _ rfl) (.bind (p _ rfl) fun _ => p _ rfl)
  · exact .ite (p _ rfl) (p _ rfl)
  · exact .ite (p _ rfl) (p _ rfl)
theorem fixes_runCode (k : ℕ) (st : PState G κ) (p : AProg G α) :
    Fixes (fun z => z.run ≠ none) (runCode F c k st p) := .via (fixes_resolve c _ _ _) _

/-- The points that a step in run `k` leaves alone: those of other runs and those of the ideal functionality. -/
def Still (k : ℕ) (z : Pt G κ) : Prop := (z.run ≠ none ∧ z.run ≠ some k) ∨ z.ideal
theorem fixes_pStep (k : ℕ) (r : Run G κ Yb) (i : Party) (ext : Over) (inbox : Outbox G κ) :
    Fixes (Still k) (pStep F c expandA false k r i ext inbox) := by
  have code : ∀ {α : Type} (st : PState G κ) (p : AProg G α), Fixes (Still k) (runCode F c k st p) := fun st p T r hr z hz =>
    fixes_runCode F c k st p T r hr z (by rcases hz with h | h; exacts [h.1, by cases z <;> simp_all [Pt.ideal, Pt.run]])
  have p : ∀ z : Pt G κ, (z.run = none ∨ z.run = some k) → ¬ z.ideal → Fixes (Yb := Yb) (Still k) (at' z) :=
    fun z h h' => .point (by unfold Still; tauto)
  have d : ∀ q ss s, Fixes (Still k) (derive (κ := κ) F c k q ss s) := fun _ _ _ => .ite (p _ (Or.inr rfl) id) (.pure _)
  unfold pStep
  refine .ite (.pure _) (.ite (.pure _) (.ite ?_ (.ite (.pure _) (.bind (p _ (Or.inr rfl) id) fun _ => code _ _))))
  unfold step₂; dsimp only; split
  · exact .pure _
  refine .bind (p _ (Or.inl rfl) id) fun _ => .bind (d _ _ _) fun _ => .bind (d _ _ _) fun _ => .ite (.pure _) (.bind ?_ fun _ => code _ _)
  exact .bind (p _ (Or.inr rfl) id) fun _ => .bind (p _ (Or.inr rfl) id) fun _ => .pure _

/-! ## The host of an honest party in the simulator's mode -/

/-- Answers the calls of honest party `i` as the simulator's mode does. -/
def ans (coins : Party → Party → κ.Coins) (u : Str32) (i : Party) :
    (x : PCall G κ) → Tables G Yb → OProg G κ (x.Reply × Tables G Yb)
  | .oracle x, T => (·, T) <$> call (R := Call.Reply) x
  | .derive p ss s, T => if p = c then (fun v => (v.1.2.pair, (v.2, T.2))) <$> lookupRec T.1 (.inr s)
      else pure ((F ss (.inr s)).2.pair, T)
  | .seed p k s, T => if p = c then (fun v => (v.1.2, (T.1, update T.2 s v.2))) <$> lookupRec (T.2 s) (.inr s)
      else pure ((F k (.inr s)).2, T)
  | .keypair j, T => pure (kemAns c coins u i (.keypair j), T)
  | .encaps j ek, T => pure (kemAns c coins u i (.encaps j ek), T)
  | .decaps j ct, T => pure (kemAns c coins u i (.decaps j ct), T)

theorem via_lookupRec {Q Q' N : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
    (T : N → Option (Yb × KRec G)) (x : N) : (lookupRec T x).via g = lookupRec T x := by
  unfold lookupRec; split <;> rfl
theorem answer_sim {X : Type} {RX : X → Type} (r : Run G κ Yb) (i : Party) (x : PCall G κ) (T : Tables G Yb) :
    answer (X := X) (RX := RX) F c .sim r i x T = (ans F c r.coins r.key i x T).via oracle := by
  cases x <;> simp only [answer, ans, Mode.sim, kemAns, pairRec, valsRec]
  · rfl
  · split_ifs
    · simp only [via_map, via_lookupRec, Functor.map_map]
    · rfl
  · split_ifs
    · simp only [via_map, via_lookupRec, Functor.map_map]
    · rfl
  · rfl
  · rfl
  · split_ifs <;> rfl
theorem serve_sim {X : Type} {RX : X → Type} (r : Run G κ Yb) (i : Party) (p : Prog (PCall G κ) PCall.Reply α)
    (T : Tables G Yb) :
    p.serve (answer (X := X) (RX := RX) F c .sim r i) T = (p.serve (ans F c r.coins r.key i) T).via oracle := by
  rw [via_serve]; exact congrArg (p.serve · T) (funext fun x => funext fun T => answer_sim F c r i x T)

/-! ## Reads of the random functions -/

variable {T : Table G κ Yb} {O : OTab G κ}
omit [Fintype Yb] [Nonempty Yb] in
theorem update_same {z : Pt G κ} {v : z.Val Yb} (h : T z = some v) : update T z (some v) = T := by
  rw [← h, update_eq_self]

theorem joint_of_eq {γ : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} {ν : PMF γ} {f : γ → α} {g : γ → β}
    (e : p = ν.map f) (e' : p' = ν.map g) (h : ∀ x, Rel (f x) (g x)) : Joint Rel p p' :=
  e ▸ e' ▸ Joint.of_map ν f g fun x _ => h x

/-- A read of a random function against the draw of one point. -/
theorem hop_look (t : Tie T O) {N : Type} (tb : N → Option (Yb × KRec G)) (x : N) {z : Pt G κ}
    (g : Yb × KRec G → z.Val Yb) (hl : (unif _).map g = z.law) (hz : T z = (tb x).map g) (hn : z.name = none)
    (hp : ∀ y, z ≠ .pub y) :
    Hop (fun a b => a = (z.view (g b.1.1), update T z (some (g b.1.1))) ∧ b.1.2 = update tb x (some b.1.1) ∧ Tie a.2 b.2)
      (at' z) T (lookupRec tb x) O := by
  unfold Hop Until lookupRec
  rw [at', lawWith_call]
  rcases e : tb x with _ | w
  · rw [e, Option.map_none] at hz
    rw [table, seen_none _ _ hz, ← hl, PMF.map_comp, lawWith_sample_seq]
    refine Joint.of_map (unif _) _ (fun w => ((w, update tb x (some w)), O)) fun w _ => ?_
    by_cases nh : HitKey (update T z (some (g w)))
    · exact Or.inl nh
    · exact Or.inr ⟨rfl, rfl, t.outer hz hn hp nh⟩
  · rw [e, Option.map_some] at hz
    rw [table, seen_some _ _ hz]
    exact Joint.pure (Or.inr ⟨by rw [update_same hz], by rw [← e, update_eq_self], t⟩)

/-- A read of the honest pair's record against the draw of its values and its keys. -/
theorem hop_record (t : Tie T O) {k : ℕ} {tb : Tables G Yb} (m : Mirror T k tb) (s : Str64) :
    Hop (fun a b => a.1 = plainOf b.1.1.2 ∧ update tb.2 s b.1.2 s (.inr s) = some b.1.1 ∧ Tie a.2 b.2 ∧
        Mirror a.2 k (tb.1, update tb.2 s b.1.2)) (readRec false k s) T (lookupRec (tb.2 s) (.inr s)) O := by
  have hv := m.vals s
  have hk := m.keys s
  unfold Hop Until lookupRec readRec
  simp only [at', lawWith_call_seq, Bool.false_eq_true, if_false]
  rcases e : tb.2 s (.inr s) with _ | w
  · rw [e, Option.map_none] at hv hk
    have hk' : ∀ v, update T (.vals k s) (some v) (.keys k s) = none := fun v => by rw [update_of_ne (by simp), hk]
    simp only [table, seen_none _ _ hv, PMF.bind_map, Function.comp_def, seen_none _ _ (hk' _), lawWith_pure]
    have : ((Pt.vals (G := G) (κ := κ) k s).law (Yb := Yb)).bind (fun v => ((Pt.keys (G := G) (κ := κ) k s).law (Yb := Yb)).bind
        fun u => PMF.pure (v, update (update T (.vals k s) (some v)) (.keys k s) (some u))) =
        (unif (Yb × KRec G)).map fun w => (plainOf w.2,
          update (update T (.vals k s) (some (plainOf w.2))) (.keys k s) (some (keysOf w.2))) := by
      rw [show (fun w : Yb × KRec G => (plainOf w.2,
          update (update T (.vals k s) (some (plainOf w.2))) (.keys k s) (some (keysOf w.2)))) =
        (fun x : Plain G × Keys => (x.1, update (update T (.vals k s) (some x.1)) (.keys k s) (some x.2))) ∘
          fun w => (plainOf w.2, keysOf w.2) from rfl, ← PMF.map_comp, unif_record, unif_prod, PMF.map_bind]
      simp only [PMF.map_comp]; rfl
    refine joint_of_eq (g := fun w => ((w, @update _ _ (fun _ _ => propDecidable _) (tb.2 s) (.inr s) (some w)), O)) this
      (by rw [lawWith_sample_seq]; rfl) fun w => ?_
    dsimp only
    by_cases nh : HitKey (update (update T (.vals k s) (some (plainOf w.2))) (.keys k s) (some (keysOf w.2)))
    · exact Or.inl nh
    have t' := t.outer (v := plainOf w.2) hv rfl (by simp) fun h => nh (hit_mono _ _ (extends_update (Or.inr (hk' _))) h)
    refine Or.inr ⟨rfl, by simp, t'.outer (hk' _) rfl (by simp) nh, fun s' => ?_, fun s' => ?_, fun s' => ?_,
      fun s' x => ?_⟩
    · simpa using m.pair s'
    · by_cases h : s' = s
      · subst h; simp
      · simpa [h] using m.vals s'
    · by_cases h : s' = s
      · subst h; simp
      · simpa [h] using m.keys s'
    · by_cases h : s' = s
      · subst h; simpa using m.batch s' x
      · simpa [h] using m.batch s' x
  · rw [e, Option.map_some] at hv hk
    simp only [table, seen_some _ _ hv, PMF.pure_bind, seen_some _ _ hk]
    exact Joint.pure (Or.inr ⟨rfl, by rw [update_self]; exact e, t, by rw [update_eq_self]; exact m⟩)

end Nunatak.Engine.Keygen.Couple
