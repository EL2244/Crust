import Sylvanite.Proof.Math.Passwords.RevealView
import Sylvanite.Proof.Math.Passwords.ToolsRun
/-! The law of keyed hashing with reveals. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Uc Sylvanite.Comp Privacy
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {U Rest P K α : Type}
  {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
  [DecidableEq U] [DecidableEq Rest] (ins : Rest → O → Bytes) (idx : Rest → U)

/-- The view in which the hash function agrees with the keyed hash under all secrets. -/
noncomputable def seenAll (V : U → Prop) (pt : Point → Src U) :
    ∀ q : X, Comp (Base U Rest P) (BaseR O RP) (RX O q)
  | .inl s => seenHash ins idx true (fun _ => True) s
  | .inr p => seenAt blank ins idx true V pt (.inr p)

noncomputable def pstep : ∀ q : KSig ef U Rest P, ef.τ × (U → Prop) →
    Comp (Base U Rest P) (BaseR O RP) (KAns ef RP q × ef.τ × (U → Prop))
  | .inl (.inl e), s => (fun o => (o.1, o.2, s.2)) <$>
      (ef.impl e.1 s.1).subst (seenAll (blank := blank) ins idx s.2 e.2)
  | .inl (.inr q), s => (·, s) <$> seenAll (blank := blank) ins idx s.2 (fun _ => .orig) q
  | q, s => kstep ef blank ins idx true q s

/-! ### The patch -/
abbrev YR (O : Type) (RP : P → Type) : X ⊕ Rest ⊕ P → Type := SumR (RX O) (SumR (fun _ => Block) RP)

def kU : ∀ q : Base U Rest P, Comp (U ⊕ (X ⊕ Rest ⊕ P)) (SumR (fun _ => O) (YR O RP)) (BaseR O RP q)
  | .inl x => Comp.ask (R := SumR (fun _ => O) (YR O RP)) (.inr (.inl x))
  | .inr (.inl u) => Comp.ask (R := SumR (fun _ => O) (YR O RP)) (.inl u)
  | .inr (.inr (.inl r)) => Comp.ask (R := SumR (fun _ => O) (YR O RP)) (.inr (.inr (.inl r)))
  | .inr (.inr (.inr p)) => Comp.ask (R := SumR (fun _ => O) (YR O RP)) (.inr (.inr (.inr p)))

theorem renames_kU : Renames (kU (O := O) (U := U) (Rest := Rest) (RP := RP)) := ⟨fun d => out_rename _
  (fun q q' => q' = Sum.elim (.inr ∘ .inl) (Sum.elim .inl (.inr ∘ .inr)) q)
  (by rintro (a | a | a) (b | b | b) _ rfl h <;> simp_all)
  (by rintro (a | a | a | a) <;> exact ⟨_, rfl, id, (id_map _).symm, PMF.map_id _⟩) d⟩

/-- The secrets are `κ` and the ideal hash is never read. -/
noncomputable def secretsAt (κ : U → O) : ∀ q : Base U Rest P, Comp (X ⊕ P) (SumR (RX O) RP) (BaseR O RP q)
  | .inl x => Comp.ask (R := SumR (RX O) RP) (.inl x)
  | .inr (.inl u) => .pure (κ u)
  | .inr (.inr (.inl _)) => .pure (Classical.arbitrary Block)
  | .inr (.inr (.inr p)) => Comp.ask (R := SumR (RX O) RP) (.inr p)

def plainY : ∀ q : X ⊕ P, Comp (X ⊕ Rest ⊕ P) (YR O RP) (SumR (RX O) RP q)
  | .inl x => Comp.ask (R := YR O RP) (.inl x)
  | .inr p => Comp.ask (R := YR O RP) (.inr (.inr p))

noncomputable def patchY (κ : U → O) : ∀ q : X ⊕ P, Comp (X ⊕ Rest ⊕ P) (YR O RP) (SumR (RX O) RP q)
  | .inl (.inl s) => (seenHash ins idx true (fun _ => True) s).subst fun q => (kU q).subst (fixC κ)
  | q => plainY q

variable {ins} {π : O → K} {lam : ℝ≥0∞} (hi : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
include hi

theorem seenHash_of {V : U → Prop} {r a} (hV : V (idx r)) :
    seenHash (RP := RP) ins idx true V (ins r a) = secretOf (idx r) >>= fun b =>
      if ins r b = ins r a then idealOf r else oracleAt (ins r a) := by
  classical
  have h : true = true ∧ ∃ r', (∃ a', ins r' a' = ins r a) ∧ V (idx r') := ⟨rfl, r, ⟨a, rfl⟩, hV⟩
  obtain ⟨a', e⟩ := h.2.choose_spec.1
  have e' := (hi _ _ _ _ e).1
  rw [seenHash, dif_pos h]
  simp only [e']

omit hi in
theorem seenHash_not {V : U → Prop} {s} (h : ¬ ∃ r, (∃ a, ins r a = s) ∧ V (idx r)) :
    seenHash (RP := RP) ins idx true V s = oracleAt s := dif_neg fun h' => h h'.2

theorem out_patchY (κ : U → O) (d : Comp (X ⊕ P) (SumR (RX O) RP) α) :
    out (unif _) (d.subst (patchY ins idx κ)) [] = out (unif _) (d.subst (plainY (Rest := Rest))) [] := by
  rw [out_rename plainY (fun q q' => q' = Sum.map id .inr q)
    (by rintro (a | a) (b | b) _ rfl h <;> simp_all)
    (by rintro (a | a) <;> exact ⟨_, rfl, id, (id_map _).symm, PMF.map_id _⟩)]
  refine out_rename _ (fun q q' => q' = Sum.map id .inr q ∨
    ∃ r, q' = .inr (.inl r) ∧ q = .inl (.inl (ins r (κ (idx r))))) ?_ ?_ d
  · rintro q₁ q₂ _ (rfl | ⟨r, rfl, rfl⟩) (h | ⟨r', h, rfl⟩)
    · rcases q₁ with a | a <;> rcases q₂ with b | b <;> simp_all
    · rcases q₁ with a | a <;> simp at h
    · rcases q₂ with a | a <;> simp at h
    · cases h; rfl
  · rintro ((s | p) | p)
    · by_cases h : ∃ r, (∃ a, ins r a = s) ∧ True
      · obtain ⟨r, ⟨a, rfl⟩, -⟩ := h
        by_cases e : ins r (κ (idx r)) = ins r a
        · refine ⟨.inr (.inl r), .inr ⟨r, rfl, by rw [e]⟩, id, ?_, PMF.map_id _⟩
          simp only [patchY, seenHash_of idx hi (V := fun _ => True) trivial]
          simp [secretOf, kU, fixC, e, idealOf]
        · refine ⟨_, .inl rfl, id, ?_, PMF.map_id _⟩
          simp only [patchY, seenHash_of idx hi (V := fun _ => True) trivial]
          simp [secretOf, kU, fixC, e, oracleAt]
      · refine ⟨_, .inl rfl, id, ?_, PMF.map_id _⟩
        simp only [patchY, seenHash_not idx (V := fun _ => True) h]; rfl
    all_goals exact ⟨_, .inl rfl, id, (id_map _).symm, PMF.map_id _⟩

theorem out_pstep (c : Comp (KSig ef U Rest P) (KAns ef RP) α) (s) :
    out (unif _) (Prod.fst <$> c.sim (kstep ef blank ins idx false) s) [] =
      out (unif _) (Prod.fst <$> c.sim (pstep (blank := blank) ins idx) s) [] := by
  refine close_zero (renames_kU.close renames_kU fun κ => .of_eq ?_)
  have pt : ∀ V pt p (J : ∀ q : X ⊕ P, Comp (X ⊕ Rest ⊕ P) (YR O RP) (SumR (RX O) RP q)),
      J (.inl (.inr p)) = plainY (.inl (.inr p)) →
      ((seenAt blank ins idx true V pt (.inr p)).subst fun q => (kU q).subst (fixC κ)) =
        ((seenAt blank ins idx false V pt (.inr p)).subst (secretsAt κ)).subst J := fun V pt p J h => by
    simp only [seenAt]
    cases pt p with
    | sec u => dsimp only; split_ifs <;> rfl
    | blank => rfl
    | orig => exact ((bind_pure' _).trans h).symm
  have h1 : ∀ q s, ((kstep ef blank ins idx false q s).subst fun q => (kU (RP := RP) q).subst (fixC κ)) =
      ((kstep ef blank ins idx false q s).subst (secretsAt κ)).subst plainY := by
    rintro ((e | s | p) | (r | W | u) | p) ⟨t, V⟩
    · simp only [kstep, subst_map, subst_subst]
      congr 2; funext x
      rcases x with s | p
      · simp only [seenAt, seenHash_false]; rfl
      · exact (pt V e.2 p _ rfl).trans (subst_subst _ _ _)
    · simp only [kstep, seenAt, seenHash_false]; rfl
    · rfl
    · rfl
    · rfl
    · simp only [kstep]; split_ifs <;> rfl
    · rfl
  have h2 : ∀ q s, ((pstep (ef := ef) (blank := blank) ins idx q s).subst fun q => (kU (RP := RP) q).subst (fixC κ)) =
      ((kstep ef blank ins idx false q s).subst (secretsAt κ)).subst (patchY ins idx κ) := by
    rintro ((e | s | p) | (r | W | u) | p) ⟨t, V⟩
    · simp only [pstep, kstep, subst_map, subst_subst]
      congr 2; funext x
      rcases x with s | p
      · simp only [seenAt, seenHash_false, seenAll]
        exact ((bind_pure' _).trans (bind_pure' (patchY ins idx κ (.inl (.inl s))))).symm
      · exact (pt V e.2 p (patchY ins idx κ) rfl).trans (subst_subst _ _ _)
    · simp only [pstep, kstep, seenAt, seenHash_false, seenAll, subst_map]
      exact congrArg _ (bind_pure' _).symm
    · rfl
    · simp [pstep, kstep, secretOf, oracleAt, idealOf, secretsAt, patchY, kU, fixC,
        seenHash_of idx hi (V := fun _ => True) trivial]
    · rfl
    · simp only [pstep, kstep]; split_ifs <;> rfl
    · rfl
  simp only [subst_map, subst_sim, h1, h2]
  simp only [← subst_sim, ← subst_map]
  exact (out_patchY idx hi κ _).symm

/-! ### Fixed functions -/
omit hi
abbrev VI (U : Type) := (U → Prop) × (Point → Src U)
variable (ins)

open Classical in
noncomputable def hashAt (ω : ∀ q : Base U Rest P, BaseR O RP q) (V : U → Prop) (s : Bytes) : Block :=
  if h : ∃ r, (∃ a, ins r a = s) ∧ V (idx r) then
    if ins h.choose (ω (.inr (.inl (idx h.choose)))) = s then ω (.inr (.inr (.inl h.choose))) else ω (.inl (.inl s))
  else ω (.inl (.inl s))

/-- The oracle under the view `i`; `all` patches the hash under every secret. -/
noncomputable def viewAt (blank : O) (ω : ∀ q : Base U Rest P, BaseR O RP q) (all : Prop) (i : VI U) : ∀ x, RX O x :=
  both (hashAt ins idx ω fun u => all ∨ i.1 u)
    (ptAt blank (fun p => ω (.inl (.inr p))) (fun u => ω (.inr (.inl u))) i.1 i.2)

open Classical in
noncomputable def vI (ω : ∀ q : Base U Rest P, BaseR O RP q) : ∀ q : KSig ef U Rest P, (U → Prop) →
    Comp (ISig ef (VI U)) (IAns ef) (KAns ef RP q × (U → Prop))
  | .inl (.inl e), V => (·, V) <$> Comp.ask (R := IAns ef) (.inl (e.1, V, e.2))
  | .inl (.inr x), V => (·, V) <$> Comp.ask (R := IAns ef) (.inr (x, V, fun _ => .orig))
  | .inr (.inl (.hash r)), V => .pure (ω (.inr (.inr (.inl r))), V)
  | .inr (.inl (.reveal W)), V => .pure ((), fun u => W u ∨ V u)
  | .inr (.inl (.read u)), V => .pure (if V u then ω (.inr (.inl u)) else blank, V)
  | .inr (.inr p), V => .pure (ω (.inr (.inr (.inr p))), V)

theorem eval_seenHash (ω : ∀ q : Base U Rest P, BaseR O RP q) (V s) :
    (seenHash ins idx true V s).eval ω = PMF.pure (hashAt ins idx ω V s) := by
  unfold seenHash hashAt
  by_cases h : ∃ r, (∃ a, ins r a = s) ∧ V (idx r)
  · rw [dif_pos ⟨rfl, h⟩, dif_pos h]
    simp only [secretOf, ask_bind, Comp.eval]
    split_ifs <;> exact eval_ask _ _
  · rw [dif_neg fun h' => h h'.2, dif_neg h]; exact eval_ask _ _

theorem eval_seenAt (ω : ∀ q : Base U Rest P, BaseR O RP q) (V pt x) :
    (seenAt blank ins idx true V pt x).eval ω = PMF.pure (viewAt ins idx blank ω False (V, pt) x) := by
  rcases x with s | p
  · simp [seenAt, eval_seenHash, viewAt, both]
  · simp only [seenAt, viewAt, both, ptAt]
    cases pt p with
    | sec u => dsimp only; split_ifs; exacts [eval_ask _ _, rfl]
    | blank => rfl
    | orig => exact eval_ask _ _

theorem eval_seenAll (ω : ∀ q : Base U Rest P, BaseR O RP q) (V pt x) :
    (seenAll (blank := blank) ins idx V pt x).eval ω = PMF.pure (viewAt ins idx blank ω True (V, pt) x) := by
  rcases x with s | p
  · simp [seenAll, eval_seenHash, viewAt, both]
  · exact eval_seenAt ins idx ω V pt (.inr p)

theorem eval_kstep (ω : ∀ q : Base U Rest P, BaseR O RP q) (q : KSig ef U Rest P) (t V) :
    (kstep ef blank ins idx true q (t, V)).eval ω =
      ((vI (blank := blank) ω q V).run (stepJ ef (viewAt ins idx blank ω False)) t).map
        fun o => (o.1.1, o.2, o.1.2) := by
  rcases q with (e | x) | (r | W | u) | p
  · simp only [kstep, vI, eval_map, run_map, run_ask, stepJ, PMF.map_comp,
      eval_subst_of _ _ _ (eval_seenAt ins idx ω V e.2)]; rfl
  · simp [kstep, vI, stepJ, eval_seenAt, PMF.pure_map]
  · simp [kstep, vI, idealOf, PMF.pure_map]
  · simp [kstep, vI, PMF.pure_map]
  · simp only [kstep, vI]; split_ifs <;> simp [secretOf, PMF.pure_map]
  · simp [kstep, vI, PMF.pure_map]

theorem eval_pstep (ω : ∀ q : Base U Rest P, BaseR O RP q) (q : KSig ef U Rest P) (t V) :
    (pstep (blank := blank) ins idx q (t, V)).eval ω =
      ((vI (blank := blank) ω q V).run (stepJ ef (viewAt ins idx blank ω True)) t).map
        fun o => (o.1.1, o.2, o.1.2) := by
  rcases q with (e | x) | (r | W | u) | p
  · simp only [pstep, vI, eval_map, run_map, run_ask, stepJ, PMF.map_comp,
      eval_subst_of _ _ _ (eval_seenAll ins idx ω V e.2)]; rfl
  · simp [pstep, vI, stepJ, eval_seenAll, PMF.pure_map]
  · exact (eval_kstep (blank := blank) ins idx ω (.inr (.inl (.hash r))) t V).trans (by simp [vI])
  · exact (eval_kstep (blank := blank) ins idx ω (.inr (.inl (.reveal W))) t V).trans (by simp [vI])
  · exact (eval_kstep (blank := blank) ins idx ω (.inr (.inl (.read u))) t V).trans (by simp [vI])
  · exact (eval_kstep (blank := blank) ins idx ω (.inr (.inr p)) t V).trans (by simp [vI])

theorem pr_eval_sim {ω : ∀ q : Base U Rest P, BaseR O RP q} {Ω}
    {st : ∀ q : KSig ef U Rest P, ef.τ × (U → Prop) →
      Comp (Base U Rest P) (BaseR O RP) (KAns ef RP q × ef.τ × (U → Prop))}
    (h : ∀ q t V, (st q (t, V)).eval ω =
      ((vI (blank := blank) ω q V).run (stepJ ef Ω) t).map fun o => (o.1.1, o.2, o.1.2))
    (c : Comp (KSig ef U Rest P) (KAns ef RP) α) (t V) (E : α → Prop) :
    Pr ((Prod.fst <$> c.sim st (t, V)).eval ω) E =
      Pr ((c.sim (vI (blank := blank) ω) V).run (stepJ ef Ω) t) fun o => E o.1.1 := by
  induction c generalizing t V with
  | pure a => simp
  | sample p k ih =>
    simp only [sim_sample, run_sample, pr_bind_ex, ← ih]; exact pr_bind_ex ..
  | query q k ih =>
    simp only [sim_query, map_bind, eval_bind, run_bind, pr_bind_ex, h, ex_map, ih]

/-! ### The weight on unrevealed secrets -/

/-- `x` is keyed with an unrevealed secret. -/
def Hot (κ : U → O) (V : U → Prop) (x : X) : Prop := ∃ r, ¬ V (idx r) ∧ x = .inl (ins r (κ (idx r)))

open Classical in
noncomputable def hot (V : U → Prop) (x : X) : Comp (Base U Rest P) (BaseR O RP) ℕ :=
  if h : ∃ r, ¬ V (idx r) ∧ ∃ a, x = .inl (ins r a) then
    (fun a => if x = .inl (ins h.choose a) then 1 else 0) <$> secretOf (idx h.choose)
  else .pure 0

def plus {Q : Type} {R : Q → Type} (a b : Comp Q R ℕ) : Comp Q R ℕ := a >>= fun n => (n + ·) <$> b

theorem ex_eval_plus {Q : Type} {R : Q → Type} (a b : Comp Q R ℕ) (ω) :
    Ex ((plus a b).eval ω) (↑) = Ex (a.eval ω) (↑) + Ex (b.eval ω) (↑) := by
  simp only [plus, eval_bind, eval_map, ex_bind, ex_map, Nat.cast_add, ex_add, ex_const]

theorem ex_out_plus {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    (a b : Comp Q R ℕ) (L) :
    Ex (out (unif R) (plus a b) L) (↑) = Ex (out (unif R) a L) (↑) + Ex (out (unif R) b L) (↑) := by
  simp only [ex_out_overlay, ex_eval_plus]
  exact lintegral_add_left ((meas_eval a _).comp (meas_overlay L)) _

noncomputable def hots (V : U → Prop) : List X → Comp (Base U Rest P) (BaseR O RP) ℕ
  | [] => .pure 0
  | x :: l => plus (hot ins idx V x) (hots V l)

variable (peek : ef.E → ef.τ → PMF (List X))
noncomputable def klooks : KSig ef U Rest P → ef.τ → PMF (List X)
  | .inl (.inl e), t => peek e.1 t
  | .inl (.inr x), _ => PMF.pure [x]
  | .inr _, _ => PMF.pure []

/-- Counts the inputs looked at that are keyed with an unrevealed secret. -/
noncomputable def cnt : Comp (KSig ef U Rest P) (KAns ef RP) α → ef.τ × (U → Prop) →
    Comp (Base U Rest P) (BaseR O RP) ℕ
  | .pure _, _ => .pure 0
  | .query q k, s => plus (.sample (klooks peek q s.1) (hots ins idx s.2))
      (kstep ef blank ins idx true q s >>= fun o => cnt (k o.1) o.2)
  | .sample p k, s => .sample p fun b => cnt (k b) s

variable {ins}
include hi

open Classical in
theorem eval_hots (ω : ∀ q : Base U Rest P, BaseR O RP q) (V) (l : List X) :
    Ex ((hots ins idx V l).eval ω) (↑) =
      (l.countP fun x => Hot ins idx (fun u => ω (.inr (.inl u))) V x : ℕ) := by
  induction l with
  | nil => simp [hots, ex_pure]
  | cons x l ih =>
    rw [hots, ex_eval_plus, ih, List.countP_cons, Nat.cast_add, add_comm]
    congr 1
    unfold hot
    split_ifs with h h' h'
    · obtain ⟨r, -, e⟩ := of_decide_eq_true h'
      obtain ⟨a, e'⟩ := h.choose_spec.2
      have : h.choose = r := (hi _ _ _ _ (Sum.inl.inj (e'.symm.trans e))).1
      subst this
      simp only [secretOf, eval_map, eval_ask, ex_map, ex_pure]
      rw [if_pos e]
    · simp only [secretOf, eval_map, eval_ask, ex_map, ex_pure]
      rw [if_neg fun e => h' (decide_eq_true ⟨_, h.choose_spec.1, e⟩)]
    · obtain ⟨r, hr, e⟩ := of_decide_eq_true h'
      exact absurd ⟨r, hr, _, e⟩ h
    · simp [Comp.eval, ex_pure]

theorem eval_cnt (ω : ∀ q : Base U Rest P, BaseR O RP q) (c : Comp (KSig ef U Rest P) (KAns ef RP) α) (t V) :
    Ex ((cnt (blank := blank) ins idx peek c (t, V)).eval ω) (↑) =
      totJ ef peek (fun i => Hot ins idx (fun u => ω (.inr (.inl u))) i.1) (viewAt ins idx blank ω False)
        (c.sim (vI (blank := blank) ω) V) t := by
  induction c generalizing t V with
  | pure a => simp [cnt, totJ, ex_pure]
  | sample p k ih => simp only [cnt, Comp.eval, ex_bind, ih, sim_sample, totJ]
  | query q k ih =>
    simp only [cnt, ex_eval_plus, Comp.eval, ex_bind, eval_bind, eval_hots idx hi, eval_kstep, ex_map, ih]
    rcases q with (e | x) | (r | W | u) | p
    · simp only [vI, run_map, run_ask, ex_map]; rfl
    · simp only [vI, run_map, run_ask, ex_map]; rfl
    all_goals simp [vI, klooks, ex_pure]

variable (hl : ∀ k, Pr (PMF.uniformOfFintype O) (π · = k) ≤ lam)
include hl

theorem out_hots {V : U → Prop} {L : Log (Base U Rest P) (BaseR O RP)}
    (hL : ∀ u, ¬ V u → L.get (.inr (.inl u)) = none) (l : List X) :
    Ex (out (unif _) (hots ins idx V l) L) (↑) ≤ l.length * lam := by
  classical
  induction l with
  | nil => simp [hots, ex_pure]
  | cons x l ih =>
    rw [hots, ex_out_plus, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine add_le_add ih ?_
    unfold hot
    split_ifs with h
    · obtain ⟨a, e⟩ := h.choose_spec.2
      simp only [out, secretOf, run_map, run_ask, ro_of_none _ (hL _ h.choose_spec.1), ex_map]
      refine le_trans (ex_mono _ fun b _ => ?_) ((pr_eq_ex _ _).ge.trans (hl (π a)))
      split_ifs with h1 h2
      · simp
      · exact absurd (hi _ _ _ _ (Sum.inl.inj (h1.symm.trans e))).2 h2
      all_goals simp
    · simp [ex_pure]

omit hi hl in
theorem kstep_unread (q : KSig ef U Rest P) (s) {L : Log (Base U Rest P) (BaseR O RP)}
    (hL : ∀ u, ¬ s.2 u → L.get (.inr (.inl u)) = none) :
    ∀ o ∈ ((kstep ef blank ins idx true q s).run (ro (unif _)) L).support,
      ∀ u, ¬ o.1.2.2 u → o.2.get (.inr (.inl u)) = none := by
  classical
  let w : Base U Rest P → ℕ := fun | .inr (.inl u) => if s.2 u then 0 else 1 | _ => 0
  have keep : ∀ {β : Type} (c : Comp (Base U Rest P) (BaseR O RP) β), c.Cost w 0 → ∀ L,
      (∀ u, ¬ s.2 u → L.get (.inr (.inl u)) = none) → ∀ o ∈ (c.run (ro (unif _)) L).support,
        ∀ u, ¬ s.2 u → o.2.get (.inr (.inl u)) = none := fun c hc => by
    induction c with
    | pure a => intro L h o ho; simp at ho; subst ho; exact h
    | sample p k ih =>
      intro L h o ho
      simp only [run_sample, PMF.mem_support_bind_iff] at ho
      obtain ⟨b, -, ho⟩ := ho
      exact ih b (hc.of_sample b) L h o ho
    | query q k ih =>
      intro L h o ho
      simp only [run_query, PMF.mem_support_bind_iff] at ho
      obtain ⟨m, hm, ho⟩ := ho
      refine ih _ (by simpa using hc.of_query.2 m.1) _ (fun u hu => ?_) o ho
      rcases mem_support_ro _ hm with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
      · exact h u hu
      · rw [Log.get_cons_ne, h u hu]
        rintro rfl
        have := hc.of_query.1
        simp [w, hu] at this
  have sec : ∀ u, s.2 u → (secretOf (O := O) (RP := RP) (Rest := Rest) u).Cost w 0 := fun u hu =>
    (Cost.ask (R := BaseR O RP) _).mono (by simp [w, hu])
  have seen : ∀ pt x, (seenAt (RP := RP) blank ins idx true s.2 pt x).Cost w 0 := by
    rintro pt (b | p)
    · simp only [seenAt, seenHash]
      split_ifs with h
      · refine (sec _ h.2.choose_spec.2).bind (m := 0) fun a => ?_
        split_ifs <;> exact Cost.ask (R := BaseR O RP) _
      · exact Cost.ask (R := BaseR O RP) _
    · simp only [seenAt]
      cases pt p with
      | sec u => dsimp only; split_ifs with h; exacts [sec u h, .pure _ _]
      | blank => exact .pure _ _
      | orig => exact Cost.ask (R := BaseR O RP) _
  have hc : (kstep (RP := RP) ef blank ins idx true q s).Cost w 0 ∧
      (kstep (RP := RP) ef blank ins idx true q s).All fun o => ∀ u, s.2 u → o.2.2 u := by
    rcases q with (e | x) | (r | W | u) | p
    · exact ⟨(Cost.subst (seen _) (Cost.zero _)).map _, .map (.of_forall _ fun _ _ h => h)⟩
    · exact ⟨(seen _ _).map _, .map (.of_forall _ fun _ _ h => h)⟩
    · exact ⟨(Cost.ask (R := BaseR O RP) _).map _, .map (.of_forall _ fun _ _ h => h)⟩
    · exact ⟨.pure _ _, .pure _ fun _ h => .inr h⟩
    · refine ⟨Cost.map ?_ _, .map (.of_forall _ fun _ _ h => h)⟩
      split_ifs with h; exacts [sec u h, .pure _ _]
    · exact ⟨(Cost.ask (R := BaseR O RP) _).map _, .map (.of_forall _ fun _ _ h => h)⟩
  exact fun o ho u hu => keep _ hc.1 L hL o ho u fun h => hu (hc.2.run _ _ o ho u h)

theorem out_cnt (hk : ∀ e t, ∀ l ∈ (peek e t).support, l.length ≤ ef.cost e)
    {c : Comp (KSig ef U Rest P) (KAns ef RP) α} {T : ℕ}
    (hc : c.Cost (Sum.elim (Sum.elim (fun e => ef.cost e.1) fun _ => 1) fun _ => 0) T) (s)
    {L : Log (Base U Rest P) (BaseR O RP)} (hL : ∀ u, ¬ s.2 u → L.get (.inr (.inl u)) = none) :
    Ex (out (unif _) (cnt (blank := blank) ins idx peek c s) L) (↑) ≤ T * lam := by
  induction hc generalizing s L with
  | pure a n => simp [cnt, ex_pure]
  | sample p k n _ ih => rw [cnt, out_sample, ex_bind]; exact ex_le_of_le _ fun b _ => ih b s hL
  | query q k n _ ih =>
    rw [cnt, ex_out_plus, out_sample, out_bind, ex_bind, ex_bind, Nat.cast_add, add_mul]
    refine add_le_add (ex_le_of_le _ fun l h => (out_hots idx hi hl hL l).trans ?_)
      (ex_le_of_le _ fun o ho => ih _ _ (kstep_unread idx q s hL o ho))
    gcongr
    rcases q with (e | x) | q
    · exact hk _ _ l h
    all_goals simp [klooks] at h; simp [h]

omit hi hl in
theorem keysR_of {f g} (hp : ef.Peeks f) (hf : Concave f g) :
    KeysR ef blank fun T lam => g T (T * lam) := by
  intro U Rest K P α RP _ _ _ _ _ ins idx π lam hi hl c T hc
  obtain ⟨peek, hk, hop⟩ := hp
  rw [krun_eq, krun_eq, out_pstep idx hi]
  refine Close.of_le fun E => ?_
  refine hf.add ?_ (Pr_le_one _ _) (Pr_le_one _ _)
  rw [pr_out, pr_out]
  have hτ := out_cnt (blank := blank) idx hi peek hl hk hc (ef.t₀, fun _ => False) (L := []) fun _ _ => rfl
  rw [ex_out_overlay] at hτ
  refine le_trans (lintegral_mono fun ω => ?_) ((hf.avg T _ (meas_eval
    (cnt (blank := blank) ins idx peek c (ef.t₀, fun _ => False)) (↑)) (meas_pr_eval _ E)).trans
    (hf.mono T hτ le_rfl))
  rw [eval_cnt idx hi, pr_eval_sim (eval_pstep ins idx ω), pr_eval_sim (eval_kstep ins idx ω)]
  refine (hop _ _ _ (wI ef) ?_ (fun _ => .inr le_rfl) _ T ?_ fun a : α × (U → Prop) => E a.1).1
  · rintro ⟨V, pt⟩ (s | p) h
    · simp only [viewAt, both, hashAt]
      by_cases h1 : ∃ r, (∃ a, ins r a = s) ∧ (True ∨ V (idx r))
      · obtain ⟨a, ea⟩ := h1.choose_spec.1
        rw [dif_pos h1]
        by_cases h2 : ∃ r, (∃ a, ins r a = s) ∧ (False ∨ V (idx r))
        · obtain ⟨b, eb⟩ := h2.choose_spec.1
          rw [dif_pos h2, (hi _ _ _ _ (ea.trans eb.symm)).1]
        · rw [dif_neg h2, if_neg fun e => h ⟨_, fun hV => h2 ⟨_, ⟨a, ea⟩, .inr hV⟩, by rw [e]⟩]
      · rw [dif_neg h1, dif_neg fun ⟨r, h, _⟩ => h1 ⟨r, h, .inl trivial⟩]
    · rfl
  · exact hc.sim (by
      rintro ((e | x) | (r | W | u) | p) V <;>
        first | exact .pure _ _ | exact (Cost.ask (R := IAns ef) _).map _) _

end Sylvanite.Pw
