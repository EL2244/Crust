import LatticeFold.OwnOutputs
/-! A protocol over a field in which the prover chooses its messages, its honest prover, and a prover that grinds. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

/-- The chance of an event that depends on the oracle's table alone is its share of the tables. -/
theorem table_prob {Pt Val : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] (s : Strategy Pt Val)
    [Fintype (Fin s.n → Val)] [DecidableEq (Fin s.n → Val)] (p : (Pt → Val) → Prop) :
    ‖pj (fun b : Bas (Fin s.n → Val) Pt Val => p b.2) s.adv.φ‖ ^ 2 = (univ.filter p).card / Fintype.card (Pt → Val) := by
  have u : Uni (At s.adv.U s.adv.O s.adv.q 0) := run_uni s.adv.uniU s.adv.uniO _ _
  have c := fun W => pj_ctrl (A := Fin s.n → Val) p W
  rw [QuantumRewinding.Adv.φ, ← Module.End.mul_apply, At, run_comm (U := s.adv.U) (O := s.adv.O) (fun _ => c _) (fun _ => c _),
    Module.End.mul_apply, ← At, u.norm, s.adv_U, Module.End.one_apply, pj_norm, Fintype.sum_prod_type,
    sum_eq_single (fun _ => s.v0) (fun a _ ne => by simp [Strategy.adv, ne]) (by simp)]
  simp only [Strategy.adv, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
/-- The share of tables that miss the set S t at the point y t, for n distinct points. -/
theorem tables_miss {Pt Val : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Val] [Nonempty Val] {n : ℕ} (y : Fin n → Pt)
    (inj : Function.Injective y) (S : Fin n → Val → Prop) {x : ℝ}
    (hS : ∀ t, ((univ.filter fun v => ¬ S t v).card : ℝ) = x * Fintype.card Val) :
    ((univ.filter fun g : Pt → Val => ∀ t, ¬ S t (g (y t))).card : ℝ) = x ^ n * Fintype.card (Pt → Val) := by
  have e : (univ.filter fun g : Pt → Val => ∀ t, ¬ S t (g (y t)))
      = Fintype.piFinset fun z => univ.filter fun v => ∀ t, z = y t → ¬ S t v := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h z t e => e ▸ h t, fun h t => h _ t rfl⟩
  have f : ∀ z, ((univ.filter fun v => ∀ t, z = y t → ¬ S t v).card : ℝ)
      = (if z ∈ univ.image y then x else 1) * Fintype.card Val := fun z => by
    split_ifs with h
    · obtain ⟨t, -, rfl⟩ := mem_image.1 h
      rw [← hS t]
      congr 2
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun k => k t rfl, fun k t' e => inj e ▸ k⟩
    · rw [filter_true_of_mem fun v _ t e => (h (mem_image.2 ⟨t, mem_univ _, e.symm⟩)).elim, card_univ, one_mul]
  rw [e, Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun z _ => f z, prod_mul_distrib, prod_ite_mem, univ_inter,
    prod_const, prod_const, card_image_of_injective _ inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]

variable (F Z C : Type) [Field F] [Fintype F] [AddCommGroup Z] [Module F Z] [Fintype Z] [AddCommGroup C] [Module F C] [Fintype C]
/-- Four rounds and eight columns over a field. A message lists the commitments to the columns and to the mask, and is
its own digest. -/
abbrev fieldSets : Sets :=
  { r := 3, k := 8, St := Unit, Dg := Option (Fin 8) → C, Msg := Option (Fin 8) → C, Rg := F, Zm := Z, Cm := C, Ym := F,
    Ω := F, Cl := F, O := Unit, Z := F, o0 := () }
variable {F Z C} (Com : Z →ₗ[F] C) (L : Bool → Z →ₗ[F] F)
/-- A witness lists preimages of the commitments on which the linear maps L false and L true vanish, and the first
challenge batches the two claims. -/
def fieldProto : Proto (fieldSets F Z C) (1 / Fintype.card F) fun _ => 1 / Fintype.card F where
  valid _ d M := M = d
  ok _ := True
  ch ω := ω
  cls ω := ω
  small n := by simpa using card_le_one.2 fun a p b q => (mem_filter.1 p).2.trans (mem_filter.1 q).2.symm
  Com := Com
  U M i := M (some i)
  U0 M := M none
  Y _ _ := 0
  Y0 _ := 0
  Ev _ _ ρ := L false + (ρ (0 : Fin 3)).1 • L true
  Vis _ _ _ := True
  Vl _ _ := True
  Op o := IsUnit o.2
  unit _ h := h
  forks _ _ ω j ω' _ _ h _ _ := isUnit_iff_ne_zero.2 (sub_ne_zero.2 h)
  Wit _ M W := ∀ i, Com (W i) = M (some i) ∧ ∀ b, L b (W i) = 0
  Bad _ _ _ _ W := univ.filter fun v => (∃ i b, L b (W i) ≠ 0) ∧ ∀ i, L false (W i) + v.1 * L true (W i) = 0
  past _ _ _ _ _ _ _ _ _ := rfl
  sparse _ _ _ _ W _ := one_seed _ fun v p v' q => by_contra fun ne => by
    obtain ⟨⟨i, b, hb⟩, p⟩ := (mem_filter.1 p).2
    have q := (mem_filter.1 q).2.2 i
    have z : L true (W i) = 0 := (mul_eq_zero.1 (show (v.1 - v'.1) * L true (W i) = 0 by
      linear_combination p i - q)).resolve_left (sub_ne_zero.2 ne)
    cases b
    · exact hb (by simpa [z] using q)
    · exact hb z
  lucky _ _ _ W h _ k := ⟨(0 : Fin 3), mem_filter.2 ⟨mem_univ _, by
    by_contra! z
    exact h fun i => ⟨(k i).1, z i⟩, fun i => (k i).2⟩⟩
theorem field_hard {A K : Type} [Fintype A] [Fintype K] (inj : Function.Injective Com) {𝔯 : K → Run (fieldSets F Z C) _ _ A}
    (h : ∀ κ, (𝔯 κ).P = fieldProto Com L) (wK : K → ℝ) {Ah Az CR α φ : ℝ} (a : 0 ≤ Ah) (b : 0 ≤ Az) (c : 0 ≤ CR) (d : 0 ≤ α)
    (e : 0 ≤ φ) : Hard wK 𝔯 Ah Az CR α φ :=
  binding_core wK 𝔯 (fun κ _ _ _ _ p q => by rw [h] at p q; exact p.trans q.symm) (fun κ => by rw [h]; exact inj) a b c d e

/-- The last point when every round sends the message M. -/
def lastPt (F Z : Type) [Field F] [Fintype F] [AddCommGroup Z] [Module F Z] [Module F C] [Fintype Z] (M : Option (Fin 8) → C) :
    (fieldSets F Z C).Pt := pt (𝕊 := fieldSets F Z C) (Fin.last _) ((), fun _ => M)
theorem lastPt_inj : Function.Injective (lastPt (C := C) F Z) := fun _ _ e =>
  Option.some.inj (congrFun (congrArg (fun y => y.2.2) e) 0)
/-- Query t goes to the last point of the message M t. -/
def fieldQuery (n : ℕ) (M : ℕ → Option (Fin 8) → C) : Strategy (fieldSets F Z C).Pt (fieldSets F Z C).Val :=
  ⟨n, Classical.arbitrary _, fun t _ => lastPt F Z (M t), fun _ _ _ _ => rfl⟩
/-- The honest prover with the mask w none and the columns w (some i). -/
def fieldRun (w : Option (Fin 8) → Z) (τ0 β0 τ1 β1 : ℝ) :
    Run (fieldSets F Z C) (1 / Fintype.card F) (fun _ => 1 / Fintype.card F) (Fin 1 → (fieldSets F Z C).Val) :=
  ⟨fieldProto Com L, (fieldQuery 1 fun _ i => Com (w i)).adv,
    fun a => (((), fun _ i => Com (w i)), fun _ i => Com (w i), w none + ∑ i, (a 0).2.2 i • w (some i)), fun _ => True,
    τ0, β0, τ1, β1⟩
theorem field_w0 (w : Option (Fin 8) → Z) (hL : ∀ b i, L b (w i) = 0) (τ0 β0 τ1 β1 : ℝ) :
    (fieldRun Com L w τ0 β0 τ1 β1).w0 = 1 := by
  refine (congrArg (‖·‖ ^ 2) (pj_fix_iff.2 fun b ne => ?_)).trans (QuantumRewinding.Adv.φ_norm _)
  have e : b.1 0 = b.2 (lastPt F Z fun i => Com (w i)) :=
    Strategy.answers (fieldQuery (F := F) (Z := Z) 1 fun _ i => Com (w i)) ne (i := 0) Nat.one_pos
  refine ⟨⟨fun _ => rfl, rfl, fun _ => trivial, trivial, trivial, ?_, ?_⟩, trivial⟩
  · show Com (w none + ∑ i, (b.1 0).2.2 i • w (some i))
      = Com (w none) + ∑ i, (b.2 (lastPt F Z fun i => Com (w i))).2.2 i • Com (w (some i))
    simp only [e, map_add, map_sum, map_smul]
  · show (L false + _ • L true) (w none + ∑ i, (b.1 0).2.2 i • w (some i)) = 0 + ∑ i, _ • 0
    simp [hL]

/-- The first column is committed as u and the others as 0. The commitment −au to the mask bets that c₁ = a. -/
def bet (u : C) (a : F) : Option (Fin 8) → C := fun i => i.elim (-a • u) fun i => if i = 0 then u else 0
/-- The elements of F in a list. -/
def nth (F : Type) [Field F] [Fintype F] (t : ℕ) : F :=
  if h : t < Fintype.card F then (Fintype.equivFin F).symm ⟨t, h⟩ else 0
/-- The bet that the answers a have won, if any. -/
def won {n : ℕ} (a : Fin n → (fieldSets F Z C).Val) : F :=
  if h : ∃ t : Fin n, (a t).2.2 (0 : Fin 8) = nth F t then nth F h.choose else 0
/-- The prover that places n different bets and answers with the response 0 on one that it has won. -/
def grindRun (u : C) (n : ℕ) (τ0 β0 τ1 β1 : ℝ) :
    Run (fieldSets F Z C) (1 / Fintype.card F) (fun _ => 1 / Fintype.card F) (Fin n → (fieldSets F Z C).Val) :=
  ⟨fieldProto Com L, (fieldQuery n fun t => bet u (nth F t)).adv,
    fun a => (((), fun _ => bet u (won a)), fun _ => bet u (won a), 0), fun _ => True, τ0, β0, τ1, β1⟩
theorem grind_fail {u : C} (hu : u ∉ LinearMap.range Com) (n : ℕ) (τ0 β0 τ1 β1 : ℝ) :
    (grindRun Com L u n τ0 β0 τ1 β1).fail = (grindRun Com L u n τ0 β0 τ1 β1).w0 := by
  rw [Run.fail, sum_eq_zero fun a _ => sum_eq_zero fun W _ => ?_, sub_zero]; rfl
  split_ifs with h; swap; rfl
  refine sq_eq_zero_iff.2 (norm_eq_zero.2 (by_contra fun ne => ?_))
  obtain ⟨y, rfl⟩ := Run.extract_out _ ne
  exact hu ⟨_, (h (0 : Fin 8)).1⟩
theorem grind_w0 {u : C} (hu : u ≠ 0) {n : ℕ} (hn : n ≤ Fintype.card F) (τ0 β0 τ1 β1 : ℝ) :
    1 - (1 - 1 / Fintype.card F : ℝ) ^ n ≤ (grindRun Com L u n τ0 β0 τ1 β1).w0 := by
  let s := fieldQuery (F := F) (Z := Z) n fun t => bet u (nth F t)
  let y : Fin n → (fieldSets F Z C).Pt := fun t => lastPt F Z (bet u (nth F t))
  have inj : Function.Injective y := fun t t' e => by
    have a : -nth F t • u = -nth F t' • u := congrFun (lastPt_inj e) none
    have b := neg_injective (smul_left_injective F hu a)
    rw [nth, nth, dif_pos (t.2.trans_le hn), dif_pos (t'.2.trans_le hn)] at b
    exact Fin.ext (Fin.mk.inj_iff.1 ((Fintype.equivFin F).symm.injective b))
  have cF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have miss := tables_miss y inj (fun t (v : (fieldSets F Z C).Val) => v.2.2 (0 : Fin 8) = nth F t) (x := 1 - 1 / Fintype.card F) fun t => by
    let φ : F × Unit × (Fin 8 → F) →+ F := ⟨⟨fun v => v.2.2 0, rfl⟩, fun _ _ => rfl⟩
    have k : ((univ.filter fun v : (fieldSets F Z C).Val => v.2.2 (0 : Fin 8) = nth F t).card : ℝ) * Fintype.card F
        = Fintype.card (fieldSets F Z C).Val := by
      exact_mod_cast fiber_card φ (fun a => ⟨(0, (), fun _ => a), rfl⟩) (nth F t)
    have l : ((univ.filter fun v : (fieldSets F Z C).Val => v.2.2 (0 : Fin 8) = nth F t).card : ℝ)
        + (univ.filter fun v : (fieldSets F Z C).Val => ¬ v.2.2 (0 : Fin 8) = nth F t).card
        = Fintype.card (fieldSets F Z C).Val := by exact_mod_cast card_filter_add_card_filter_not _
    rw [eq_sub_of_add_eq' l, ← k]; field_simp
  have cT : (0 : ℝ) < Fintype.card ((fieldSets F Z C).Pt → (fieldSets F Z C).Val) := by exact_mod_cast Fintype.card_pos
  have a := table_prob s fun g => ∀ t, ¬ (g (y t)).2.2 (0 : Fin 8) = nth F t
  have b := pj_le_or' (p := fun _ => True) (q := (grindRun Com L u n τ0 β0 τ1 β1).good)
    (r := fun b => ∀ t, ¬ (b.2 (y t)).2.2 (0 : Fin 8) = nth F t) s.adv.φ fun b ne _ => by
      have e : ∀ t : Fin n, b.1 t = b.2 (y t) := fun t => by
        exact (dif_pos (show (t : ℕ) < s.n from t.2)).symm.trans (s.answers ne (i := t) t.2)
      refine or_iff_not_imp_right.2 fun k => ?_
      have h : ∃ t : Fin n, (b.1 t).2.2 (0 : Fin 8) = nth F t := by simpa only [e, not_forall, not_not] using k
      have w : won b.1 = nth F h.choose := dif_pos h
      refine ⟨⟨fun _ => rfl, rfl, fun _ => trivial, trivial, trivial, ?_, ?_⟩, trivial⟩
      · show Com 0 = -won b.1 • u + ∑ i : Fin 8, (b.2 (lastPt F Z (bet u (won b.1)))).2.2 i • if i = 0 then u else 0
        rw [w, show b.2 (lastPt F Z _) = b.1 h.choose from (e _).symm]
        simp [h.choose_spec]
      · show (L false + _ • L true) 0 = 0 + ∑ i, _ • 0
        simp
  replace b := (s.adv.φ_norm.symm.trans (by rw [pj_true fun _ => trivial]; rfl)).trans_le b
  have c := a.trans ((div_eq_iff cT.ne').2 (by convert miss))
  exact sub_le_iff_le_add.2 (b.trans_eq (congrArg _ c))
end LatticeFold
