import LargeTables.Proof.Rings.Error

/-! # Changes of the wires of the check -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct
namespace Setting
variable {G : Setting} {ρ : G.Rg}
/-- The change is zero on the wires of the program and of lifts. -/
structure Aside (d : G.Pts) : Prop where
  prog : ∀ ρ x, d ρ (.prog x) = 0
  seed : ∀ ρ l, d ρ (.seed l) = 0
  root : ∀ ρ l, d ρ (.root l) = 0
  iota : ∀ ρ l, d ρ (.iota l) = 0
theorem Aside.zero : Aside (0 : G.Pts) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Aside.factors {d : G.Pts} (h : Aside d) (y : G.Pts) (t : G.Term ρ) : t.factors (y + d) = t.factors y := by
  cases t <;> simp [Term.factors, h.prog, h.seed, h.root, h.iota]
theorem Aside.form {d : G.Pts} (h : Aside d) (y : G.Pts) (φ : G.Form ρ) : Form.at φ (y + d) = Form.at φ y := by simp only [Form.at, h.factors]
namespace Program
variable (P : G.Program) {d : G.Pts}
theorem row_aside (h : Aside d) (y : G.Pts) (z : G.Row ρ) (hz : ∀ t i, z = .guard (.blind t) i → d ρ (.blind t) = 0) : P.row (y + d) z = P.row y z := by
  cases z with
  | value v => simp only [row, h.factors, Pi.add_apply, h.prog, add_zero]
  | guard x i =>
    simp only [row]; split_ifs with c
    · rfl
    · have : d ρ x = 0 := by
        cases x
        exacts [h.prog .., h.seed .., h.root .., h.iota .., absurd (.inr rfl) c, absurd (.inr rfl) c, absurd (.inr rfl) c, hz _ _ rfl,
          absurd (.inr rfl) c, absurd (.inr rfl) c]
      simp only [Pi.add_apply, this, add_zero]
  | square l a => simp only [row, Pi.add_apply, h.seed, h.root, add_zero]
  | inverse l a => simp only [row, Pi.add_apply, h.iota, h.root, add_zero]
  | bits ρ' l e a => cases e; simp only [row, bitsRow, h.factors, Pi.add_apply, h.seed, h.root, add_zero]
  | further e => simp only [row, h.factors]
theorem row_right (h : Aside d) (y : G.Pts) (z : G.Row ρ) (i : ℕ) : ((P.row (y + d) z)[i]?).map (·.2.2.2) = ((P.row y z)[i]?).map (·.2.2.2) := by
  by_cases c : ∃ t j, z = .guard (.blind t) j
  · obtain ⟨t, j, rfl⟩ := c
    simp only [row]; split_ifs
    · rfl
    · simp only [List.getElem?_map, Option.map_map, Function.comp_def]
  · rw [P.row_aside h y z fun t j e => absurd ⟨t, j, e⟩ c]
theorem first_Y_aside (h : Aside d) (y : G.Pts) (c : G.Coins) (n : ℕ) :
    (P.first ρ (y + d) c).Y n = (P.first ρ y c).Y n + if n = P.atY ρ then (G.kind ρ).join (d ρ <| .y₀ ·) else 0 := by
  have e : ((P.lead ρ n).bind fun z => (P.row (y + d) z.1)[z.2]?).map (fun t => (G.kind ρ).right t.2.2.2) =
      ((P.lead ρ n).bind fun z => (P.row y z.1)[z.2]?).map fun t => (G.kind ρ).right t.2.2.2 := by
    cases P.lead ρ n with
    | none => rfl
    | some z => simpa only [Option.bind_some, Option.map_map, Function.comp_def] using congrArg (Option.map (G.kind ρ).right) (P.row_right h y z.1 z.2)
  simp only [first, e, Pi.add_apply, Kind.join_add]
  split_ifs <;> simp [add_assoc]
theorem first_X_aside (h : Aside d) (hb : ∀ t, d ρ (.blind t) = 0) (y : G.Pts) (c : G.Coins) (s : G.σ) (n : ℕ) :
    (P.first ρ (y + d) c).X s n = (P.first ρ y c).X s n + if n = P.atX ρ then (G.kind ρ).join (d ρ <| .x₀ ·) else 0 := by
  simp only [first, P.row_aside h y _ fun t _ _ => hb t, Pi.add_apply, Kind.join_add]
  split_ifs <;> simp [add_assoc]
/-- The change of X reads the change alone. -/
theorem first_X_gap (h : Aside d) (y y' : G.Pts) (c : G.Coins) (s : G.σ) (n : ℕ) :
    (P.first ρ (y + d) c).X s n - (P.first ρ y c).X s n = (P.first ρ (y' + d) c).X s n - (P.first ρ y' c).X s n := by
  let F (z : G.Row ρ) (y : G.Pts) : (G.kind ρ).Wide := ((P.row y z).zipIdx.map fun t => if P.entry ρ z t.2 = n ∧ t.1.2.1 = s then
      ((c.weigh (P.pair ρ z) * P.scale ρ z) ⊗ₜ (t.1.1 * t.1.2.2.1) : (G.kind ρ).Wide) else 0).sum
  have key (z : G.Row ρ) : F z (y + d) - F z y = F z (y' + d) - F z y' := by
    by_cases c : ∃ t j, z = .guard (.blind t) j
    · obtain ⟨t, j, rfl⟩ := c
      simp only [F, row]; split_ifs
      · simp
      · simp only [List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id, Pi.add_apply, mul_add, TensorProduct.tmul_add]
        generalize (P.held (.blind t)).used.toList.zipIdx = L
        induction L with
        | nil => simp
        | cons a L ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> linear_combination ih
    · simp only [F, P.row_aside h _ z fun t j e => absurd ⟨t, j, e⟩ c, sub_self]
  have := sum_congr rfl fun z (_ : z ∈ univ) => key z
  simp only [sum_sub_distrib] at this
  simp only [first, Pi.add_apply, Kind.join_add]
  split_ifs <;> linear_combination this
theorem mask_add (y d : G.Pts) (i : ℕ) (m : Fin 14) : mask ρ (y + d) i m = mask ρ y i m + mask ρ d i m := by
  unfold mask; split_ifs <;> simp [Kind.glue_add]

variable (ρ) (v : G.Seen)
/-- The weight of entry a in entry n after i levels. -/
def coef (a : ℕ) : ℕ → ℕ → G.Λ ρ
  | 0, n => if n = a then 1 else 0
  | i + 1, n => ∑ m ∈ range ((P.blocks ρ).getD i 0), lag (G.kind ρ).node ((P.blocks ρ).getD i 0) m (v.coins (i + 1) ρ).2 *
      coef a i (m * ((P.blocks ρ).drop (i + 1)).prod + n)
/-- What the masks μ add to Z after i levels. -/
def zsum (μ : ℕ → Fin 14 → G.Λ ρ) : ℕ → G.σ → G.Λ ρ
  | 0, _ => 0
  | i + 1, s => let k := G.kind ρ; let b := (P.blocks ρ).getD i 0; let ζ := (v.coins (i + 1) ρ).2
    lag k.node (2 * b - 1) 0 ζ * zsum μ i s + ∑ m : Fin 14 with m.val < 2 * b - 2,
      (lag k.node (2 * b - 1) (m + 1) ζ - if m.val + 1 < b then lag k.node (2 * b - 1) 0 ζ else 0) * if (G.nodeAt m).2 = s then μ i m else 0
variable {ρ}
theorem fold_add (b B : ℕ) (X X' : ℕ → (G.kind ρ).Wide) (z : G.Λ ρ) (n : ℕ) :
    (G.kind ρ).fold b B (fun n => X n + X' n) z n = (G.kind ρ).fold b B X z n + (G.kind ρ).fold b B X' z n := by simp [Kind.fold, sum_add_distrib]
theorem fold_smul (b B : ℕ) (c : ℕ → G.Λ ρ) (x : (G.kind ρ).Wide) (z : G.Λ ρ) (n : ℕ) :
    (G.kind ρ).fold b B (fun n => c n • x) z n = (∑ m ∈ range b, lag (G.kind ρ).node b m z * c (m * B + n)) • x := by simp [Kind.fold, sum_smul, mul_smul]
theorem folded_Y_aside (h : Aside d) (y : G.Pts) (i n : ℕ) :
    (P.folded ρ (y + d) v i).Y n = (P.folded ρ y v i).Y n + P.coef ρ v (P.atY ρ) i n • (G.kind ρ).join (d ρ <| .y₀ ·) := by
  induction i generalizing n with
  | zero => simp only [folded, P.first_Y_aside h, coef, ite_smul, one_smul, zero_smul]
  | succ i ih => simp only [folded, funext ih, fold_add, fold_smul, coef]
theorem folded_X_aside (h : Aside d) (hb : ∀ t, d ρ (.blind t) = 0) (y : G.Pts) (i : ℕ) (s : G.σ) (n : ℕ) :
    (P.folded ρ (y + d) v i).X s n = (P.folded ρ y v i).X s n + P.coef ρ v (P.atX ρ) i n • (G.kind ρ).join (d ρ <| .x₀ ·) := by
  induction i generalizing n with
  | zero => simp only [folded, P.first_X_aside h hb, coef, ite_smul, one_smul, zero_smul]
  | succ i ih => simp only [folded, funext ih, fold_add, fold_smul, coef]
theorem folded_X_gap (h : Aside d) (y y' : G.Pts) (i : ℕ) (s : G.σ) (n : ℕ) :
    (P.folded ρ (y + d) v i).X s n - (P.folded ρ y v i).X s n = (P.folded ρ (y' + d) v i).X s n - (P.folded ρ y' v i).X s n := by
  induction i generalizing n with
  | zero => exact P.first_X_gap h ..
  | succ i ih => simp only [folded, Kind.fold, ← sum_sub_distrib, ← smul_sub, ih]
theorem folded_Z_add (y d : G.Pts) (i : ℕ) (s : G.σ) {μ : ℕ → Fin 14 → G.Λ ρ} (h : ∀ j < i, ∀ m, (G.nodeAt m).2 = s → m.val < 2 * (P.blocks ρ).getD j 0 - 2 → mask ρ d j m = μ j m) :
    (P.folded ρ (y + d) v i).Z s = (P.folded ρ y v i).Z s + P.zsum ρ v μ i s := by
  induction i with
  | zero => simp [folded, first, zsum]
  | succ i ih =>
    simp only [folded, zsum, ih fun j hj => h j (by omega), mask_add]
    have key : ∀ (c e : Fin 14 → G.Λ ρ), ∑ m : Fin 14 with m.val < 2 * (P.blocks ρ).getD i 0 - 2,
        c m * ((if (G.nodeAt m).2 = s then mask ρ y i m + mask ρ d i m else 0) + e m) =
        ∑ m : Fin 14 with m.val < 2 * (P.blocks ρ).getD i 0 - 2, c m * ((if (G.nodeAt m).2 = s then mask ρ y i m else 0) + e m) +
        ∑ m : Fin 14 with m.val < 2 * (P.blocks ρ).getD i 0 - 2, c m * if (G.nodeAt m).2 = s then μ i m else 0 := fun c e => by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      split_ifs with c₁
      · rw [h i (by omega) m c₁ (mem_filter.1 hm).2]; ring
      · ring
    rw [key]; ring
theorem zsum_add (μ μ' : ℕ → Fin 14 → G.Λ ρ) (i : ℕ) (s : G.σ) : P.zsum ρ v (μ + μ') i s = P.zsum ρ v μ i s + P.zsum ρ v μ' i s := by
  induction i with
  | zero => simp [zsum]
  | succ i ih =>
    simp only [zsum, ih, Pi.add_apply, ite_add_zero, mul_add, sum_add_distrib]; ring
theorem zsum_smul (u : G.Λ ρ) (μ : ℕ → Fin 14 → G.Λ ρ) (i : ℕ) (s : G.σ) : P.zsum ρ v (u • μ) i s = u * P.zsum ρ v μ i s := by
  induction i with
  | zero => simp [zsum]
  | succ i ih =>
    simp only [zsum, ih, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    congr 1; ring
    exact sum_congr rfl fun m _ => by split_ifs <;> ring
/-- The weight of an entry after the last level is a unit, if no coin meets a node. -/
theorem coef_unit (hb : ∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8) (hv : ∀ i < (P.blocks ρ).length, ¬ Meets (G.kind ρ).node (v.coins (i + 1) ρ).2)
    {a : ℕ} (ha : a < (P.blocks ρ).prod) : IsUnit (P.coef ρ v a (P.blocks ρ).length 0) := by
  have key (i : ℕ) (hi : i ≤ (P.blocks ρ).length) : ∃ u, IsUnit u ∧ ∃ a' < ((P.blocks ρ).drop i).prod,
      ∀ n < ((P.blocks ρ).drop i).prod, P.coef ρ v a i n = if n = a' then u else 0 := by
    induction i with
    | zero => exact ⟨1, isUnit_one, a, ha, fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨u, hu, a', lt, e⟩ := ih (by omega)
      have hi' : i < (P.blocks ρ).length := hi
      rw [List.drop_eq_getElem_cons hi', List.prod_cons] at lt e
      obtain ⟨h1, h8⟩ := hb _ (List.getElem_mem hi')
      simp only [coef, List.getD_eq_getElem _ _ hi']
      generalize (P.blocks ρ)[i] = b at *
      generalize ((P.blocks ρ).drop (i + 1)).prod = B at *
      have B0 : 0 < B := Nat.pos_of_ne_zero fun c => by simp [c] at lt
      have q : a' / B < b := (Nat.div_lt_iff_lt_mul B0).2 lt
      refine ⟨lag (G.kind ρ).node b (a' / B) (v.coins (i + 1) ρ).2 * u, IsUnit.mul ?_ hu, a' % B, Nat.mod_lt _ B0, fun n hn => ?_⟩
      · refine IsUnit.prod_iff.2 fun m hm => IsUnit.mul (not_not.1 fun c => hv i hi' ⟨m, by have := mem_range.1 (mem_erase.1 hm).2; omega, c⟩) ?_
        have := mem_range.1 (mem_erase.1 hm).2
        exact ((G.kind ρ).nodes _ (by omega) _ (by omega) (mem_erase.1 hm).1.symm).ringInverse
      · rw [sum_eq_single (a' / B) (fun m hm ne => ?_) (fun c => absurd (mem_range.2 q) c), e _ (by nlinarith)]
        · have := Nat.div_add_mod' a' B
          split_ifs <;> first | rfl | omega | simp
        · rw [e _ (by have := mem_range.1 hm; nlinarith), if_neg, mul_zero]
          rintro rfl
          exact ne (by rw [add_comm, Nat.add_mul_div_right _ _ B0, Nat.div_eq_of_lt hn, zero_add])
  obtain ⟨u, hu, a', lt, e⟩ := key _ le_rfl
  simp only [List.drop_length, List.prod_nil, Nat.lt_one_iff] at lt e
  rw [e 0 rfl, if_pos lt.symm]; exact hu
end Program
end Setting
end LargeTables
