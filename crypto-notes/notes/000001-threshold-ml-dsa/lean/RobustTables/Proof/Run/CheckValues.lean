import RobustTables.Proof.Run.Plan
import RobustTables.Proof.RunPasses.Shares
import SeedEngine.Proof.CheckRing
import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.ChainFolds

/-! # The run for `u`: the error of the claim on values, and the ideal of the tested wires -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {u u' : Y.Sight} {v : Under} {μ μ' o : Y.Masks} {b : Name} {l : List ℕ}

/-- The error of the first claim is the sum of the rows under the weights. -/
theorem startV_error (ok : Y.Ok) {n : ℕ} (hn : 2816 ≤ n) : (startV u v μ b).error n = errorAt u b (reply v) o 0 := by
  rw [errorAt, Triple.error, ← sum_fiberwise (g := Y.slotOf)]
  refine sum_congr rfl fun s _ => ?_
  simp only [startV]
  rw [Passes.inner_two _ _ _ _ _ hn]
  simp only [Sight.joined, sum_mul]
  rw [sum_comm, sum_comm (γ := Fin (6 * 256)), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_comm (γ := Fin (6 * 256)), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  have cast {n} (k : ℤ) (x : Vec n ℤ) (i) : raised c (fun i => (k : X.R.R₁) * x i) i = k * (raised c x i : ℤ) := by
    simp only [raised]; split_ifs <;> simp
  have e₁ := cast 1 (v.x a).1; have e₂ := cast 2 (v.x a).2
  simp only [Int.cast_one, one_mul, Int.cast_ofNat] at e₁ e₂
  simp only [ok.twice.2.2, e₁, e₂, reply, Pi.sub_apply, map_sub, map_add, map_mul, map_intCast, map_ofNat, product, Pi.add_apply, Pi.mul_apply,
    ← Passes.raised_cross, mul_assoc, ← mul_sum]
  simp only [Pi.ofNat_apply, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
  ring

theorem startV_congr (h : u.said.head? = u'.said.head?) : startV u v μ b = startV u' v μ b := by
  have e₁ : u.first = u'.first := by simp only [Sight.first, h]
  have e₂ : u.weight = u'.weight := by funext a c; simp only [Sight.weight, h]
  unfold startV Sight.joined
  rw [e₁, e₂]
theorem foldedV_congr {n : ℕ} (h : ∀ k ≤ n, u.said[k]? = u'.said[k]?) : foldedV u v μ b l n = foldedV u' v μ b l n := by
  induction n with
  | zero => exact startV_congr (by simpa only [List.head?_eq_getElem?] using h 0 le_rfl)
  | succ n ih => simp only [foldedV, ih fun k hk => h k (by omega), Sight.kept, Sight.coin, h (n + 1) le_rfl]
theorem foldedV_off (ok : Y.Ok) {s} (hs : s ∉ Y.zone b) (n k) : (foldedV u v μ b l n).X s k = 0 := by
  induction n generalizing k with
  | zero =>
    have e {m} (g : Name → Vec m X.R.R₁) : u.joined b g s = fun _ => 0 := funext fun i => sum_eq_zero fun a ha =>
      (hs ((mem_filter.1 ha).2 ▸ ((ok.layout b).2 a (List.mem_toFinset.1 (mem_filter.1 ha).1)).1)).elim
    simp only [foldedV, startV, e, if_neg hs, List.ofFn_const, List.getD_eq_getElem?_getD]
    cases h : (_ : List Y.Λ)[k]? with
    | none => rfl
    | some x =>
      have := List.mem_of_getElem? h
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at this
      rcases this with (⟨-, e⟩ | ⟨-, e⟩) | e <;> exact e
  | succ n ih => simp [foldedV, Triple.next, SeedEngine.fold, ih]
/-- The factors read the masks of Open alone. -/
theorem foldedV_factors (h : μ.2 = μ'.2) (n : ℕ) :
    (foldedV u v μ b l n).X = (foldedV u v μ' b l n).X ∧ (foldedV u v μ b l n).Y = (foldedV u v μ' b l n).Y := by
  induction n with
  | zero => simp only [foldedV, startV, h, and_self]
  | succ n ih => simp only [foldedV, Triple.next, ih.1, ih.2, and_self]
theorem levels_eq (hl : Y.blocks b = some l) : levels Y b = l := by rw [levels, hl]; rfl
theorem blocks_ok (ok : Y.Ok) (hl : Y.blocks b = some l) : l.length ≤ Y.deep ∧ (∀ n ∈ l, 1 ≤ n ∧ n ≤ 8) ∧ 2816 < l.prod := by
  have bl := ok.blocks b
  simpa only [hl] using bl
theorem drop_prod {n : ℕ} (hn : n < l.length) : (l.drop n).prod = l.getD n 0 * (l.drop (n + 1)).prod := by
  rw [List.getD_eq_getElem _ _ hn, ← List.prod_cons, ← List.drop_eq_getElem_cons hn]
theorem block_mem (ok : Y.Ok) (hl : Y.blocks b = some l) {n : ℕ} (hn : n < l.length) : 1 ≤ l.getD n 0 ∧ l.getD n 0 ≤ 8 := by
  rw [List.getD_eq_getElem _ _ hn]; exact (blocks_ok ok hl).2.1 _ (List.getElem_mem hn)
theorem maskAt_part {n m : ℕ} (h : part Y (some n) o = part Y (some n) μ) : maskAt o n m = maskAt μ n m := by
  unfold maskAt
  split_ifs with k
  · simpa [part] using congrFun (congrArg Prod.fst h) (⟨n, k.1⟩, ⟨m, k.2⟩)
  · rfl

/-- The error after each level follows from the values that the levels show. -/
theorem foldedV_error (ok : Y.Ok) (hl : Y.blocks b = some l) (h : ∀ n < l.length, part Y (some n) o = part Y (some n) (opens u v μ b)) {n : ℕ}
    (hn : n ≤ l.length) : (foldedV u v μ b l n).error (l.drop n).prod = errorAt u b (reply v) o n := by
  induction n with
  | zero => exact startV_error ok (blocks_ok ok hl).2.2.le
  | succ n ih =>
    have r := block_mem ok hl hn
    have δ : ∀ m < 15, ∑ s, (foldedV u v μ b l n).part Y.node (l.getD n 0) (l.drop (n + 1)).prod (Y.node m) s - (maskAt μ n m + u.kept n m) =
        maskAt o n m - u.kept n m := fun m hm => by
      have k : n < Y.deep ∧ m < 15 := ⟨by have := (blocks_ok ok hl).1; omega, hm⟩
      rw [maskAt_part (h n hn), maskAt, maskAt, dif_pos k, dif_pos k]
      simp only [opens, levels_eq hl]
      ring
    rw [foldedV, SeedEngine.Proof.levelError _ _ _ ok.ring.2.1 _ _ r.1 r.2, ← drop_prod hn, ih (by omega), errorAt]
    simp only [levels_eq hl]
    congr 1
    · congr 2
      exact sum_congr rfl fun m hm => δ m (by have := mem_Ico.1 hm; omega)
    · exact sum_congr rfl fun m hm => by rw [δ m (by have := mem_Ico.1 hm; omega)]

theorem spanned (Y : X.Course) (C : Finset p.Party) (U : Sets p.Party p.f) : Spanned Y C U := by
  intro fit u v μ o b h
  cases hl : Y.blocks b with
  | none =>
    congr 2
    funext i
    cases i with
    | none =>
      simp only [wires, testedV, gens, levels, hl, Option.getD_none, List.length_nil]
      exact startV_error fit.ok le_rfl
    | some s => simp [wires, testedV, gens, hl]
  | some l =>
    obtain ⟨h₁, h₂⟩ := h (by simp [hl])
    rw [levels_eq hl] at h₁
    have e := foldedV_error fit.ok hl h₁ le_rfl
    rw [List.drop_length, List.prod_nil] at e
    have w : wires u v μ b = fun i => ∑ s, (foldedV u v μ b l l.length).tested (u.opened b) i s := by
      funext i; simp only [wires, testedV, hl]
    rw [w, SeedEngine.Proof.openIdeal, e, Option.range_eq]
    congr 2
    · simp only [gens, levels_eq hl]
    · congr 1
      funext s
      have := congrFun (congrArg Prod.snd h₂) s
      simp only [part, AddMonoidHom.coe_mk, ZeroHom.coe_mk, opens, levels_eq hl] at this
      by_cases hs : s ∈ Y.zone b
      · simp [gens, hl, hs, this]
      · simp only [comp, gens, hs, and_false, if_false, foldedV_off fit.ok hs, Sight.opened]
        split <;> simp

end RobustTables.Run
