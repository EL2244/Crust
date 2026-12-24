import Refine.LargeEngine.Proof.Weighs
import Refine.LargeEngine.Proof.Supply.Kit
/-! The pieces of a vector. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)

theorem turnsOf_le (n idle : ℕ) : 1 ≤ turnsOf n idle ∧ turnsOf n idle ≤ 16 := by
  refine List.foldlRecOn (motive := fun x => 1 ≤ x ∧ x ≤ 16) _ _ ⟨le_rfl, by omega⟩ fun a ha k hk => ?_
  have := List.mem_range.1 (List.mem_of_mem_drop hk)
  split
  · rename_i c
    refine ⟨Nat.pos_of_ne_zero fun e => ?_, by omega⟩
    simp [e] at c
  · exact ha
theorem unknowns_le (t : Terms) (ρ : Ring) (κ : Kind) (y : List (Pt ρ)) (v : Valid t) (use : InUse t ρ κ) : (unknowns t ρ κ y).length ≤ 256 * 8 := by
  have := Supply.sizes v
  have := coords_le ρ
  have key := Nat.mul_le_mul ((Frames.slots_pos v κ).2.trans (by omega : _ ≤ 256)) (Frames.basis_length ρ κ)
  unfold unknowns
  split
  case h_4 k =>
    have : k.val ≤ t.slots.val := by
      simp only [InUse, CodeOk, Admits, reduceCtorEq, false_and, or_false] at use
      split at use <;> simp_all
    simp; omega
  case h_6 => simpa [List.length_flatMap] using key
  all_goals simp; try omega
section
variable (t : Terms) (ρ : Ring) (κ : Kind) (count shift : ℕ)
theorem pieces_length : 1 ≤ (pieces t ρ κ count shift).length ∧ (pieces t ρ κ count shift).length ≤ 16 := by
  have := turnsOf_le t.n.val (t.f.val + (unknowns t ρ κ []).length / coords ρ)
  simp only [pieces, List.length_map, List.length_range]
  omega
theorem pieces_mem {t ρ κ count shift} (hn : 0 < t.n.val) {y} (h : y ∈ pieces t ρ κ count shift) : y.1 + y.2.1 ≤ count ∧ y.2.2 < t.n.val := by
  have := turnsOf_le t.n.val (t.f.val + (unknowns t ρ κ []).length / coords ρ)
  simp only [pieces, List.mem_map, List.mem_range] at h
  generalize turnsOf _ _ = turns at *
  generalize min (max (count / 32) 1) turns = parts at *
  obtain ⟨k, hk, rfl⟩ := h
  have a : count * k / parts ≤ count * (k + 1) / parts := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have b : count * (k + 1) / parts ≤ count := Nat.div_le_of_le_mul (by rw [Nat.mul_comm parts]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨by dsimp only; omega, Nat.div_lt_of_lt_mul ?_⟩
  rw [Nat.mul_comm turns]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by omega)) hn
theorem pieces_sum : ((pieces t ρ κ count shift).map (·.2.1)).sum ≤ count := by
  simp only [pieces, List.map_map, Function.comp_def]
  generalize min (max (count / 32) 1) _ = parts
  have key (m : ℕ) : ((List.range m).map fun k => count * (k + 1) / parts - count * k / parts).sum = count * m / parts := by
    induction m with
    | zero => simp
    | succ m ih =>
      have a : count * m / parts ≤ count * (m + 1) / parts := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp; omega
  rw [key]
  exact Nat.div_le_of_le_mul (Nat.mul_comm ..).le
end

def triple (x : Usize × Usize × Usize) : ℕ × ℕ × ℕ := (x.1.val, x.2.1.val, x.2.2.val)
theorem turns_spec [Fact Words64] (n idle b : Usize) (hn : 3 ≤ n.val) (hi : idle.val < 2 ^ 16) (hb : b.val = min n.val 16 + 1) :
    supply.pieces_loop0 ⟨2#usize, b⟩ n idle 1#usize ⦃ r => r.val = turnsOf n.val idle.val ⦄ := by
  have := Calls.wide
  unfold supply.pieces_loop0
  refine spec_mono (fold_loop _ (fun x : Usize => x.val) (fun turns k => if idle.val * turns / n.val * k < idle.val * k / n.val * turns then k else turns)
    (fun _ x => x.val ≤ 16) _ _ _ (by simp; omega) (by simp) ?_ ?_) fun r h => ?_
  · intro k it it' x _ hk nx hx
    have hk' : k.val ≤ 16 := by omega
    have a : idle.val * k.val ≤ 2 ^ 16 * 16 := Nat.mul_le_mul hi.le hk'
    have b : idle.val * x.val ≤ 2 ^ 16 * 16 := Nat.mul_le_mul hi.le hx
    have c : idle.val * k.val / n.val * x.val ≤ 2 ^ 16 * 16 * 16 := Nat.mul_le_mul ((Nat.div_le_self ..).trans a) hx
    have d : idle.val * x.val / n.val * k.val ≤ 2 ^ 16 * 16 * 16 := Nat.mul_le_mul ((Nat.div_le_self ..).trans b) hk'
    simp only [supply.pieces_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [h1] at h2
    rw [← h2] at c
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [h4] at h5
    rw [← h5] at d
    step as ⟨i6, h6⟩
    rw [← h2, ← h5, ← h3, ← h6]
    split
    · rename_i e
      exact (spec_ok _).2 ⟨_, rfl, (if_pos (by simpa using e)).symm, hk'⟩
    · rename_i e
      exact (spec_ok _).2 ⟨_, rfl, (if_neg (by simpa using e)).symm, hx⟩
  · intro it it' x nx
    simp only [supply.pieces_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rw [h.1, turnsOf, List.range_eq_range', List.drop_range', hb]
    rfl
theorem clamp_spec (a b : Usize) (hb : 1 ≤ b.val) : core.cmp.impls.OrdUsize.clamp a 1#usize b ⦃ r => r.val = min (max a.val 1) b.val ⦄ := by
  unfold core.cmp.impls.OrdUsize.clamp UScalar.clamp
  step* <;> scalar_tac
theorem pieces_spec {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ] {t : Terms} {κ : Kind}
    (v : Valid t) (use : InUse t ρ κ) (gate : κ ≠ .Gate) (count shift : Usize) (hc : count.val < 2 ^ 44) (hs : shift.val < 2 ^ 62) :
    supply.pieces B t κ count shift ⦃ r => r.val.map triple = pieces t ρ κ count.val shift.val ⦄ := by
  have := Calls.wide
  have := Supply.sizes v
  have := unknowns_le t ρ κ [] v use
  have cw := coords_pos ρ
  unfold supply.pieces
  simp only [lift, bind_tc_ok, L.ring]
  refine spec_bind ((weighs_holds B ρ t v).2.1 κ _ [] (.inl use) fun e => absurd e gate) fun u hu => ?_
  have len : u.len.val = (unknowns t ρ κ []).length := by simpa using hu.length_eq
  step as ⟨w, hw⟩
  step as ⟨a, ha⟩
  have : a.val ≤ 256 * 8 := by rw [ha, len]; exact (Nat.div_le_self ..).trans ‹_›
  step as ⟨idle, hi⟩
  step as ⟨m, hm⟩
  step as ⟨b, hb⟩
  refine spec_bind (turns_spec t.n idle b (by omega) (by omega) (by rw [hb, hm]; simp)) fun turns ht => ?_
  have le := ht ▸ turnsOf_le t.n.val idle.val
  step as ⟨c, hc'⟩
  refine spec_bind (clamp_spec c turns le.1) fun parts hp => ?_
  unfold supply.pieces_loop1
  refine spec_mono (Frames.map_loop (fun x y => triple x = y) (fun k => (count.val * k / parts.val, count.val * (k + 1) / parts.val - count.val * k / parts.val,
    t.n.val * ((k * turns.val / parts.val + shift.val) % turns.val) / turns.val)) _ parts _ [] .nil (by simp; omega) ?_ ?_) fun r h => ?_
  · intro k it it' x hk nx hx
    have hk' : k.val + 1 ≤ 16 := by omega
    have a1 : count.val * (k.val + 1) ≤ 2 ^ 44 * 16 := Nat.mul_le_mul hc.le hk'
    have a2 : count.val * k.val ≤ count.val * (k.val + 1) := Nat.mul_le_mul_left _ (by omega)
    have a3 : k.val * turns.val ≤ 16 * 16 := Nat.mul_le_mul (by omega) le.2
    simp only [supply.pieces_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨x1, e1⟩
    step as ⟨i2, h2⟩
    rw [← h2] at a1 a2
    step as ⟨i3, h3⟩
    step as ⟨x2, e2⟩
    have : x1.val ≤ x2.val := by rw [e1, e2, h1, h3]; exact Nat.div_le_div_right a2
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have : i6.val ≤ 16 * 16 := by rw [h6, h5]; exact (Nat.div_le_self ..).trans a3
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    have : t.n.val * i8.val ≤ 256 * 16 := Nat.mul_le_mul (by omega) (by have := Nat.mod_lt i7.val le.1; omega)
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    exact Frames.pushed hx (by simp only [triple, h4, e1, e2, h1, h2, h3, h10, h9, h8, h7, h6, h5])
  · intro it it' x nx
    simp only [supply.pieces_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    simp only [pieces, ← len, ← hw, ← ha, ← hi, ← ht, ← hp, ← hc']
    simpa [hp, hc'] using h

end Refine.LargeEngine.Proof.Slices
