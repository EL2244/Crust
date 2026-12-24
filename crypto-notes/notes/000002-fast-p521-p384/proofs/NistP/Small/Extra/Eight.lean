import NistP.Small.End
/-! # What the programs on eight give -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real Ideal RTree Sig Expected)
set_option exponentiation.threshold 600

variable {K : Consts}
variable {C : Curve} {R : C.S} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

omit rt in
/-- String i of those of n bytes that lie in a row -/
def part (n : ℕ) (b : Bytes) (i : ℕ) : Bytes := (b.drop (n * i)).take n

theorem loadAt_real {h o m} {b : Bytes} (e : ι h = values b) (l : o + m ≤ b.length) :
    f (S) "load" ((List.range m).map fun j => (S).call "items" (o + j) [(S).inp h]) = [beNat ((b.drop o).take m)] := by
  have : ((List.range m).map fun j => (S).call "items" (o + j) [(S).inp h]) = ((b.drop o).take m).map ([·.toNat]) := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    show ((ι h).map ([·])).getD (o + i) [] = _
    simp [e, values, List.getD_eq_getElem?_getD, show o + i < b.length by simp at h1; omega]
  rw [this]
  generalize (b.drop o).take m = b
  show [(b.map ([·.toNat])).flatten.foldl (256 * · + ·) 0] = [b.foldl (fun a b => a * 256 + b.toNat) 0]
  generalize 0 = a
  induction b generalizing a with
  | nil => rfl
  | cons x b ih => simpa [mul_comm] using ih _

omit rt in
theorem mem_eight {i} : i ∈ eight ↔ i < 8 := List.mem_range
theorem held_real {a} (h : a < C.p) : held (S) [a] = [a] := by rw [held, set_real, get_real, ZMod.val_natCast, Nat.mod_eq_of_lt h]

omit rt in
theorem together {zs : List C.F} (l : 2 ≤ zs.length) (nz : ∀ z ∈ zs, z ≠ 0) :
    ((ops C).cofactors zs).2 ≠ 0 ∧ ((ops C).cofactors zs).1.map (· * ((ops C).cofactors zs).2⁻¹) = zs.map (·⁻¹) := by
  obtain ⟨e, c⟩ := cofactors_spec l
  change ((ringOps C.F).cofactors zs).2 ≠ 0 ∧ ((ringOps C.F).cofactors zs).1.map (· * ((ringOps C.F).cofactors zs).2⁻¹) = _
  generalize (ringOps C.F).cofactors zs = r at e c
  have q : r.2 ≠ 0 := e ▸ List.prod_ne_zero fun h => nz 0 h rfl
  refine ⟨q, ?_⟩
  generalize r.1 = a at c
  clear e l
  induction c with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, List.map_cons, ih fun z hz => nz z (List.mem_cons_of_mem _ hz), ← h]
    have := nz _ List.mem_cons_self
    have := left_ne_zero_of_mul (h ▸ q)
    congr 1; field_simp

theorem checks_real {o} : ∀ {l : List ℕ}, checks (S) K [o] (l.map ([·])) = [if ∀ a ∈ l, 0 < a ∧ a < K.n then o else 0]
  | [] => by simp [checks]
  | a :: l => by
    have := @checks_real (if 0 < a ∧ a < K.n then o else 0) l
    simp only [checks, List.map_cons, List.foldl_cons, check_real, List.forall_mem_cons] at this ⊢
    rw [this]; by_cases c : 0 < a ∧ a < K.n <;> simp [c]

variable (k : K.Of C R)
include k

theorem item_real {h i} {b : Bytes} (e : ι h = values b) (l : b.length = 8 * C.bytes) (hi : i < 8) : item (S) K h i = [beNat (part C.bytes b i)] := by
  rw [item, k.size]; exact loadAt_real e (by rw [l]; nlinarith)

/-- The eight sums, and the inverses of their denominators -/
theorem sums8_real {h} (y : Bool) (hc : HasComb K 1 ι C.G) {b : Bytes} (e : ι h = values b) (l : b.length = 8 * C.bytes)
    (v : ∀ i < 8, 0 < beNat (part C.bytes b i) ∧ beNat (part C.bytes b i) < C.n) :
    let u := unders (S) (sums8 (S) K h) y
    (∀ x ∈ needs8 (S) K h u.2, (D).pre x.1 x.2) ∧ guard8 (S) K h u.2 = [ones] ∧ ∃ E x y' : ℕ → C.F, (∀ i < 8, E i ≠ 0 ∧ IsAff ((beNat (part C.bytes b i) : C.S) • C.G) (x i) (y' i)) ∧
      sums8 (S) K h = eight.map (fun i => ((x i * E i ^ 2, 2 * y' i * E i ^ 3), E i ^ 2, E i ^ 3)) ∧ inverses (S) K u = eight.map fun i => (if y then E i ^ 3 else E i ^ 2)⁻¹ := by
  have one (i) (hi : i < 8) : (∀ x ∈ looked (S) K 1 (halfOf (S) K h i), (D).pre x.1 x.2) ∧ ∃ E x y' : C.F, (E ≠ 0 ∧ IsAff ((beNat (part C.bytes b i) : C.S) • C.G) x y') ∧
      sum (S) K 1 (halfOf (S) K h i) = ((x * E ^ 2, 2 * y' * E ^ 3), E ^ 2, E ^ 3) := by
    obtain ⟨q, nz⟩ := halved k (v i hi).1 (v i hi).2 (mont k.ne (beNat (part C.bytes b i)) K.half)
    obtain ⟨n, E, r, E0, s, x, y', aff, rfl⟩ := sum_real k (i := 1) (by simp) C.G_ne_zero hc (ZMod.val_lt _) nz
    rw [halfOf, item_real k e l hi, num_real, wmul_real]
    exact ⟨n, E, x, y', ⟨E0, q ▸ aff⟩, s⟩
  choose! E x y' a s using fun i hi => (one i hi).2
  have es : sums8 (S) K h = eight.map (fun i => ((x i * E i ^ 2, 2 * y' i * E i ^ 3), E i ^ 2, E i ^ 3)) := List.map_congr_left fun i hi => s i (mem_eight.1 hi)
  obtain ⟨q, c⟩ := together (C := C) (zs := eight.map fun i => if y then E i ^ 3 else E i ^ 2) (by simp [eight]) fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    split <;> exact pow_ne_zero _ (a i (mem_eight.1 hi)).1
  have u : unders (S) (sums8 (S) K h) y = (ops C).cofactors (eight.map fun i => if y then E i ^ 3 else E i ^ 2) := by rw [unders, es, List.map_map]; rfl
  dsimp only
  refine ⟨?_, ?_, E, x, y', a, es, ?_⟩
  · simp only [needs8, List.forall_mem_append, List.forall_mem_cons, inverse_real k.p, num_real, get_real, List.forall_mem_flatMap]
    refine ⟨⟨by simp [pre_set, pre_inverse, k.p, ZMod.val_lt], opening_real⟩, fun i hi => ⟨?_, (one i (mem_eight.1 hi)).1⟩⟩
    rw [item_real k e l (mem_eight.1 hi), pre_mul, k.n]; exact ⟨rfl, (v i (mem_eight.1 hi)).2, k.half.1⟩
  · rw [guard8, List.map_congr_left fun i hi => item_real k e l (mem_eight.1 hi), all_real, show (eight.map fun i => [beNat (part C.bytes b i)]) = (eight.map fun i => beNat (part C.bytes b i)).map ([·]) from by rw [List.map_map]; rfl, checks_real, if_pos (by simpa [mem_eight, k.n] using v), u]
    exact congrArg ([·]) (if_pos ⟨Nat.pos_of_ne_zero fun z => q ((ZMod.val_eq_zero _).1 z), (ZMod.val_lt _).trans_eq k.p.symm⟩)
  · rw [inverses, u, inverse_real k.p, set_real, ZMod.natCast_zmod_val]; exact c.trans (List.map_map ..)

theorem stored_real {o : ℕ} (h : o = 0 ∨ o = ones) (l) : ∀ x ∈ stored (S) K [o] l, (D).pre x.1 x.2 := by simp [stored, pre_status, pre_store, h]

/-- STATUS: for eight scalars in range, EIGHT_KEYS gives the eight points. -/
theorem keys8_real (hc : HasComb K 1 ι C.G) {b : Bytes} (e : ι 0 = values b) (l : b.length = 8 * C.bytes) (v : ∀ i < 8, 0 < beNat (part C.bytes b i) ∧ beNat (part C.bytes b i) < C.n) :
    ∃ x y : ℕ → C.F, (∀ i < 8, IsAff ((beNat (part C.bytes b i) : C.S) • C.G) (x i) (y i)) ∧
      (keys8 (S) K).Holds (D) ([0] :: shown (eight.flatMap fun i => beBytes C.bytes (x i).val ++ beBytes C.bytes (y i).val)) := by
  obtain ⟨n, gd, E, x, y, a, es, ei⟩ := sums8_real k true hc e l v
  refine ⟨x, y, fun i hi => (a i hi).2, ?_⟩
  have p : points8 (S) K (sums8 (S) K 0) (inverses (S) K (unders (S) (sums8 (S) K 0) true)) = eight.flatMap fun i => [[(x i).val], [(y i).val]] := by
    rw [points8, ei, es, List.zipWith_map, List.zipWith_self, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := (a i (mem_eight.1 hi)).1
    have h := k.halfY.2
    simp only [get_real, num_real, set_real, if_true, ops_real, show ∀ a b, (ops C).mul a b = a * b from fun _ _ => rfl]
    rw [show x i * E i ^ 2 * (E i ^ 2 * (E i ^ 3)⁻¹ * (E i ^ 2 * (E i ^ 3)⁻¹)) = x i by field_simp,
      show 2 * y i * E i ^ 3 * (E i ^ 3)⁻¹ * K.halfY = y i by rw [mul_inv_cancel_right₀ (pow_ne_zero _ this)]; linear_combination y i * h]
  have o : ones ≠ 0 := by decide
  simp only [keys8, gd, p]
  refine ⟨?_, ?_⟩
  · simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨k.halfY.1, stored_real k (.inr rfl) _, n⟩
  · simp [status_real, o, List.flatMap_assoc, bytes_real, shown, List.map_flatMap, k.size]

end NistP.Small
