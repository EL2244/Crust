import Refine.GraupelKeygen.Proof.Rounds
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinUnaided.Proof.Scalar
/-! # src/projection.rs: entries, rows and loops -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
namespace Proj
section Lists
variable {α γ : Type} {φ : α → γ} {l : List α} {n : ℕ} {g : ℕ → γ}
theorem len (h : l.map φ = upTo n g) : l.length = n := by simpa using congrArg List.length h
theorem get (h : l.map φ = upTo n g) {i} (hi : i < l.length) : φ l[i] = g i := by
  have := congrArg (·[i]?) h
  simpa [hi, upTo, ← len h] using this
theorem put (h : l.map φ = upTo n g) (i : ℕ) (a : α) {g' : ℕ → γ} (hi : φ a = g' i) (ho : ∀ j < n, j ≠ i → g j = g' j) :
    (l.set i a).map φ = upTo n g' := by
  refine List.ext_getElem (by simp [len h]) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h1
  rw [List.getElem_map, upTo_getElem, List.getElem_set]
  split
  · subst_vars; exact hi
  · rw [get h hj, ho j (len h ▸ hj) (by omega)]
theorem replicate (a : α) (n : ℕ) : (List.replicate n a).map φ = upTo n fun _ => φ a := by
  refine List.ext_getElem (by simp) fun j h1 h2 => by simp
theorem part_of (h : l.map φ = upTo n g) {a b : ℕ} (hb : b ≤ n) : (l.slice a b).map φ = upTo (b - a) fun j => g (a + j) := by
  have := len h
  refine List.ext_getElem (by simp [List.slice]; omega) fun j h1 h2 => ?_
  have hj : j < b - a := by simpa using h2
  simp only [List.slice, List.getElem_map, List.getElem_take, List.getElem_drop, upTo_getElem]
  exact get h _
theorem ofFn_eq {n : ℕ} (x : Fin n → γ) (g : ℕ → γ) (h : ∀ i : Fin n, x i = g i) : List.ofFn x = upTo n g :=
  List.ext_getElem (by simp) fun j h1 h2 => by rw [List.getElem_ofFn, upTo_getElem, h]
theorem p_val : moulin_core.field.P ⦃ r => r.val = Moulin.P ⦄ := by
  unfold moulin_core.field.P moulin_core.field.Q
  step*
theorem flat_upTo (m n : ℕ) (f : ℕ → ℕ → γ) : (List.range m).flatMap (fun a => upTo n (f a)) = upTo (m * n) fun t => f (t / n) (t % n) := by
  induction m with
  | zero => simp [upTo]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, upTo_add]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    refine upTo_congr fun i hi => ?_
    have hn : 0 < n := by omega
    rw [Nat.mul_comm m n, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
/-- A loop that appends one value in each turn. -/
theorem push_loop (φ : α → γ) (f : ℕ → γ) (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (b : Usize) (v : alloc.vec.Vec α) (hv : v.val = [])
    (hs : ∀ (i : Usize) it it' (s : alloc.vec.Vec α), i.val < b.val → nextOf it = ok (some i, it') → s.val.length = i.val →
      body (it, s) ⦃ r => ∃ s' a, r = cont (it', s') ∧ s'.val = s.val ++ [a] ∧ φ a = f i.val ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => r.val.map φ = upTo b.val f ⦄ := by
  refine index_loop body (fun k s => s.val.map φ = upTo k f) _ _ _ _ (by simp) (by simp [hv, upTo]) ?_ ?_
  · intro i it it' s hi en h
    refine spec_mono (hs i it it' s hi en (len h)) ?_
    rintro _ ⟨s', a, rfl, e, ea⟩
    exact ⟨_, rfl, by rw [e, List.map_append, h, upTo_succ, ← ea]; rfl⟩
  · intro it it' s en h
    rw [hd it it' s en]; exact (spec_ok _).2 ⟨_, rfl, h⟩
end Lists

theorem main_val : draws.places.MAIN.val = 61440 := by unfold draws.places.MAIN; rfl
theorem projection_val : draws.places.PROJECTION.val = 512 := by unfold draws.places.PROJECTION; rfl
theorem gamma_val : draws.places.GAMMA.val = 128 := by unfold draws.places.GAMMA; rfl
theorem long_val : draws.places.LONG_GROUPS.val = 51 := by unfold draws.places.LONG_GROUPS; rfl
theorem bmod_small {x : ℤ} {k : ℕ} (h : |x| < 2 ^ k) : x.bmod (2 ^ (k + 1)) = x := by
  rw [abs_lt] at h
  have : (((2 ^ (k + 1) : ℕ) : ℤ)) = 2 * 2 ^ k := by push_cast; ring
  exact Int.bmod_eq_of_le (by rw [this]; omega) (by rw [this]; omega)
theorem wide {t s : IScalarTy} (x : IScalar s) (h : s.numBits ≤ t.numBits) : (IScalar.cast t x).val = x.val := by
  have hb := x.hBounds
  have hn := s.numBits_nonzero
  obtain ⟨k, hk⟩ : ∃ k, s.numBits = k + 1 := ⟨s.numBits - 1, by omega⟩
  rw [IScalar.cast_val_eq, Nat.min_eq_right h, hk]
  rw [hk, Nat.add_sub_cancel] at hb
  have : (((2 ^ (k + 1) : ℕ) : ℤ)) = 2 * 2 ^ k := by push_cast; ring
  exact Int.bmod_eq_of_le (by rw [this]; omega) (by rw [this]; omega)

/-- The entry of a code. -/
def hter (c : ℕ) : ℤ := Projection.ternary (![0, 2, 1, 3] (.ofNat 4 c))
theorem tern_congr {a b : ℕ} (h : a % 4 = b % 4) : hter a = hter b := by
  unfold hter; rw [show Fin.ofNat 4 a = Fin.ofNat 4 b from Fin.ext h]
theorem tern_abs (c : ℕ) : |hter c| ≤ 1 := by
  unfold hter; generalize Fin.ofNat 4 c = x; revert x; decide
theorem entryOf_eq (row : ℕ → Stream) (k i : ℕ) : entryOf row k i = hter ((row k (i / 4)).val / 4 ^ (i % 4)) := rfl
theorem entry_abs (row : ℕ → Stream) (k i : ℕ) : |entryOf row k i| ≤ 1 := tern_abs _
theorem bits_eq : ∀ c < 256, c &&& 1 ≤ 1 ∧ c &&& 2 ≤ 2 ∧ ((c &&& 1 : ℕ) : ℤ) * (1 - (c &&& 2 : ℕ)) = hter c := by decide +kernel
theorem entry_spec (c : U8) : projection.entry c ⦃ r => r.val = hter c.val ⦄ := by
  obtain ⟨h1, h2, h3⟩ := bits_eq c.val (by scalar_tac)
  unfold projection.entry
  simp only [Std.lift, bind_tc_ok]
  have e1 : (UScalar.hcast .I16 (c &&& 1#u8)).val = (c.val &&& 1 : ℕ) := by
    rw [UScalar.hcast_val_eq, UScalar.val_and]; exact bmod_small (k := 15) (by rw [abs_lt]; constructor <;> simp <;> omega)
  have e2 : (UScalar.hcast .I16 (c &&& 2#u8)).val = (c.val &&& 2 : ℕ) := by
    rw [UScalar.hcast_val_eq, UScalar.val_and]; exact bmod_small (k := 15) (by rw [abs_lt]; constructor <;> simp <;> omega)
  step as ⟨i4, h4⟩
  have t := abs_le.1 (tern_abs c.val)
  have e : (UScalar.hcast .I16 (c &&& 1#u8)).val * i4.val = hter c.val := by rw [h4, e1, e2, ← h3]
  step as ⟨r, hr⟩
  rw [hr, e]
theorem first_eq (f : Stream) (n : ℕ) : f.first n = upTo n f := by
  refine List.ext_getElem (by simp [Stream.first]) fun j h1 h2 => by simp [Stream.first]
theorem rows_eq {m : projection.Projection} {row : ℕ → Stream} (hm : MatrixIs m row) :
    m.rows.val.map byte = upTo (512 * 15360) fun t => row (t / 15360) (t % 15360) := by
  have := hm.1
  simp only [first_eq] at this
  rw [← flat_upTo]; exact this
theorem row_spec {m : projection.Projection} {row : ℕ → Stream} (hm : MatrixIs m row) (k n : Usize) (hk : k.val < 512) (hn : n.val ≤ 61440) :
    projection.Projection.row m k n ⦃ v => ints v.val = upTo n.val (entryOf row k.val) ⦄ := by
  have hr := rows_eq hm
  have hl := len hr
  have := usize_big
  have := main_val
  unfold projection.Projection.row projection.Projection.row_loop
  refine push_loop _ _ _ _ _ rfl ?_ fun it it' s en => by unfold projection.Projection.row_loop.body; simp [en]
  intro i it it' s hi en hs
  unfold projection.Projection.row_loop.body
  simp only [en, bind_tc_ok]
  step as ⟨i1, h1⟩
  rw [main_val] at h1
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step with entry_spec as ⟨i9, h9⟩
  step as ⟨o, ho⟩
  refine ⟨_, _, rfl, ho, ?_⟩
  have e := get hr (i := i4.val) (by omega)
  rw [← h5, show i4.val / 15360 = k.val by omega, show i4.val % 15360 = i.val / 4 by omega] at e
  rw [h9, h8, entryOf_eq, ← e, byte_val, Nat.shiftRight_eq_div_pow, h7, h6, pow_mul]; rfl
theorem sum_bound {f : ℕ → ℤ} {n : ℕ} {B : ℤ} (h : ∀ i < n, |f i| ≤ B) : |∑ i ∈ Finset.range n, f i| ≤ n * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i hi => h i (Finset.mem_range.1 hi)).trans ?_)
  simp
theorem term_bound (row : ℕ → Stream) (k i : ℕ) (x : ℤ) : |entryOf row k i * x| ≤ |x| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (entry_abs ..)
end Proj
end Refine.GraupelKeygen
