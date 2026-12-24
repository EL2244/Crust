import Refine.LargeEngine.Statement.Base
import Rust.Std.Spec
/-! # Rings with one lane in each word

Lemmas for the rings modulo 2^32, 2^64 and 2^128, in which a word is a value. -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnWords
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine
open large_engine.base (Ring)

/-! ## Loops that add -/
/-- A loop whose turn i adds d i to the view of its state. -/
theorem sum_loop {σ R : Type} [AddCommMonoid R] (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (view : σ → R) (J : σ → Prop)
    (d : ℕ → R) (n : Usize) (s : σ) (h0 : J s)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → J x →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J x' ∧ view x' = view x + d i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => J r ∧ view r = view s + ∑ i ∈ range n.val, d i ⦄ := by
  refine index_loop body (fun k x => J x ∧ view x = view s + ∑ i ∈ range k, d i) _ _ _ _ (by simp) ⟨h0, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h1) ?_
    rintro _ ⟨x', rfl, h3, h4⟩
    exact ⟨_, rfl, h3, by rw [h4, h2, sum_range_succ, add_assoc]⟩
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ e => ⟨x, e, h⟩
theorem single_sum {R : Type} [AddCommMonoid R] (a n : ℕ) (g : ℕ → R) (j : ℕ) :
    (∑ i ∈ range n, (Pi.single (a + i) (g i) : ℕ → R)) j = if a ≤ j ∧ j < a + n then g (j - a) else 0 := by
  rw [Finset.sum_apply]
  split
  · rw [sum_eq_single (j - a) (fun i _ h => Pi.single_eq_of_ne (by omega) _) fun h => absurd (mem_range.2 (by omega)) h,
      show a + (j - a) = j by omega, Pi.single_eq_same]
  · exact sum_eq_zero fun i hi => Pi.single_eq_of_ne (by have := mem_range.1 hi; omega) _
theorem first_sum {R : Type} [AddCommMonoid R] {n : ℕ} (g : ℕ → R) {j : ℕ} (h : j < n) :
    (∑ i ∈ range n, (Pi.single i (g i) : ℕ → R)) j = g j := by simp [h]
theorem two_sum {R : Type} [AddCommMonoid R] {n : ℕ} (u w : ℕ → R) {j : ℕ} (h : j < 2 * n) :
    (∑ i ∈ range n, ((Pi.single i (u i) : ℕ → R) + (Pi.single (n + i) (w i) : ℕ → R))) j = if j < n then u (j % n) else w (j % n) := by
  have := single_sum 0 n u j
  simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero] at this
  rw [sum_add_distrib, Pi.add_apply, this, single_sum]
  split
  · rw [if_neg (by omega), add_zero, Nat.mod_eq_of_lt ‹_›]
  · rw [if_pos (by omega), zero_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## Words as numbers -/
variable {ty : UScalarTy} {ρ : Ring}
/-- Word i, or zero past the end. -/
def num (l : List (UScalar ty)) (i : ℕ) : ℕ := (nats l).getD i 0
theorem num_eq (l : List (UScalar ty)) (i : ℕ) : num l i = (l[i]?.map (·.val)).getD 0 := by simp [num, nats]
theorem num_get {l : List (UScalar ty)} {i : ℕ} {v} {p : i < l.length} (h : v = l[i]) : v.val = num l i := by simp [num_eq, h, p]
theorem num_past {l : List (UScalar ty)} {i : ℕ} (h : l.length ≤ i) : num l i = 0 := by simp [num_eq, h]
theorem num_lt (l : List (UScalar ty)) (i : ℕ) : num l i < 2 ^ ty.numBits := by
  by_cases h : i < l.length
  · rw [← num_get (p := h) rfl]; exact UScalar.hBounds _
  · rw [num_past (by omega)]; positivity
theorem num_set {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) (v j) : num (l.set i v) j = if j = i then v.val else num l j := by
  split
  · rename_i e; subst e; simp [num_eq, h]
  · rename_i e; simp [num_eq, List.getElem?_set_ne (Ne.symm e)]
theorem num_part (l : List (UScalar ty)) (a : ℕ) {n i : ℕ} (h : i < n) : num ((l.drop a).take n) i = num l (a + i) := by
  simp [num_eq, h]
theorem num_slice (l : List (UScalar ty)) {a b i : ℕ} (h : a + i < b) : num (List.slice a b l) i = num l (a + i) :=
  num_part l a (by omega)
theorem num_back (l s : List (UScalar ty)) (a j : ℕ) (h : a + s.length ≤ l.length) :
    num (l.setSlice! a s) j = if a ≤ j ∧ j < a + s.length then num s (j - a) else num l j := by
  simp only [num_eq]
  split
  · rw [List.setSlice!_getElem?_middle _ _ _ _ (by omega)]
  · by_cases c : j < a
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ c]
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]
theorem num_replicate (n : ℕ) (v : UScalar ty) {i : ℕ} (h : i < n) : num (List.replicate n v) i = v.val := by simp [num_eq, h]
/-- All words through φ. -/
def look {R : Type} (φ : ℕ → R) (l : List (UScalar ty)) (j : ℕ) : R := φ (num l j)
theorem look_set {R : Type} [AddCommMonoid R] (φ : ℕ → R) {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) {v : UScalar ty} {y : R}
    (e : φ v.val = look φ l i + y) : look φ (l.set i v) = look φ l + Pi.single i y := by
  funext j
  rw [Pi.add_apply, look, num_set h]
  split
  · rename_i c; rw [c, e, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne ‹_›, add_zero]; rfl

/-! ## Words modulo their size -/
section
variable {N : ℕ} (hN : N = 2 ^ ty.numBits)
include hN
theorem mod_add (a b : UScalar ty) : ((a.wrapping_add b).val : ZMod N) = a.val + b.val := by
  rw [UScalar.wrapping_add_val_eq, Scalar.size_eq, ← hN, ZMod.natCast_mod, Nat.cast_add]
theorem mod_mul (a b : UScalar ty) : ((a.wrapping_mul b).val : ZMod N) = a.val * b.val := by
  rw [UScalar.wrapping_mul_val_eq, Scalar.size_eq, ← hN, ZMod.natCast_mod, Nat.cast_mul]
theorem mod_narrow {ty' : UScalarTy} (a : UScalar ty') : ((UScalar.cast ty a).val : ZMod N) = a.val := by
  rw [UScalar.cast_val_eq, ← hN, ZMod.natCast_mod]
end
theorem size_dvd (ρ : Ring) : size ρ ∣ pub ρ := by cases ρ <;> simp only [size, pub] <;> norm_num
theorem scalar_see {a : U64} {s : ℤ} (h : IsScalar ρ a s) : ((scalar ρ a : ℤ) : ZMod (size ρ)) = s :=
  (ZMod.intCast_eq_intCast_iff ..).2 (((ZMod.intCast_eq_intCast_iff ..).1 h.2).of_dvd (Int.natCast_dvd_natCast.2 (size_dvd ρ)))

/-- A word of this type is one value of the ring. -/
structure Fits (ρ : Ring) (ty : UScalarTy) : Prop where
  lane : ∀ (l : List (UScalar ty)) i, lane ρ l i = num l i
  size : size ρ = 2 ^ ty.numBits
  per : per ρ = 1
theorem small : Fits .Small .U32 := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem wide : Fits .Wide .U64 := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem huge : Fits .Huge .U128 := ⟨fun _ _ => rfl, rfl, rfl⟩

namespace Fits
variable (F : Fits ρ ty)
include F
theorem look (l : List (UScalar ty)) : see ρ l = look Nat.cast l := funext fun i => by rw [see, F.lane]; rfl
theorem see_eq (l : List (UScalar ty)) (i : ℕ) : see ρ l i = num l i := by rw [see, F.lane]
theorem got {l : List (UScalar ty)} {i : ℕ} {v} {p : i < l.length} (h : v = l[i]) : (v.val : ZMod (LargeEngine.size ρ)) = see ρ l i := by
  rw [F.see_eq, num_get h]
theorem reduced (l : List (UScalar ty)) : Reduced ρ l := fun i => by rw [F.lane, F.size]; exact num_lt l i
theorem words (n : ℕ) : wordsFor ρ n = n := by simp [wordsFor, F.per]
theorem became {l r : List (UScalar ty)} {f} (h : r.length = l.length) (e : ∀ i < l.length, see ρ r i = f i) : Became ρ l r f :=
  ⟨h, F.reduced r, by simpa [F.per] using e⟩
theorem plane {l : List (UScalar ty)} {n f} (h : l.length = n) (e : ∀ i < n, see ρ l i = f i) : Plane ρ n l f :=
  ⟨by rw [F.words, h], F.reduced l, e, fun i hi => by rw [F.lane, num_past (by omega)]⟩
theorem set {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) {v : UScalar ty} {y} (e : (v.val : ZMod _) = see ρ l i + y) :
    see ρ (l.set i v) = see ρ l + Pi.single i y := by
  rw [F.look] at e; rw [F.look, F.look]; exact look_set _ h e
theorem slice (l : List (UScalar ty)) {a b i : ℕ} (h : a + i < b) : see ρ (List.slice a b l) i = see ρ l (a + i) := by
  rw [F.see_eq, F.see_eq, num_slice l h]
theorem start (l : List (UScalar ty)) {b i : ℕ} (h : i < b) : see ρ (List.slice 0 b l) i = see ρ l i := by
  rw [F.slice l (by omega), Nat.zero_add]
theorem zeros (n : ℕ) {z : UScalar ty} (h : z.val = 0) : see ρ (List.replicate n z) = 0 := funext fun i => by
  rw [F.see_eq]
  by_cases c : i < n
  · rw [num_replicate n z c, h]; simp
  · rw [num_past (by simpa using c)]; simp
/-- One value is added in one lane. -/
theorem put {x : Slice (UScalar ty)} {i : Usize} (h : i.val < x.val.length) {v : UScalar ty} {y} (e : (v.val : ZMod _) = see ρ x.val i.val + y) :
    Became ρ x.val (x.set i v).val fun j => see ρ x.val j + if j = i.val then y else 0 :=
  F.became (by simp) fun j _ => by rw [Slice.set_val_eq, F.set h e, Pi.add_apply, Pi.single_apply]
/-- A loop whose turn i adds g i in lane a + i. -/
theorem add_loop (body : Span × Slice (UScalar ty) → Result (ControlFlow (Span × Slice (UScalar ty)) (Slice (UScalar ty))))
    (out : Slice (UScalar ty)) (a : ℕ) (n : Usize) (g : ℕ → ZMod (LargeEngine.size ρ)) (hn : a + n.val ≤ out.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice _), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = out.val.length →
      body (it, x) ⦃ r => ∃ j v, r = cont (it', x.set j v) ∧ j.val = a + i.val ∧ (v.val : ZMod _) = see ρ x.val j.val + g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r =>
      Became ρ out.val r.val fun j => see ρ out.val j + if a ≤ j ∧ j < a + n.val then g (j - a) else 0 ⦄ := by
  refine spec_mono (sum_loop body (fun x => see ρ x.val) (fun x => x.val.length = out.val.length) (fun i => Pi.single (a + i) (g i)) n out rfl
    ?_ hd) ?_
  · intro i it it' x hi e hx
    refine spec_mono (hs i it it' x hi e hx) ?_
    rintro _ ⟨j, v, rfl, hj, hv⟩
    exact ⟨_, rfl, by simpa using hx, by rw [Slice.set_val_eq, F.set (by omega) hv, hj]⟩
  · rintro r ⟨h1, h2⟩
    exact F.became h1 fun j _ => by rw [h2, Pi.add_apply, single_sum]
/-- The same on all lanes. -/
theorem all_loop (body : Span × Slice (UScalar ty) → Result (ControlFlow (Span × Slice (UScalar ty)) (Slice (UScalar ty))))
    (out : Slice (UScalar ty)) (n : Usize) (g : ℕ → ZMod (LargeEngine.size ρ)) (hn : n.val = out.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice _), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = out.val.length →
      body (it, x) ⦃ r => ∃ v, r = cont (it', x.set i v) ∧ (v.val : ZMod _) = see ρ x.val i.val + g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => Became ρ out.val r.val fun j => see ρ out.val j + g j ⦄ := by
  refine spec_mono (F.add_loop body out 0 n g (by omega) (fun i it it' x hi e hx => spec_mono (hs i it it' x hi e hx) ?_) hd) ?_
  · rintro _ ⟨v, rfl, hv⟩
    exact ⟨i, v, rfl, by omega, hv⟩
  · intro r h
    refine F.became h.1 fun j hj => ?_
    refine (h.2.2 j (by simpa [F.per] using hj)).trans ?_
    dsimp only
    rw [if_pos (by omega), Nat.sub_zero]
/-- A loop whose turn i writes the value f i in lane i. -/
theorem fill_loop (body : Span × Slice (UScalar ty) → Result (ControlFlow (Span × Slice (UScalar ty)) (Slice (UScalar ty))))
    (out : Slice (UScalar ty)) (n : Usize) (f : ℕ → ℕ) (hn : out.val.length = n.val)
    (hs : ∀ (i : Usize) it it' (x : Slice _), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = n.val →
      body (it, x) ⦃ r => ∃ v, r = cont (it', x.set i v) ∧ v.val = f i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => Plane ρ n.val r.val fun i => (((List.range n.val).map f).getD i 0 : ℕ) ⦄ := by
  refine index_loop body (fun k x => x.val.length = n.val ∧ ∀ j < k, num x.val j = f j) _ _ _ _ (by simp) ⟨hn, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h1) ?_
    rintro _ ⟨v, rfl, hv⟩
    refine ⟨_, rfl, by simpa using h1, fun j hj => ?_⟩
    rw [Slice.set_val_eq, num_set (by omega)]
    split
    · rename_i c; rw [c, hv]
    · exact h2 j (by omega)
  · rintro it it' x e ⟨h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ e => ⟨x, e, F.plane h1 fun j hj => by rw [F.see_eq, h2 j hj]; simp [hj]⟩
end Fits

/-- Lane i of piece c of the words x. -/
theorem chunks (N : Usize) (hN : 0 < N.val) (x : Slice (UScalar ty)) (cols : ℕ) (h : x.val.length = cols * N.val) :
    core.slice.Slice.as_chunks N x ⦃ s _ => s.val.length = cols ∧
      ∀ c (hc : c < s.val.length), ∀ i < N.val, num s.val[c].val i = num x.val (c * N.val + i) ⦄ := by
  obtain ⟨s, r, e, hs⟩ := as_chunks_spec N hN x
  rw [h, Nat.mul_div_cancel _ hN] at hs
  have hl : s.val.length = cols := by simpa using congrArg List.length hs
  rw [e]
  refine (spec_ok _).2 ⟨hl, fun c hc i hi => ?_⟩
  have : s.val[c].val = (x.val.drop (N.val * c)).take N.val := by
    have := List.getElem_of_eq hs (i := c) (by simpa using hc)
    rwa [List.getElem_map, List.getElem_map, List.getElem_range] at this
  rw [this, num_part _ _ hi, mul_comm]

end Refine.LargeEngine.Proof.OnWords
