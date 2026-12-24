import Refine.LargeEngine.Statement.Keys
import Refine.LargeEngine.Proof.Calls.Numbers
import Refine.SeedEngine.Proof.Hash
/-! # Lists of holders, sums of strings and flat lists of keys -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false

theorem umax [W : Fact Words64] : Usize.max = 18446744073709551615 := Calls.wide
theorem _root_.Refine.LargeEngine.Valid.small {t : Terms} (h : Valid t) :
    3 ≤ t.n.val ∧ t.n.val ≤ 254 ∧ t.base.val ≤ 253 ∧ t.slots.val ≤ 253 ∧ 2 * t.f.val < t.n.val := by
  have := h.corrupt; have := h.slots; have := h.majority; have := h.apart
  unfold deg at *; omega

/-! ## The other holders -/
theorem mem_others {n j l : ℕ} : l ∈ others n j ↔ l < n ∧ l ≠ j := by simp [others]
theorem others_succ (n j : ℕ) : others (n + 1) j = others n j ++ if n = j then [] else [n] := by
  by_cases h : n = j <;> simp [others, List.range_succ, List.filter_append, h]
@[simp] theorem others_zero (j : ℕ) : others 0 j = [] := rfl
theorem others_length (n j : ℕ) : (others n j).length = if j < n then n - 1 else n := by
  induction n with
  | zero => simp
  | succ n ih => rw [others_succ, List.length_append, ih]; split_ifs <;> simp <;> omega
theorem total_const (n j c : ℕ) : total n j (fun _ => c) = c * if j < n then n - 1 else n := by
  rw [total, ← others_length]; simp [Nat.mul_comm]

/-! ## Bytes -/
theorem byte_cast (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq]
  simp [le, Fin.ofNat]
theorem le_two_cast (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = le 2 x.val := by
  rw [u16_to_le, UScalar.cast_val_eq]; exact le_mod 2 _
theorem le_four_cast (x : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = le 4 x.val := by
  rw [u32_to_le, UScalar.cast_val_eq]; exact le_mod 4 _
theorem filled {N : Usize} (a : Array U8 N) (y : Slice U8) (e : y.val.length = N.val) : (a.from_slice y).val = y.val := by
  simp only [Array.from_slice]
  rw [dif_pos e]
  simp
theorem full_slice {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem array_inj {N : Usize} {a b : Array U8 N} (e : bytes a.val = bytes b.val) : a = b := Std.Array.ext _ _ (bytes_injective e)
theorem zero_arrays (N n : Usize) : alloc.vec.from_elem (core.clone.CloneArray N core.clone.CloneU8) (Array.repeat N 0#u8) n
    ⦃ v => v.val = List.replicate n.val (Array.repeat N 0#u8) ∧ v.val.length = n.val ⦄ :=
  alloc.vec.from_elem_spec _ _ n (array_clone _)
theorem zero_bytes (N : Usize) : bytes (Array.repeat N 0#u8).val = zeros N.val := by simp [bytes, zeros]; exact .inr rfl
theorem short_length (k : Bytes) (s : String) (x : Bytes) : (short k s x).length = 32 := by simp [short, Refine.Mldsa.read]
theorem digest_length (s : String) (x : Bytes) : (digest s x).length = 64 := by simp [digest, Refine.Mldsa.read]
theorem pair_at (k : Keys) {l : ℕ} (h : l < k.pairs.val.length) : bytes (k.pairs.val[l]).val = pairAt k l := by
  simp [pairAt, keyList, h]
theorem list_set {N : Usize} {v : alloc.vec.Vec (Array U8 N)} {n : ℕ} {f : ℕ → Bytes} (e : v.val.map (bytes ·.val) = (List.range n).map f)
    (l : Usize) (a : Array U8 N) : (v.set l a).val.map (bytes ·.val) = (List.range n).map (Function.update f l.val (bytes a.val)) := by
  have : (v.set l a).val.map (bytes ·.val) = (v.val.map (bytes ·.val)).set l.val (bytes a.val) := by simp [List.map_set]
  rw [this, e]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, eq_comm]
theorem keyList_set {v : alloc.vec.Vec (Array U8 32#usize)} {n : ℕ} {f : ℕ → Bytes} (e : keyList v = (List.range n).map f)
    (l : Usize) (a : Array U8 32#usize) : keyList (v.set l a) = (List.range n).map (Function.update f l.val (bytes a.val)) := list_set e l a

/-! ## Sums of strings -/
/-- The first k bytes of a have taken those of b. -/
def Xored (k : ℕ) (a b x : List U8) : Prop := x.length = a.length ∧ ∀ i < a.length, x[i]! = if i < k then a[i]! ^^^ b[i]! else a[i]!
theorem Xored.zero (a b : List U8) : Xored 0 a b a := ⟨rfl, fun _ _ => by simp⟩
theorem Xored.step {k : ℕ} {a b x : List U8} (h : Xored k a b x) (hk : k < a.length) {v : U8} (e : v = x[k]! ^^^ b[k]!) :
    Xored (k + 1) a b (x.set k v) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have := h.1
  by_cases c : i = k
  · subst c
    rw [e, h.2 i hi, if_neg (by omega), if_pos (by omega), getElem!_pos _ i (by simpa [this] using hi)]; simp
  · rw [getElem!_pos _ i (by simpa [this] using hi), List.getElem_set_ne (Ne.symm c), ← getElem!_pos x i (by omega), h.2 i hi]
    exact if_congr (by omega) rfl rfl
theorem Xored.done {n : ℕ} {a b x : List U8} (h : Xored n a b x) (ha : a.length = n) (hb : b.length = n) :
    bytes x = xorBytes (bytes a) (bytes b) := by
  have := h.1
  refine List.ext_getElem (by simp [xorBytes]; omega) fun i h1 h2 => ?_
  have hi : i < n := by simp at h1; omega
  have e := h.2 i (by omega)
  rw [if_pos hi, getElem!_pos x i (by omega), getElem!_pos a i (by omega), getElem!_pos b i (by omega)] at e
  apply Fin.ext
  have := (a[i]'(by omega) ^^^ b[i]'(by omega)).hBounds
  simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, e, byte_val, Fin.val_ofNat, UScalar.val_xor] at this ⊢
  exact (Nat.mod_eq_of_lt this).symm

/-! ## Flat lists -/
theorem flat_length {α β : Type} {f : α → List β} {n : ℕ} {l : List α} (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) h]; simp [Nat.mul_comm]
theorem flat_inj {α β : Type} {f : α → List β} {n : ℕ} (hl : ∀ x, (f x).length = n) (hi : ∀ x y, f x = f y → x = y) :
    ∀ {a b : List α}, a.length = b.length → a.flatMap f = b.flatMap f → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, e => by
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa using e : f x ++ a.flatMap f = f y ++ b.flatMap f) ((hl x).trans (hl y).symm)
    rw [hi x y e1, flat_inj hl hi (by simpa using l) e2]
theorem flat_chunks {α : Type} (n : ℕ) : ∀ (l : List (List α)) (y : List α), y.length = n * l.length →
    (∀ i (h : i < l.length), l[i] = (y.drop (n * i)).take n) → l.flatten = y
  | [], y, hy, _ => by simpa using hy.symm
  | x :: l, y, hy, h => by
    have := flat_chunks n l (y.drop n) (by rw [List.length_drop, hy, List.length_cons, Nat.mul_succ]; omega) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at this
      rw [this, List.drop_drop, Nat.mul_succ, Nat.add_comm]
    have h0 := h 0 (by simp)
    rw [List.flatten_cons, this, show x = _ from h0]; simp
theorem flattened {T : Type} {N : Usize} (s : Slice (Array T N)) (h : N.val * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  have l : (s.val.flatMap (·.val)).length ≤ Usize.max := (flat_length fun x _ => x.property).trans_le h
  rw [dif_pos l, spec_ok, Slice.from_val]
theorem flattened_mut {T : Type} {N : Usize} (s : Slice (Array T N)) (h : N.val * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ r back => r.val.length = N.val * s.val.length ∧
      ∀ y : Slice T, y.val.length = N.val * s.val.length → (back y).val.length = s.val.length ∧ (back y).val.flatMap (·.val) = y.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  step with flattened s h as ⟨r, hr⟩
  refine ⟨by rw [hr, flat_length fun x _ => x.property], fun y hy => ⟨by simp, ?_⟩⟩
  rw [List.flatMap_def]
  refine flat_chunks N.val _ _ (by simpa using hy) fun i hi => ?_
  have hi' : i < s.val.length := by simpa using hi
  have l : ((y.val.drop (N.val * i)).take N.val).length = N.val := by
    have := Nat.mul_le_mul_left N.val (show i + 1 ≤ s.val.length from hi')
    rw [List.length_take, List.length_drop, Nat.mul_succ] at *; omega
  simp only [Slice.from_val, List.getElem_map, List.getElem_mapIdx]
  split
  · simp
  · exact absurd l ‹_›
theorem flat_bytes {N : Usize} (l : List (Array U8 N)) : bytes (l.flatMap (·.val)) = (l.map fun a => bytes a.val).flatten := by
  simp [bytes, List.flatMap_def, List.map_flatten, Function.comp_def]
theorem flat_size {N : Usize} (l : List (Array U8 N)) : (l.map fun a => bytes a.val).flatten.length = N.val * l.length := by
  rw [← flat_bytes, bytes_length, flat_length fun x _ => x.property]
theorem flat_eq {N : Usize} {a b : alloc.vec.Vec (Array U8 N)} (hN : 0 < N.val)
    (e : (a.val.map fun a => bytes a.val).flatten = (b.val.map fun a => bytes a.val).flatten) : a = b := by
  have l := congrArg List.length e
  rw [flat_size, flat_size] at l
  rw [← flat_bytes, ← flat_bytes, bytes_inj] at e
  exact (alloc.vec.Vec.eq_iff _ _).2 (flat_inj (fun x => x.property) (fun x y e => Std.Array.ext _ _ e) (Nat.eq_of_mul_eq_mul_left hN l) e)

/-! ## Bytes that are all zero -/
theorem unfilled_iff (l : List U8) : Unfilled (bytes l) ↔ ∀ i < l.length, (l[i]!).val = 0 := by
  simp only [Unfilled, bytes, List.forall_mem_map, Fin.ext_iff]
  refine ⟨fun h i hi => by rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi), fun h x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← getElem!_pos l i hi]; exact h i hi
theorem filled_ones (n : Usize) (h : 0 < n.val) : ¬ Unfilled (bytes (Array.repeat n 1#u8).val) := fun c => by
  simpa [h] using (unfilled_iff _).1 c 0 (by simpa using h)
theorem blank_spec (x : Slice U8) : keys.blank x ⦃ r => (r = true ↔ Unfilled (bytes x.val)) ⦄ := by
  unfold keys.blank keys.blank_loop
  refine spec_bind (Pₘ := fun (s : U8) => s.val = 0 ↔ ∀ i < x.val.length, (x.val[i]!).val = 0)
    (index_loop _ (fun k (s : U8) => s.val = 0 ↔ ∀ i < k, (x.val[i]!).val = 0) _ _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · intro i it it' s hi e hs
    have hi : i.val < x.val.length := by simpa using hi
    simp only [keys.blank_loop.body, e, bind_tc_ok, lift]
    step as ⟨v, ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, hs, ev, ← getElem!_pos x.val i.val hi]
    exact ⟨fun c k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (c.1 k) fun e => e ▸ c.2, fun c => ⟨fun k hk => c k (by omega), c _ (by omega)⟩⟩
  · intro it it' s e hs
    simp only [keys.blank_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs⟩
  · simp only [ct.open, spec_ok, decide_eq_true_eq, UScalar.eq_equiv, unfilled_iff]; exact hs
theorem blank_array {n : Usize} (a : Array U8 n) : keys.blank a.to_slice ⦃ r => (r = true ↔ Unfilled (bytes a.val)) ⦄ :=
  spec_mono (blank_spec _) fun _ h => by simpa using h

end Refine.LargeEngine.Proof.Pairs
