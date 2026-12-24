import Refine.SeedEngine.Proof.Lam.Eight
import Refine.SeedEngine.Proof.Lam.Newton
import Rust.SeedEngineCheck.Funs.CheckRing
/-! # Cells, loans and small calls for the check in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

abbrev Poly (W : Type) := Array W 256#usize
abbrev Eight (W : Type) := Array (lam.eight.Lanes W) 256#usize
abbrev Long (W : Type) := Array (lam.eight.Lanes W) 512#usize

theorem big (w : Words64) : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, w]; norm_num
theorem mul_ok (w : Words64) (a b : Usize) (h : a.val * b.val < 2 ^ 62) : (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ⦄ :=
  Usize.mul_spec (by have := big w; omega)
theorem add_ok (w : Words64) (a b : Usize) (h : a.val + b.val < 2 ^ 63) : (a + b : Result Usize) ⦃ r => r.val = a.val + b.val ⦄ :=
  Usize.add_spec (by have := big w; omega)
theorem sub_ok (a b : Usize) (h : b.val ≤ a.val) : (a - b : Result Usize) ⦃ r => r.val = a.val - b.val ⦄ :=
  spec_mono (Usize.sub_spec h) fun _ e => e.1
theorem div_ok (a b : Usize) (h : 0 < b.val) : (a / b : Result Usize) ⦃ r => r.val = a.val / b.val ⦄ := Usize.div_spec _ (by omega)
theorem rem_ok (a b : Usize) (h : 0 < b.val) : (a % b : Result Usize) ⦃ r => r.val = a.val % b.val ⦄ := Usize.rem_spec _ (by omega)
theorem ceil_ok (a b : Usize) (h : 0 < b.val) : core.num.Usize.div_ceil a b ⦃ r => r.val = (a.val + b.val - 1) / b.val ⦄ :=
  core.num.Usize.div_ceil_spec a b h
theorem least_ok (a b : Usize) : check.ring.least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold check.ring.least; split <;> simp only [spec_ok] <;> scalar_tac

section Cells
variable {T : Type}
/-- a is cell i of l: each reading of a is that of the cell. -/
def At (l : List T) (i : ℕ) (a : T) : Prop := l[i]? = some a
theorem At.rd {l : List T} {i : ℕ} {a : T} (h : At l i a) (f : T → R) : rd f l i = f a := by simp [Polys.rd, show l[i]? = some a from h]
theorem At.mem {l : List T} {i : ℕ} {a : T} (h : At l i a) : a ∈ l := List.mem_of_getElem? h
theorem at_get {l : List T} {i : ℕ} (h : i < l.length) : At l i l[i] := List.getElem?_eq_getElem h
theorem slice_at (s : Slice T) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i ⦃ a => At s.val i.val a ⦄ :=
  spec_mono (Slice.index_usize_spec s i h) fun _ e => e ▸ at_get h
theorem array_at {N : Usize} (s : Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize s i ⦃ a => At s.val i.val a ⦄ :=
  spec_mono (Array.index_usize_spec s i (by have := s.property; scalar_tac)) fun _ e => e ▸ at_get _
theorem vec_at (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ a => At s.val i.val a ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec s i h) fun _ e => e ▸ at_get h
theorem slice_put (s : Slice T) (i : Usize) (a : T) (h : i.val < s.val.length) : Slice.update s i a ⦃ r => r.val = s.val.set i.val a ⦄ :=
  spec_mono (Slice.update_spec s i a h) fun _ e => by rw [e, Slice.set_val_eq]
theorem array_put {N : Usize} (s : Array T N) (i : Usize) (a : T) (h : i.val < N.val) :
    Array.update s i a ⦃ r => r.val = s.val.set i.val a ⦄ :=
  spec_mono (Array.update_spec s i a (by have := s.property; scalar_tac)) fun _ e => by rw [e]; simp
theorem slice_lend (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_mut_usize s i ⦃ a back => At s.val i.val a ∧ ∀ c, (back c).val = s.val.set i.val c ⦄ := by
  refine spec_mono (Slice.index_mut_usize_spec s i h) ?_
  rintro ⟨a, back⟩ ⟨e, e'⟩
  exact ⟨e ▸ at_get h, fun c => by rw [e']; simp⟩
theorem vec_lend (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ a back => At s.val i.val a ∧ ∀ c, (back c).val = s.val.set i.val c ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec s i h) ?_
  rintro ⟨a, back⟩ ⟨e, e'⟩
  exact ⟨e ▸ at_get h, fun c => by rw [e']; simp⟩
theorem push_ok (w : Words64) (v : alloc.vec.Vec T) (a : T) (h : v.val.length < 2 ^ 63) : alloc.vec.Vec.push v a ⦃ r => r.val = v.val ++ [a] ⦄ :=
  alloc.vec.Vec.push_spec v a (by have := big w; omega)
theorem copies_ok (c : core.clone.Clone T) (a : T) (h : c.clone a = ok a) (n : Usize) :
    alloc.vec.from_elem c a n ⦃ r => r.val = List.replicate n.val a ⦄ := by
  step*
theorem rd_push (f : T → R) (l : List T) (a : T) (i : ℕ) : rd f (l ++ [a]) i = if i = l.length then f a else rd f l i := by
  rw [rd_append]
  rcases Nat.lt_trichotomy i l.length with h | rfl | h
  · rw [if_pos h, if_neg h.ne]
  · simp [rd]
  · rw [if_neg (by omega), if_neg h.ne', rd_past (by simp; omega), rd_past h.le]
theorem rd_getD (f : T → R) (l : List T) (i : ℕ) : (l.map f).getD i 0 = rd f l i := by simp [rd, List.getD_eq_getElem?_getD]
theorem rd_congr {f g : T → R} {l : List T} (h : ∀ a ∈ l, f a = g a) (i : ℕ) : rd f l i = rd g l i := by
  by_cases c : i < l.length
  · rw [← rd_get c, ← rd_get c, h _ (List.getElem_mem c)]
  · rw [rd_past (by omega), rd_past (by omega)]
end Cells

/-- A list of arrays, read by polynomials or by coefficients. -/
theorem rd_ev {N : Usize} (l : List (Array W N)) (j : ℕ) : rd (ev φ x) l j = sm x N.val fun a => rd (cell φ a) l j := by
  by_cases c : j < l.length
  · simp only [← rd_get c]; rfl
  · rw [rd_past (by omega), sm_zero fun a _ => rd_past (by omega)]
theorem sm_swap (z : R) (d k : ℕ) (f : ℕ → ℕ → R) : sm z d (fun c => sm x k (f c)) = sm x k fun a => sm z d fun c => f c a := by
  simp only [sm, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

section
variable (L : Laws I φ)
include L
theorem poly_clone (a : Poly W) : (core.clone.CloneArray 256#usize I.coremarkerCopyInst.cloneInst).clone a = ok a := clone_array L.clone a
theorem eights_clone {N : Usize} (a : Array (lam.eight.Lanes W) N) :
    (core.clone.CloneArray N (lam.eight.Lanes.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst)).clone a = ok a :=
  clone_array (lanes_clone L) a
theorem zero_ev : lam.zero I ⦃ r => ev φ x r = 0 ⦄ := spec_mono (zero_spec L) fun _ => ev_zero
theorem plus_ev (a b : Poly W) : lam.plus I a b ⦃ r => ev φ x r = ev φ x a + ev φ x b ⦄ := spec_mono (plus_spec L a b) fun _ => ev_plus
theorem minus_ev (a b : Poly W) : lam.minus I a b ⦃ r => ev φ x r = ev φ x a - ev φ x b ⦄ := spec_mono (minus_spec L a b) fun _ => ev_minus
theorem zero8 : lam.zero (LanesI I) ⦃ r => ∀ l < 8, ∀ i, rd (cell φ l) r.val i = 0 ⦄ := spec_all (by norm_num) fun _ hl => zero_spec (L.lane hl)
theorem plus8 (a b : Eight W) : lam.plus (LanesI I) a b ⦃ r => ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x a + ev (cell φ l) x b ⦄ :=
  spec_all (by norm_num) fun _ hl => plus_ev (L.lane hl) a b
theorem minus8 (a b : Eight W) : lam.minus (LanesI I) a b ⦃ r => ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x a - ev (cell φ l) x b ⦄ :=
  spec_all (by norm_num) fun _ hl => minus_ev (L.lane hl) a b
theorem reduce8 (root : modulusK x = 0) (a : Long W) : lam.reduce (LanesI I) a ⦃ r => ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x a ⦄ :=
  spec_all (by norm_num) fun _ hl => reduce_spec (L.lane hl) root a
omit L in
theorem put_ev (t : Eight W) (lane : Usize) (a : Poly W) : lam.eight.put I t lane a ⦃ r =>
    ∀ l < 8, ev (cell φ l) x r = if l = lane.val % 8 then ev φ x a else ev (cell φ l) x t ⦄ :=
  spec_mono (put_spec (φ := φ) t lane a) fun r h l hl => by
    split <;> exact sm_congr fun i _ => by rw [h l hl i]; simp [*]
theorem take_ev (t : Eight W) (lane : Usize) : lam.eight.take I t lane ⦃ r => ev φ x r = ev (cell φ (lane.val % 8)) x t ⦄ :=
  spec_mono (take_spec L t lane) fun _ h => sm_congr fun i _ => h i
theorem spread_ev (a : Poly W) : lam.eight.spread I a ⦃ r => ∀ l < 8, ev (cell φ l) x r = ev φ x a ⦄ :=
  spec_mono (spread_spec L a) fun _ h l hl => sm_congr fun i _ => h l hl i
/-- n polynomials that are zero. -/
theorem zeros_ok {β : Type} (n : Usize) {k : alloc.vec.Vec (Poly W) → Result β} {post : β → Prop}
    (h : ∀ v : alloc.vec.Vec (Poly W), v.val.length = n.val → (∀ a j, rd (cell φ a) v.val j = 0) → k v ⦃ post ⦄) (a : Poly W)
    (ha : ∀ i, rd φ a.val i = 0) :
    (alloc.vec.from_elem (core.clone.CloneArray 256#usize I.coremarkerCopyInst.cloneInst) a n >>= k) ⦃ post ⦄ :=
  spec_bind (copies_ok _ a (poly_clone L a) n) fun v e => h v (by simp [e]) fun i j => by rw [e]; exact rd_replicate (φ := cell φ i) _ (ha i) j
theorem wipe_polys (v : alloc.vec.Vec (Poly W)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket I.zeroizeDefaultIsZeroesInst)) v ⦃ _ => True ⦄ := (L.wipes.arrays _).vec v
theorem wipe_eights {N : Usize} (v : alloc.vec.Vec (Array (lam.eight.Lanes W) N)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes I))) v ⦃ _ => True ⦄ :=
  ((wipes_lanes L).arrays _).vec v
end
theorem ev_repeat {N : Usize} {a : W} (h : φ a = 0) : ev φ x (Array.repeat N a) = 0 := ev_zero fun i => by
  simpa using rd_replicate N.val h i

/-- The point in lane i of m planes with count words each, for the root z, and zero past the last lane. -/
def pt (z : R) (m count : ℕ) (l : List U64) (i : ℕ) : R := if i < count then sm z m fun c => rd (w64 R) l (c * count + i) else 0
theorem pt_nil (z : R) (m count i : ℕ) : pt z m count [] i = 0 := by
  unfold pt; split
  · exact sm_zero fun _ _ => rd_past (by simp)
  · rfl
/-- Entry k of block m, for blocks of size entries. -/
def blk (f : ℕ → R) (size m k : ℕ) : R := if k < size then f (m * size + k) else 0
/-- The inner product of block m of f and block n of g. -/
def crs (f g : ℕ → R) (size m n : ℕ) : R := ∑ k ∈ range size, f (m * size + k) * g (n * size + k)

end Refine.SeedEngine.Polys.Ring
