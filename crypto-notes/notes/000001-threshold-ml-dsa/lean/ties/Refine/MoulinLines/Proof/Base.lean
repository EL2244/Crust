import Refine.MoulinLines.Statement
import Refine.MoulinCore.Proof.Ntt.Base
import Refine.MoulinCore.Proof.Field.Each
import Rust.Std.Spec
import Refine.MoulinCore.Proof.Secret
/-! # Vectors of values mod P, and the states that the proofs share -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

abbrev Words64 : Prop := System.Platform.numBits = 64
theorem usize_max (h : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, h]

/-! ## Vectors -/
section
variable {l l' : List U64} {n c : ℕ} {f g : ℕ → Fp}
theorem vals_eq (l : List U64) (i : ℕ) : vals l i = (l[i]!.val : Fp) := by
  rw [vals, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
theorem Reduced.fps (h : Reduced l) : Fps l l.length (vals l) := ⟨rfl, fun i hi => ⟨by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi), (vals_eq l i).symm⟩⟩
theorem fps_reduced (h : Fps l n f) : Reduced l := fun w hw => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact (h.get hi).1
theorem fps_vals (h : Fps l n f) {i : ℕ} (hi : i < n) : vals l i = f i := (vals_eq l i).trans (h.2 i hi).2
theorem fps_below (h : Fps l n f) : Below P l fun i : Fin n => f i := by
  refine List.ext_getElem (by simp [h.1]) fun i h1 h2 => ?_
  simpa [nats] using (h.get (by simpa using h1)).val
theorem below_fps {x : Fin n → Fp} (h : Below P l x) : Fps l n fun i => if hi : i < n then x ⟨i, hi⟩ else 0 := by
  refine ⟨h.length, fun i hi => ?_⟩
  have hl : i < l.length := h.length ▸ hi
  have e : l[i].val = (x ⟨i, hi⟩).val := by
    have := List.getElem_of_eq h (i := i) (by simpa using hl)
    simpa [nats] using this
  beta_reduce
  rw [getElem!_pos l i hl, dif_pos hi]
  exact ⟨e ▸ ZMod.val_lt _, by rw [e]; exact ZMod.natCast_zmod_val _⟩
theorem below_vals {x : Fin n → Fp} (h : Below P l x) (i : Fin n) : vals l i = x i :=
  (fps_vals (below_fps h) i.isLt).trans (dif_pos i.isLt)
theorem fps_slice (h : Fps l n f) {a b : ℕ} (hb : b ≤ n) : Fps (l.slice a b) (b - a) fun i => f (a + i) := Circ.Fps.slice h hb
theorem fps_setSlice (h : Fps l n f) (h' : Fps l' c g) {a : ℕ} (hc : a + c ≤ n) :
    Fps (l.setSlice! a l') n fun i => if a ≤ i ∧ i < a + c then g (i - a) else f i := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  beta_reduce
  by_cases h1 : i < a
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ h1, if_neg (by omega)]; exact h.2 i hi
  by_cases h2 : i < a + c
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by rw [h'.1, h.1]; omega), if_pos (by omega)]; exact h'.2 _ (by omega)
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [h'.1]; omega), if_neg (by omega)]; exact h.2 i hi
theorem fps_push (h : Fps l n f) {x : U64} {a : Fp} (hx : Fp1 x a) : Fps (l ++ [x]) (n + 1) fun i => if i = n then a else f i := by
  have hl : l.length = n := h.1
  refine ⟨by simp [hl], fun i hi => ?_⟩
  beta_reduce
  rw [getElem!_pos _ i (by simp [hl]; omega)]
  by_cases e : i = n
  · rw [if_pos e, List.getElem_append_right (by omega)]; simpa using hx
  · rw [if_neg e, List.getElem_append_left (by omega)]; exact h.get _
theorem zeros_spec (k : Usize) : alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone moulin_core.field.Fp.ZERO k
    ⦃ r => Fps r.val k.val fun _ => 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ k rfl) fun r h => ⟨h.2, fun i hi => by
    rw [h.1, getElem!_pos _ i (by simpa using hi), List.getElem_replicate]; exact Circ.zero_fp⟩
theorem pow_spec (x e : U64) (a : Fp) (hx : Fp1 x a) : moulin_core.field.Fp.pow x e ⦃ r => Fp1 r (a ^ e.val) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; exact fp_pow_spec x e hx
theorem dot_spec (a b : Slice U64) (ha : Fps a.val n f) (hb : Fps b.val n g) (hn : n < 2 ^ 32) :
    moulin_core.field.Fp.dot a b ⦃ r => Fp1 r (∑ i ∈ range n, f i * g i) ⦄ := by
  refine spec_mono (fp_dot_spec a b (fps_reduced ha) (fps_reduced hb) (by rw [ha.1, hb.1]; omega)) fun r h => ⟨h.1, h.2.trans ?_⟩
  have e : ∀ {l : List U64} {f : ℕ → Fp}, Fps l n f → ∀ i < n, (l.map fpOf).getD i 0 = f i := fun {l f} h i hi => by
    have hl : i < l.length := h.1 ▸ hi
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]; exact (h.get hl).2
  rw [dotOf, ha.1, hb.1, min_self]
  exact sum_congr rfl fun i hi => by rw [e ha i (mem_range.1 hi), e hb i (mem_range.1 hi)]
@[simp] theorem held_eq {T : Type} (v : alloc.vec.Vec T) : held v = v.val := rfl
end

/-! ## The transform -/
/-- The values of the polynomial f at the powers of the root in reversed order, and the transposed map of inverses. -/
def spread (n : ℕ) (f : ℕ → Fp) (u : ℕ) : Fp := ∑ j ∈ range (2 ^ n), f j * root n ^ (reversed n u * j)
def gather (n : ℕ) (y : ℕ → Fp) (j : ℕ) : Fp := ∑ u ∈ range (2 ^ n), y u * (root n)⁻¹ ^ (reversed n u * j)
/-- t holds the tables for the length 2^n. -/
structure Tabled (t : transform.Transform) (n : ℕ) : Prop where
  one : 1 ≤ n
  le : n ≤ 17
  roots : Fps t.roots.val (2 ^ (n - 1)) fun i => root n ^ reversed (n - 1) i
  inverses : Fps t.inverses.val (2 ^ (n - 1)) fun i => (root n)⁻¹ ^ reversed (n - 1) i

/-! ## The mixer -/
/-- The quadratic character mod p as a value mod P. -/
def chi (p : ℕ) (a : ℤ) : Fp := jacobiSym a p
/-- The count of pieces of 2^n values that hold H - 1 values. -/
def piecesOf (H n : ℕ) : ℕ := (H - 1 + 2 ^ n - 1) / 2 ^ n
/-- Slot u of window e over the length of the transform. -/
def windowAt (H n e u : ℕ) : Fp := (2 ^ (n + 1))⁻¹ *
  spread (n + 1) (fun x => chi (H - 1) (2 ^ n - 1 - x + (e - piecesOf H n + 1) * 2 ^ n)) u
/-- U holds the tables for the order H with pieces of 2^n values. -/
structure Made (U : paley.Paley) (H n : ℕ) : Prop where
  order : U.order.val = H
  four : 4 ≤ H
  cap : H ≤ 2 ^ 30
  tabled : Tabled U.transform (n + 1)
  pieces : U.pieces.val = piecesOf H n
  windows : Fps U.windows.val (2 ^ (n + 1) * (2 * piecesOf H n - 1)) fun i =>
    windowAt H n (i % (2 * piecesOf H n - 1)) (i / (2 * piecesOf H n - 1))

/-! ## Profiles -/
/-- The values e are the secret signs s in the order of the code. -/
structure Lays (M : Profile) (e : ℕ → Fp) (s : M.Secret) : Prop where
  points : ∀ p, e (pointNo M p) = sign (s.1 p)
  first : ∀ l : M.Line, e (pointCount M + l) = sign (s.2.1 l)
  second : ∀ l : M.Line, e (pointCount M + M.lines + l) = sign (s.2.2.1 l)
  outer : ∀ v : M.Line, v < 2816 * M.attempts → e (outerAt M + v) = sign (s.2.2.2 v)
/-- The facts on a profile of the model that the proofs on sums and on the nonce use. -/
structure Good (M : Profile) (first : Fin 3 → M.Line) : Prop where
  q : M.q < 256
  length : 4 ≤ M.length ∧ M.length < 128
  directions : directions M < 64
  all : M.lines + M.skip.2 = MoulinLines.directions M * M.q ^ 2
  classes : (first 1).val ≤ first 2 ∧ (first 2).val ≤ M.skip.1 ∧ M.skip.1 ≤ M.lines
  weight : ∀ l k, 4 ≤ k → k < M.length → M.weight l k = levelWeight M first (classAt M first (listed M l)) k
  small : ∀ c k, 0 ≤ levelWeight M first c k ∧ levelWeight M first c k ≤ 12
  own : 0 ≤ M.own ∧ M.own ≤ 40
  even : ∀ l, Even (M.own + ∑ k : Fin M.length with 4 ≤ k.val, M.weight l k)
  order : (M.lines - 1).Prime ∧ M.lines % 4 = 0 ∧ M.lines ≤ 2 ^ 20
end Refine.MoulinLines
