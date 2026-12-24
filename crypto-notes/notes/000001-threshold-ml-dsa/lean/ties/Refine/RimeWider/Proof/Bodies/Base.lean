import Refine.RimeWider.Statement.Bodies
import Refine.Mldsa.Proof.Keccak
import Rust.Std.Spec
/-! # Reading cSHAKE256 under a label -/
noncomputable section
namespace Refine.RimeWider.Body
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Fips204 Rust rime_wider_hash
open Refine.Mldsa (Took cshakeHead labelled_spec with_spec finish_spec squeeze_spec digest64_spec labelled_eq)
open AllLive.Tie (first blocks)
open Rime (ascii)
variable {φ : Fns}

/-- x has taken the label and the parts. -/
def Has (x : mldsa.keccak.Xof) (label : String) (l : List Bytes) : Prop :=
  Took x 136 24 4 (cshakeHead [] (ascii ("rime-wider/" ++ label)) ++ l.flatten)
theorem start (label : String) (s : Slice U8) (h : bytes s.val = ascii ("rime-wider/" ++ label))
    (hl : s.val ≠ [] ∧ s.val.length < 64) : mldsa.keccak.Xof.labelled s ⦃ (Has · label []) ⦄ :=
  spec_mono (labelled_spec s hl.1 (by omega)) fun x hx => by simpa [Has, ← h] using hx
theorem more {x label l} (h : Has x label l) (y : Slice U8) {b} (e : bytes y.val = b) :
    mldsa.keccak.Xof.with x y ⦃ (Has · label (l ++ [b])) ⦄ :=
  spec_mono (with_spec x y h) fun z hz => by simpa [Has, ← e] using hz
theorem flow_eq (label : String) (l : List Bytes) :
    Keccak.spongeP 136 24 4 (cshakeHead [] (ascii ("rime-wider/" ++ label)) ++ l.flatten) = φ.standard.flow label l :=
  labelled_eq _ _ (by simp [ascii, String.toList_append])
theorem finish {x label l} (h : Has x label l) :
    mldsa.keccak.Xof.finish x ⦃ s => Mldsa.Gives s (φ.standard.flow label l) 0 ⦄ :=
  spec_mono (finish_spec x h) fun _ hs => flow_eq (φ := φ) label l ▸ hs
theorem digest {x label l} (h : Has x label l) :
    mldsa.keccak.Xof.digest64 x ⦃ a => bytes a.val = φ.standard.H label l (64#usize).val ⦄ :=
  spec_mono (digest64_spec x h) fun a e => by rw [e, flow_eq (φ := φ)]; rfl
theorem fill {x label l} (h : Has x label l) {N : Usize} {a : Array U8 N} (s : Slice U8) (hs : s.val.length = N.val) : (do
    let t ← mldsa.keccak.Xof.finish x
    let (_, u) ← mldsa.keccak.Stream.squeeze t s
    ok (a.from_slice u)) ⦃ r => bytes r.val = φ.standard.H label l N.val ⦄ := by
  refine spec_bind (finish (φ := φ) h) fun t ht => spec_bind (squeeze_spec t s ht) fun ⟨_, u⟩ ⟨e1, e2, _⟩ => (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ (e1.trans hs), e2, hs]; rfl
theorem full_mut {N : Usize} (z : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) z () = ok (z.to_slice, z.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem whole {N : Usize} (a : Array U8 N) : bytes a.to_slice.val = bytes a.val := congrArg bytes (to_slice_val a)
theorem word8 (x : U64) : bytes (core.num.U64.to_le_bytes x).to_slice.val = le 8 x.val := by rw [to_slice_val, u64_to_le]
theorem word2 (x : U16) : bytes (core.num.U16.to_le_bytes x).to_slice.val = le 2 x.val := by rw [to_slice_val, u16_to_le]
theorem word1 (x : U8) : bytes (Array.make 1#usize [x]).to_slice.val = le 1 x.val := by rw [le_one]; rfl
theorem size8 (x : Usize) : bytes (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).to_slice.val = le 8 x.val := by
  rw [word8, usize_cast_u64]
theorem read_add (f : ℕ → Fin 256) (a b : ℕ) : Mldsa.read f 0 (a + b) = Mldsa.read f 0 a ++ Mldsa.read f a b := by
  simp [Mldsa.read, List.ofFn_add]

theorem read_body {x label l} (h : Has x label l) (n : Usize) : hash.read x n ⦃ (Same · (φ.standard.H label l n.val)) ⦄ := by
  unfold hash.read
  step as ⟨v, hv, hv'⟩
  simp only [lift, bind_tc_ok, wipe.Wiped.new, alloc.vec.Vec.deref_mut]
  refine spec_bind (finish (φ := φ) h) fun t ht => spec_bind (squeeze_spec t _ ht) fun ⟨_, u⟩ ⟨e1, e2, _⟩ => (spec_ok _).2 ?_
  have lv : v.slice.val.length = n.val := hv'
  show bytes u.val = _
  rw [e2, lv]; rfl
theorem blocks_body {x label l} (h : Has x label l) (count : Usize) :
    hash.blocks x count ⦃ v => v.val.map (bytes ·.val) = blocks (φ.standard.flow label l) count.val ⦄ := by
  unfold hash.blocks wipe.Wiped.new
  refine spec_bind (alloc.vec.from_elem_spec _ _ count (array_clone _)) fun v ⟨hv, hv'⟩ => ?_
  simp only [bind_tc_ok]
  refine spec_bind (finish (φ := φ) h) fun s hs => ?_
  unfold hash.blocks_loop
  generalize φ.standard.flow label l = f at hs ⊢
  refine range_loop _ count.val (fun n (z : alloc.vec.Vec (Array U8 136#usize) × mldsa.keccak.Stream) =>
    z.1.val.length = count.val ∧ Mldsa.Gives z.2 f (136 * n) ∧
      ∀ m < n, bytes (z.1.val[m]!).val = List.ofFn (AllLive.Tie.Stream.cut f (136 * m) 136))
    _ _ _ rfl (Nat.zero_le _) ⟨by simpa using hv', hs, fun m hm => by simp at hm⟩ ?_ ?_
  · rintro i it it' ⟨out, t⟩ hi e ⟨h1, h2, h3⟩
    unfold hash.blocks_loop.body
    dsimp only at h1 h2 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    refine spec_bind (squeeze_spec t _ h2) ?_
    rintro ⟨t', y⟩ ⟨y1, y2, y3⟩
    have hl : y.val.length = (136#usize).val := by rw [y1]; simp
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, h1], by simpa [mul_add] using y3, fun m hm => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
    · rw [← h3 m c]; congr 2; simp [getElem!_def, List.getElem?_set_ne (show i.val ≠ m by omega)]
    · rw [getElem!_pos _ _ (by simpa [h1] using hi), List.getElem_set_self, Array.from_slice_val _ _ hl, y2]
      simp only [Array.val_to_slice, a.property]; rfl
  · rintro it ⟨out, t⟩ e ⟨h1, -, h3⟩
    unfold hash.blocks_loop.body
    dsimp only at h1 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem
      (by rw [List.length_map, h1, blocks, List.length_map, List.length_range]) fun m m1 m2 => ?_⟩
    have hm : m < count.val := by rwa [List.length_map, h1] at m1
    simp only [blocks, List.getElem_map, List.getElem_range]
    rw [← h3 m hm, getElem!_pos out.val m (by omega)]
end Refine.RimeWider.Body
