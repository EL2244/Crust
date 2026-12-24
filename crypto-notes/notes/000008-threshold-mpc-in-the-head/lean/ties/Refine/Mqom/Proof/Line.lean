import Refine.Mqom.Proof.Pack
import Refine.Mqom.Proof.Tree
import Refine.Mqom.Proof.LineSums
/-! line.rs, from streams to lines -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

structure LineOf (l : line.Line) (t : Tree Leaf P.ell) : Prop where
  key_sum : pair l.key_sum = ((t.map (·.seed)).sum, (t.map (·.w)).sum)
  x0 : Words l.x0.val 64 ((x₀ t).getD · 0)
  u : pair l.u = (⟨pack (u₀ t) 128⟩, ⟨pack (u₁ t) 128⟩)

/-- Entry `b` is the sum of the streams whose point has bit `b` set, and the last is the sum of all. -/
def FoldsOf (l : List (Std.Array K 3#usize)) (t : Tree Leaf P.ell) : Prop :=
  l.map triple = tab (P.ell + 1) fun b =>
    let part (g : Leaf → K) := t.total fun i s => if b = P.ell ∨ (i ^^^ i >>> 1).testBit b then g s else 0
    (part (·.seed), part (·.w), part (·.v))

/-- The value of `F` on each part of the streams. -/
def parts (F : (Leaf → K) → K) : K × K × K := (F (·.seed), F (·.w), F (·.v))

theorem add_streams_spec {a b : Std.Array K 3#usize} {F G} (ha : triple a = parts F) (hb : triple b = parts G) :
    line.add a b ⦃ r => triple r = parts fun g => F g + G g ⦄ := by
  unfold line.add
  step*
  simp_all [triple, parts]

theorem trailing_zeros_spec (x : Usize) : core.num.Usize.trailing_zeros x ⦃ r =>
    r.val = (List.range System.Platform.numBits).findIdx x.val.testBit ⦄ := by
  have := List.findIdx_le_length (p := x.val.testBit) (xs := List.range System.Platform.numBits)
  have := System.Platform.numBits_eq
  rw [core.num.Usize.trailing_zeros, spec_ok]
  exact Nat.mod_eq_of_lt (by simp at *; omega)

theorem fold_spec (h : Set P p) {l : Slice (Std.Array K 3#usize)} {t : Tree Leaf P.ell}
    (hl : l.val.map triple = t.toList.map fun s => (s.seed, s.w, s.v)) : line.fold p l ⦃ r => FoldsOf r.val t ⦄ := by
  have := h.tree_sizes
  have := h.depth
  have hn : l.val.length = 2 ^ P.ell := by simpa [length_toList] using congrArg List.length hl
  let I (k : Nat) (r : alloc.vec.Vec (Std.Array K 3#usize) × Std.Array K 3#usize) :=
    r.1.val.map triple = tab P.ell (fun b => parts fun g => folded P.ell (fun j => g (t.get j)) k b) ∧
    triple r.2 = parts fun g => upTo (fun j => g (t.get j)) k
  unfold line.fold
  step
  step as ⟨folds, hf⟩
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec tf_core.gf128.Gf128.Insts.CoreCloneClone
      (.repeat 3#usize g) fun _ _ => rfl)
    exact e
  have loop : line.fold_loop ⟨0#usize, l.len⟩ p.depth l folds (.repeat 3#usize g) ⦃ r => I l.len r ⦄ := by
    refine state_loop I (by simp)
      ⟨List.ext_getElem (by simp [*, tab]) (by simp [*, tab, triple, parts, folded, apart, upTo]),
        by simp [*, triple, parts, upTo]⟩ ?_ fun it it' s e => by simp [line.fold_loop.body, e]
    rintro k it it' ⟨folds, all⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    replace hk : k.val < 2 ^ P.ell := by simpa [hn] using hk
    have hs : folds.val.length = P.ell := by simpa [tab] using congrArg List.length h1
    simp only [line.fold_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have := congrArg (·[k.val]?) hl
    simp only [List.getElem?_map, getElem?_toList t hk, List.getElem?_eq_getElem (hn ▸ hk), ← ha, Option.map_some,
      Option.some.injEq] at this
    step with add_streams_spec (G := fun g => g (t.get k)) h2 this as ⟨all, ha⟩
    step
    step with trailing_zeros_spec
    step*
    have hb : bit.val < P.ell := by scalar_tac
    have := List.getElem_of_eq h1 (i := bit) (by simpa [hs] using hb)
    simp only [List.getElem_map, tab, List.getElem_range, ← a1_post] at this
    step with add_streams_spec this ha as ⟨a2, ha2⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_, ha⟩
    have next := fun g b => folded_succ (k := k) (bit := bit) System.Platform.numBits_eq
      (by rcases h.cases with rfl | rfl <;> decide) hk (by scalar_tac) g b
    simp only [hback, alloc.vec.Vec.set_val_eq, List.map_set, h1, ha2, next]
    exact List.ext_getElem (by simp [tab]) fun b _ _ => by
      simp [tab, List.getElem_set]; split <;> rename_i c <;> simp [c, upTo]
  step with loop as ⟨folds, all, h1, h2⟩
  step as ⟨r, hr⟩
  · have := congrArg List.length h1
    simp [tab] at this; scalar_tac
  rw [FoldsOf, hr, List.map_append, h1, tab, tab, List.range_succ, List.map_append]
  congr 1
  · exact List.map_congr_left fun b hb => by simp [parts, hn, folded_all, (List.mem_range.1 hb).ne]
  · simp [h2, parts, total_eq_upTo, hn]

theorem words_repeat (a : L P) : Words (Array.repeat 64#usize (word a)).val 64 fun _ => a := by
  rw [Words, tab, List.map_const', List.length_range, Array.repeat_val]; rfl

theorem line_new_spec (h : Set P p) {l : Slice (Std.Array K 3#usize)} {t : Tree Leaf P.ell} (hl : FoldsOf l.val t) :
    line.Line.new p l ⦃ r => LineOf r t ⦄ := by
  obtain ⟨hn, -, ht, -⟩ := h.sizes
  have hb : P.ell ≤ P.b ∧ P.b ≤ 16 := by rcases h.cases with rfl | rfl <;> decide
  have hs : l.val.length = P.ell + 1 := by simpa [tab] using congrArg List.length hl
  have entry (b : Nat) (hb : b < l.val.length) : triple l.val[b] =
      parts fun g => t.total fun i s => if b = P.ell ∨ (gray i).testBit b then g s else 0 := by
    have := List.getElem_of_eq hl (i := b) (by simpa using hb)
    simp only [List.getElem_map, tab, List.getElem_range] at this
    exact this
  let I (k : Nat) (r : Std.Array U16 64#usize × K) :=
    Words r.1.val 64 ((xBelow t k).getD · 0) ∧ r.2 = ⟨pack (uBelow t k) 128⟩
  unfold line.Line.new
  step as ⟨bits, hbits⟩
  replace hbits : bits.val = P.ell := by scalar_tac
  step
  have loop : line.Line.new_loop ⟨0#usize, bits⟩ p l (.repeat 64#usize 0#u16) u0 ⦃ r => I bits r ⦄ := by
    refine state_loop I (by simp) ⟨(word_zero (P := P) ▸ words_repeat 0).congr fun i _ => (xBelow_zero t i).symm,
      u0_post.trans (pack_uBelow_zero t).symm⟩ ?_ fun it it' s e => by simp [line.Line.new_loop.body, e]
    rintro k it it' ⟨x0, u0⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [line.Line.new_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have := entry k (by omega)
    simp only [← ha, triple, parts, show k.val ≠ P.ell by omega, false_or, Prod.mk.injEq] at this
    step as ⟨s, back, hs, hback⟩
    step as ⟨r, hr, _⟩
    obtain rfl : r = word (⟨.ofNat _ (2 ^ k.val)⟩ : L P) := UScalar.eq_of_val_eq (by
      have : 2 ^ k.val < 2 ^ P.b := Nat.pow_lt_pow_right (by decide) (by omega)
      show _ = ((BitVec.ofNat P.b (2 ^ k.val)).setWidth 16).toNat
      rw [hr, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, Nat.one_shiftLeft]
      simp [U16.size, U16.numBits])
    step as ⟨s1, hs1⟩
    step as ⟨g0, hg0⟩
    step as ⟨g1, hg1⟩
    step with embed_key_spec h as ⟨v, hv⟩
    step with add_products_spec h (sum := s) (a := s1) (b := v.deref) (hs ▸ h1) (x := fun _ => ⟨.ofNat _ (2 ^ k.val)⟩)
      (by rw [hs1, Array.val_to_slice]; exact words_repeat _) (by simpa [alloc.vec.Vec.deref] using hv) as ⟨s3, hs3⟩
    step as ⟨g2, hg2⟩
    step with scale_spec h as ⟨g3, hg3⟩
    step as ⟨u1, hu1⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hback, Array.from_slice_val _ _ (Words.length hs3), xBelow_succ, ← this.1, ← this.2.1]
      exact Words.congr hs3 fun c hc => by simp [xBelow, scale, Vector.getD, hn, hc, hg0, hg1]
    · rw [hu1, h2, hg3, uBelow_succ, pack_add, ← this.2.2]; simp [hg2]
  step with loop as ⟨x0, u0, h1, h2⟩
  have := entry bits (by omega)
  simp only [triple, parts, hbits, true_or, ite_true, Prod.mk.injEq, total_const] at this
  rw [hbits, xBelow_all] at h1
  step*
  exact ⟨by simp [pair, *, ← this.1, ← this.2.1], h1,
    by simp [pair, *, uBelow_all t ht, u₁_eq t ht, pack_elem, ← this.2.2]⟩

end Refine.Mqom
