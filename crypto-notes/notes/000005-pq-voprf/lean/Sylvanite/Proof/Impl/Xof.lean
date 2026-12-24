import Sylvanite.Gen.Xof
import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Lemmas.Code.Sponge
import Sylvanite.Proof.Impl.Shake
import Sylvanite.Proof.Impl.Digest
import Sylvanite.Proof.Math.Hash
/-! The word hashes and the counter-mode stream of `xof.rs`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Xof
open Fips202 Hash Keccak
variable {𝒪 : List Byte → Block} [Hashing 𝒪]

@[step] theorem hash_block_spec (tag : U64) (a b : Slice U64) :
    Hasher.hash_block tag a b ⦃ r =>
      blockV r = hashFn (hashIn tag.bv (wordsV a.val ++ wordsV b.val)) ⦄ := Hashing.hash_block_spec tag a b

@[step] theorem hash4_spec (tag : Array U64 4#usize) (m : Slice (Array U64 4#usize)) :
    Hasher.hash4 tag m ⦃ r => ∀ l < 4,
      digestV r.val[l]! = Hash.hash hashFn (tag.val[l]!).bv (laneV m.val l) ⦄ := Hashing.hash4_spec tag m

@[step] theorem block4_spec (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid ctr : Array U64 4#usize) :
    Hasher.block4 tag seed sid ctr ⦃ r => ∀ l < 4, ∀ i : Fin 17, ((r.val[i.val]!).val[l]!).bv =
      hashFn (streamIn tag.bv (digestV seed) (sid.val[l]!).bv (ctr.val[l]!).bv) i ⦄ :=
  Hashing.block4_spec tag seed sid ctr

theorem digest_of_block (s : Array U64 17#usize) :
    wire.digest_at s.to_slice ⦃ r => digestV r = digest (blockV s) ⦄ := by
  refine WP.spec_mono (digest_at_get _ (by simp)) fun r hr => funext fun i => ?_
  have := i.2
  simp only [digestV, digest, blockV, hr, Array.val_to_slice, Fin.val_castLE, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt this]

@[step] theorem hash2_spec (tag : U64) (a b : Slice U64) :
    xof.hash2 tag a b ⦃ r =>
      digestV r = Hash.hash hashFn tag.bv (wordsV a.val ++ wordsV b.val) ⦄ := by
  unfold xof.hash2
  step as ⟨s, hs⟩
  simp only [lift, bind_tc_ok]
  exact WP.spec_mono (digest_of_block s) fun r hr => by rw [hr, hs, Hash.hash]

@[step] theorem hash_spec (tag : U64) (m : Slice U64) :
    xof.hash tag m ⦃ r => digestV r = Hash.hash hashFn tag.bv (wordsV m.val) ⦄ := by
  unfold xof.hash
  step*
  simp_all [wordsV, Std.Array.empty]

theorem copy_block_spec (buf : Array U64 68#usize) (s : St4) (l : Usize) (hl : l.val < 4) :
    xof.copy_block buf s l ⦃ r => ∀ k, r.val[k]! =
      if 17 * l.val ≤ k ∧ k < 17 * l.val + 17 then (s.val[k - 17 * l.val]!).val[l.val]! else buf.val[k]! ⦄ := by
  unfold xof.copy_block xof.copy_block_loop
  apply loop.spec_decr_nat (fun (x : Array U64 68#usize × Usize) => 17 - x.2.val)
    (fun x => x.2.val ≤ 17 ∧ ∀ k, x.1.val[k]! =
      if 17 * l.val ≤ k ∧ k < 17 * l.val + x.2.val then (s.val[k - 17 * l.val]!).val[l.val]! else buf.val[k]!)
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold xof.copy_block_loop.body
    split
    · have hi : i.val < 17 := by scalar_tac
      rw [index_ok _ _ (by simp; omega), bind_tc_ok, index_ok _ _ (by simp; omega), bind_tc_ok]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, fun k => ?_, by omega⟩
      rw [ha, get_set _ _ _ (by simp; omega), h2]
      by_cases e : k = i3.val
      · rw [if_pos e, if_pos (by omega), show k - 17 * l.val = i.val by omega]
      · rw [if_neg e]; exact if_congr (by omega) rfl rfl
    · have : i.val = 17 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h2; exact h2
  · exact ⟨by simp, fun k => by rw [if_neg (by simp)]⟩

/-- The words of the blocks from index `c` on. -/
def from' (x : xof.Stream) (c : Word) : ℕ → Word :=
  flat fun j => hashFn (streamIn x.tag.bv (digestV x.seed) x.sid.bv (c + BitVec.ofNat 64 j))

/-- What is left in the buffer, then the blocks from `ctr` on. -/
def view (x : xof.Stream) (n : ℕ) : Word :=
  if x.p.val + n < 68 then (x.buf.val[x.p.val + n]!).bv else from' x x.ctr.bv (x.p.val + n - 68)

theorem refill_spec (x : xof.Stream) (hp : x.p.val = 68) :
    xof.Stream.refill x ⦃ y => y.p.val = 0 ∧ view y = view x ⦄ := by
  unfold xof.Stream.refill
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs⟩
  step with copy_block_spec as ⟨a1, h1⟩
  step with copy_block_spec as ⟨a2, h2⟩
  step with copy_block_spec as ⟨a3, h3⟩
  step with copy_block_spec as ⟨a4, h4⟩
  refine ⟨by simp, funext fun n => ?_⟩
  simp only [view, hp, UScalar.ofNatCore_val_eq, Nat.zero_add, Nat.add_sub_cancel_left]
  rw [if_neg (show ¬ 68 + n < 68 by omega)]
  simp only [from', flat]
  split_ifs with c
  · have hl : n / 17 < 4 := by omega
    have e : a4.val[n]! = (s.val[n % 17]!).val[n / 17]! := by
      have g (a b : ℕ) (ha : a = n % 17) (hb : b = n / 17) :
          (s.val[a]!).val[b]! = (s.val[n % 17]!).val[n / 17]! := by rw [ha, hb]
      rw [h4, h3, h2, h1]
      split_ifs <;> first | omega | exact g _ _ (by omega) (by omega)
    rw [e, hs _ hl ⟨n % 17, Nat.mod_lt _ (by decide)⟩, repeat4 _ _ hl, Array.make_val]
    generalize n / 17 = l at hl
    interval_cases l <;> simp [core.num.U64.wrapping_add]
  · have e1 : (n - 68) % 17 = n % 17 := by omega
    have e2 : n / 17 = 4 + (n - 68) / 17 := by omega
    simp only [e1]
    rw [e2, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [core.num.U64.wrapping_add]

theorem top_up (x : xof.Stream) (hp : x.p.val ≤ 68) :
    (if x.p = 68#usize then xof.Stream.refill x else .ok x) ⦃ y => y.p.val < 68 ∧ view y = view x ⦄ := by
  split
  · apply WP.spec_mono (refill_spec x (by scalar_tac))
    rintro y ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · simp only [WP.spec_ok, and_true]; scalar_tac

theorem view_skip (x : xof.Stream) (p : Usize) (k : ℕ) (h : p.val = x.p.val + k) :
    view { x with p := p } = fun n => view x (n + k) := by
  funext n
  simp only [view, h, from', show x.p.val + k + n = x.p.val + (n + k) by omega]

theorem word_spec (x : xof.Stream) (hp : x.p.val ≤ 68) :
    xof.Stream.Insts.Sylvanite_coreXofXof.word x ⦃ w x' =>
      x'.p.val ≤ 68 ∧ w.bv = view x 0 ∧ view x' = fun n => view x (n + 1) ⦄ := by
  unfold xof.Stream.Insts.Sylvanite_coreXofXof.word
  step with top_up x hp as ⟨y, hy, hv⟩
  rw [index_ok _ _ (by simpa), bind_tc_ok]
  step as ⟨i, hi⟩
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hv, view, if_pos (by omega)]; rfl
  · rw [view_skip _ _ 1 hi, hv]

theorem copy_words_spec (out : Slice U64) (i : Usize) (buf : Array U64 68#usize) (p n : Usize)
    (h1 : i.val + n.val ≤ out.length) (h2 : p.val + n.val ≤ 68) :
    xof.copy_words out i buf p n ⦃ r => r.length = out.length ∧ ∀ k, r.val[k]! =
      if i.val ≤ k ∧ k < i.val + n.val then buf.val[p.val + (k - i.val)]! else out.val[k]! ⦄ := by
  unfold xof.copy_words xof.copy_words_loop
  apply loop.spec_decr_nat (fun (x : Slice U64 × Usize) => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ x.1.length = out.length ∧ ∀ k, x.1.val[k]! =
      if i.val ≤ k ∧ k < i.val + x.2.val then buf.val[p.val + (k - i.val)]! else out.val[k]!)
  · rintro ⟨b, k⟩ ⟨h3, h4, h5⟩
    dsimp only at h3 h4 h5 ⊢
    unfold xof.copy_words_loop.body
    split
    · have hk : k.val < n.val := by scalar_tac
      step as ⟨i1, hi1⟩
      rw [index_ok _ _ (by simp; omega), bind_tc_ok]
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, by simp [ha, ← h4], fun t => ?_, by omega⟩
      by_cases e : t = i3.val
      · rw [if_pos (by omega), show p.val + (t - i.val) = i1.val by omega, ha, e]
        have : i3.val < b.val.length := by scalar_tac
        simp [this]
      · have := h5 t
        rw [if_congr (show _ ↔ (i.val ≤ t ∧ t < i.val + k.val) by omega) rfl rfl, ← this, ha]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    · have : k.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h5; exact ⟨h4, h5⟩
  · exact ⟨by simp, rfl, fun k => by rw [if_neg (by simp)]⟩

theorem fill_spec (x : xof.Stream) (out : Slice U64) (hp : x.p.val ≤ 68) :
    xof.Stream.Insts.Sylvanite_coreXofXof.fill x out ⦃ x' out' =>
      x'.p.val ≤ 68 ∧ wordsV out'.val = (List.range out.length).map (view x) ∧
      view x' = fun n => view x (n + out.length) ⦄ := by
  unfold xof.Stream.Insts.Sylvanite_coreXofXof.fill xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop
  apply loop.spec_decr_nat (fun (z : xof.Stream × Slice U64 × Usize) => out.length - z.2.2.val)
    (fun z => z.2.2.val ≤ out.length ∧ z.2.1.length = out.length ∧ z.1.p.val ≤ 68 ∧
      (∀ k < z.2.2.val, (z.2.1.val[k]!).bv = view x k) ∧ view z.1 = fun n => view x (n + z.2.2.val))
  · rintro ⟨y, b, i⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop.body
    dsimp only
    split
    · have hi : i.val < out.length := by scalar_tac
      step with top_up y h3 as ⟨z, hz, hv⟩
      step as ⟨left, hl⟩
      step as ⟨hav, hh⟩
      have hn : (if left < hav then Result.ok left else .ok hav) ⦃ n => n.val = min left.val hav.val ⦄ := by
        split <;> simp only [WP.spec_ok] <;> scalar_tac
      step with hn as ⟨n, hn⟩
      have hl' : left.val = out.length - i.val := by scalar_tac
      have hh' : hav.val = 68 - z.p.val := by scalar_tac
      step with copy_words_spec b i z.buf z.p n (by omega) (by omega) as ⟨o, ho1, ho2⟩
      step as ⟨p, hp'⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ho1.trans h2, by show p.val ≤ 68; omega, fun k hk => ?_, ?_, by omega⟩
      · rw [ho2]
        split_ifs with c
        · have := congrFun (hv.trans h5) (k - i.val)
          rw [view, if_pos (by omega), show k - i.val + i.val = k by omega] at this
          exact this
        · exact h4 k (by omega)
      · rw [view_skip _ _ _ hp', hv, h5, hj]
        funext t; exact congrArg (view x) (by omega)
    · have : i.val = out.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h4 h5
      refine ⟨h3, ?_, h5⟩
      apply List.ext_getElem (by simpa [wordsV] using h2)
      intro k k1 k2
      have hk : k < out.length := by simpa using k2
      have := h4 k hk
      rw [getElem!_pos b.val k (by scalar_tac)] at this
      simp only [wordsV, List.getElem_map, List.getElem_range, this]
  · exact ⟨by simp, rfl, hp, by simp, by simp⟩

def streamSpec : XofSpec xof.Stream.Insts.Sylvanite_coreXofXof where
  inv x := x.p.val ≤ 68
  view := view
  word := word_spec
  fill := fill_spec

@[step] theorem at_block_spec (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid j : U64) :
    xof.Stream.at_block tag seed sid j ⦃ x => streamSpec.inv x ∧ streamSpec.view x =
      fun n => stream hashFn tag.bv (digestV seed) sid.bv (17 * j.val + n) ⦄ := by
  unfold xof.Stream.at_block
  simp only [WP.spec_ok, streamSpec, UScalar.ofNatCore_val_eq, le_refl, true_and]
  funext n
  have e1 : (17 * j.val + n) % 17 = n % 17 := by omega
  have e2 : (17 * j.val + n) / 17 = j.val + n / 17 := by omega
  simp only [view, UScalar.ofNatCore_val_eq, from', stream, flat, e1, e2]
  rw [if_neg (by omega), BitVec.ofNat_add]
  simp

@[step] theorem new_spec (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid : U64) :
    xof.Stream.new tag seed sid ⦃ x => streamSpec.inv x ∧
      streamSpec.view x = stream hashFn tag.bv (digestV seed) sid.bv ⦄ := by
  unfold xof.Stream.new
  step as ⟨x, h1, h2⟩
  exact ⟨h1, by simpa using h2⟩

end Sylvanite.Impl.Xof
