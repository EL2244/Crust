import Sylvanite.Proof.Impl.ReduceKeyB
import Sylvanite.Proof.Impl.ProtoWire
import Sylvanite.Proof.Math.Cost.Pub
import Sylvanite.Proof.Impl.ReduceOmuTries
/-! The first steps of `omu::step`: the key that is built from the challenge. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix

namespace Sylvanite.Impl
open Params Cost Reduce Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} (wf : Ctx.WF cx C)

/-- The rows of a matrix, as `mlweMachine` writes them. -/
noncomputable abbrev rowWords {r n : ℕ} (M : Fin r → Fin n → P.Rq) : List Word :=
  (List.ofFn fun i => coeffWords (M i)).flatten

theorem coefs2_words (hq : P.q ≤ 2 ^ 64) {r n : ℕ} (M : Fin r → Fin n → P.Rq) :
    Coefs2 P.q P.N (u64s (rowWords M)) M := by
  have e : nats (u64s (rowWords M)) = flat3 fun i j c => (Neg.coeff (M i j) c).val := by
    simp only [nats, u64s, rowWords, coeffWords, flat3, List.map_map, List.ofFn_eq_map (f := M _),
      List.ofFn_eq_map (f := fun i => List.flatMap _ _), ← List.flatMap_def, List.map_flatMap,
      List.flatMap_map, List.map_ofFn]
    congr 1; funext i; congr 1; funext j; congr 1; funext c
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hq))
  refine ⟨len_of_flat3 e, bd_of_flat3 e fun _ _ _ => ZMod.val_lt _, fun i j => ?_⟩
  rw [← Neg.coeff.symm_apply_apply (M i j)]
  exact congrArg Neg.ofCoeff (funext fun u => by rw [blk, vw, get_of_flat3 e, ZMod.natCast_zmod_val])

theorem coefs_words (hq : P.q ≤ 2 ^ 64) {n : ℕ} (y : Fin n → P.Rq) : Coefs P.q P.N (u64s (coeffWords y)) y := by
  have := coefs2_words hq fun _ : Fin 1 => y
  simp only [rowWords, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil] at this
  exact ⟨by simpa using this.len, this.red, fun i => by simpa using this.eq 0 i⟩

/-- The PRF keys that the reduction knows, the matrix and the public key. -/
abbrev Built (P : Params) := P.F × (Fin P.e → P.F) × P.MatA × P.PubMat

/-- On the challenge `x` and `n` words the code builds the key `g`. -/
structure KeyOk (cf : omu.Conf) (x : List Word) (n : ℕ) (g : List Word → Built P) : Prop where
  short : x.length < 2 ^ 31 ∧ n < 2 ^ 31
  words : omu.key_words cf cx ⦃ i => i.val = n ⦄
  key : ∀ xv w : Slice U64, xv.val = u64s x → w.length = n → omu.key cf cx xv w ⦃ st =>
    let o := g (wordsV w.val); StartRep wf st o.1 o.2.1 o.2.2.1 o.2.2.2 ⦄

theorem tape_zero (c : List U64) : tape c 0 = fun i => (wordsV c).getD i 0 := by
  funext i; simp [tape]

theorem split_spec {α} (x : Slice U64) (o : Usize) {a b : List U64} (e : x.val = a ++ b) (ho : o.val = a.length)
    (k : Slice U64 → Slice U64 → Result α) {p} (hk : ∀ s t, s.val = a → t.val = b → WP.spec (k s t) p) :
    WP.spec (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) x
        { start := 0#usize, «end» := o }
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) x
        { start := o, «end» := Slice.len x }
      k s s1) p := by
  have l : x.length = a.length + b.length := by simp [Slice.length, e]
  step as ⟨s, hs, _⟩
  step as ⟨t, ht, _⟩
  exact hk s t (by simp [hs, e, ho, List.slice]) (by simp [ht, e, ho, List.slice])

variable {cf : omu.Conf} (hq : P.q ≤ 2 ^ 64)
include hq

theorem keyOk_b (hk : cf.kind.val = 0) {j : Fin P.m} (hj : cf.col.val = j) (hn : colBW P < 2 ^ 31)
    (A : P.MatA) (y) : KeyOk wf cf (rowWords A ++ coeffWords y) (colBW P) fun ws =>
      let o := onList (colB j A y) ws; (o.1 0, Fin.tail o.1, A, o.2) := by
  have hk' : cf.kind = 0#u8 := by scalar_tac
  obtain ⟨s1, s2, s3, -⟩ := wf.num.small
  have a := coefs2_words hq A
  have b := coefs_words hq y
  have n1 : P.n * P.n ≤ 16 * 16 := Nat.mul_le_mul s2 s2
  have n2 : P.n * P.n * P.N ≤ 256 * 1024 := Nat.mul_le_mul n1 s1
  have n3 : P.n * P.N ≤ 16 * 1024 := Nat.mul_le_mul s2 s1
  refine ⟨⟨?_, hn⟩, ?_, fun xv w hx hw => ?_⟩
  · have := a.len; have := b.len; simp only [length_u64s, List.length_append] at *; omega
  · unfold omu.key_words; rw [if_pos hk']; exact words_b_spec wf
  · unfold omu.key; rw [if_pos hk']
    have hn := wf.num.n; have hd := wf.num.deg
    step as ⟨i, hi⟩
    have : i.val * cx.s.deg.val ≤ 2 ^ 18 := by rw [hi, hn, hd]; omega
    step as ⟨o, ho⟩
    refine split_spec xv o (hx.trans List.map_append) (by rw [ho, hi, hn, hd]; exact a.len.symm) _
      fun s t hs ht => ?_
    simpa only [tape_zero, onList] using key_b_spec wf s t cf.col w j (hs ▸ a) (ht ▸ b) hj hw.ge

theorem keyOk_uv (hk : cf.kind.val = 1) {j : Fin ((P.e + 1) * P.m)} (hj : cf.col.val = j)
    (hn : colUVW P < 2 ^ 31) (M : Matrix (Fin P.n ⊕ Fin P.m) (Fin P.n) P.Rq) (y : Fin P.n ⊕ Fin P.m → P.Rq) :
    KeyOk wf cf (rowWords (fun r => M (finSumFinEquiv.symm r)) ++ coeffWords fun r => y (finSumFinEquiv.symm r))
      (colUVW P) fun ws => let o := onList (colUV j M y) ws; (o.1 0, Fin.tail o.1, o.2.1, o.2.2) := by
  have hk0 : ¬ cf.kind = 0#u8 := by scalar_tac
  have hk' : cf.kind = 1#u8 := by scalar_tac
  obtain ⟨s1, s2, s3, -⟩ := wf.num.small
  have a := coefs2_words hq fun r => M (finSumFinEquiv.symm r)
  have b := coefs_words hq fun r => y (finSumFinEquiv.symm r)
  have n1 : (P.n + P.m) * P.n ≤ 32 * 16 := Nat.mul_le_mul (by omega) s2
  have n2 : (P.n + P.m) * P.n * P.N ≤ 512 * 1024 := Nat.mul_le_mul n1 s1
  have n3 : (P.n + P.m) * P.N ≤ 32 * 1024 := Nat.mul_le_mul (by omega) s1
  refine ⟨⟨?_, hn⟩, ?_, fun xv w hx hw => ?_⟩
  · have := a.len; have := b.len; simp only [length_u64s, List.length_append] at *; omega
  · unfold omu.key_words; rw [if_neg hk0, if_pos hk']; exact words_uv_spec wf
  · unfold omu.key; rw [if_neg hk0, if_pos hk']
    have hn := wf.num.n; have hm := wf.num.m; have hd := wf.num.deg
    step as ⟨i, hi⟩
    have : i.val * cx.s.n.val ≤ 512 := by rw [hi, hn, hm]; omega
    step as ⟨i1, hi1⟩
    have : i1.val * cx.s.deg.val ≤ 2 ^ 19 := by rw [hi1, hi, hn, hm, hd]; omega
    step as ⟨o, ho⟩
    refine split_spec xv o (hx.trans List.map_append) (by rw [ho, hi1, hi, hn, hm, hd]; exact a.len.symm) _
      fun s t hs ht => ?_
    simpa only [tape_zero, onList] using key_uv_spec wf s t cf.col w j (hs ▸ a) (ht ▸ b) hj hw.ge

omit hq in
theorem keyOk_prf (hk : cf.kind.val = 2) (hn : uniKeyW P < 2 ^ 31) :
    KeyOk wf cf [] (uniKeyW P) fun ws => let o := onList (uniKey P) ws; (0, o.1, o.2.1, o.2.2) := by
  have hk0 : ¬ cf.kind = 0#u8 := by scalar_tac
  have hk1 : ¬ cf.kind = 1#u8 := by scalar_tac
  refine ⟨⟨by simp, hn⟩, ?_, fun xv w hx hw => ?_⟩
  · unfold omu.key_words; rw [if_neg hk0, if_neg hk1]; exact words_prf_spec wf
  · unfold omu.key; rw [if_neg hk0, if_neg hk1]
    simpa only [tape_zero, onList] using key_prf_spec wf w hw.ge

end Sylvanite.Impl
