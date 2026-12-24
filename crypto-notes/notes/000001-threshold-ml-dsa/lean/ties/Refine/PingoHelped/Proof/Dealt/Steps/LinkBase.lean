import Refine.PingoHelped.Proof.Dealt.Steps.Base
import Refine.PingoHelped.Proof.Steps.Roots.Kappa
import Refine.PingoHelped.Proof.Desk.Base
import Refine.PingoHelped.Proof.Dealt.Provers
import Refine.PingoHelped.Proof.Dealt.Small
/-! # Lengths of bodies, and small calls of Link and Ready -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)

namespace Lk

theorem run_lifted {β : Type} (x : Except Abort β) (s : Bytes) : (lifted x s).run = some (x.map (·, s)) := by cases x <;> rfl
theorem putFp_length (x : Fp) : (putFp x).length = 10 := le_length ..
theorem putK_length (x : K) : (putK x).length = 30 := by simp [putK, putFp_length]
theorem flat_length {α : Type} (f : α → Bytes) (n : ℕ) (h : ∀ x, (f x).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
theorem masking_length (x z : List Fp) : (masking x z).length ≤ 10 * x.length := by
  rw [masking, flat_length _ 10 putFp_length, List.length_zipWith]; omega
theorem folded_length (l μ) : ∀ r n X Y h v, folded l μ r n X Y h = some v → v.length = 2 * r + 1
  | 0, _, _, _, _, _, e => by cases e; rfl
  | r + 1, n, X, Y, h, v, e => by
    simp only [folded, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨t, -, w, e, ⟨⟩⟩ := e
    simp [folded_length l μ r _ _ _ _ w e]; ring
theorem dr_bind {α β : Type} (x : Dr α) (f : α → Dr β) (i : ℕ) : (x >>= f) i = (x i).bind fun y => f y.1 y.2 := by
  show StateT.bind x f i = _
  unfold StateT.bind
  cases x i <;> rfl
theorem dr_lift {α : Type} (x : Option α) (i : ℕ) : (StateT.lift x : Dr α) i = x.map (·, i) := by cases x <;> rfl
theorem rows_length (s l parts x zero d) : ∀ n i r j, rowsOf s l parts x zero d n i = some (some r, j) →
    r.1.length = 960 ∧ r.2.1.length = 12 * s.bits
  | 0, _, _, _, e => by cases e
  | n + 1, i, r, j, e => by
    rw [rowsOf, dr_bind] at e
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
    rw [dr_bind] at e
    obtain ⟨⟨⟨z, k⟩, k'⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases z with
    | none => exact rows_length s l parts x zero d n _ r j e
    | some z =>
      cases e
      refine ⟨by rw [flat_length _ 10 fun _ => putFp_length _]; simp, ?_⟩
      simp only [putBits_length, List.sum_replicate, smul_eq_mul]; omega
theorem clog_le {n k : ℕ} (h : n ≤ 2 ^ k) : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).2 h
theorem sizes {m : ℕ} (h : m < 2 ^ 20) : width m ≤ 21 ∧ levels m ≤ 21 ∧ sharings m < 2 ^ 13 := by
  have a : width m ≤ 21 := (Nat.sub_le _ _).trans (clog_le (by omega))
  have b : levels m ≤ 21 := clog_le (by unfold tested; omega)
  exact ⟨a, b, by unfold sharings entries; omega⟩
theorem link_length {S m κ bits zero d i b j} (hm : m < 2 ^ 20) (e : linkProve S m κ bits zero d i = some (.ok b, j)) : b.length < 2 ^ 20 := by
  obtain ⟨w1, w2, -⟩ := sizes hm
  unfold linkProve at e
  rw [dr_bind] at e
  obtain ⟨⟨_ | r, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  · cases e
  obtain ⟨l1, l2⟩ := rows_length _ _ _ _ _ _ _ _ _ _ e1
  simp only [dr_bind, dr_lift, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨γ, -, rfl⟩, _, ⟨y, e2, rfl⟩, e⟩ := e
  rw [← Except.ok.inj (Prod.mk.inj (Option.some.inj e)).1]
  have l3 := folded_length _ _ _ _ _ _ _ _ e2
  have l4 := masking_length ((List.range 160).flatMap fun t => bitsOf ((bits[m + t]! + ∑ s ∈ picked S.tr S.party m t, bits[s]!) / 2) (width m)) zero
  have l5 : ((List.range 160).flatMap fun t => bitsOf ((bits[m + t]! + ∑ s ∈ picked S.tr S.party m t, bits[s]!) / 2) (width m)).length = 160 * width m := by
    have (f : ℕ → ℕ) (l : List ℕ) : (l.flatMap fun t => bitsOf (f t) (width m)).length = l.length * width m := by
      simp [List.length_flatMap, bitsOf]
    rw [this, List.length_range]
  simp only [List.length_append, putBits_length, l1, l2, flat_length _ 30 putK_length, l3, linkScale, List.sum_replicate, smul_eq_mul] at l4 ⊢
  omega
theorem proof_length {n A w zero d i b j} (e : proveOf n A w zero d i = some (.ok b, j)) (hz : zero.length = 462) : b.length < 2 ^ 20 := by
  unfold proveOf at e
  cases ev : entriesOf n A w with
  | none => rw [ev] at e; cases e
  | some v =>
    rw [ev] at e
    dsimp only at e
    rw [dr_bind] at e
    obtain ⟨⟨_ | r, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    · cases e
    obtain ⟨l1, l2⟩ := rows_length _ _ _ _ _ _ _ _ _ _ e1
    simp only [dr_bind, dr_lift, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨γ, -, rfl⟩, _, ⟨y, e2, rfl⟩, ⟨⟩⟩ := e
    have l3 := folded_length _ _ _ _ _ _ _ _ e2
    have l4 : (masking (v.map Int.cast) zero).length ≤ 10 * 462 := by
      rw [masking, flat_length _ 10 putFp_length, List.length_zipWith]; omega
    simp only [List.length_append, l1, l2, flat_length _ 30 putK_length, l3, proofScale] at l4 ⊢
    omega
theorem are_length {l v} (h : AreFp l v) : l.length = v.length := List.Forall₂.length_eq h
theorem are_take {l v} (h : AreFp l v) (n : ℕ) : AreFp (l.take n) (v.take n) := List.forall₂_take n h
theorem are_drop {l v} (h : AreFp l v) (n : ℕ) : AreFp (l.drop n) (v.drop n) := List.forall₂_drop n h
theorem clone_fp (v : alloc.vec.Vec fp.Fp) : alloc.vec.CloneVec.clone fp.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := fp.Fp.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem zero_slice {Z : Type} (inst : zeroize.DefaultIsZeroes Z) (d : Z) (h : ∀ x, zeroize.Zeroize.Blanket.zeroize inst x = ok d) (s : Slice Z) :
    Slice.Insts.ZeroizeZeroize.zeroize inst s ⦃ r => r.val = .replicate s.length d ⦄ := by
  have : ∀ l, ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize inst) l = ok m ∧ m.val = .replicate l.length d := fun l => by
    induction l with
    | nil => exact ⟨_, rfl, rfl⟩
    | cons a l ih =>
      obtain ⟨m, e, hm⟩ := ih
      exact ⟨_, by rw [zeroize.each, h, bind_tc_ok, e, bind_tc_ok], by simp [hm, List.replicate_succ]⟩
  obtain ⟨m, e, hm⟩ := this s.val
  simp only [Slice.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok]
  simpa using hm
theorem wiped_tail {R : Type} [Zero R] (l : List R) (i n : ℕ) (h : l.length = i + n) : wiped i n l = l.take i ++ .replicate n 0 := by
  refine List.ext_getElem (by simp [wiped]; omega) fun k h1 h2 => ?_
  have : k < i + n := by simpa [wiped, h] using h1
  simp only [wiped, List.getElem_mapIdx, List.getElem_append, List.length_take, List.getElem_take, List.getElem_replicate]
  split_ifs <;> first | rfl | omega
theorem get₂ {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {v : List β} (h : List.Forall₂ R l v) (i : ℕ) (hi : i < l.length) :
    R l[i] v[i]! := by
  have := h.length_eq
  rw [getElem!_pos _ _ (by omega)]
  exact (List.forall₂_iff_get.1 h).2 i hi (by omega)

variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
include c

theorem t_val : key.group.val.d.row.t.val = 25 := by
  obtain ⟨r, -, -, -, l, hl, e1, -⟩ := c.isKey.group.row
  rw [r.T, ← e1]
  simp only [dealtLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rfl
theorem twins_lt : S.twins < 2 ^ 20 := by have := c.layout.2.2.1; unfold Group.twins; omega
theorem twins_spec : dealt.names.twins ℓ ⦃ y => y.val = S.twins ⦄ := by
  have := c.layout.1; have := c.layout.2.2.1; have := c.words.max
  have k : pingo.params.SCORE_BITS.val = 13 := by simp [pingo.params.SCORE_BITS]
  unfold dealt.names.twins Group.twins
  step as ⟨y, hy⟩
  rw [hy, k]; omega
theorem pooled_bytes_spec (v : Slice U8) (hv : v.length = S.rootedLength) :
    dealt.session.pooled_bytes ℓ v ⦃ r => bytes r.val = S.pooledBytes (bytes v.val) ∧ r.length < 2 ^ 30 ⦄ := by
  have := c.layout.1; have := c.layout.2.2.1; have := c.words.max
  unfold Group.rootedLength Group.pooled Group.twins at hv
  unfold dealt.session.pooled_bytes Signer.pooledBytes Group.pooled Group.twins
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  step as ⟨r, h1, h2⟩
  refine ⟨?_, by scalar_tac⟩
  rw [h1, List.slice, bytes_take, bytes_drop]
  congr 1
  · scalar_tac
  · congr 1; scalar_tac
theorem opened_spec {tr r x} (h : PoolIs S O tr 25 S.rootedLength r x) (s : Slice U8) (hs : s.length = 32 * 25) :
    dealt.session.opened r s ⦃ b => (b = true ↔ ∀ q < 25, sealed x.pid q (((bytes s.val).drop (32 * q)).take 32) = x.common[q]!.drop (S.rootedLength - 64)) ⦄ := by
  obtain ⟨p1, -, p3, p4, p5, -⟩ := h
  have len : r.common.val.length = 25 := by rw [← p4, ← p3]; simp
  have := c.words.max
  unfold dealt.session.opened dealt.session.opened_loop
  refine spec_mono (index_loop _ (fun k (b : Bool) => b = true ↔ ∀ q < k, sealed x.pid q (((bytes s.val).drop (32 * q)).take 32) =
    x.common[q]!.drop (S.rootedLength - 64)) (fun b : Bool => b = true ↔ ∀ q < 25, sealed x.pid q (((bytes s.val).drop (32 * q)).take 32) =
    x.common[q]!.drop (S.rootedLength - 64)) _ _ _ (by simp) (by simp) ?_ ?_) fun _ h => h
  · intro i it it' b hi e hb
    have hi : i.val < 25 := by simpa [len] using hi
    have g : x.common[i.val]! = bytes (r.common.val[i.val]).val := by rw [← p3, owned_get _ _ (by omega)]; rfl
    have l : (r.common.val[i.val]).val.length = S.rootedLength := by
      rw [← p5 _ (by rw [← p3]; exact List.mem_map_of_mem (List.getElem_mem (l := r.common.val) (n := i.val) (by omega)))]; exact (bytes_length _).symm
    have big : 64 ≤ S.rootedLength := by unfold Group.rootedLength; omega
    simp only [dealt.session.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v1, h1⟩
    step as ⟨v2, h2⟩
    step as ⟨i1, h3⟩
    step as ⟨ls, h4⟩
    step as ⟨i2, h5⟩
    step as ⟨i3, h6⟩
    step as ⟨i4, h7⟩
    step as ⟨t, h8, h9⟩
    step with ((hashes' c.words r.pid r.pid t t i (alloc.vec.Vec.deref (alloc.vec.Vec.new _)) (by scalar_tac) (by scalar_tac) (by simp)).2.2.1) as ⟨a, ha⟩
    simp only [Nm.full_index, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index, slice_eq, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have e1 : bytes t.val = ((bytes s.val).drop (32 * i.val)).take 32 := by
      rw [h8, List.slice, bytes_take, bytes_drop]; congr 1
      · scalar_tac
      · congr 1
    have e2 : bytes ls.val = x.common[i.val]!.drop (S.rootedLength - 64) := by
      rw [h4, g, bytes_drop, h1]; congr 1; scalar_tac
    rw [Bool.and_eq_true, hb, decide_eq_true_iff, Nat.forall_lt_succ_right, ← bytes_inj, to_slice_val, ha, p1, e1, e2]
  · intro it it' b e hb
    simp only [dealt.session.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [len] using hb⟩

end Lk

end Refine.PingoHelped.Dealt
