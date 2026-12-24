import Refine.RimeWider.Proof.Bodies.Base
import Refine.AllLive.Proof.Ranges
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Listed
import Refine.Mldsa.Proof.Sign
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Exact
import Fips204.Main
/-! # H, ExpandA, two hashes with more than one output, and ML-DSA-87 -/
noncomputable section
namespace Refine.RimeWider.Body
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Fips204 Rust rime_wider_hash
open Refine.Mldsa (Took cshakeHead labelled_spec with_spec finish_spec squeeze_spec digest64_spec labelled_eq)
open AllLive.Tie (first blocks)
open Rime (ascii)
open Refine.Mldsa (used par verify_spec)
variable {φ : Fns}

theorem h_body (a b : Slice U8) :
    labels.h a b ⦃ v => bytes v.val = Common.take 64 (φ.standard.fips (bytes a.val ++ bytes b.val)) ⦄ := by
  unfold labels.h
  refine spec_bind Mldsa.shake256_spec fun x0 h0 => spec_bind (with_spec _ a h0) fun x1 h1 =>
    spec_bind (with_spec _ b h1) fun x2 h2 => spec_mono (digest64_spec _ h2) fun r hr => ?_
  rw [hr, Mldsa.shake256_eq, List.nil_append]
  refine List.ext_getElem (by rw [Mldsa.read, Common.take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => ?_
  simp only [Mldsa.read, Common.take, List.getElem_take, List.getElem_ofFn, Nat.zero_add]
  rfl
theorem matrix_body (rho : Array U8 32#usize) : labels.matrix rho
    ⦃ m good => AllLive.Tie.IsMat m (φ.standard.mat (bytes rho.val)) ∧ good = φ.standard.whole (bytes rho.val) ⦄ := by
  unfold labels.matrix
  refine spec_mono (Mldsa.try_expand_a_exact .MlDsa65 rho) ?_
  rintro ⟨m, good⟩ ⟨h1, -, h3⟩
  exact ⟨⟨_, h1, rfl⟩, h3⟩
theorem salt_body (did vw : Array U8 64#usize) (x : Slice U8) : labels.salt did vw x
    ⦃ salt rho => bytes salt.val ++ bytes rho.val = φ.standard.H "salt" [bytes did.val, bytes vw.val, bytes x.val] 96 ⦄ := by
  unfold labels.salt
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (start "salt" _ (by decide) (by decide)) fun _ h => spec_bind (more h _ (whole _)) fun _ h =>
    spec_bind (more h _ (whole _)) fun _ h => spec_bind (more h _ rfl) fun _ h => spec_bind (finish (φ := φ) h) fun s hs =>
    spec_bind (squeeze_spec s _ hs) ?_
  rintro ⟨t, u⟩ ⟨e1, e2, e3⟩
  refine spec_bind (squeeze_spec t _ e3) ?_
  rintro ⟨t', w⟩ ⟨f1, f2, -⟩
  have l1 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  have l2 : (Array.repeat 32#usize 0#u8).to_slice.val.length = 32 := by simp
  rw [l1] at e1 e2 f2; rw [l2] at f1 f2
  refine (spec_ok _).2 ?_
  show bytes (Array.from_slice _ u).val ++ bytes (Array.from_slice _ w).val = _
  rw [Array.from_slice_val _ _ e1, Array.from_slice_val _ _ f1, e2, f2, Nat.zero_add, ← read_add]; rfl
theorem commitPad_body (gid : Array U8 64#usize) (i : U16) (sd : Slice U8) (a n len : Usize) (ha : a.val + n.val ≤ 2 ^ 16)
    (hl : len.val ≤ 2 ^ 12) : hash.commit_pad gid i sd a n len ⦃ (Same · ((List.range' a.val n.val).flatMap fun k =>
      φ.standard.H "commit-pad" [bytes gid.val, le 2 i.val, bytes sd.val, le 2 k] len.val)) ⦄ := by
  have big := usize_big
  have most (k : ℕ) (hk : k ≤ n.val) : k * len.val ≤ 2 ^ 16 * 2 ^ 12 := Nat.mul_le_mul (by omega) hl
  unfold hash.commit_pad hash.commit_pad_loop
  simp only [lift, bind_tc_ok, wipe.Wiped.new]
  refine spec_bind (start "commit-pad" _ (by decide) (by decide)) fun _ h => spec_bind (more h _ (whole _)) fun _ h =>
    spec_bind (more h _ (word2 _)) fun _ h => spec_bind (more h _ rfl) fun head h =>
    spec_bind (Usize.mul_spec (by have := most _ le_rfl; omega)) fun all hall => ?_
  step as ⟨v, hv, lv⟩
  let f (k : ℕ) := φ.standard.H "commit-pad" [bytes gid.val, le 2 i.val, bytes sd.val, le 2 k] len.val
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => o.val.length = n.val * len.val ∧
    bytes (o.val.take (j * len.val)) = (List.range' a.val j).flatMap f) _ _ _ _ (by simp) ⟨lv.trans hall, by simp⟩ ?_ ?_
  · rintro j it it' o hj e ⟨a1, a2⟩
    have m1 := most (j.val + 1) hj
    have m2 : (j.val + 1) * len.val ≤ n.val * len.val := Nat.mul_le_mul_right _ hj
    have m3 : (j.val + 1) * len.val = j.val * len.val + len.val := Nat.succ_mul ..
    unfold hash.commit_pad_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (Mldsa.xof_clone_spec head) fun y hy => ?_
    subst hy
    step as ⟨k, hk⟩
    have cast : (UScalar.cast .U16 k).val = a.val + j.val := by scalar_tac
    refine spec_bind (more h _ ((word2 _).trans (congrArg (le 2) cast))) fun _ h' => spec_bind (finish (φ := φ) h') fun s hs =>
      spec_bind (Usize.mul_spec (by omega)) fun lo hlo => ?_
    step as ⟨j1, hj1⟩
    refine spec_bind (Usize.mul_spec (by rw [hj1]; omega)) fun hi hhi => ?_
    rw [hj1] at hhi
    refine spec_bind (AllLive.Tie.vec_range_mut o lo hi (by omega) (by omega)) ?_
    rintro ⟨z, back⟩ ⟨z1, z2⟩
    have lz : z.val.length = len.val := by rw [z1, List.length_take, List.length_drop]; omega
    refine spec_bind (squeeze_spec s z hs) ?_
    rintro ⟨t, u⟩ ⟨e1, e2, -⟩
    rw [lz] at e1 e2
    have eb := z2 u (by omega)
    have lt : (o.val.take lo.val).length = j.val * len.val := by rw [List.length_take]; omega
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [eb, List.length_append, List.length_append, lt, List.length_drop]; omega
    · rw [eb, List.take_left' (by rw [List.length_append, lt]; omega), bytes_append, hlo, a2, e2, List.range'_concat,
        List.flatMap_append, List.flatMap_singleton, Nat.one_mul]
      rfl
  · rintro it it' o e ⟨a1, a2⟩
    unfold hash.commit_pad_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le a1.le] at a2⟩

/-! ## ML-DSA-87 on the key of a seed -/
theorem verify_body (vk ctx msg sig : Slice U8) : ext.verify vk ctx msg sig
    ⦃ r => r = φ.standard.verify (bytes vk.val) (bytes ctx.val) (bytes msg.val) (bytes sig.val) ⦄ := by
  unfold ext.verify
  step with Mldsa.filled_spec as ⟨b, hb⟩
  split
  · rename_i c
    exact spec_mono (verify_spec .MlDsa87 vk ctx msg sig) fun r hr => Bool.eq_iff_iff.2
      ((hr.trans (and_iff_right (of_decide_eq_true (hb ▸ c))).symm).trans decide_eq_true_iff.symm)
  · rename_i c
    exact (spec_ok _).2 (decide_eq_false fun h => c (hb.trans (decide_eq_true h.1))).symm
theorem identity_body (k : Array U8 32#usize) :
    ext.identity k ⦃ r => r.length ≤ 2592 ∧ Same r (φ.standard.identity (bytes k.val)) ⦄ := by
  have main : ext.identity k ⦃ r => bytes r.val = (keyGen ml87 real used (bytes k.val)).elim [] (·.1) ⦄ := by
    unfold ext.identity wipe.Wiped.new
    step*
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨b, s, t, h1, h2, h3⟩
    have l : (keyGen ml87 real used (bytes k.val)).isSome → b = true := fun h => h1.2
      ⟨pk_post1.trans (by simp only [keygen.IDENTITY]; rfl), v_post1.trans rfl, h⟩
    split
    · rename_i hb; have := h3 hb; simp only [par] at this; simp [this]
    · rename_i hb; cases e : keyGen ml87 real used (bytes k.val) with
      | none => simp
      | some x => exact absurd (l (by simp [e])) hb
  refine spec_mono main fun r hr => ⟨?_, hr⟩
  show r.val.length ≤ 2592
  rw [← bytes_length, hr]
  cases e : keyGen ml87 real used (bytes k.val) with
  | none => simp
  | some y => exact ((Fips204.Main.correct ml87 (by simp [Stock]) real used y.1 y.2).1 _ e).1.le
theorem accepted_lengths {pk M s c : Bytes} (h : Fips204.verify ml87 real used pk M s c = some (some true)) :
    pk.length = 2592 ∧ s.length = 4627 := by
  by_contra n
  have : pk.length ≠ ml87.pkLen ∨ s.length ≠ ml87.sigLen := not_and_or.1 n
  unfold Fips204.verify verifyInternal verifyMu at h
  split at h <;> simp_all
theorem sign_body (k : Array U8 32#usize) (ctx msg : Slice U8) (rnd : Array U8 32#usize) : ext.sign k ctx msg rnd ⦃ r =>
    (∀ s ∈ r, s.length = 4627) ∧
      r.map (bytes ·.val) = φ.standard.sign (bytes k.val) (bytes ctx.val) (bytes msg.val) (bytes rnd.val) ⦄ := by
  show _ ⦃ (r : Option (alloc.vec.Vec U8)) => (∀ s ∈ r, s.length = 4627) ∧ r.map (bytes ·.val) =
    (keyGen ml87 real used (bytes k.val)).bind fun x =>
      (Fips204.sign ml87 real used x.2 (bytes msg.val) (bytes ctx.val) (bytes rnd.val)).join ⦄
  unfold ext.sign wipe.Wiped.new
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨b, s, t, h1, h2, h3⟩
  have l : (keyGen ml87 real used (bytes k.val)).isSome → b = true := fun h => h1.2
    ⟨v_post1.trans (by simp only [keygen.IDENTITY]; rfl), v1_post1.trans rfl, h⟩
  step as ⟨sig, e1, e2⟩
  split
  · rename_i hb
    have e := h3 hb; simp only [par] at e
    have hl := (Fips204.Main.correct ml87 (by simp [Stock]) real used _ _).1 _ e
    step as ⟨c, u, g, g2, g3⟩
    have dv : ({ slice := t } : alloc.vec.Vec U8).deref.val = t.val := by simp [alloc.vec.Vec.deref]
    rw [dv] at g g3; simp only [par] at g g3
    have l0 : sig.slice.val.length = 4627 := e2.trans (by simp only [keygen.SIGNATURE]; rfl)
    rw [e, Option.bind_some]
    split
    · rename_i hc
      simp only [spec_ok, Option.map_some, g3 hc]
      refine ⟨fun w hw => ?_, rfl⟩
      cases hw
      have c1 := Fips204.Main.correct ml87 (by simp [Stock]) real used (bytes s.val) (bytes t.val)
      simpa using (accepted_lengths ((c1.2 hl.2.1 hl.2.2 _ _ _ [] _).2.2.1 (Option.join_eq_some_iff.1 (g3 hc)))).2
    · rename_i hc
      cases e' : (sign ml87 real used (bytes t.val) (bytes msg.val) (bytes ctx.val) (bytes rnd.val)).join with
      | none => simp
      | some x => exact absurd (g.2 ⟨by simpa using hl.2.1, l0, by simp [e']⟩) hc
  · rename_i hb; cases e : keyGen ml87 real used (bytes k.val) with
    | none => simp
    | some x => exact absurd (l (by simp [e])) hb
end Refine.RimeWider.Body
