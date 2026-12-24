import Refine.MoulinCore.Proof.Fips.Standard
import Refine.MoulinCore.Proof.All.Meets
import Refine.MoulinCore.Statement.OnBytes
import Fips204.Proof.Derived.Values
import Fips204.Streams
import Common.Tools.Encoding
import Common.Hops.Proof.ExpandA.Transform
/-! # The calls signature and verifies against Verify_internal -/
namespace Refine.MoulinCore.Bytewise
open Common Fips204 Fips204.Derived Refine.Moulin Refine.Moulin.Fips

theorem toSig_ofVec (s : Sig) : toSig s.ct (ofVec (centred s.z)) (ofVec s.h) = s := by
  cases s with | mk ct z h =>
  simp only [toSig, toVec_ofVec]
  congr 1; funext i; exact ZMod.coe_valMinAbs _

/-- The claim in the form in which the ties use it: on a signature of the games. -/
theorem onSig (E : Refine.MoulinCore.Encodes) (s : Sig) (v : Valid s) : Refine.Moulin.sigEncode s = encodeSig s := by
  have hn : norm (ofVec (centred s.z) : Vector R 5) < 524288 - 196 := by rw [norm_eq_size, ← toVec_eq, toVec_ofVec]; exact v.2.1
  have := E s.ct (ofVec (centred s.z)) (ofVec s.h) v.1 (fun i j => by
      have := (norm_lt _ (by norm_num)).1 hn i j
      have e : (ml65.gamma1 : ℤ) = 524288 := rfl
      rw [e]; omega) (by rw [← weight_toVec, toVec_ofVec]; exact v.2.2)
  rwa [toSig_ofVec] at this

/-- The guard of each use of sigEncode gives the premises. -/
theorem guard {H pk mu s} (a : Accepts H pk mu s) (w : Common.weight s.h ≤ 55) : Valid s :=
  ⟨by rw [a.2, take, List.length_take, List.length_ofFn]; rfl, a.1, w⟩

/-- The composition with Verify_internal on bytes, given the key. -/
theorem verifies (E : Refine.MoulinCore.Encodes) (X : Fips204.Xof) (b : Bound) (pk M : Bytes) (A) (s : Sig) (hb : b.ball ≤ 256)
    (hpk : pk.length = 1952) (hA : A ∈ expandA ml65 X b (pkDecode ml65 pk).1) (hc : (sampleInBall ml65 X b s.ct).isSome)
    (a : Accepts X.out (toPK pk A) (muOf X.out (toPK pk A) M) s) (w : Common.weight s.h ≤ 55) :
    verifyInternal ml65 X b pk M (Refine.Moulin.sigEncode s) = some true := by
  have v := guard a w
  rw [onSig E s v]
  obtain ⟨l, d⟩ := decode_of_valid v
  refine (Fips204.agrees X b pk M _ A hb hpk hA (by rw [d]; exact hc)).2 ⟨l, _, _, _, d, ?_⟩
  rw [toSig_ofVec, fixed_accepts, pure_eq_true]
  exact ⟨a, w⟩

/-- The reading sigOf is sigDecode of the standard, in both directions. -/
theorem decodes (y : Bytes) (s : Sig) :
    sigOf y = some s ↔ y.length = 3309 ∧ ∃ ct z h, sigDecode ml65 y = (ct, z, some h) ∧ s = toSig ct z h := by
  constructor
  · intro e
    have e' := e
    (unfold sigOf at e'; rewrite [Shared.GamesMoulin.Strong.sigDecode_fun] at e'; beta_reduce at e')
    split at e'
    · rename_i l
      obtain ⟨hh, u, -⟩ := Option.map_eq_some_iff.1 e'
      have H : Hinted ml65 (y.drop 3248) := by
        unfold Shared.GamesMoulin.Strong.unpackH at u
        simp only at u
        split at u
        · rename_i c; exact ⟨c.1, c.2.1 rfl, c.2.2 rfl⟩
        · cases u
      obtain ⟨h, f, -⟩ := (hintBitUnpack_cases _).1 H
      have m : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by decide +kernel
      have p : Fips204.part y (ml65.lambda / 4 + 32 * (1 + bitlen (ml65.gamma1 - 1)) * ml65.l) (ml65.omega + ml65.k) = y.drop 3248 := by
        rw [m]; exact List.take_of_length_le (by show (y.drop 3248).length ≤ 61; simp [l])
      have d : sigDecode ml65 y = ((sigDecode ml65 y).1, (sigDecode ml65 y).2.1, some h) := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rewrite [sigDecode]
        show hintBitUnpack ml65 _ = _
        rw [p]; exact f
      refine ⟨l, _, _, _, d, ?_⟩
      have one : sigOf y = _ := Refine.MoulinCore.Standard.strong_decode l d
      exact Option.some.inj (e.symm.trans one)
    · cases e'
  · rintro ⟨l, ct, z, h, d, rfl⟩
    exact Refine.MoulinCore.Standard.strong_decode l d
theorem ntt_eq (w : Fin 256 → Fq) : Shared.Games.Rust.Ntt.ntt w = ExpandA.ntt w := by
  have : ∀ i : Fin 256, Shared.Games.Rust.Ntt.brv i = ExpandA.brv i := by decide +kernel
  funext i; simp only [Shared.Games.Rust.Ntt.ntt_form, ExpandA.ntt_form, Shared.Games.Rust.Ntt.root, ExpandA.zeta, this]
theorem matrix (X : moulin_core.Ext) (rho A) (e : Refine.Moulin.Fips.Expands X rho A) (b : Bound) (hb : 448 ≤ b.ntt) :
    ∃ a ∈ expandA ml65 (xof X) b (List.ofFn rho), toMat a = A := by
  have st (r s) : 256 ≤ (ExpandA.taken (Streams.stream (xof X) (rho, r, s))).length ∧
      ExpandA.rej (Streams.stream (xof X) (rho, r, s)) = Shared.Games.Rust.Ntt.ntt (A r s) := by
    obtain ⟨x, hx, l, j⟩ := e r s
    have : Streams.stream (xof X) (rho, r, s) = x := by
      funext i
      rw [← hx i]
      have : Streams.input (rho, r, s) = entryInput rho r s := by simp [Streams.input, entryInput, integerToBytes]
      simp only [Streams.stream, xof, this]
    rw [this]; exact ⟨l, j⟩
  obtain ⟨a, ha, e⟩ := (Fips204.Streams.agrees.2 (xof X) rho b).1 (fun r s => (st r s).1) hb
  refine ⟨a, ha, ?_⟩
  simp only [Common.ExpandA.expandA, map_pure, Common.each_pure] at e
  have e' := Common.Prog.ret.inj e
  funext r s
  refine (congrFun (congrFun e' r) s).symm.trans ?_
  show ExpandA.intt (ExpandA.rej _) = _
  rw [(st r s).2, ntt_eq, ExpandA.intt_ntt]
theorem key (k : PK) (a) (h : toMat a = k.A) : toPK k.encode a = k ∧ (pkDecode ml65 k.encode).1 = List.ofFn k.rho := by
  have hpk := PK.length_encode k
  obtain ⟨e1, e2⟩ := PK.encode_inj (encode_toPK hpk a)
  refine ⟨?_, by rw [← rho_toPK hpk a, e1]⟩
  cases k with | mk rho A t1 =>
  cases hk : toPK (PK.encode ⟨rho, A, t1⟩) a with
  | mk rho' a' t1' =>
    have e5 : a' = toMat a := (congrArg Common.PK.A hk).symm
    rw [hk] at e1 e2
    obtain rfl : rho' = rho := e1
    obtain rfl : t1' = t1 := e2
    rw [e5, h]
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games _root_.Rust Shared.Games.Rust moulin_core in
/-- The whole composition: what the translated call signature returns on mu of M passes Verify_internal of the standard on the
key's own bytes. -/
theorem whole (E : Refine.MoulinCore.Encodes) (X : moulin_core.Ext) (S : Refine.MoulinCore.Steps X) k rho A T mu c (z w1 : Slice I64)
    (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16)) (hk : PublicKeyIs k rho A T) (hz : IntsAre z.val x) (hx : ∀ i, |x i| ≤ 4190208)
    (hw : IntsAre w1.val fun i => (v i).val) (M : Bytes) (hm : bytes mu.val = muOf X.H ⟨rho, A, high T⟩ M)
    (e : Refine.Moulin.Fips.Expands X rho A) (b : Bound) (hn : 448 ≤ b.ntt) (hb : b.ball ≤ 256)
    (hc : (Fips204.sampleInBall ml65 (xof X) b (bytes c.val)).isSome) :
    fips.PublicKey.signature k mu c z w1 ⦃ r => ∀ o ∈ r, verifyInternal ml65 (xof X) b (bytes k.bytes.val) M (bytes o.val) = some true ⦄ := by
  refine Aeneas.Std.WP.spec_mono (S.signature k rho A T mu c z w1 x v hk hz hx hw) fun r hr o ho => ?_
  simp only at hr
  rw [Option.mem_def.1 ho, Option.map_some] at hr
  split at hr
  · rename_i g
    obtain ⟨a, ha, ea⟩ := matrix X rho A e b hn
    obtain ⟨k1, k2⟩ := key ⟨rho, A, high T⟩ a ea
    rw [Option.some.inj hr, hk.2.2]
    refine verifies E (xof X) b _ M a _ hb (PK.length_encode _) (by rw [k2]; exact ha) hc ?_ g.1
    rw [k1]
    have := g.2
    rw [hm] at this
    exact this
  · cases hr
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games _root_.Rust Shared.Games.Rust moulin_core in
/-- The translated verifier accepts exactly what Verify_internal of the standard accepts. -/
theorem wholeVerify (X : moulin_core.Ext) (S : Refine.MoulinCore.Steps X) k rho A T (M sig : Slice U8) (hk : PublicKeyIs k rho A T)
    (e : Refine.Moulin.Fips.Expands X rho A) (b : Bound) (hn : 448 ≤ b.ntt) (hb : b.ball ≤ 256)
    (hc : (Fips204.sampleInBall ml65 (xof X) b (Fips204.sigDecode ml65 (bytes sig.val)).1).isSome) :
    fips.PublicKey.verifies k M sig ⦃ r => (r = true ↔
      verifyInternal ml65 (xof X) b (bytes k.bytes.val) (bytes M.val) (bytes sig.val) = some true) ⦄ := by
  refine Aeneas.Std.WP.spec_mono (S.verifies k rho A T M sig hk) fun r hr => hr.trans ?_
  obtain ⟨a, ha, ea⟩ := matrix X rho A e b hn
  obtain ⟨k1, k2⟩ := key ⟨rho, A, high T⟩ a ea
  rw [hk.2.2, Fips204.agrees (xof X) b _ _ _ a hb (PK.length_encode _) (by rw [k2]; exact ha) hc, k1]
  constructor
  · rintro ⟨s, hs, acc⟩
    obtain ⟨l, ct, z, h, d, rfl⟩ := (decodes _ s).1 hs
    refine ⟨l, ct, z, h, d, ?_⟩
    rw [fixed_accepts, pure_eq_true]
    exact ⟨acc, (weight_toVec h).trans_le (Fips204.weight_le_omega (congrArg (·.2.2) ((Fips204.sigDecode_form ..).symm.trans d)))⟩
  · rintro ⟨l, ct, z, h, d, acc⟩
    rw [fixed_accepts, pure_eq_true] at acc
    exact ⟨_, (decodes _ _).2 ⟨l, ct, z, h, d, rfl⟩, acc.1⟩
theorem onBytes : OnBytes := ⟨decodes, fun X b pk M A s hb hpk hA hc a w => verifies Standard.encodes X b pk M A s hb hpk hA hc a w,
  fun X pk M s b e hn hb hc g w => by
    obtain ⟨a, ha, ea⟩ := matrix X pk.rho pk.A e b hn
    obtain ⟨k1, k2⟩ := key pk a ea
    exact verifies Standard.encodes (xof X) b _ M a s hb (Common.PK.length_encode _) (by rw [k2]; exact ha) hc (by rw [k1]; exact g) w,
  fun X k rho A T mu c z w1 x v M b hk hz hx hw hm e hn hb hc => whole Standard.encodes X (claim.fips.2 X) k rho A T mu c z w1 x v hk hz hx hw M hm e b hn hb hc,
  fun X k rho A T M sig b hk e hn hb hc => wholeVerify X (claim.fips.2 X) k rho A T M sig hk e b hn hb hc⟩
end Refine.MoulinCore.Bytewise
