import Refine.Ogive.Witness.Keys
import Refine.Ogive.Witness.Worked.Best1
import Refine.Ogive.Witness.Worked
import Refine.Ogive.Witness.Worked.Pick1
import Refine.Rime.Witness.Twin.Pick
import Refine.Rime.Proof.CombineModel
/-! # A pick and a response that give a signature on real SHAKE, from values that the kernel has checked -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (ml65 real toMat expandA)
open Refine.Mldsa (used)
open AllLive.Tie (polys)
open Rime.Tie.Combine
open RimeTwin (rests phasesOf nonceOf)
open Worked (dealt try1)

theorem signs_pairs : ∃ rho B, ∃ t : Vec 6 Fq, ∃ ctx msg, ∃ x : List ℕ, ∃ pk : Pick, ∃ z : Vec 5 Fq, ∃ σ, rho.length = 32 ∧
    expandA ml65 real used rho = some B ∧ ctx.length < 256 ∧ msg.length < 2 ^ 10 ∧ x.length = 1536 ∧ (∀ v ∈ x, v < 1024) ∧
    Common.size (centred z) < 524092 ∧ ∀ g : Group, g.τ.form ≠ .three → g.τ.row = row₁₃ → g.rho = rho → g.A = toMat B → g.t = t →
      g.steer (muOf g.tr ctx msg) (g.τ.row.opened x) = some pk ∧
      Fips204.assemble ml65 real used g.pk pk.ctilde (polys z) (polys fun p => ((pk.w1 p).val : ℤ)) = some σ ∧
      Fips204.verify ml65 real used g.pk msg σ ctx = some (some true) := by
  have : Rime.Tie.Form := { mode := .plain }
  obtain ⟨B, e, ⟨k₁, k₂⟩, -, o, z, s, hs⟩ := Worked.finished
  have len : dealt.rho.length = 32 := by simp [dealt, Fips204.Witness.hex, Fips204.integerToBytes]
  have bits : 2 ^ Rime.bits 1 = 1024 := by decide +kernel
  unfold Worked.Opens at o
  generalize (Rime.cellOf (image (toMat B) (nonceOf try1.nonce1))).wrap + (Rime.cellOf (image (toMat B) (nonceOf try1.nonce2))).wrap = w at o
  obtain ⟨-, p₂, p₃, p₄, p₅, p₆⟩ := RimeTwin.picks_spec o Worked.best1 Worked.picks1
  have small : Common.size (centred z) < 524092 := by
    simp only [Rime.combine, Option.ite_none_right_eq_some] at hs; exact hs.1.1
  refine ⟨dealt.rho, B, rests q 6 23 dealt.sum, [], Rime.ascii "m1", List.ofFn fun p => (w p).val,
    ⟨(Rime.cells (toMat B) 21372 (Rime.openSum 2 w)).shift, rests 16 6 4 try1.high, try1.ct, RimeTwin.ballOf try1.ball⟩, z,
    Rime.Tie.sigBytes s, len, e, by decide, by decide, List.length_ofFn, fun v hv => ?_, small, fun g hf hr h1 h2 h3 => ?_⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hv
    exact bits ▸ ZMod.val_lt _
  have eW : g.τ.row.opened (List.ofFn fun p => (w p).val) = Rime.openSum 2 w := funext fun p => by
    rw [hr, Row.opened, if_pos (show row₁₃.L = 0 from rfl), getElem!_pos _ _ (by rw [List.length_ofFn]; exact p.isLt), List.getElem_ofFn]; rfl
  have h (x : Bytes) : Mldsa.read (Shake.h x) 0 64 = real.h x 64 := by
    simp only [Mldsa.read, Fips204.Xof.h, Nat.zero_add]; rfl
  have r : List.ofFn (PK.of (fix 32 g.rho, g.A) g.t).rho = g.rho := ofFn_fix _ _ (by rw [h1, len])
  have mu : muOf g.tr [] (Rime.ascii "m1") = dealt.mu := by
    rw [← k₂, k₁, ← h3, ← h1]
    have : g.pk = g.rho ++ bitPack 10 fun i => (high g.t i).val := by rw [Group.pk, PK.encode_form, r]; rfl
    rw [← this, muOf, Group.tr, h, h]
  generalize hk : PK.of (fix 32 g.rho, g.A) g.t = k at r
  have pk : g.pk = k.encode := by rw [Group.pk, hk]
  have hm : toMat B = k.A := by rw [← hk, ← h2]; rfl
  obtain ⟨c, ec, ec'⟩ := ball_in real try1.ct (p₅ ▸ p₆)
  have rho : (Fips204.pkDecode ml65 k.encode).1 = dealt.rho := by
    rw [← Fips204.rho_toPK k.length_encode B, toPK_encode k hm, r, h1]
  have on := on_combine k (rests q 6 23 dealt.sum) (by rw [← hk, h3]; rfl) hm c try1.ct z (rests 16 6 4 try1.high)
  rw [ec', p₅, ← hm, hs] at on
  have made := (assemble_on (rho ▸ e) ec).trans on
  refine ⟨?_, pk ▸ made, ?_⟩
  · rw [eW, mu, Group.steer, if_neg hf, hr, h2, h3]
    exact (congrArg (Option.map _) p₃).trans (congrArg some (by rw [← p₅, ← p₄, ← p₂]; rfl))
  · have := Fips204.assembleSound ml65 (.inr (.inl rfl)) real used k.encode dealt.mu _ _ _ _ k.length_encode
      (by rw [w1Encode_polys, ← p₄, p₂]; exact Fips204.take_out (m := 48) _ (by omega)) made
    rw [Fips204.verify, if_neg (by decide), Fips204.verifyInternal, show Fips204.integerToBytes 0 1 ++
      Fips204.integerToBytes ([] : Bytes).length 1 ++ [] ++ Rime.ascii "m1" = Rime.format [] (Rime.ascii "m1") by
        simp [Fips204.integerToBytes, Rime.format], ← h, ← h, show Mldsa.read (Shake.h
          (Mldsa.read (Shake.h g.pk) 0 64 ++ Rime.format [] (Rime.ascii "m1"))) 0 64 = dealt.mu from mu, pk, this]; rfl
end Refine.Ogive.Witness
