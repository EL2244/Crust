import Refine.Ogive.Witness.Keys
import Refine.Ogive.Witness.Worked.Best0
import Refine.Ogive.Witness.Worked
import Refine.Ogive.Witness.Worked.Pick0
import Refine.Rime.Witness.Twin.Pick
/-! # A pick on real SHAKE, from values that the kernel has checked for a key of two pieces -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (ml65 real toMat expandA)
open RimeTwin (rests phasesOf nonceOf)
open Worked (dealt try0)

theorem pick_pairs : ∃ rho B, ∃ t : Vec 6 Fq, ∃ ctx msg, ∃ x : List ℕ, rho.length = 32 ∧ expandA ml65 real Mldsa.used rho = some B ∧
    ctx.length < 256 ∧ msg.length < 2 ^ 10 ∧ x.length = 1536 ∧ (∀ v ∈ x, v < 1024) ∧
    ∀ g : Group, g.τ.form ≠ .three → g.τ.row = row₁₃ → g.rho = rho → g.A = toMat B → g.t = t →
      (g.steer (muOf g.tr ctx msg) (g.τ.row.opened x)).isSome := by
  obtain ⟨B, e, ⟨k₁, k₂⟩, o, -⟩ := Worked.finished
  have len : dealt.rho.length = 32 := by simp [dealt, Fips204.Witness.hex, Fips204.integerToBytes]
  have bits : 2 ^ Rime.bits 1 = 1024 := by decide +kernel
  unfold Worked.Opens at o
  generalize (Rime.cellOf (image (toMat B) (nonceOf try0.nonce1))).wrap + (Rime.cellOf (image (toMat B) (nonceOf try0.nonce2))).wrap = w at o
  refine ⟨dealt.rho, B, rests q 6 23 dealt.sum, [], Rime.ascii "m1", List.ofFn fun p => (w p).val, len, e, by decide, by decide,
    List.length_ofFn, fun v hv => ?_, fun g hf hr h1 h2 h3 => ?_⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hv
    exact bits ▸ ZMod.val_lt _
  have eW : g.τ.row.opened (List.ofFn fun p => (w p).val) = Rime.openSum 2 w := funext fun p => by
    rw [hr, Row.opened, if_pos (show row₁₃.L = 0 from rfl), getElem!_pos _ _ (by rw [List.length_ofFn]; exact p.isLt), List.getElem_ofFn]; rfl
  have mu : muOf g.tr [] (Rime.ascii "m1") = dealt.mu := by
    rw [← k₂, k₁, ← h3, ← h1]
    have : g.pk = g.rho ++ bitPack 10 fun i => (high g.t i).val := by
      rw [Group.pk, PK.encode_form, show List.ofFn (PK.of (fix 32 g.rho, g.A) g.t).rho = g.rho from ofFn_fix _ _ (by rw [h1, len])]; rfl
    rw [← this]
    have h (x : Bytes) : Mldsa.read (Shake.h x) 0 64 = real.h x 64 := by
      simp only [Mldsa.read, Fips204.Xof.h, Nat.zero_add]; rfl
    rw [muOf, Group.tr, h, h]
  obtain ⟨-, -, c, -⟩ := RimeTwin.picks_spec o Worked.best0 Worked.picks0
  rw [eW, mu, Group.steer, if_neg hf, hr, h2, h3, Option.isSome_map]
  exact Option.isSome_iff_exists.2 ⟨_, c⟩
end Refine.Ogive.Witness
