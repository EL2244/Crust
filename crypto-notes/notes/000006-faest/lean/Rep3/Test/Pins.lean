import Rep3.Spec.IdealStreams
import Rep3.Spec.Layouts
import Rep3.Spec.PresignListing
import Rep3.Spec.Sboxes
import Rep3.Basic.Fields
import Faest.Proof.IdealBaseUniform
import Test.Toy
/-! As `Test/Pins.lean`, for the three-party MPC. Most are small cases, which Lean evaluates. -/
namespace Faest.Pins
open Prog hiding pure bind
open Rep3 Rep3.E2E

/-- With the key 1 and the block 16 as its seed, a stream encrypts 16 and then 17 under the key 1. -/
theorem stream_blocks : roll (fun q : Empty => q.elim) (cipherStreams (fun k x => 256 * k + x) (.ofNat 128) 256) (1 + 16 * 2 ^ 128) =
    0x111 * 2 ^ 128 + 0x110 := by decide +kernel

theorem block_not_fixed (k x : BitVec 128) : icm (fun E : Cipher 128 128 => if E.enc k x = x then 1 else 0) ≠ 1 := fun h => by
  have ⟨one, step⟩ := (idealCipherUniform 128 128).2 [] (k, x, x) (by simp)
  simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at one step
  rw [h, one, List.countP_nil] at step
  exact absurd step (by decide +kernel)

/-- The calls are answered by the cipher of the streams. -/
theorem calls_meet_streams (k x) : CipherDistinguisher.accepts
    (.query (.inr ⟨true, k, x⟩) fun y => .query (.inl 128) fun σ => .pure (σ == y)) (fun E n => .pure ((E.enc k x).setWidth n)) = 1 := by
  refine .trans (congrArg icm (funext fun E => ?_)) (expect_const _ 1)
  simp [given, lift, Prog.bind, ask, prob, Cipher.answer]

/-- A weighted key share is read back as it was. -/
theorem unweigh_weigh : unweigh toy ⟨none, 0, false, false, false⟩ 0 (weigh toy ⟨none, 0, false, false, false⟩ 0 fun _ => 1) 0 = 1 := by
  decide +kernel

/-- After a failed key check, nothing more is opened. -/
theorem key_check_stops : let R : Presigning toy := ⟨fun _ => 0, ⟨0, 0⟩, ⟨none, 1, false, false, false⟩, fun i c => if i = 0 ∧ c = 2 then 1 else 0, fun _ => 1⟩
    R.keyCheck ≠ 0 ∧ R.opened.length = 128 + 8 := by
  decide +kernel

/-- With option O1 and no pads, the line through the secret 1 and the second signer's share vanishes at the first signer. -/
theorem first_share_vanishes : let b : Batch := ⟨some 0, 1, true, false, false⟩
    let P : Presigner toy := ⟨fun _ => 0, ⟨0, 0⟩, b, fun _ => [], false, byRound⟩
    let share := (P.maskedShares ⟨fun _ => 0, ⟨0, 0⟩, b, fun _ _ => 0, fun _ => 0⟩ 0 (.replicate _ 1) (fun _ => 0) default).headD 0
    (share + 1) * (trio toy).point 1 = (trio toy).point 2 := by
  decide +kernel

/-- The products that prepare a mask give its 21st power. -/
theorem prepares_power : let r : GF 8 := ⟨0x53⟩
    ((Listing.compute byRound 0 (Sbox.prepare 0 (inputElement 8 0 0)) fun p => .reveal (fun s => toBits (p.r21 s).val) fun _ => .done).run
      (fun _ => false) (fun _ => 0) (.start fun _ => r.val.getLsbD)).opened = toBits (r ^ 21).val := by
  decide +kernel

/-- A listing that opens a mask. -/
def maskOpened : Listing := .step (.mask [] .F2) fun _ => .step (.opening [(·.val (.mask []))]) fun _ => .done

theorem maskOpened_wellFormed (branch) (h : maskOpened.Branch branch) : WellFormed (fun _ => 0) 0 branch := by
  rcases h with _ | ⟨_, _, _ | ⟨_, _, _ | _⟩⟩
  refine ⟨fun before i after e => ?_, .nil, ⟨_, rfl, rfl⟩, fun before _ _ e => by cases before <;> cases e⟩
  match before, e with
  | [], e => cases e; exact nofun
  | [_], e =>
    cases e
    refine ⟨rfl, fun l m => ?_⟩
    cases List.mem_singleton.1 m
    exact ⟨fun _ _ _ => (K.add_zero _).symm, fun _ _ h _ => h _ ⟨_, .head _⟩⟩
  | _ :: _ :: l, e => cases l <;> cases e

/-- It is well formed, and it does not compute the constant 0, which it opens only under the mask 0. -/
theorem mask_is_no_constant : ¬maskOpened.Valid ⟨fun _ => 0, 0, fun _ _ => ⟨[false], fun _ => []⟩⟩ := fun v =>
  absurd (congrArg Output.opened (v.computes (fun _ => 0) 0 fun _ => 1)) (by decide +kernel)

def zeroPrf (G : Group) : Static.Prf G := ⟨fun _ _ => ⟨default, default, 0, default⟩, fun _ _ => default⟩

/-- A signer whose coins are zero expects the MAC 0, and refuses another. -/
theorem trio_checks_mac :
    let D : Scenario := ⟨toy, fun _ => 0, zeroPrf _, fun _ => [], fun _ => [], fun _ => 0, true, 0, none, fun _ _ _ _ _ _ _ => .stop, none, 1⟩
    let answer (m) := (roll (S := Needs toy) (fun | .box _ => ⟨fun _ _ => [], fun _ => .waiting⟩ | .key _ => 0)
      (D.parties (some ⟨0, ⟨0, 0⟩, fun _ => default⟩) (.round2 ⟨⟨none, 1, false, false, false⟩, [], 0⟩ 0 [] default m)
        { output := fun _ _ => some ([], []) }) 0).1
    (answer 0 matches .pads ..) ∧ (answer 1 matches .badMac) := by
  decide +kernel

end Faest.Pins
