import Gyre.Async.Proof.Model.OutputOpen
import Gyre.Async.Witness.Control.OutBase
import Gyre.Async.Witness.Control.OutLeak

namespace Gyre.Async

namespace Leak

open Gyre.Async.Wit Gyre.Async.Fallback

theorem give_trueShare {σ : St} {pub : Pub ℕ Z} (h : ctx.Prescribed Faults.none σ late .give pub) (j : ℕ) :
    ctx.giveVals Faults.none late pub j (ctx.truePt late 0) = trueShare pub.deal j := by
  have hm : pub.vals.map (·.1) = [.pre 0] := Output.presc_reads h (by simp [Step.needs])
  obtain ⟨y, hy, e⟩ := List.map_eq_singleton_iff.1 hm
  have hT := h.2.2.2.1 y (by simp [hy])
  obtain ⟨st, xs⟩ := y
  cases e
  have hx : xs = padded late.f
      (ctx.stepVals Faults.none late ⟨[pub.deal], [], none, []⟩ (.pre 0) (ctx.truePt late 0)) := by
    cases hT with
    | mk hn _ _ hxs =>
      obtain ⟨rfl, hv⟩ := Output.needsOn_spec (by simp [Step.needs]) hn
      rw [preFree, List.map_eq_nil_iff] at hv
      subst hv
      exact hxs
  simp only [trueShare, Ctx.giveVals, Ctx.shapeOn, Ctx.wires, givePub]
  rw [Output.presc_deals h, hy, hx]

def ackOff (σ : St) (j : ℕ) : Bool :=
  σ.sigs.any fun y => decide (y.p = j - 1) && match y.x with
    | .ack s r z => decide (s = late) && σ.procs.all fun x => x.mem.all fun w => match w with
      | .held (.deal _ _ D) => decide (z ≠ ctx.encryptShare (j - 1) late j r (trueShare D j))
      | _ => true
    | _ => false

theorem ackOff_sound {σ : St} {j : ℕ} (hj : late.party' j = some (j - 1)) (h : ackOff σ j = true) :
    ctx.Knows Faults.none σ (.share late j) := by
  obtain ⟨⟨pid, p, b⟩, hy, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  cases b <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨rfl, h⟩ := h
  refine .shareAcked ⟨_, hy, rfl, rfl⟩ hj fun ⟨pub, hP, e⟩ => ?_
  obtain ⟨x, hx, hm⟩ := Output.presc_held hP
  exact of_decide_eq_true (h x hx _ hm) (e.trans (by rw [give_trueShare hP]))

def ackedBare (σ : St) : Bool := joinedB σ late && ([1, 2, 3].all (ackOff σ)) && fixesPass σ fun _ => false

def ackAt (σ : St) (j : ℕ) : Share Z :=
  (σ.net.findSome? fun y => match y.x.2 with
    | .obj p (.ack s _ z) => if y.x.1 = 3 ∧ p = j - 1 ∧ s = late then some z else none
    | _ => none).getD []

def readsAcks (σ : St) : Bool :=
  onDeal σ fun D => ([1, 2, 3].all fun j => decide (ackAt σ j = trueShare D j)) &&
    decide (keyFrom (ackAt σ) = trueVal D 0)

theorem encrypt_run : playK ctx (Faults.only .ackUnencrypted) acked State.init
    (fun σ => noLuckIn ctx σ && (ackedBare σ && readsAcks σ)) = true := by
  decide +kernel

end Leak

namespace Wit

open Gyre.Async.Leak Gyre.Async.Fallback

theorem shares_need_encrypt : ctx.Fails (Faults.only .ackUnencrypted) (ctx.SharesCounted Faults.none) ∧
    ctx.Fails (Faults.only .ackUnencrypted) (ctx.SharesTotal Faults.none) ∧
    ctx.Fails (Faults.only .ackUnencrypted) (ctx.KeyHidden Faults.none) := by
  have key : ∀ σ, (ackedBare σ && readsAcks σ) = true → ¬ ctx.SharesCounted Faults.none σ ∧
      ¬ ctx.SharesTotal Faults.none σ ∧ ¬ ctx.KeyHidden Faults.none σ := fun σ k => by
    simp only [ackedBare, Bool.and_eq_true, List.all_eq_true] at k
    have hJ := joinedB_sound k.1.1.1
    have hk : ∀ j ∈ [1, 2, 3], ctx.Knows Faults.none σ (.share late j) := fun j hj =>
      ackOff_sound (by revert j; decide) (k.1.1.2 j hj)
    refine ⟨fun hS => ?_, not_of_shares hJ hk⟩
    obtain ⟨acks, hf, -⟩ := hS late 1 hJ (by decide) (by decide) (hk 1 (by simp))
    cases fixesPass_sound k.1.2 hf
  exact ⟨fails_of_run good preFree encrypt_run fun σ k => (key σ k).1,
    fails_of_run good preFree encrypt_run fun σ k => (key σ k).2.1,
    fails_of_run good preFree encrypt_run fun σ k => (key σ k).2.2⟩

end Wit

end Gyre.Async
