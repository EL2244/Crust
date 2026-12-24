import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def Awaits (s : OnState G) (c : ℕ) (key : KeyInfo) : Prop := ∃ l e a k', s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧
  s.1.2.2.2.runs[e]? = some a ∧ a.wait = some k' ∧ Reports key k'

def Numbered (z : GameState G) (key : KeyInfo) : Prop := (∃ x ∈ z.1.committed[key.runNo]?, x.1.1 matches .keygen _) ∧
  key.keyNo = (z.1.committed.take key.runNo).countP (·.1.1 matches .keygen _)
def Rooted (z : GameState G) (key : KeyInfo) : Prop :=
  ∃ y ∈ z.2.stored, Numbered z y.2.1 ∧ y.2.1.keyNo = key.keyNo ∧ y.2.1.rho = key.rho ∧ y.2.1.t = key.t
def StoresOnly {γ : Type} (P : KeyInfo → Prop) : PostCommit G γ → Prop
  | .ask x k => (∀ key sh, x = .store key sh → P key) ∧ ∀ y, StoresOnly P (k y)
  | .send _ k => ∀ r l, StoresOnly P (k r l)
  | _ => True
def CoreMade (z : GameState G) : Prop := (∀ y ∈ z.2.stored, Rooted z y.2.1) ∧
  (∀ a ∈ z.1.runs, ∀ S key ρ, a.transcript.task = .reshare S key ρ → Rooted z key) ∧
  ∀ a ∈ z.2.runs, ∀ k ∈ a.wait, ∀ r l, StoresOnly (fun key => Numbered z key ∨ Rooted z key) (k r l)
def KeysMade (s : OnState G) : Prop := CoreMade s.1.2.2 ∧ ∀ x ∈ s.1.1.stored, Rooted s.1.2.2 x.2.2.1
end Refine.MoulinMajorityFull
