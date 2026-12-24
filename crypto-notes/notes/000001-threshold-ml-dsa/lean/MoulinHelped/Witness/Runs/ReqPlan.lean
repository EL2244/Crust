import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.FlowStageDefs
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.KeyAlgProg
import MoulinHelped.Witness.Runs.KeyLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def sg0 (n : ℕ) : Moulin.Fp := sgTail n

def OnCurve (t : Task G) (x : Party G → Vals) (P : Vals → Prop) : Prop :=
  ∃ C : ℕ → Vals, (∀ i ∈ t.parties, x i = curve t.f C (G.point i)) ∧ P (C 0)

structure ZeroKeep (t : Task G) (own : Party G → OutputShares) : Prop where
  key : OnCurve t (fun i => own i .key) fun c => ∀ k, (c k).1 = 0
  qm : OnCurve t (fun i => own i .quotient) fun c => ∀ k, (c k).1 = 0
  bits : OnCurve t (fun i => own i .testBits) fun c => (c 0).1 = 1 ∧ (c 1).1 = 1
  om : OnCurve t (fun i => own i .seedCoin) fun _ => True
  mb : OnCurve t (fun i => own i .tieMask) fun _ => True
  guard : OnCurve t (fun i => own i .macKeys) fun _ => True
  test : OnCurve t (fun i => own i .tagTest) fun _ => True
  pad : ∑ j ∈ t.dealers.toFinset, own j .pad = 0
  wide : ∀ j ∈ t.parties, own j .wideMask = 0

def TagFits (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (j : Party G)
    (c4 c5 c6 c7 : ℕ → Vals) : Prop :=
  fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 4 j).2 = some c4 ∧
  fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 5 j).2 = some c5 ∧
  fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 6 j).2 = some c6 ∧
  fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 7 j).2 = some c7 ∧ wide (c7 0) = 0

def KeyGoes (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) : Prop :=
  ∃ c1 c3 c4 c5 c6 c7 : ℕ → Vals, ∀ j, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 j).2 = some c1 ∧
    (∃ oa, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 j).2 = some oa) ∧
    fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 j).2 = some c3 ∧
    KeyReq g t D₀ c1 c3 (heardAt g t S own (keyQ t D₀) 0 j).1 ∧ TagFits g t S own D₀ j c4 c5 c6 c7

def PassWalk : Prop := ∀ (G : Setup) (t : Task G) (o : Party G → PartyState G) (l : List (Broadcast G)) (i : Party G) (κ : PrepResult G),
  G.Ok → t.Ok → t.receivers = ∅ → t.slots = 0 → Find.Agree t o → Find.Replies t o l → after t i l = .done κ →
  ∃ r₂ out seen γ, l[2]? = some r₂ ∧ κ = t.plan.ended t out r₂ ∧
    (∀ n < t.plan.signs, (r₂.sum n).1 = Find.totals t o false n ^ 2 ∧ Find.totals t o false n ≠ 0) ∧
    walk (t.plan.program (signsOf r₂.sum) (candidateOf t r₂)) t.plan.start (squares t.plan r₂) (l.drop 3) = some (out, seen, γ) ∧
    Met (Find.totals t o) seen

def ZeroOut : Prop := ∀ (G : Setup) (t : Task G) (ρ : ℕ) (o : Party G → PartyState G) (l : List (Broadcast G)) (i : Party G) (κ : PrepResult G)
  (pad : Party G → Vals) (own : Party G → OutputShares), G.Ok → t = .keygen ρ → t.Ok → Find.Agree t o → Find.Replies t o l →
  after t i l = .done κ → (∀ n < 36616, seen (Find.totals t o) n = sg0 n) → ∑ j ∈ t.dealers.toFinset, pad j = 0 →
  (∀ j ∈ t.parties, own j = κ.out j (o j) + Pi.single .pad (pad j)) → ZeroKeep t own

def LateGoes : Prop := ∀ (G : Setup) (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G),
  G.Ok → t.Ok → t.receivers = ∅ → t.slots = 0 → S.Nonempty → (∀ rho c j k, g (Ora.a rho) c j k = 0) → ZeroKeep t own → KeyGoes g t S own D₀
end MoulinHelped.Witness
