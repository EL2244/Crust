import Refine.MoulinMajorityFull.Proof.BatchPlan
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.KeyRunOnStep
import Rust.MoulinMajorityFull.Types.Key
open Common MoulinMajority
open moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def makeShows (t : MoulinMajority.Task G) (i : Party G) : PreCommit G (Outputs Affine × List OpenedRelation × ℕ × Broadcast G) := do
  let P := t.plan
  let a (n : ℕ) := cell false n
  let (r, _) ← exchange { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 P.signs fun n => P.eval t i o (a n) ^ 2, toCoordinator := P.roundingMessage t i o } }
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
  let (out, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • a n) (candidateOf t r)) (if · then P.firstKeptMask else P.signs)
    ((List.range P.signs).map fun n => (([(a n, a n)], 0), (r.sum n).1)) 4 fun o => if t.attempts = 0 then {} else P.audit t i o r
  pure (out, seen, n, r)

omit X in
theorem makeShows_split (t : MoulinMajority.Task G) (i : Party G) :
    Batch.batchShows t i = (exchange { body := fun o => { deal := fun b => t.plan.entry t i o b } } : PreCommit G _) >>=
      fun _ => makeShows t i := by
  rfl

def DealtAt (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (x : dealt.Points) : Prop :=
  Check.Tab IsP x.kept.val (t.plan.count t true).1 (fun k => (t.plan.points t i o true k).1) ∧
  Check.Tab IsQ x.kept_q.val (t.plan.count t true).2 (fun k => (t.plan.points t i o true k).2) ∧
  if i ∈ t.dealers then Check.Tab IsP x.plain.val (t.plan.count t false).1 (fun k => (t.plan.points t i o false k).1) ∧
    Check.Tab IsQ x.plain_q.val (t.plan.count t false).2 (fun k => (t.plan.points t i o false k).2)
  else x.plain.val = []

def OutputsAt (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (out : Outputs Affine) (outs : key.Outputs) (pts : dealt.Points)
    (prog : program.Program) : Prop :=
  ∃ tf hf bf : ℕ → Moulin.Fp,
    dealt.Points.unmasked pts prog outs.tied ⦃ r => Fps r.val 4352 tf ⦄ ∧
    dealt.Points.unmasked pts prog outs.half ⦃ r => Fps r.val 128 hf ⦄ ∧
    dealt.Points.unmasked pts prog outs.bits ⦃ r => Fps r.val 2 bf ⦄ ∧
    (∀ k < 4352, t.plan.eval t i o (if k < 2816 then out.shared .key k else out.shared .quotient (k - 2816)) = tf k) ∧
    (∀ k < 128, t.plan.eval t i o (out.shared .key (2816 + k)) =
      intt (fun j : Fin 256 => hf (if j.val < 128 then j.val else 255 - j.val)) (.ofNat 256 k)) ∧
    (∀ k < 2, t.plan.eval t i o (out.shared .testBits k) = bf k) ∧
    (∀ k < 21, t.plan.eval t i o (out.shared .tieMask k) = (t.plan.points t i o true k).1) ∧
    (∀ l < 12, t.plan.eval t i o (out.shared .seedCoin l) = (t.plan.points t i o true (21 + l)).1) ∧
    (∀ l, 12 ≤ l → t.plan.eval t i o (out.shared .seedCoin l) = 0) ∧
    (∀ k, t.plan.eval t i o (out.shared .pad k) = 0) ∧ (∀ k, t.plan.eval t i o (out.shared .wideMask k) = 0)

structure ShowLaws (p : Role G S) (Rel : Self → S → Prop) (nOf : S → ℕ) (t : MoulinMajority.Task G) (i : Party G)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    : Prop extends ShowParty p Rel nOf t i Flight Out Shown where
  beside3 : ∀ s k (e : alloc.vec.Vec U8) (fs fs' : alloc.vec.Vec wire.Field) (dt' : alloc.vec.Vec (alloc.vec.Vec U8))
    (b : Message G), (∃ x, Rel x s) → k = 30984 → empty wire.Name.Dealt = ok fs → BesideFields k fs fs' →
      dt'.val = [e, alloc.vec.Vec.new U8] →
      _root_.Rust.bytes e.val = (if i ∈ t.dealers then MoulinMajority.pack [(false, k)] b.sum else []) → nOf s = 3 → Flight fs' dt' s b t.parties false false .other
  sums3 : ∀ k (fs fs' : alloc.vec.Vec wire.Field) ld s' y, empty wire.Name.Dealt = ok fs → BesideFields k fs fs' →
    k = 30984 → (∃ x, Rel x s') → Out fs' ld s' y → SumsAt ld k y.r
  sumsCut : ∀ k (fs fs' : alloc.vec.Vec wire.Field) ld s' y, empty wire.Name.Dealt = ok fs → BesideFields k fs fs' →
    k = 30984 → (∃ x, Rel x s') → Out fs' ld s' y → ∀ n, k ≤ n → (y.r.sum n).1 = 0
  head3 : ∀ b s l l' y s', exec X.toTables ((p.head b t.parties false false .other).run s).run l = (.ok (.ok (.done y, s')), l') →
    nOf s' = nOf s + 1 ∧ p.own s' = p.own s ∧ y.n + 2 = nOf s'
  after3 : ∀ s, (p.after t.parties false false).run s = pure ((), s)
  audit : ∀ (fs : alloc.vec.Vec wire.Field) ld s' y, (∃ x, Rel x s') → Out fs ld s' y → y.r.audited = ∅
  quiet : ∀ y σ, y.n + 2 = nOf σ → 4 ≤ nOf σ → nOf σ ≤ 17 → ∃ σ₁, (p.tail y).run σ = pure ((y.r, y.lst), σ₁) ∧
    (∀ z, Rel z σ → Rel z σ₁) ∧ nOf σ₁ = nOf σ ∧ ∀ z, Rel z σ → p.own σ₁ = p.own σ

end Refine.MoulinMajorityFull.Key
