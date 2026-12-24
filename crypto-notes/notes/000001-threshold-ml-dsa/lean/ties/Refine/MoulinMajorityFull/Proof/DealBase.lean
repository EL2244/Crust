import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LinkKeys
open Common Moulin MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure DealIs (d : engine.deal.Deal) (t : MoulinMajority.Task G) (b : Bool) : Prop where
  (kept : d.kept = b)
  (side : d.«to» = if b then (if t.receivers = ∅ then Side.Old else Side.New) else Side.Dealers)
  (counts : d.counts.val.map (·.val) = [(t.plan.count t b).1, (t.plan.count t b).2])

def DealsAre (ds : dealt.Deals) (t : MoulinMajority.Task G) : Prop :=
  ∃ d0 d1 : engine.deal.Deal, ds.val = [d0, d1] ∧ DealIs d0 t false ∧ DealIs d1 t true

def dealMore (b h : Bool) : List Bytes := [text (if b then "kept" else "plain"), le 8 (modulus h)]

def DealKeys (H : Here G) (b : Bool) : Prop := ∀ j ∈ H.l.task.partners H.l.party, ∀ u ∈ [Use.point b, Use.deal b],
  ∀ n : Fin (2 ^ 21), let w := if u = .point b then "point" else "deal"
  (H.own.streams j).1 u n = (((runStream H.l.task H.runs H.l.party w H.l.party j (dealMore b false)).draw Moulin.P n : Fp),
      ((runStream H.l.task H.runs H.l.party w H.l.party j (dealMore b true)).draw q n : Fq)) ∧
  (H.own.streams j).2 u n = (((runStream H.l.task H.runs H.l.party w j H.l.party (dealMore b false)).draw Moulin.P n : Fp),
      ((runStream H.l.task H.runs H.l.party w j H.l.party (dealMore b true)).draw q n : Fq))

def DealUnspent (H : Here G) (b : Bool) : Prop := ∀ j ∈ H.l.task.partners H.l.party, ∀ w ∈ ["point", "deal"], ∀ h : Bool,
  let count := Check.ceilDiv (if h then (H.l.task.plan.count H.l.task b).2 else (H.l.task.plan.count H.l.task b).1) H.l.task.width
  (runStream H.l.task H.runs H.l.party w H.l.party j (dealMore b h)).Unspent' (modulus h) 0 count ∧
  (runStream H.l.task H.runs H.l.party w j H.l.party (dealMore b h)).Unspent' (modulus h) 0 count

def dealBody (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Message G := { deal := fun b => t.plan.entry t i o b }

def dealCount (t : MoulinMajority.Task G) (b : Bool) (m : ℕ) : ℕ := if m = Moulin.P then (t.plan.count t b).1 else (t.plan.count t b).2

end Refine.MoulinMajorityFull
