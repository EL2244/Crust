import Coordinator.Ledger
import CoordinatorProg.LineCodeB
import CoordinatorProg.Sift
import MoulinProg.Refine
/-! The stores of the coordinator's code for batches. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
noncomputable section

/-- What the start has tested. -/
structure Fine (c : Lot) : Prop where
  ok : c.R.Ok ∧ c.R.pk ∧ c.hd.kind = .batch ∧ c.hd.kh = some c.x.key
  task : TaskOk c.hd
  sorted : c.R.places.Pairwise (· < ·)
structure BRep (c : Lot) (B : Ledger) (pub : Vec) : Prop where
  fine : Fine c
  size : pub.size = 2 ^ 19 ∧ Bnd pub 256
  round : rd pub 0 = B.round ∧ 1 ≤ B.round ∧ B.round ≤ 21 ∧ rd pub 1 = B.ok.toNat
  hd : Params c.R (c.R.S.headD 0) (slice pub 64 608) ∧ word pub 344 = 0 ∧ Has pub 544 (bytesOf B.rid)
  task : Has pub 1032 (encTask c.hd (some c.x.name)) ∧ word pub 1024 = (encTask c.hd (some c.x.name)).length ∧ word pub 1024 ≤ 6464
  key : Has pub 7552 (keyBytes c.x.key ++ head c.W c.d)
  ns : ∀ k, k < c.R.places.length → Has pub (16384 + 64 * k) (bytesOf (B.ns.getD k fun _ => 0))
  ths : ∀ n, n < 22 → Has pub (24576 + 64 * n) (bytesOf (B.ths n))
  w : W4 pub 63520 65536 B.w
  last : B.ok = true → B.round = 21
def Rep (_ : Ops) : Option (Lot × Ledger) → Bytes → Prop
  | some x, p => BRep x.1 x.2 p.toArray
  | none, p => p.length = 2 ^ 19 ∧ IsBytes p ∧ p.headD 0 = 0
/-- The head of place i, as l_head makes it. -/
structure HeadOf (c : Lot) (B : Ledger) (i : Place) (hd : Vec) : Prop where
  par : Params c.R i hd
  round : rd hd 9 = B.round ∧ word hd 280 = 0
  ids : Has hd 416 (bytesOf (c.nonce B i)) ∧ Has hd 480 (bytesOf B.rid) ∧ Has hd 544 (bytesOf (B.ths B.round))
def zeroKey : E2E.Vec := ⟨.replicate 3968 0, .replicate 1792 0⟩
structure YRep (o : Ops) (c : Lot) (B : Ledger) (Y : Rerun) (pub sec : Vec) : Prop where
  fine : Fine c
  size : 108800 ≤ pub.size ∧ 85672 ≤ sec.size ∧ Bnd pub 256 ∧ Bnd sec 256
  round : rd pub 0 = Y.tr.length + 2 ∧ Y.tr.length ≤ 15
  hdr : Hdr c.R Y.i (eng.ep c.R) (eng.es c.R) (eng.mx c.R) (slice pub 64 608) (pxOf pub) (sxOf sec)
  rho : Has pub 32 (rhoBytes c.x.key.ρ)
  ths : ∀ n, n < 22 → Has pub (1024 + 64 * n) (bytesOf (B.ths n))
  keys : Keys o c.R Y.i B.rid (Y.view o c B).s zeroKey (slice pub 64 608) (ksOf sec)
  om : Y.ω.1 = zeroOm.1 ∧ Y.ω.2.1 = zeroOm.2.1
  seeds : Y.seeds = tab (c.seedNo Y.i) (seedAt (ksOf sec))
  st : eng.St o c.R Y.i (Y.view o c B).s zeroKey c.x.key Y.tr (pxOf pub) (sxOf sec)
  text : Has (sxOf sec) (word pub 352) (Y.text o c B) ∧ word pub 8 = (Y.text o c B).length ∧ (Y.text o c B).length ≤ eng.mx c.R + 4096
def Run (o : Ops) : Option (Lot × Ledger × Rerun) → Store → Prop
  | some x, z => YRep o x.1 x.2.1 x.2.2 z.1.toArray z.2.toArray
  | none, z => z.1.headD 0 = 0
end
end Threshold.JPf.Ln
