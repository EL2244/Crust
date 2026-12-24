import SpongeEnd.End
import SpongeEnd.EndOneOracle
import SpongeEnd.EndT
import SpongeEnd.EndC
import SpongeEnd.Bin
import SpongeEnd.Light
import SpongeEnd.Tied
import SpongeProg.Top
import SpongeKem.Spread
import Sponge.FiveGames
import Sponge.FiveBrief
import MoulinBinary.End
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/--
info: Threshold.Moulin.On.carried (i : Bool) :
  Threshold.Processor.HoldsAll (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry (fun x => x = Threshold.Moulin.Entry.make)
    (Threshold.Moulin.On.shows Threshold.JCode.entry i)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.carried
/-- info: 'Threshold.Moulin.On.carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.carried

/--
info: Threshold.Moulin.On.asm_carried (i : Bool) :
  Threshold.Processor.HoldsAll (Threshold.Processor.moulin (fun x => Threshold.JCode.j_asm) i) (fun x => Threshold.JCode.j_asm) (fun x => True)
    (Threshold.Moulin.On.shows (fun x => Threshold.JCode.j_asm) i)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.asm_carried
/-- info: 'Threshold.Moulin.On.asm_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.asm_carried

/--
info: Threshold.Moulin.Perm.secure :
  Threshold.Moulin.Perm.Secure (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK Threshold.Moulin.OneOracle.dual
    Threshold.Moulin.Perm.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.secure
/-- info: 'Threshold.Moulin.Perm.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secure

/--
info: Threshold.Moulin.Perm.secureA :
  Threshold.Moulin.Perm.SecureA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    Threshold.Moulin.OneOracle.dual Threshold.Moulin.Perm.reductionA
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.secureA
/-- info: 'Threshold.Moulin.Perm.secureA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secureA

/--
info: Threshold.Moulin.Perm.priced :
  Threshold.Moulin.Perm.Priced (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK Threshold.Moulin.OneOracle.dual
    Threshold.Moulin.Perm.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.priced
/-- info: 'Threshold.Moulin.Perm.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.priced

/--
info: Threshold.Moulin.Perm.pricedA :
  Threshold.Moulin.Perm.PricedA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    Threshold.Moulin.OneOracle.dual Threshold.Moulin.Perm.reductionA
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.pricedA
/-- info: 'Threshold.Moulin.Perm.pricedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.pricedA

/--
info: Threshold.Moulin.Perm.OneOracle.secure (c : Bool) :
  Threshold.Moulin.Perm.Secure (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    (Threshold.Moulin.OneOracle.way c) Threshold.Moulin.Perm.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.OneOracle.secure
/-- info: 'Threshold.Moulin.Perm.OneOracle.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.OneOracle.secure

/--
info: Threshold.Moulin.Perm.OneOracle.secureA (c : Bool) :
  Threshold.Moulin.Perm.SecureA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    (Threshold.Moulin.OneOracle.way c) Threshold.Moulin.Perm.reductionA
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.OneOracle.secureA
/-- info: 'Threshold.Moulin.Perm.OneOracle.secureA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.OneOracle.secureA

/--
info: Threshold.Moulin.Perm.OneOracle.priced (c : Bool) :
  Threshold.Moulin.Perm.Priced (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    (Threshold.Moulin.OneOracle.way c) Threshold.Moulin.Perm.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.OneOracle.priced
/-- info: 'Threshold.Moulin.Perm.OneOracle.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.OneOracle.priced

/--
info: Threshold.Moulin.Perm.OneOracle.pricedA (c : Bool) :
  Threshold.Moulin.Perm.PricedA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    (Threshold.Moulin.OneOracle.way c) Threshold.Moulin.Perm.reductionA
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.OneOracle.pricedA
/-- info: 'Threshold.Moulin.Perm.OneOracle.pricedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.OneOracle.pricedA

/--
info: Threshold.Moulin.Perm.secureT :
  Threshold.Moulin.Perm.SecureT (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    Threshold.Moulin.OneOracle.dual Threshold.Moulin.Perm.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.secureT
/-- info: 'Threshold.Moulin.Perm.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secureT

/--
info: Threshold.Moulin.Perm.pricedT :
  Threshold.Moulin.Perm.PricedT (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    Threshold.Moulin.OneOracle.dual Threshold.Moulin.Perm.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.pricedT
/-- info: 'Threshold.Moulin.Perm.pricedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.pricedT

/--
info: Threshold.Moulin.Perm.OneOracle.secureT (c : Bool) :
  Threshold.Moulin.Perm.SecureT (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    (Threshold.Moulin.OneOracle.way c) Threshold.Moulin.Perm.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.OneOracle.secureT
/-- info: 'Threshold.Moulin.Perm.OneOracle.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.OneOracle.secureT

/--
info: Threshold.Moulin.Perm.OneOracle.pricedT (c : Bool) :
  Threshold.Moulin.Perm.PricedT (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Perm.moulinK
    (Threshold.Moulin.OneOracle.way c) Threshold.Moulin.Perm.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.OneOracle.pricedT
/-- info: 'Threshold.Moulin.Perm.OneOracle.pricedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.OneOracle.pricedT

/-- info: Threshold.Moulin.Perm.single : Threshold.Moulin.Perm.Single Threshold.Moulin.Perm.reductionC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.single
/-- info: 'Threshold.Moulin.Perm.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.single

/-- info: Threshold.Moulin.Perm.singleA : Threshold.Moulin.Perm.SingleA Threshold.Moulin.Perm.reductionCA -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.singleA
/-- info: 'Threshold.Moulin.Perm.singleA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.singleA

/--
info: Threshold.Moulin.Perm.carried (i : Bool) :
  Threshold.Processor.InPlaceOn (Threshold.Moulin.Perm.moulinK i) (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry
    (fun x => x = Threshold.Moulin.Entry.make) (Threshold.Moulin.Perm.showsOn i)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.carried
/-- info: 'Threshold.Moulin.Perm.carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.carried

/--
info: Threshold.Moulin.Perm.permutes (i : Bool) :
  Threshold.Processor.PermutesIn (Threshold.Moulin.Perm.moulinK i) (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry fun x =>
    x = Threshold.Moulin.Entry.make
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.permutes
/-- info: 'Threshold.Moulin.Perm.permutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.permutes

/--
info: Threshold.Moulin.Perm.few (O : Threshold.Lang.Oracle) (e : Threshold.Moulin.Entry) (ins : List Threshold.Bytes)
  (h : ∀ (v : Threshold.Bytes), v ∈ ins → List.length v ≤ 2 ^ 32 ∧ ∀ (z : Nat), z ∈ v → z < 256) :
  Threshold.Processor.Few (Threshold.Lang.trace O (Threshold.KCode.Ora.asking (Threshold.JCode.entry e)) ins)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.few
/-- info: 'Threshold.Moulin.Perm.few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.few

/-- info: Threshold.Moulin.Perm.tied : Threshold.Moulin.Perm.KemTied -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.tied
/-- info: 'Threshold.Moulin.Perm.tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.tied

/-- info: Threshold.Moulin.Perm.kem_inside : Threshold.Moulin.Perm.KemInside -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.kem_inside
/-- info: 'Threshold.Moulin.Perm.kem_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.kem_inside

/-- info: Threshold.Moulin.Perm.kem_back : Threshold.Moulin.Perm.KemBack -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.kem_back
/-- info: 'Threshold.Moulin.Perm.kem_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.kem_back

/-- info: Threshold.Moulin.Perm.hashes : Threshold.Moulin.Perm.Hashes -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.hashes
/-- info: 'Threshold.Moulin.Perm.hashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.hashes

/--
info: Threshold.Moulin.Perm.same_marks (e : Threshold.Moulin.Entry) (ins : List Threshold.Bytes) :
  Threshold.Lang.marks (Threshold.Sponge.Five.sponge Threshold.Sponge.keccakF) (Threshold.KCode.Ora.asking (Threshold.JCode.entry e)) ins =
    Threshold.Lang.marks Threshold.keccakOracle (Threshold.JCode.entry e) ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.same_marks
/-- info: 'Threshold.Moulin.Perm.same_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.same_marks

/--
info: Threshold.Moulin.Ora.refines_wiped (k : Threshold.Moulin.Ora.Kit) :
  ∃ Rep,
    Threshold.Moulin.Ora.Refines (fun e => Threshold.KCode.Ora.asking (Threshold.JCode.entry e)) Threshold.Moulin.fits Rep ∧
      ∀ (W : Threshold.Moulin.Num → Threshold.Moulin.Com) (U : E2E.Setup) (o : Threshold.Moulin.Spec.Ops) (P : Option Threshold.Moulin.Spec.SP)
        (s : Threshold.Lang.Store), Rep W U o P s → Threshold.Moulin.Wiped s ∧ Threshold.Moulin.Staged U P s
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Ora.refines_wiped
/-- info: 'Threshold.Moulin.Ora.refines_wiped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Ora.refines_wiped

/-- info: Threshold.Moulin.Perm.spread : Threshold.Moulin.Perm.SpreadAt (1 / 2 ^ 255) (1 / 2 ^ 364) -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Perm.spread
/-- info: 'Threshold.Moulin.Perm.spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.spread

/--
info: Threshold.Sponge.Five.indifferentiable (L : Nat) :
  Threshold.Sponge.Five.Indifferentiable (Threshold.Sponge.Five.capped L) (Threshold.Sponge.Five.Upto L) fun x N => Threshold.Sponge.term N
-/
#guard_msgs (whitespace := lax) in #check Threshold.Sponge.Five.indifferentiable
/-- info: 'Threshold.Sponge.Five.indifferentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Sponge.Five.indifferentiable

/-- info: Threshold.Sponge.Five.transfers (L : Nat) : Threshold.Sponge.Five.Transfers L -/
#guard_msgs (whitespace := lax) in #check Threshold.Sponge.Five.transfers
/-- info: 'Threshold.Sponge.Five.transfers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Sponge.Five.transfers

/-- info: Threshold.Sponge.Five.brief (L : Nat) : Threshold.Sponge.Five.Brief L -/
#guard_msgs (whitespace := lax) in #check Threshold.Sponge.Five.brief
/-- info: 'Threshold.Sponge.Five.brief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Sponge.Five.brief
