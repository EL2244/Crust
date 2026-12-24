import MoulinBinary.End
import MoulinBinary.EndX
import MoulinBinary.EndTQ
import MoulinBinary.EndN
import MoulinBinary.EndA
import MoulinBinary.EndL
import MoulinBinary.EndP
import MoulinBinary.EndW
import MoulinBinary.Blank
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/--
info: Threshold.Moulin.On.secure :
  Threshold.Moulin.SecureOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduce (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.secure
/-- info: 'Threshold.Moulin.On.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.secure

/--
info: Threshold.Moulin.On.secureQ :
  Threshold.Moulin.SecureOnQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.secureQ
/-- info: 'Threshold.Moulin.On.secureQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.secureQ

/--
info: Threshold.Moulin.On.sure :
  Threshold.Moulin.SureOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceS (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.sure
/-- info: 'Threshold.Moulin.On.sure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.sure

/--
info: Threshold.Moulin.On.hidden :
  Threshold.Moulin.HiddenOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceH (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.hidden
/-- info: 'Threshold.Moulin.On.hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.hidden

/--
info: Threshold.Moulin.On.heard :
  Threshold.Moulin.HeardOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceN (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.heard
/-- info: 'Threshold.Moulin.On.heard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.heard

/--
info: Threshold.Moulin.On.aligned :
  Threshold.Moulin.AlignedOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceA (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.aligned
/-- info: 'Threshold.Moulin.On.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.aligned

/--
info: Threshold.Moulin.On.locked :
  Threshold.Moulin.LockedOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceL (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.locked
/-- info: 'Threshold.Moulin.On.locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.locked

/--
info: Threshold.Moulin.On.parted :
  Threshold.Moulin.PartedOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceP (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.parted
/-- info: 'Threshold.Moulin.On.parted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.parted

/--
info: Threshold.Moulin.On.secureT :
  Threshold.Moulin.SecureOnT (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceT (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.secureT
/-- info: 'Threshold.Moulin.On.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.secureT

/--
info: Threshold.Moulin.On.secureTQ :
  Threshold.Moulin.SecureOnTQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceTQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.secureTQ
/-- info: 'Threshold.Moulin.On.secureTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.secureTQ

/--
info: Threshold.Moulin.On.shown (i : Bool) :
  Threshold.Processor.ShownIn (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry (fun x => x = Threshold.Moulin.Entry.make)
    (Threshold.Moulin.On.shows Threshold.JCode.entry i)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.shown
/-- info: 'Threshold.Moulin.On.shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.shown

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
info: Threshold.Moulin.On.priced :
  Threshold.Moulin.PricedOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduce (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.priced
/-- info: 'Threshold.Moulin.On.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.priced

/--
info: Threshold.Moulin.On.pricedQ :
  Threshold.Moulin.PricedOnQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.pricedQ
/-- info: 'Threshold.Moulin.On.pricedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.pricedQ

/--
info: Threshold.Moulin.On.joins :
  ∃ Rep,
    Threshold.Moulin.Refines Threshold.JCode.entry Threshold.Moulin.fits Rep ∧
      (∀ (W : Threshold.Moulin.Num → Threshold.Moulin.Com) (U : E2E.Setup) (o : Threshold.Moulin.Spec.Ops) (P : Option Threshold.Moulin.Spec.SP)
          (s : Threshold.Lang.Store), Rep W U o P s → Threshold.Moulin.Wiped s ∧ Threshold.Moulin.Staged U P s) ∧
        ∀ (i : Bool), Threshold.Moulin.JoinedOn (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry Threshold.Moulin.fits Rep
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.joins
/-- info: 'Threshold.Moulin.On.joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.joins

/--
info: Threshold.Moulin.On.refuses (i : Bool) (e : Threshold.Moulin.Entry)
  (he : e ∈ [Threshold.Moulin.Entry.keygen, Threshold.Moulin.Entry.batch, Threshold.Moulin.Entry.leave, Threshold.Moulin.Entry.join])
  (pub sec inp msg priv coins : Threshold.Bytes) (hb : Threshold.IsBytes inp ∧ Threshold.IsBytes msg)
  (h :
    List.getD pub 0 0 ≠ 0 ∨
      List.length priv ≠ (Threshold.Moulin.heads msg e).snd ∨
        ∃ o, o ∈ (Threshold.Moulin.heads msg e).fst ∧ ¬Threshold.Moulin.InRange msg o) :
  Threshold.Moulin.Ran (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry e [pub, sec, inp, msg, priv, coins] fun x =>
    x = [Threshold.Ev.commit (pub, sec), Threshold.Ev.reply [] []]
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.refuses
/-- info: 'Threshold.Moulin.On.refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.refuses

/--
info: Threshold.Moulin.On.hear_refuses (i : Bool) (pub sec inp msg priv coins : Threshold.Bytes)
  (hb : Threshold.IsBytes inp ∧ Threshold.IsBytes msg)
  (h :
    List.length msg ≠ 8813 ∨
      List.length priv ≠ 31424 ∨
        ¬Threshold.Moulin.InRange msg 8800 ∨
          List.getD msg 8810 0 ≤ List.getD msg 8812 0 ∨ List.take 64 inp ≠ List.take 64 msg) :
  Threshold.Moulin.Ran (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry Threshold.Moulin.Entry.hear
    [pub, sec, inp, msg, priv, coins] fun x => x = [Threshold.Ev.commit (pub, sec), Threshold.Ev.reply [] []]
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.hear_refuses
/-- info: 'Threshold.Moulin.On.hear_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.hear_refuses

/--
info: Threshold.Moulin.On.assembles (i : Bool) (inp msg : Threshold.Bytes) (hb : Threshold.IsBytes inp) :
  ∃ σ,
    (Threshold.Moulin.Ran (Threshold.Processor.moulin (fun x => Threshold.JCode.j_asm) i) (fun x => Threshold.JCode.j_asm) ()
        [[], [], inp, msg, [], []] fun x => x = [Threshold.Ev.reply σ []]) ∧
      (σ = [] ∨
        Threshold.Gives Threshold.keccakOracle (Threshold.Fips.verify (List.take 2592 inp) msg σ) (some true) ∨
          Threshold.Gives Threshold.keccakOracle (Threshold.Fips.verify (List.take 2592 inp) msg σ) none)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.assembles
/-- info: 'Threshold.Moulin.On.assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.assembles

/--
info: Threshold.Moulin.On.blank_refused (i : Bool) :
  Threshold.Moulin.OnBlank fun e ins =>
    Threshold.Moulin.Ran (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry e ins Threshold.Moulin.Mute
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.blank_refused
/-- info: 'Threshold.Moulin.On.blank_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.blank_refused
