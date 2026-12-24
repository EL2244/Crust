import Moulin.End
import Moulin.EndQ
import Moulin.EndT
import Moulin.EndTQ
import Moulin.EndH
import Moulin.Hits
import MoulinProg.SJoined
import MoulinProg.OAsm
import MoulinProg.Timing
import Moulin.Blank
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/-- info: Threshold.Moulin.secure : Threshold.Moulin.Secure Threshold.JCode.entry Threshold.Moulin.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.secure
/-- info: 'Threshold.Moulin.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.secure

/-- info: Threshold.Moulin.secureQ : Threshold.Moulin.SecureQ Threshold.JCode.entry Threshold.Moulin.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.secureQ
/-- info: 'Threshold.Moulin.secureQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.secureQ

/-- info: Threshold.Moulin.secureT : Threshold.Moulin.SecureT Threshold.JCode.entry Threshold.Moulin.reductionT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.secureT
/-- info: 'Threshold.Moulin.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.secureT

/-- info: Threshold.Moulin.secureTQ : Threshold.Moulin.SecureTQ Threshold.JCode.entry Threshold.Moulin.reductionTQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.secureTQ
/-- info: 'Threshold.Moulin.secureTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.secureTQ

/-- info: Threshold.Moulin.sure : Threshold.Moulin.Sure Threshold.JCode.entry Threshold.Moulin.reductionS -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.sure
/-- info: 'Threshold.Moulin.sure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.sure

/-- info: Threshold.Moulin.hidden : Threshold.Moulin.Hidden Threshold.JCode.entry Threshold.Moulin.reductionH -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.hidden
/-- info: 'Threshold.Moulin.hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.hidden

/--
info: Threshold.Moulin.hits {σ : Type} (W : Threshold.Moulin.Num → Threshold.Moulin.Com) (w : Threshold.Moulin.World σ)
  (hW : ∀ (d : Threshold.Moulin.Num), (W d).Fit) (hc : ∀ (P : Threshold.Moulin.Proc σ), P ∈ w.procs → P.said <+: P.calls)
  (h : Threshold.Moulin.World.NoGood W w) :
  ∃ d L,
    Threshold.Moulin.Quorum W d L ∧
      ∀ (i : Nat),
        i ∈ L →
          Threshold.Moulin.Honest W (d, i) →
            ∃ P,
              P ∈ w.procs ∧
                ∃ P',
                  P' ∈ w.procs ∧ P.who = (d, i) ∧ P'.who = (d, i) ∧ P.task.coins = P'.task.coins ∧ P.calls ≠ P'.calls
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.hits
/-- info: 'Threshold.Moulin.hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.hits

/--
info: Threshold.Moulin.said_kept {Q σ : Type} (m : Threshold.Moulin.Machine Q σ) (W : Threshold.Moulin.Num → Threshold.Moulin.Com)
  (w : Threshold.Moulin.World σ) (hp : ∀ (P : Threshold.Moulin.Proc σ), P ∈ w.procs → P.said <+: P.calls) (c : Threshold.Moulin.Cmd Q) :
  Threshold.LazyTools.Rets (fun r => ∀ (P : Threshold.Moulin.Proc σ), P ∈ r.snd.procs → P.said <+: P.calls) (Threshold.Moulin.step m W w c)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.said_kept
/-- info: 'Threshold.Moulin.said_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.said_kept

/--
info: Threshold.Moulin.refines :
  ∃ Rep,
    Threshold.Moulin.Refines Threshold.JCode.entry Threshold.Moulin.fits Rep ∧
      ∀ (W : Threshold.Moulin.Num → Threshold.Moulin.Com) (U : E2E.Setup) (o : Threshold.Moulin.Spec.Ops) (P : Option Threshold.Moulin.Spec.SP)
        (s : Threshold.Lang.Store), Rep W U o P s → Threshold.Moulin.Wiped s ∧ Threshold.Moulin.Staged U P s
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.refines
/-- info: 'Threshold.Moulin.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.refines

/-- info: Threshold.Moulin.tied_all (O : Threshold.Lang.Oracle) : Threshold.Moulin.Spec.Tied O (Threshold.Moulin.opsAt O) -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.tied_all
/-- info: 'Threshold.Moulin.tied_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.tied_all

/--
info: Threshold.Moulin.fits_exists (U : E2E.Setup) (t : E2E.Head) (ok : (U.par t).Ok) :
  ∃ a b, a < 2 ^ 31 ∧ b < 2 ^ 31 ∧ Threshold.Moulin.fits U t a b
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.fits_exists
/-- info: 'Threshold.Moulin.fits_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.fits_exists

/--
info: Threshold.JPf.asm_valid (O : Threshold.Lang.Oracle) (pub sec inp msg priv coins : Threshold.Bytes) (hb : Threshold.IsBytes inp) :
  ∃ σ,
    Threshold.Lang.marks O Threshold.JCode.j_asm [pub, sec, inp, msg, priv, coins] = [Threshold.Ev.reply σ []] ∧
      (σ = [] ∨
        Threshold.Gives O (Threshold.Fips.verify (List.take 1952 inp) msg σ) (some true) ∨
          Threshold.Gives O (Threshold.Fips.verify (List.take 1952 inp) msg σ) none)
-/
#guard_msgs (whitespace := lax) in #check Threshold.JPf.asm_valid
/-- info: 'Threshold.JPf.asm_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.JPf.asm_valid

/--
info: Threshold.MoulinProg.linked (O : Threshold.Lang.Oracle) (e : Threshold.Moulin.Entry) (ins : List Threshold.Bytes) :
  Threshold.Lang.trace O (Threshold.JCode.entry e).link ins =
    Threshold.Lang.expand (Threshold.Lang.trace Threshold.keccakOracle (Threshold.JCode.entry e) ins)
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.linked
/-- info: 'Threshold.MoulinProg.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.linked

/--
info: Threshold.MoulinProg.linked_asm (O : Threshold.Lang.Oracle) (ins : List Threshold.Bytes) :
  Threshold.Lang.trace O Threshold.JCode.j_asm.link ins =
    Threshold.Lang.expand (Threshold.Lang.trace Threshold.keccakOracle Threshold.JCode.j_asm ins)
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.linked_asm
/-- info: 'Threshold.MoulinProg.linked_asm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.linked_asm

/--
info: Threshold.MoulinProg.shipped :
  Threshold.JCode.shipped = List.map (fun e => (Threshold.JCode.entry e).link) Threshold.JCode.entries ++ [Threshold.JCode.j_asm.link]
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.shipped
/-- info: 'Threshold.MoulinProg.shipped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.MoulinProg.shipped

/-- info: Threshold.MoulinProg.printable : Except.isOk (Threshold.Lang.Program.check Threshold.JCode.shipped) = true -/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.printable
/-- info: 'Threshold.MoulinProg.printable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.printable

/-- info: Threshold.MoulinProg.shipped_checked : (Threshold.JCode.shipped.all fun x => x.entryChecked) = true -/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.shipped_checked
/-- info: 'Threshold.MoulinProg.shipped_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.shipped_checked

/--
info: Threshold.MoulinProg.widths (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped) (ins : List Threshold.Bytes)
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b) :
  Threshold.Lang.trace O p.tight ins = Threshold.Lang.trace O p ins ∧
    ∀ (e : Threshold.Ev Threshold.Lang.Store), e ∈ Threshold.Lang.trace O p ins → e.Words
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.widths
/-- info: 'Threshold.MoulinProg.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.widths

/--
info: Threshold.MoulinProg.loud (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped) :
  p.loud.entryChecked = true ∧
    ∀ (O : Threshold.Lang.Oracle) (ins : List Threshold.Bytes), Threshold.Lang.marks O p.loud ins = Threshold.Lang.marks O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.loud
/-- info: 'Threshold.MoulinProg.loud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.loud

/--
info: Threshold.MoulinProg.references (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped)
  (ins : List Threshold.Bytes) : Threshold.Lang.heapTrace O p ins = Threshold.Lang.trace O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.references
/-- info: 'Threshold.MoulinProg.references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.references

/--
info: Threshold.MoulinProg.printed (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped) (ins : List Threshold.Bytes)
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins) : Threshold.Lang.C.events O p ins = Threshold.Lang.marks O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.printed
/-- info: 'Threshold.MoulinProg.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.printed

/--
info: Threshold.MoulinProg.printed_rust (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped)
  (ins : List Threshold.Bytes) (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins) : Threshold.Lang.Rust.events O p ins = Threshold.Lang.marks O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.printed_rust
/-- info: 'Threshold.MoulinProg.printed_rust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.printed_rust

/--
info: Threshold.MoulinProg.printed_time (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped)
  (pub inp msg sec sec' priv priv' coins coins' : Threshold.Bytes)
  (hl :
    List.length sec = List.length sec' ∧ List.length priv = List.length priv' ∧ List.length coins = List.length coins')
  (ins ins' : List Threshold.Bytes) (e : ins = [pub, sec, inp, msg, priv, coins])
  (e' : ins' = [pub, sec', inp, msg, priv', coins'])
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins ++ ins' → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins ∧ ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins')
  (h :
    List.map Threshold.MoulinProg.outside (Threshold.Lang.marks O p ins) =
      List.map Threshold.MoulinProg.outside (Threshold.Lang.marks O p ins')) :
  List.map Threshold.MoulinProg.outside (Threshold.Lang.C.timed O p ins) =
    List.map Threshold.MoulinProg.outside (Threshold.Lang.C.timed O p ins')
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.printed_time
/-- info: 'Threshold.MoulinProg.printed_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.printed_time

/--
info: Threshold.MoulinProg.printed_time_rust (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped)
  (pub inp msg sec sec' priv priv' coins coins' : Threshold.Bytes)
  (hl :
    List.length sec = List.length sec' ∧ List.length priv = List.length priv' ∧ List.length coins = List.length coins')
  (ins ins' : List Threshold.Bytes) (e : ins = [pub, sec, inp, msg, priv, coins])
  (e' : ins' = [pub, sec', inp, msg, priv', coins'])
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins ++ ins' → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins ∧ ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins')
  (h :
    List.map Threshold.MoulinProg.outside (Threshold.Lang.marks O p ins) =
      List.map Threshold.MoulinProg.outside (Threshold.Lang.marks O p ins')) :
  List.map Threshold.MoulinProg.outside (Threshold.Lang.Rust.timed O p ins) =
    List.map Threshold.MoulinProg.outside (Threshold.Lang.Rust.timed O p ins')
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.printed_time_rust
/-- info: 'Threshold.MoulinProg.printed_time_rust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.printed_time_rust

/--
info: Threshold.MoulinProg.names_match (P : Threshold.Lang.Program) (h : Threshold.Lang.Program.check Threshold.JCode.shipped = Except.ok P) :
  Threshold.Lang.C.Names P
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.names_match
/-- info: 'Threshold.MoulinProg.names_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.names_match

/--
info: Threshold.MoulinProg.names_match_rust (P : Threshold.Lang.Program) (h : Threshold.Lang.Program.check Threshold.JCode.shipped = Except.ok P) :
  Threshold.Lang.Rust.NamesMatch P
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.names_match_rust
/-- info: 'Threshold.MoulinProg.names_match_rust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.names_match_rust

/--
info: Threshold.MoulinProg.apart (e : Threshold.Moulin.Entry) :
  Threshold.KemApart.apart (Threshold.JCode.entry e).body = true ∧ Threshold.KemApart.apart Threshold.JCode.j_asm.body = true
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.apart
/-- info: 'Threshold.MoulinProg.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.apart

/--
info: Threshold.MoulinProg.printed_marks (O : Threshold.Lang.Oracle) (e : Threshold.Moulin.Entry) (ins : List Threshold.Bytes)
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.marks Threshold.keccakOracle (Threshold.JCode.entry e) ins) :
  Threshold.Lang.C.events O (Threshold.JCode.entry e).link ins = Threshold.Lang.marks Threshold.keccakOracle (Threshold.JCode.entry e) ins ∧
    Threshold.Lang.Rust.events O (Threshold.JCode.entry e).link ins = Threshold.Lang.marks Threshold.keccakOracle (Threshold.JCode.entry e) ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.printed_marks
/-- info: 'Threshold.MoulinProg.printed_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.printed_marks

/-- info: Threshold.MoulinProg.simulated (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shipped) : Threshold.MoulinProg.Simulated p -/
#guard_msgs (whitespace := lax) in #check Threshold.MoulinProg.simulated
/-- info: 'Threshold.MoulinProg.simulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.MoulinProg.simulated

/--
info: Threshold.JPf.entry_closes (e : Threshold.Moulin.Entry) :
  e ≠ Threshold.Moulin.Entry.make → Threshold.JPf.closes 200 true (Threshold.JPf.flat (Threshold.JCode.entry e).body) = true
-/
#guard_msgs (whitespace := lax) in #check Threshold.JPf.entry_closes
/-- info: 'Threshold.JPf.entry_closes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.JPf.entry_closes

/--
info: Threshold.Moulin.tilt {X Z : Type} [DecidableEq X] [DecidableEq Z] {R : Skel.Q.Reg X Z} {uZ : List Z} (hZ : Skel.Q.Full uZ)
  (D D' : X → Skel.Dist Z) (hD : ∀ (x : X), (D x).mass = 1 ∧ (D' x).mass = 1) {ε η : Rat} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16)
  (hη : 0 < η) (h : ∀ (x : X) (z : Z), (D' x).pmf z ≤ (1 + ε) * (D x).pmf z ∧ (1 - ε) * (D x).pmf z ≤ (D' x).pmf z)
  {zs : List X} (hn : zs.Nodup) (hp : ∀ (x : X), x ∈ R.pts → x ∈ zs) (T : Skel.Q.QP R X Z Bool) (c : Skel.Q.Cov zs T)
  {n : Nat} (hT : Skel.Q.QP.Budget (fun x => 1) 1 T n) :
  ((Skel.prodF D (fun x => R.y0) zs).E fun t => Skel.Q.ev t Skel.ind T R.v0) ≤
    ((1 + η) * (Skel.prodF D' (fun x => R.y0) zs).E fun t => Skel.Q.ev t Skel.ind T R.v0) + (1 + η⁻¹) * (2 * ↑n * ε) ^ 2
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.tilt
/-- info: 'Threshold.Moulin.tilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.tilt

/--
info: Threshold.Moulin.blank_refused (O : Threshold.Lang.Oracle) (o : Threshold.Moulin.Spec.Ops) (T : Threshold.Moulin.Spec.Tied O o) :
  Threshold.Moulin.OnBlank fun e ins => Threshold.Moulin.Mute (Threshold.Lang.marks O (Threshold.JCode.entry e) ins)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.blank_refused
/-- info: 'Threshold.Moulin.blank_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.blank_refused
/-- info: 'Threshold.Moulin.blank_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.blank_checks
