import MoulinBinary.Lift
import MoulinBinary.ShownOf
import MoulinBinary.Wide
import MoulinBinary.Join
import MoulinBinary.JoinQ
import MoulinBinary.JoinSure
import MoulinBinary.JoinAsm
import MoulinBinary.Facts
import Moulin.Fits
import Moulin.Refuses
import MoulinBinary.Binaries
import MoulinBinary.Bin.MoulinX64Ok
import MoulinBinary.Bin.MoulinA64Ok
/-! The end theorems on machine code: x86-64 and AArch64 in one game. -/
namespace Threshold.Moulin.On
open Lang Processor
open Small (onStore Data Lowers wide_lowers lanedM held)

noncomputable def shows {ε : Type} (code : ε → Lang.Proc) : Bool → ε → Processor.Place → List Nat → Tr
  | false => MoulinX64.data.lift Small.X64.full fun e => MoulinX64.data.held MoulinX64.keeps MoulinX64.data.wide Small.srcMoulin (code e)
  | true => MoulinA64.data.lift Small.A64.view fun e => MoulinA64.data.held MoulinA64.keeps MoulinA64.data.wide Small.srcMoulin (code e)
theorem lowers (D : Data) : Lowers (D.cfg D.wide) := wide_lowers (D.cfg fun _ => none) lanedM
theorem sideX : MoulinX64.data.side MoulinX64.entries = true := by decide +kernel
theorem sideA : MoulinA64.data.side MoulinA64.entries = true := by decide +kernel
theorem held_of {ε : Type} {code : ε → Lang.Proc} {bare : ε → Prop} (he : ∀ e, code e ∈ Small.srcMoulin.E.map (·.2))
    (ho : ∀ e, onStore true (code e).body = true) (hb : ∀ e, (code e).head.name ∈ ["j_makee", "j_asm"] → bare e)
    (hc : ∀ e, (code e).entryChecked = true) : ∀ i, HoldsAll (moulin code i) code bare (shows code i)
  | false => held (D := MoulinX64.data) (lowers _) Small.MoulinSrc.ok MoulinX64.ok MoulinX64.kept MoulinX64.places MoulinX64.small he ho
      (ends_or MoulinX64.ending he hb) hc sideX (V := Small.X64.full) (.inl ⟨Small.X64.fast_eq, rfl⟩)
  | true => held (D := MoulinA64.data) (lowers _) Small.MoulinSrc.ok MoulinA64.ok MoulinA64.kept MoulinA64.places MoulinA64.small he ho
      (ends_or MoulinA64.ending he hb) hc sideA (V := Small.A64.view) (.inr ⟨Small.A64.fast_eq, rfl⟩)

/-- **Both binaries carry out the program and keep the store**, in constant time, and calling programs that keep their rules exist. -/
theorem carried (i : Bool) : HoldsAll (moulin JCode.entry i) JCode.entry (· = .make) (shows JCode.entry i) :=
  held_of entry_mem entry_store (fun e => by cases e <;> decide) JPf.entry_checked i
theorem asm_carried (i : Bool) :
    HoldsAll (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) (fun _ => True) (shows (fun _ => JCode.j_asm) i) :=
  held_of (fun _ => asm_mem) (fun _ => asm_store) (fun _ _ => trivial) (fun _ => asm_checked) i
/-- **All that a call shows is computed from public data.** -/
theorem shown (i : Bool) : ShownIn (moulin JCode.entry i) JCode.entry (· = .make) (shows JCode.entry i) :=
  shown_in (carried i).1 JPf.entry_checked
/-- **Security of the machine code.** -/
theorem secure : SecureOn (moulin JCode.entry) JCode.entry (reduce (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_on (fun i => (carried i).1) h.1 tidy
theorem secureQ : SecureOnQ (moulin JCode.entry) JCode.entry (reduceQ (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_onQ (fun i => (carried i).1) h.1 tidy
/-- **Reports and stored shares of the machine code are sound.** -/
theorem sure : SureOn (moulin JCode.entry) JCode.entry (reduceS (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => sure_on (fun i => (carried i).1) h.1 tidy
/-- **The chain joins.** -/
theorem joins : ∃ Rep, Refines JCode.entry fits Rep ∧ (∀ W U o P s, Rep W U o P s → Wiped s ∧ Staged U P s) ∧
    ∀ i, JoinedOn (moulin JCode.entry i) JCode.entry fits Rep :=
  refines.elim fun R h => ⟨R, h.1, h.2, fun i => joined (carried i).1 h.1⟩
theorem assembles (i : Bool) (inp msg : Bytes) (hb : IsBytes inp) :
    ∃ σ, Ran (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) ∧ (σ = [] ∨
      Gives keccakOracle (Fips.verify (inp.take 2592) msg σ) (some true) ∨ Gives keccakOracle (Fips.verify (inp.take 2592) msg σ) none) :=
  asm_ran (asm_carried i).1 inp msg hb
theorem refuses (i : Bool) (e : Entry) (he : e ∈ [Entry.keygen, .batch, .leave, .join]) (pub sec inp msg priv coins : Bytes)
    (hb : IsBytes inp ∧ IsBytes msg) (h : pub.getD 0 0 ≠ 0 ∨ priv.length ≠ (heads msg e).2 ∨ ∃ o ∈ (heads msg e).1, ¬ InRange msg o) :
    Ran (moulin JCode.entry i) JCode.entry e [pub, sec, inp, msg, priv, coins] (· = [.commit (pub, sec), .reply [] []]) :=
  have k := Moulin.refuses keccakOracle e he pub sec inp msg priv coins hb h
  ran_of (carried i).1 (fun z => by subst z; simp at he) k (by rw [k]; simp)
theorem hear_refuses (i : Bool) (pub sec inp msg priv coins : Bytes) (hb : IsBytes inp ∧ IsBytes msg)
    (h : msg.length ≠ 8813 ∨ priv.length ≠ 31424 ∨ ¬ InRange msg 8800 ∨ msg.getD 8810 0 ≤ msg.getD 8812 0 ∨ inp.take 64 ≠ msg.take 64) :
    Ran (moulin JCode.entry i) JCode.entry .hear [pub, sec, inp, msg, priv, coins] (· = [.commit (pub, sec), .reply [] []]) :=
  have k := Moulin.hear_refuses keccakOracle pub sec inp msg priv coins hb h
  ran_of (carried i).1 nofun k (by rw [k]; simp)

end Threshold.Moulin.On
