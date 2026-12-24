import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Kernel.Proof.TablesData
import Aggregate.Kernel.Proof.TablesPlan
/-! # The test on tables

If the kernel's tests pass on the data, each list whose tables 8 to 13 agree with the data passes the test on tables. -/
open Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Tables

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ.Slot.Each

noncomputable section

variable (S : StackData) (T : Tables.Tabs) (k : StackNums)

def StackData.ex := exOf S.exprs S.count
def StackNums.q10 := plan10 T.cells k.mc k.lmc k.cells k.lens
def StackNums.q11 := planCell T.cell T.beta k.cells k.top11 (move11 k.lm)
def StackNums.q12 := planCell T.cell Tables.Tabs.alpha k.cells k.top12 id

def StackNums.fits : Bool :=
  k.mc = T.mc && k.lmc = T.lmc && k.cells = 2 ^ T.lc && k.lm = T.lm && 4 ≤ T.lmc &&
    k.top11 = 2 ^ (T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8)) && k.top12 = 2 ^ (3 + T.le + 2 + 1)

def StackData.Meets (t : TT) (P : Plan) : Prop := codeOkD (S.dat t) = true ∧ Upto (S.dat t) P 8192

def StackData.Class (n : ℕ) : Prop :=
  (S.nums n).fits T = true ∧ lensOk T.cells (S.nums n).mc (S.nums n).lmc (S.nums n).lens = true ∧
    S.Meets (S.s10 n) ((S.nums n).q10 T) ∧ S.Meets (S.s11 n) ((S.nums n).q11 T) ∧ S.Meets (S.s12 n) ((S.nums n).q12 T)

def StackData.Tested : Prop :=
  Same eachCirc S.ex 8192 ∧ S.Meets S.s8 (plan8 S.ex) ∧ S.Meets S.s9 (plan9 S.ex) ∧ S.Meets S.s13 plan13 ∧
    S.Class tabs8 8 ∧ S.Class tabs10 10 ∧ S.Class tabs12 12

end

variable {S : StackData} {T : Tables.Tabs} {n : ℕ} {L : Terms} {ly : Lay}

theorem StackData.codes_ok (same : Same eachCirc S.ex 8192) (h8 : S.Meets S.s8 (plan8 S.ex))
    (h9 : S.Meets S.s9 (plan9 S.ex)) (h13 : S.Meets S.s13 plan13) (hc : S.Class T n) {cz : ℕ}
    (ha : stackAgrees (S.codes n) ly n L = true) (hz : cz ≤ ly.MU ∧ 18 ≤ ly.M) : listOk (wants T) ly n cz L = true := by
  obtain ⟨hf, hl, h10, h11, h12⟩ := hc
  simp only [StackNums.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩ := hf
  simp only [StackNums.q10, StackNums.q11, StackNums.q12, f1, f2, f3, f4, f6, f7] at hl h10 h11 h12
  simp only [stackAgrees, StackData.codes, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.all_cons,
    List.all_nil, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at ha
  obtain ⟨⟨⟨a, -⟩, c8, c9, c10, c11, c12, c13⟩, d⟩ := ha
  simp only [listOk, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
  exact ⟨⟨⟨⟨a, hz.1⟩, hz.2⟩, code_of (by decide) (by decide) h8.1 (gives8 _ same) h8.2 c8,
    code_of (by decide) (by decide) h9.1 (gives9 _ same) h9.2 c9,
    code_of (by decide) (by decide) h10.1 (gives10 T f5 hl) h10.2 c10,
    code_of (by decide) (by decide) h11.1 (givesCell T (fun _ => rfl) (.inl ⟨rfl, rfl, rfl, rfl⟩)) h11.2 c11,
    code_of (by decide) (by decide) h12.1 (givesCell T (fun _ => rfl) (.inr ⟨rfl, rfl, rfl, rfl⟩)) h12.2 c12,
    code_of (by decide) (by decide) h13.1 (gives13 _) h13.2 c13⟩, d⟩

def stackFits (byte : ℕ) : Bool :=
  match Mod.Fidelity.Tie.lays.lookup byte, Mod.Fidelity.All.circuitOf byte with
  | some ly, some x => (x.c.n = 8 || x.c.n = 10 || x.c.n = 12) &&
      decide (x.S.mu = ly.MU ∧ x.S.m = ly.M ∧ x.cz ≤ ly.MU ∧ 18 ≤ ly.M)
  | _, _ => false

theorem stack_fits : ∀ b ∈ End.bytes, stackFits b = true := by decide +kernel

theorem stack_passes (h : S.Tested) {byte : ℕ} (hb : byte ∈ End.bytes) {file : List UInt8} {x}
    (h1 : Mod.Fidelity.Tie.lays.lookup byte = some ly) (h2 : Mod.Fidelity.All.circuitOf byte = some x) (h3 : Tie.read file = some L)
    (h4 : stackAgrees (S.codes x.c.n) ly x.c.n L = true) :
    ∃ c ∈ Mod.pinnedClasses, End.stackTest (wants c.2) c.1.n byte file = true := by
  obtain ⟨same, h8, h9, h13, k8, k10, k12⟩ := h
  have s := stack_fits byte hb
  simp only [stackFits, h1, h2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s
  have fin : ∀ {T m}, x.c.n = m → S.Class T m → End.stackTest (wants T) m byte file = true := fun e k => by
    subst e
    simp only [End.stackTest, h1, h2, h3, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial, s.2.1⟩, s.2.2.1⟩, StackData.codes_ok same h8 h9 h13 k h4 s.2.2.2⟩
  rcases s.1 with (e | e) | e
  · exact ⟨(pins8, tabs8), by simp [Mod.pinnedClasses], fin e k8⟩
  · exact ⟨(pins10, tabs10), by simp [Mod.pinnedClasses], fin e k10⟩
  · exact ⟨(pins12, tabs12), by simp [Mod.pinnedClasses], fin e k12⟩

end Aggregate.Iop.Fidelity.Kernel
