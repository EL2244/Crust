import Aggregate.High.Statement.Circuit
import Aggregate.Kernel.Proof.Follows.RingRecorder
import Aggregate.Kernel.Proof.Run
import Aggregate.Kernel.Proof.TablesPass
import Aggregate.RingForm.Statement.Pinned
/-! # The three tests from their parts, for the two forms on the ring digest -/
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ.Slot.Each

variable {S : StackData} {D : Dat} {b : ℕ} {x : All.Circuit} {nP nG nL w u n : ℕ}

/-- The rows of the recording stand in each list that agrees with the data. -/
def Stands (D : Dat) (s : Sh Q) : Prop := ∀ L, D.agrees L = true → check valQ L D.ly D.cert s = true

theorem of_run {α : Type} {p q : M Q α} {a} (hok : D.ok = true) (s : @Sim Q (D.chkK nmul).ck α p q)
    (h : Ev q (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n)) : (p {}).1 = a ∧ Stands D (p {}).2 := by
  have h' : q {} = (a, stt [] nP nG nL w u n) := h.eq
  letI := (D.chkK nmul).ck
  obtain ⟨v, c, o⟩ := s.step {} {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (by rw [h']; rfl)
  rw [h'] at v c
  exact ⟨v, fun L ha => rows_sound D nmul L _ nmul_pack hok ha ⟨o.bad, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩ c.1⟩

theorem ring_of_run {a} (hok : D.ok = true) (hx : RingForm.Rec.circuitOf b = some x)
    (h : Ev (@Ring.whole Q iA iM (D.chkK nmul).ck fops flimb x) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n))
    (hf : (Built.shortLog a.2 && Nat.ble a.1.length 4) = true) (h0 : okAt a.1 0 = true) (h1 : okAt a.1 1 = true)
    (h2 : okAt a.1 2 = true) (h3 : okAt a.1 3 = true) :
    Stands D (RingForm.Rec.recording ops Q.limb b) ∧ RingForm.Rec.small b = true := by
  have e : @RingForm.Rec.whole Q ⟨fAdd⟩ ⟨fMul⟩ fops flimb x = RingForm.Rec.whole ops Q.limb x := by
    rw [fAdd_fun, fMul_fun, fops_eq, flimb_fun]
  obtain ⟨v, t⟩ := of_run hok (@sim_Ring_whole Q ⟨fAdd⟩ ⟨fMul⟩ (D.chkK nmul).ck fops flimb x) h
  rw [e] at v t
  refine ⟨by rw [RingForm.Rec.recording, hx, Option.elim_some]; exact t, ?_⟩
  simp only [RingForm.Rec.small, hx, v, Bool.and_eq_true, Nat.ble_eq] at hf ⊢
  refine ⟨hf.1, List.all_eq_true.2 fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have : okAt a.1 i = true := by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [h0, h1, h2, h3]
  simpa only [okAt, List.getElem?_eq_getElem hi, Option.all_some, innerOk] using this

/-- The test on sizes near category 3, on the value of a run. -/
def nearOk (a : High.Rec.Held Q (Top.Leaves Q (Out Q) × Lc Q × List (Lc Q) × Tr Q) × Tr Q) : Bool :=
  let os := a.1.left.rest.1.opened ++ a.1.left.rest.1.rest.opened
  Built.shortLog a.2 && Built.shortPath a.1.hashed [] && Built.shortLog a.1.left.rest.2.2.2 && decide (os.length ≤ 512) &&
    os.all fun o => Built.shortPath o.row o.kids

theorem near_of_run {a} (hok : D.ok = true) (hx : High.Rec.circuitOf b = some x)
    (h : Ev (@Near.whole Q iA iM (D.chkK nmul).ck fops flimb x) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n))
    (hf : nearOk a = true) : Stands D (High.Rec.recording ops Q.limb b) ∧ High.Rec.small b = true := by
  have e : @High.Rec.whole Q ⟨fAdd⟩ ⟨fMul⟩ fops flimb x = High.Rec.whole ops Q.limb x := by
    rw [fAdd_fun, fMul_fun, fops_eq, flimb_fun]
  obtain ⟨v, t⟩ := of_run hok (@sim_Near_whole Q ⟨fAdd⟩ ⟨fMul⟩ (D.chkK nmul).ck fops flimb x) h
  rw [e] at v t
  exact ⟨by rw [High.Rec.recording, hx, Option.elim_some]; exact t,
    by simpa only [High.Rec.small, hx, v, nearOk] using hf⟩

/-- The kernel's tests on the data for tables 8 to 13, at the tables of the ring digest. -/
def StackData.TestedRing (S : StackData) : Prop :=
  Same eachCirc S.ex 8192 ∧ S.Meets S.s8 (plan8 S.ex) ∧ S.Meets S.s9 (plan9 S.ex) ∧ S.Meets S.s13 plan13 ∧
    S.Class Tables.tabs8 8 ∧ S.Class Tables.tabs10 10 ∧ S.Class Tables.tabs12 12

/-- The byte names a circuit and a layout that fit, and the file is read as a list that agrees with the data. -/
def AgreesAt (x : Option All.Circuit) (ly : Option Lay) (S : StackData) (D : Dat) (file : List UInt8) : Prop :=
  ∃ y L, x = some y ∧ ly = some D.ly ∧ Tie.read file = some L ∧ D.agrees L = true ∧
    stackAgrees (S.codes y.c.n) D.ly y.c.n L = true

def fitsAt : Option All.Circuit → Option Lay → Bool
  | some x, some ly => (x.c.n = 8 || x.c.n = 10 || x.c.n = 12) &&
      decide (x.S.mu = ly.MU ∧ x.S.m = ly.M ∧ x.cz ≤ ly.MU ∧ 18 ≤ ly.M)
  | _, _ => false

theorem ring_tables (h : S.TestedRing) {ly : Lay} {L : Terms} (f : fitsAt (some x) (some ly) = true)
    (h4 : stackAgrees (S.codes x.c.n) ly x.c.n L = true) : ∃ c ∈ Inner.pinnedClasses,
      (decide (x.c.n = c.1.n) && decide (x.S.mu = ly.MU) && decide (x.S.m = ly.M) &&
        listOk (wants c.2) ly c.1.n x.cz L) = true := by
  obtain ⟨same, h8, h9, h13, k8, k10, k12⟩ := h
  simp only [fitsAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at f
  have fin : ∀ {T m}, x.c.n = m → S.Class T m → (decide (x.c.n = m) && decide (x.S.mu = ly.MU) &&
      decide (x.S.m = ly.M) && listOk (wants T) ly m x.cz L) = true := fun e k => by
    subst e
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial, f.2.1⟩, f.2.2.1⟩, StackData.codes_ok same h8 h9 h13 k h4 f.2.2.2⟩
  rcases f.1 with (e | e) | e
  · exact ⟨(_, Tables.tabs8), List.mem_cons_self, fin e k8⟩
  · exact ⟨(_, Tables.tabs10), List.mem_cons_of_mem _ List.mem_cons_self, fin e k10⟩
  · exact ⟨(_, Tables.tabs12), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fin e k12⟩

theorem ring_fits : ∀ b ∈ RingForm.Rec.bytes, fitsAt (RingForm.Rec.circuitOf b) (RingForm.Rec.lays.lookup b) = true := by
  decide +kernel
theorem near_fits : ∀ b ∈ High.bytes, fitsAt (High.Rec.circuitOf b) (High.Rec.lays.lookup b) = true := by
  decide +kernel

variable {D : ℕ → Dat} {file : ℕ → List UInt8}

/-- If the data pass the kernel's tests and each file agrees with them, the three tests of the ring form pass. -/
theorem ring_passed_of (hS : S.TestedRing) (h : ∀ b ∈ RingForm.Rec.bytes,
    (Stands (D b) (RingForm.Rec.recording ops Q.limb b) ∧ RingForm.Rec.small b = true) ∧
      AgreesAt (RingForm.Rec.circuitOf b) (RingForm.Rec.lays.lookup b) S (D b) (file b)) :
    RingForm.Pinned.Passed file fun b => (D b).cert := fun b hb => by
  obtain ⟨⟨t, s⟩, y, L, hx, hl, hr, ha, hs⟩ := h b hb
  have f := ring_fits b hb
  rw [hx, hl] at f
  obtain ⟨c, hc, k⟩ := ring_tables hS f hs
  exact ⟨by simp only [RingForm.Rec.tie, hl, hr]; exact t L ha,
    ⟨c, hc, by simp only [RingForm.Rec.stackTest, hl, hx, hr]; exact k⟩, s⟩

/-- The same near category 3, where the premises also ask for distinct keys. -/
theorem near_premises_of (hS : S.TestedRing) (h : ∀ b ∈ High.bytes,
    (Stands (D b) (High.Rec.recording ops Q.limb b) ∧ High.Rec.small b = true) ∧
      AgreesAt (High.Rec.circuitOf b) (High.Rec.lays.lookup b) S (D b) (file b))
    (F₀ : High.Fixed) (keys : Set.InjOn (High.names F₀) {b | b ∈ High.bytes}) :
    High.Premises F₀ file fun b => (D b).cert := by
  refine ⟨⟨fun b hb => ?_, keys⟩, fun b hb => ?_⟩ <;> obtain ⟨⟨t, s⟩, y, L, hx, hl, hr, ha, hs⟩ := h b hb
  · have f := near_fits b hb
    rw [hx, hl] at f
    obtain ⟨c, hc, k⟩ := ring_tables hS f hs
    exact ⟨c, hc, by simp only [High.stackTest, hl, hx, hr]; exact k⟩
  · exact ⟨by simp only [High.Rec.tie, hl, hr]; exact t L ha, s⟩

end Aggregate.Iop.Fidelity.Kernel
