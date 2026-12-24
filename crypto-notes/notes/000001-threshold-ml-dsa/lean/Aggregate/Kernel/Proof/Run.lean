import Aggregate.Kernel.Proof.Follows.ModRecorder
import Aggregate.Kernel.Proof.Pieces
import Aggregate.Kernel.Proof.Rows
import Aggregate.Kernel.Proof.Tied
/-! # From a run in pieces to the tests on rows and on sizes -/
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Mod.Fidelity

namespace Aggregate.Iop.Fidelity.Kernel

variable {D : Dat} {byte : ℕ} {x : All.Circuit} {nP nG nL w u n : ℕ} {c : Sh Q}

def fastRun (K : Chk) (byte : ℕ) : Sh Q := @Mod.All.recording Q ⟨fAdd⟩ ⟨fMul⟩ K.ck fops flimb byte
/-- The paths and the log of one set of inner rows are short, and at most 512 rows are opened. -/
def innerOk (l : InnerRows Q (Top.Leaves Q (Out Q) × Lc Q × List (Lc Q) × Tr Q)) : Bool :=
  let os := l.left.rest.1.opened ++ l.left.rest.1.rest.opened
  Built.shortPath l.hashed l.kids && Built.shortLog l.left.rest.2.2.2 && decide (os.length ≤ 512) &&
    os.all fun o => Built.shortPath o.row o.kids
@[inherit_doc innerOk] def okAt (ls : List (InnerRows Q (Top.Leaves Q (Out Q) × Lc Q × List (Lc Q) × Tr Q))) (i : ℕ) : Bool :=
  (ls[i]?).all innerOk

theorem small_of_run {K : Chk} {a} (hx : Mod.Fidelity.All.circuitOf byte = some x)
    (h : Ev (@Mod.All.whole Q iA iM K.ck fops flimb x) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n))
    (hf : (Built.shortLog a.2 && Nat.ble a.1.length 4) = true) (h0 : okAt a.1 0 = true) (h1 : okAt a.1 1 = true)
    (h2 : okAt a.1 2 = true) (h3 : okAt a.1 3 = true) : Built.small byte = true := by
  have e : @All.whole Q ⟨fAdd⟩ ⟨fMul⟩ fops flimb x = All.whole ops Q.limb x := by
    rw [fAdd_fun, fMul_fun, fops_eq, flimb_fun]
  have h' : @Mod.All.whole Q ⟨fAdd⟩ ⟨fMul⟩ K.ck fops flimb x {} = (a, stt [] nP nG nL w u n) := h.eq
  letI := K.ck
  have s := ((@sim_Mod_All_whole Q ⟨fAdd⟩ ⟨fMul⟩ K.ck fops flimb x).step {} {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩ (by rw [h']; rfl)).1
  rw [e, h'] at s
  have v : (All.whole ops Q.limb x {}).1 = a := s
  simp only [Built.small, hx, v, Bool.and_eq_true, Nat.ble_eq] at hf ⊢
  refine ⟨hf.1, List.all_eq_true.2 fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have : okAt a.1 i = true := by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [h0, h1, h2, h3]
  simpa only [okAt, List.getElem?_eq_getElem hi, Option.all_some, innerOk] using this

theorem sim_mod_recording (K : Chk) (byte : ℕ) (h : (fastRun K byte).bad = false) :
    Ok K (All.recording ops Q.limb byte) ∧
      (All.recording ops Q.limb byte).pend = (fastRun K byte).pend := by
  have e : @All.recording Q ⟨fAdd⟩ ⟨fMul⟩ fops flimb byte = All.recording ops Q.limb byte := by
    rw [fAdd_fun, fMul_fun, fops_eq, flimb_fun]
  letI := K.ck
  obtain ⟨c, o⟩ := @sim_Mod_recording_any Q ⟨fAdd⟩ ⟨fMul⟩ K.ck fops flimb byte h
  rw [e] at c o
  exact ⟨⟨o.bad, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩, c.1⟩

theorem tied_of_run (hok : D.ok = true) (hl : Mod.Fidelity.Tie.lays.lookup byte = some D.ly)
    (h : fastRun (D.chkK nmul) byte = stt [] nP nG nL w u n) : Tied D byte := by
  intro bytes L hr ha
  obtain ⟨o, p⟩ := sim_mod_recording (D.chkK nmul) byte (by rw [h]; rfl)
  simp only [Mod.Fidelity.Tie.tie, hl, hr]
  exact rows_sound D nmul L _ nmul_pack hok ha o (by rw [p, h]; rfl)

theorem run_end {K : Chk} {a} (hx : Mod.Fidelity.All.circuitOf byte = some x)
    (h : Ev (@Mod.All.whole Q iA iM K.ck fops flimb x) (stt [] 0 0 0 0 0 0) a c) : fastRun K byte = c := by
  unfold fastRun Mod.All.recording
  rw [hx]
  exact congrArg Prod.snd h.eq

end Aggregate.Iop.Fidelity.Kernel
