import Aggregate.Kernel.Proof.AnyTables
import Aggregate.Kernel.Proof.Follows.AnyRecorder
import Aggregate.Kernel.Proof.RingJoin
import Aggregate.Unregistered.Statement.Circuit
/-! # The three tests from their parts, for unregistered keys -/
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript

namespace Aggregate.Iop.Fidelity.Kernel

variable {S : StackData} {D : Dat} {b : ℕ} {ts : List ℕ} {x : All.Any.Circuit} {nP nG nL w u n : ℕ}

/-- The test on sizes for inner proof `i`, on the value of a run. -/
def anyAt (ls : List (Any.InnerRows Q (Top.Any.Leaves Q (Out Q) × List (Lc Q) × Tr Q))) (i : ℕ) : Bool :=
  (ls[i]?).all fun l =>
    let os := l.left.rest.1.opened ++ l.left.rest.1.rest.opened
    Built.shortPath l.hashed [] && Built.shortLog l.left.rest.2.2 && decide (os.length ≤ 512) &&
      os.all fun o => Built.shortPath o.row o.kids

theorem any_of_run {a} (hok : D.ok = true) (hx : All.Any.circuitOf b = some x)
    (h : Ev (@Fast.All.Any.whole Q iA iM (D.chkK nmul).ck fops flimb ts x) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n))
    (hf : (Built.shortLog a.2 && Nat.ble a.1.length 4) = true) (h0 : anyAt a.1 0 = true) (h1 : anyAt a.1 1 = true)
    (h2 : anyAt a.1 2 = true) (h3 : anyAt a.1 3 = true) :
    Stands D (All.Any.recording ops Q.limb ts b) ∧ Built.Any.small ts b = true := by
  have e : @All.Any.whole Q ⟨fAdd⟩ ⟨fMul⟩ fops flimb ts x = All.Any.whole ops Q.limb ts x := by
    rw [fAdd_fun, fMul_fun, fops_eq, flimb_fun]
  obtain ⟨v, t⟩ := of_run hok (@sim_Any_whole Q ⟨fAdd⟩ ⟨fMul⟩ (D.chkK nmul).ck fops flimb ts x) h
  rw [e] at v t
  refine ⟨by simp only [All.Any.recording, hx]; exact t, ?_⟩
  simp only [Built.Any.small, hx, v, Bool.and_eq_true, Nat.ble_eq] at hf ⊢
  refine ⟨hf.1, List.all_eq_true.2 fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have : anyAt a.1 i = true := by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [h0, h1, h2, h3]
  simpa only [anyAt, List.getElem?_eq_getElem hi, Option.all_some] using this

variable {D : ℕ → Dat} {file : ℕ → List UInt8}

/-- If the data pass the kernel's tests at the salt of the build, each file agrees with them and the keys differ, the
premises of the theorems on the circuit hold. -/
theorem any_premises_of (hS : S.TestedAny) (h : ∀ b ∈ Pinned.Any.bytes,
    (Stands (D b) (All.Any.recording ops Q.limb builtSalt b) ∧ Built.Any.small builtSalt b = true) ∧
      AgreesAny S (D b) b (file b))
    (key) (keys : Set.InjOn (Unregistered.names key) {b | b ∈ Pinned.Any.bytes}) :
    Unregistered.Premises builtSalt key file fun b => (D b).cert := by
  refine ⟨by decide, fun b hb => ⟨?_, any_tables hS hb (h b hb).2⟩, fun b hb => (h b hb).1.2, keys⟩
  obtain ⟨⟨t, -⟩, y, L, -, hl, hr, ha, -⟩ := h b hb
  simp only [Tie.Any.tie, hl, hr]
  exact t L ha

end Aggregate.Iop.Fidelity.Kernel
