import Model.LK.Defs
import Model.LK.Sem
/-! Roots and the test bit. -/
namespace LK
open Lean.Grind MM MM.Pg Fields E2E
open Sig (NP iv sumTo sumTo_congr)
open Sig.Circ (numN numR bit Segs)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

theorem two_ne : (2 : FP) ≠ 0 := by decide +kernel
theorem root_facts {y : FP} (h : NzSquare y) : lowRoot y * lowRoot y = y ∧ lowRoot y ≠ 0 ∧ - lowRoot y ≠ lowRoot y := by
  have a := (lowRoot_spec h).1
  have b := h.1
  have c := two_ne
  generalize lowRoot y = r at *
  refine ⟨a, by grind, by grind⟩
theorem beta_bit {y : FP} (h : NzSquare y) (b : Bool) :
    (1 + (if b then lowRoot y else - lowRoot y) / lowRoot y) / 2 = (bit b : FP) := by
  have a := (root_facts h).2.1
  have c := two_ne
  generalize lowRoot y = r at *
  cases b
  · rw [if_neg (by decide), Sig.Circ.bit_false]; grind
  · rw [if_pos rfl, Sig.Circ.bit_true]; grind

theorem two_seg {ρ : Nat → FP} {b : Nat → Bool} (bd : Nat) (h : ∀ j, j < 34 → ρ j = bit (b j)) (hb : bd < 2 ^ 34) :
    let A := (Segs.init ρ bd 17).steps (fun _ => 0) 4
    A.lt 0 + A.eq 0 * A.lt 1 = iv (numN b 34 < bd) := by
  intro A
  have hn : A.n = 2 := by rw [Segs.steps_n]; show Sig.Circ.segCount 17 4 = 2; decide
  have hv : A.val = iv (numN b 34 < bd) := by
    rw [Segs.val_steps]
    have := Segs.valFrom_init (β := ρ) bd 17 h 17 0 rfl
    rwa [Nat.mod_eq_of_lt (a := bd) (b := 4 ^ 17) hb] at this
  rw [← hv, Segs.val, hn]
  simp only [Segs.valFrom]; grind

theorem test_int (x cp r o : Int) (hr : 0 ≤ r ∧ r < 16291530649) (hc : 0 ≤ cp ∧ cp < 16291530649) (ho : o = (x + r) % 16291530649) :
    (iv (r < o + 1) - iv (r < (o - cp) % 16291530649) + iv (o < cp) : Int) = iv (x % 16291530649 ≤ cp) := by
  unfold iv
  split <;> split <;> split <;> split <;> omega

theorem r16_correct {ρ : Nat → FP} {b : Nat → Bool} (h : ∀ j, j < 34 → ρ j = bit (b j)) (hr : numN b 34 < 16291530649)
    (x : Int) {cp : Nat} (hc : cp < 16291530649) {o : FP} (ho : o = (x : FP) + ((numN b 34 : Nat) : FP)) :
    r16V ρ o.val cp = iv (x % 16291530649 ≤ (cp : Int)) := by
  have v : (o.val : Int) = (x + (numN b 34 : Nat)) % 16291530649 := by
    have e : o = ((x + (numN b 34 : Nat) : Int) : FP) := by rw [ho, Ring.intCast_add, Ring.intCast_natCast]
    rw [e]; exact Sig.ZP.val_intCast _
  have l : o.val < 16291530649 := o.val_lt
  have hA := two_seg (o.val + 1) h (by omega)
  have hB := two_seg (((o.val : Int) - cp) % primeP).toNat h (by unfold primeP; omega)
  have ht := congrArg (fun z : Int => (z : FP)) (test_int x cp (numN b 34 : Nat) o.val (by omega) (by omega) v)
  simp only [Ring.intCast_add, Ring.intCast_sub, Sig.Circ.intCast_iv] at ht
  rw [Sig.Circ.iv_congr (p' := ((numN b 34 : Nat) : Int) < (o.val : Int) + 1) (by omega)] at hA
  rw [Sig.Circ.iv_congr (p' := ((numN b 34 : Nat) : Int) < ((o.val : Int) - cp) % 16291530649) (by unfold primeP; omega)] at hB
  have hi : (ind (o.val < cp) : FP) = iv ((o.val : Int) < cp) := Sig.Circ.iv_congr (by omega)
  rw [← ht, ← hA, ← hB]
  simp only [r16V, hi]; grind

theorem cap_eq (n : Nat) : (cap n : Int) = testCap n ∧ cap n < 16291530649 := by
  unfold cap testCap
  repeat' split
  all_goals omega
end LK
