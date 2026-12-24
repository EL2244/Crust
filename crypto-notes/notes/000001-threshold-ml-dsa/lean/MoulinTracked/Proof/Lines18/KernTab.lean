import MoulinTracked.Proof.Lines18.KernRun
import MoulinTracked.Proof.Lines18.KernTb1
import MoulinTracked.Proof.Lines18.KernTb2
import MoulinTracked.Proof.Lines18.KernTb3
import MoulinTracked.Proof.Lines18.KernTb4

namespace MoulinTracked.Proof.Lines18.Kern

def l1 : Lev := ⟨340282381811475907304441295170772621329 * 2 ^ 192, 340282352030401671222617598009302746108 * 2 ^ 192, 340287295724419698108121388773935199970 * 2 ^ 192, 340277438188847210348541965795225434393 * 2 ^ 192, 23, 10⟩
def cn1 : Nat := 168311508985628418401
def tb : List (List Nat) := [tb0, tb1, tb2, tb3, tb4, tb5, tb6, tb7, tb8, tb9, tb10, tb11, tb12, tb13, tb14, tb15, tb16, tb17, tb18, tb19, tb20, tb21, tb22, tb23, tb24, tb25]
def sA0 : Sett := ⟨5, 4, 49, 50, 32, 18659213776396543170, 23058430092136939520, 4611686045690363905, 0, 0, 0, 0⟩
def sB0 : Sett := ⟨72, 625, 3, 5, 72, 18576538615125535212, 2125064917291340346, 2125064919803896215, 62129599676701079073408, 973022342319720, 8085825, 422629080773937022334780672000⟩
def sA1 : Sett := ⟨5, 4, 49, 50, 32, 18659218786505777340, 23058430092136939520, 4611686045690363905, 0, 0, 0, 0⟩
def sB1 : Sett := ⟨72, 625, 3, 5, 72, 18576541668948109603, 2125064917291340346, 2125064919803896215, 62129599676701079073408, 973022342319720, 8085825, 422629080773937022334780672000⟩
def sA2 : Sett := ⟨5, 4, 49, 50, 32, 18659223796616356753, 23058430092136939520, 4611686045690363905, 0, 0, 0, 0⟩
def sB2 : Sett := ⟨72, 625, 3, 5, 72, 18576544722771186016, 2125064917291340346, 2125064919803896215, 62129599676701079073408, 973022342319720, 8085825, 422629080773937022334780672000⟩

theorem allTo_add (f : Nat → Bool) (m : Nat) : ∀ k, allTo f (m + k) = (allTo f m && allTo (fun i => f (m + i)) k)
  | 0 => (Bool.and_true _).symm
  | k + 1 => (congrArg (· && f (m + k)) (allTo_add f m k)).trans (Bool.and_assoc ..)
theorem okFrom_cut {L tb lo n} (m : Nat) (h : m ≤ n) (a : okFrom L tb lo m = true) (b : okFrom L tb (lo + m) (n - m) = true) :
    okFrom L tb lo n = true := by
  rw [← Nat.add_sub_cancel' h, okFrom, allTo_add, Bool.and_eq_true]
  exact ⟨a, by simpa only [okFrom, Nat.add_eq, Nat.add_assoc] using b⟩

end MoulinTracked.Proof.Lines18.Kern
