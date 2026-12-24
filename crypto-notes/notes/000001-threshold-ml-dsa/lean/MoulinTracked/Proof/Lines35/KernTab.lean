import MoulinTracked.Proof.Lines35.KernRun
import MoulinTracked.Proof.Lines35.KernTb1
import MoulinTracked.Proof.Lines35.KernTb2
import MoulinTracked.Proof.Lines35.KernTb3
import MoulinTracked.Proof.Lines35.KernTb4
import MoulinTracked.Proof.Lines35.KernTb5

namespace MoulinTracked.Proof.Lines35.Kern

def l1 : Lev := ⟨340282383100991908634083263280582174998 * 2 ^ 192, 340282350740885787636430100792592927894 * 2 ^ 192, 340283159744462025811735082965293039333 * 2 ^ 192, 340281574099262095492737219503115447802 * 2 ^ 192, 31, 63⟩
def cn1 : Nat := 65881228834676970059
def tb : List (List Nat) := [tb0, tb1, tb2, tb3, tb4, tb5, tb6, tb7, tb8, tb9, tb10, tb11, tb12, tb13, tb14, tb15, tb16, tb17, tb18, tb19, tb20, tb21, tb22, tb23]
def sB0 : Sett := ⟨56, 625, 11, 25, 95, 18541280528560436446, 1652828269004375824, 1652828270477549608, 2545977317842310625, 42587733825, 378, 20847504580053516904296875⟩
def sB1 : Sett := ⟨56, 625, 11, 25, 95, 18541269581792646495, 1652828269004375824, 1652828270477549608, 2545977317842310625, 42587733825, 378, 20847504580053516904296875⟩
def sL00 : Sett := ⟨27, 25, 21, 25, 63, 18627643114523558637, 19922483599606315745, 1475739543653769544, 0, 0, 0, 0⟩
def sL01 : Sett := ⟨27, 25, 21, 25, 63, 18627622118812733064, 19922483599606315745, 1475739543653769544, 0, 0, 0, 0⟩
def sL10 : Sett := ⟨27, 25, 0, 1, 35, 18446744073709555712, 19922483599606315745, 1475739543653769544, 0, 0, 0, 0⟩
def sL11 : Sett := ⟨27, 25, 0, 1, 35, 18446744073709555712, 19922483599606315745, 1475739543653769544, 0, 0, 0, 0⟩
def eu0 : Nat := 18464304503745411265
def ed0 : Nat := 18429200344476204284
def eu1 : Nat := 18538967755019688871
def ed1 : Nat := 18354979166992842890
def eu2 : Nat := 18752515097306716962
def ed2 : Nat := 18145958830333679699
def eu3 : Nat := 19229544684046109682
def ed3 : Nat := 17695809885881254042
def eu4 : Nat := 19796553995922244882
def ed4 : Nat := 17188969706092831746
def eu5 : Nat := 18796259399805567578
def ed5 : Nat := 18103727964323498065

theorem allTo_add (f : Nat → Bool) (m : Nat) : ∀ k, allTo f (m + k) = (allTo f m && allTo (fun i => f (m + i)) k)
  | 0 => (Bool.and_true _).symm
  | k + 1 => (congrArg (· && f (m + k)) (allTo_add f m k)).trans (Bool.and_assoc ..)
theorem okFrom_cut {L tb lo n} (m : Nat) (h : m ≤ n) (a : okFrom L tb lo m = true) (b : okFrom L tb (lo + m) (n - m) = true) :
    okFrom L tb lo n = true := by
  rw [← Nat.add_sub_cancel' h, okFrom, allTo_add, Bool.and_eq_true]
  exact ⟨a, by simpa only [okFrom, Nat.add_eq, Nat.add_assoc] using b⟩

end MoulinTracked.Proof.Lines35.Kern
