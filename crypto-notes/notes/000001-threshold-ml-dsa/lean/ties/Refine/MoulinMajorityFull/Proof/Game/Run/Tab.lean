import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Task
open Common Moulin
namespace MoulinMajority
open Moulin.Proof Shared.Games
variable {α : Type}

def tab' (n : ℕ) (f : ℕ → α) : Array α := Array.ofFn (n := n) fun i => f i
def rd' [Zero α] (a : Array α) (i : ℕ) : α := a.getD i 0
def look (a : Array α) (f : ℕ → α) (i : ℕ) : α := if h : i < a.size then a[i] else f i

theorem look_tab (n : ℕ) (f : ℕ → α) : look (tab' n f) f = f := by
  funext i; unfold look; split_ifs with h <;> simp [tab']
theorem rd_tab' [Zero α] (n : ℕ) (f : ℕ → α) (i : ℕ) : rd' (tab' n f) i = if i < n then f i else 0 := by
  unfold rd'; split_ifs with h <;> simp [tab', Array.getD, h]

structure Tw where (p : Array Fp := #[]) (q : Array Fq := #[])
def Tw.vals (x : Tw) : Vals := fun i => (rd' x.p i, rd' x.q i)
def Tw.of (n : ℕ × ℕ) (f : ℕ → Fp) (g : ℕ → Fq) : Tw := ⟨tab' n.1 f, tab' n.2 g⟩
theorem Tw.vals_of (n : ℕ × ℕ) (v : Vals) : (Tw.of n (fun i => (v i).1) fun i => (v i).2).vals = cut n v := by
  funext i; simp [Tw.vals, Tw.of, rd_tab', cut]
end MoulinMajority
