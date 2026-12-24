import Gyre.Engine.Proof.GuardRun
/-! # The kinds of nodes after the lock -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical
variable {p : Setup} {S : Type}

/-- After the lock a node is an echo, a show, a tell, an ask, a store or the end. -/
theorem locked_kind [CommRing S] [Algebra Fq S] (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S)
    (task : Task p) (V : View p) (h : ((programIn Γ H E n s1 τ task).run V).2 = true) :
    ((programIn Γ H E n s1 τ task).run V).1.front.1 ∈ ({2, 3, 4, 6, 7, 8} : Set ℕ) := by
  obtain ⟨b, hb⟩ := st_run (pre_programIn Γ H E n s1 τ task) V
  generalize (programIn Γ H E n s1 τ task).run V = x at h hb
  obtain ⟨c, l⟩ := x
  cases l <;> cases c <;> simp_all [St, Post, Plan.front]
end Gyre.Engine
