import MoulinMajority.Counted.Proof.Programs.AnsBits
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {α : Type} {E : Library} {v u : Val} {c c' : Code} {a b k m m' x : ℕ} {p q : Prop}

def bit (p : Prop) : Val := code p
instance [h : Ev E v p (sized a) c m] : Ev E v (bit p) same c m := h.as fun _ g => g.1
theorem has_bit (p : Prop) : Has (sized 2) p (bit p) := ⟨rfl, Small.out p⟩
def live (x : ℕ) : Prop := x ≠ 0
instance (priority := 1100) [h : Ev E v x (sized a) c m] [h' : Ev E v p (sized b) c' m'] :
    Ev E v (live x ∧ p) (sized 2) (.ite c c' (.num 0)) (m + max m' 1 + 1) :=
  h.branch (p := live x) (fun _ g => by rw [(sized_num.1 g).1]; simp [live]) (fun hp => h'.test (by simp [hp]))
    fun hp => ev_false fun e => hp e.1
instance (priority := 1100) [h : Ev E v p (sized a) c m] [h' : Ev E v q (sized b) c' m'] :
    Ev E v (¬ p ∧ q) (sized 2) (.ite c (.num 0) c') (m + max 1 m' + 1) :=
  h.branch (fun _ => test_zero) (fun hp => ev_false fun e => e.1 hp) fun hp => h'.test (by simp [hp])
def topIf (p : Prop) (k : ℕ) : ℕ := (if p then 1 else 0) * 2 ^ k
theorem Ev.next {e : α} {r : Cost.Rep α} (h : Ev E v u same c m) (h' : Ev E u e r c' m') : Ev E v e r (.comp c' c) (m + m' + 1) :=
  h.comp fun _ g => g ▸ h'
theorem ev_same (e : run E c v = pure (u, m)) : Ev E v u same c m := ⟨_, _, e, rfl, le_rfl⟩

section
variable (w y j : ℕ)
def headP : Prop := cut (cut y 536) 24 = 514
def nameKey (low bits : ℕ) : ℕ := past low 24 + topIf (536 < bits) 512
def restOf (after bits : ℕ) : ℕ := if 536 < bits then after else 1
def restN : ℕ := restOf (past y 536) (bitsOf y)
end
end MoulinMajority.Counted.Programs.Ans
