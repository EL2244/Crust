import MoulinUnaided.Proof.Whole.Coins.FigureWit
import MoulinUnaided.Whole.Coins.Setting
noncomputable section
namespace MoulinUnaided.Whole.Draws.Quit
open Classical Shared.Games Common Shared.Gauss
open Moulin.Proof.Joint (quits)
variable {ι L I Q α : Type} {R : Q → Type} {Γ : Game I R α}

def exact (B : Type) [Fintype B] [Nonempty B] (_ : L) (p : PMF ℕ) : Option (B → ℕ) :=
  if h : ∃ r, (unif B).map r = p then some h.choose else none
def setting [Fintype ι] (m : Marking ι L Γ) (B : Type) [Fintype B] [Nonempty B] (K : ℕ) : Setting Γ :=
  { ι := ι, L := L, B := B, m := m, K := K, read := exact B, δ := 0 }
def Full (S : Setting Γ) (o : Q → Bool) (F : S.Machine) : Prop := S.Capped o F ∧
  F.Caps (marked o) 1 (2 ^ 180) (2 ^ 32) (2 ^ 180) ∧ Sends (marked o) F.shadow (2 ^ 76)

variable (B : Type) [Fintype B] [Nonempty B]
theorem exact_reads : Reads (exact (L := L) B) 0 := fun l p r hr E => by
  unfold exact at hr
  split_ifs at hr with h
  · cases hr; rw [h.choose_spec]; exact le_self_add
  · cases hr
theorem full [Fintype ι] (m : Marking ι L Γ) (K : ℕ) (h : Fintype.card ι ≤ 2 ^ 100) (o : Q → Bool) (a : α) :
    Full (setting m B K) o (quits a) :=
  have ⟨c, s, t⟩ := Moulin.Proof.Joint.full (I := I) (R := With B K R) a (marked o) (2 ^ 76)
  ⟨⟨le_rfl, exact_reads B, h, _, _, _, _, c, s, le_rfl, t⟩, c, s⟩
end MoulinUnaided.Whole.Draws.Quit
