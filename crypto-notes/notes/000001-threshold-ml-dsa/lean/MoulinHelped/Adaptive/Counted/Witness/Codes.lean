import MoulinHelped.Adaptive.Counted.Witness.Spec
import MoulinHelped.Counted.Witness.Proof.ForgeryRest
import MoulinHelped.Counted.Witness.Proof.LibraryRest
/-! # The codes are one to one -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 1100
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Circuit
open Cost.Data (code)
open MoulinHelped.Counted.Witness (tag)
variable {G : Setup}

instance : Faithful Val := ⟨fun _ _ e => e⟩
instance : Faithful (Finset (Party G)) := ⟨fun s s' e => by
  rw [← sort_toFinset s (· ≤ ·), code_inj (α := List (Party G)) e, sort_toFinset]⟩
instance : Faithful KeyInfo := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by
  cases code_inj (α := ℕ × ℕ × ℕ × Shared.Gauss.Key × Vec 6 Fq) e; rfl⟩
instance : Faithful Size := ⟨fun ⟨_, _, _, s⟩ ⟨_, _, _, s'⟩ e => by
  obtain ⟨rfl, rfl, rfl, h⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using code_inj (α := ℕ × ℕ × ℕ × List ℕ) e
  rw [← sort_toFinset s (· ≤ ·), h, sort_toFinset]⟩
instance : Faithful (Task G) := ⟨by
  rintro (_ | _ | _) (_ | _ | _) e <;> first
    | (cases tag e; done)
    | (cases code_inj (α := ℕ) (pair.inj e).2; rfl)
    | (cases code_inj (α := Finset (Party G) × KeyInfo × Size) (pair.inj e).2; rfl)
    | (cases code_inj (α := Finset (Party G) × KeyInfo × ℕ) (pair.inj e).2; rfl)⟩
instance : Faithful Win := ⟨by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) e <;> first
    | (cases tag e; done)
    | (cases code_inj (α := ℕ × Bytes × Sig) (pair.inj e).2; rfl)
    | (cases code_inj (α := ℕ × Pair) (pair.inj e).2; rfl)
    | (cases code_inj (α := ℕ × Both Moulin.Fp) (pair.inj e).2; rfl)
    | (cases code_inj (α := ℕ × Vec 5 Fq) (pair.inj e).2; rfl)⟩
instance : Faithful Use := ⟨by
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) e <;> first
    | rfl | (cases tag e; done) | (solve | cases e)
    | (cases code_inj (α := Bool) (pair.inj e).2; rfl)
    | (cases code_inj (α := Fin 32) (pair.inj e).2; rfl)⟩
instance : Faithful (Cast G) := ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _⟩ e => by
  cases code_inj (α := List Twin × List Twin × List (Party G × List Twin) × List (Party G × (ℕ ⊕ ℕ)) × Dig × List ℕ × ℕ × List Bool ×
    (List ℕ × Bytes) × Bytes × Bool) e; rfl⟩
instance : Faithful (Direct G) := ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
  cases code_inj (α := List (Party G × Strand × Strand) × List (Party G × List Twin) × List (Party G × List Twin) × List (Party G)) e; rfl⟩
instance : Faithful LowBits.Row := ⟨fun ⟨_, _⟩ ⟨_, _⟩ e => by cases code_inj (α := (Fin 256 → ℤ) × Vec 6 ℤ) e; rfl⟩
def rank : Call G → ℕ
  | .start .. => 1 | .reply .. => 2 | .abort _ => 3 | .look => 4 | .watch _ => 5 | .next .. => 6 | .sign .. => 7 | .fall _ => 8
  | .h _ => 9 | .a _ => 10 | .tie .. => 11 | .fastSign .. => 28 | .fastNext .. => 29 | .peek .. => 30
theorem code_rank (z : Call G) : (code z).fst = num (rank z) := by cases z <;> rfl
instance : Faithful (Call G) := ⟨fun x y e => by
  have r : rank x = rank y := num.inj ((code_rank x).symm.trans ((congrArg Val.fst e).trans (code_rank y)))
  replace e := congrArg Val.snd e
  cases x <;> cases y <;> first | (simp only [rank] at r; omega) | clear r
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Shared.Gauss.Key) e; rfl
  · cases code_inj (α := Dig × Omega × Fin 21) e; rfl
  · cases code_inj (α := Party G × Task G × List (Party G)) e; rfl
  · cases code_inj (α := ℕ × Cast G × Direct G × List (Party G)) e; rfl
  · cases code_inj (α := ℕ) e; rfl
  · rfl
  · cases code_inj (α := ℕ × Cast G × Direct G × List (Party G)) e; rfl
  · cases code_inj (α := ℕ × List ℕ × Bytes × List (Party G)) e; rfl
  · cases code_inj (α := ℕ) e; rfl
  · cases code_inj (α := Party G) e; rfl
  · cases code_inj (α := ℕ × List ℕ × Bytes × List Twin) e; rfl
  · cases code_inj (α := ℕ × Cast G × List Twin) e; rfl
  · cases code_inj (α := ℕ × Cast G) e; rfl⟩
theorem reply_inj : ∀ z : Call G, Inj z.Reply
  | .h _ => Faithful.inj (α := Out) | .a _ => Faithful.inj (α := Mat) | .tie .. => Faithful.inj (α := Vec 5 (Fin 256))
  | .start .. | .reply .. | .abort _ | .look | .next .. | .sign .. | .watch _ | .fall _ | .fastSign .. | .fastNext .. | .peek .. => Faithful.inj (α := Val)
theorem apart : Apart := fun _ =>
  ⟨⟨Faithful.inj, reply_inj, Faithful.inj, Faithful.inj⟩, ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj,
    fun | .inl _ => Faithful.inj (α := Out) | .inr _ => Faithful.inj (α := Option Sig), Faithful.inj, Faithful.inj, Faithful.inj⟩,
    ⟨Faithful.inj, Faithful.inj, Faithful.inj⟩, ⟨Faithful.inj, Faithful.inj⟩, ⟨Faithful.inj, Faithful.inj⟩, Faithful.inj, Faithful.inj⟩
/-- A fit committee has at most 128 members. -/
theorem card_members (hG : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 :=
  (card_le_card_of_injOn G.point (fun j _ => mem_coe.2 (mem_Icc.2 (hG.1 j))) (hG.2 ρ).1.injOn).trans (Nat.card_Icc 1 128).le
end MoulinHelped.Adaptive.Counted.Witness
