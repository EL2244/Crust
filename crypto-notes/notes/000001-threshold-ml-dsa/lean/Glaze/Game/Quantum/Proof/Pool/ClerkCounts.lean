import Glaze.Game.Quantum.Proof.Pool.ClerkBills
/-! # The pool against quantum calls: the counts of the adversary behind the clerk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Clerked
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Finset hiding image
open Sess (Costs)
variable {Γ : Setting} {α Z : Type} {V : Z → Type} (C : Finset (Party Γ.ρ))

/-- The marks on the adversary's oracle calls, and on the oracles below the clerk that slots call. -/
abbrev asked : Move (scheme₂ Γ) ⊕ Z → Bool := Sum.elim Move.isOracle fun _ => true
abbrev slotted : Move (scheme₂ Γ) ⊕ Z → Bool := Sum.elim passed fun _ => true
/-- The clerk as a front. -/
def front (s : Clerk Γ) : Extract.Front (Two (Move.Reply (S := scheme₂ Γ)) V) α (Cell₂ Γ) (Label Γ × Dig) Dig (Beneath (Γ := Γ) V) α :=
  ⟨Clerk Γ, s, clerking C, fun a _ => pure a⟩
theorem slot_other (y : Move (scheme₂ Γ) ⊕ Z ⊕ Mine₂ Γ) (h : slotted y) :
    Slot (C := Cell₂ Γ) (T := Label Γ × Dig) (Y := Dig) slotted 1 (call (R := Call.Reply Dig (Beneath V)) (.other y)) :=
  .inr ⟨call y, ⟨h, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_commitment (s : Lists Γ) (h x salt) : Slot slotted 1 (inside (V := V) (s.commitment h x salt)) := by
  simp only [Lists.commitment]
  cases (s.opened h).filter _
  · exact .inl ⟨_, id, rfl⟩
  · simp only [Option.elim]; split
    exacts [.inr ⟨.ret _, trivial, rfl⟩, .inl ⟨_, id, rfl⟩]
theorem slot_read (s : Lists Γ) (z : Ora₂ Γ) : Slot slotted 1 (inside (V := V) (s.read z)) := by
  cases z
  case tossCommit | checkCommit | shareCommit => exact slot_commitment ..
  all_goals
    simp only [Lists.read]
    cases s.written _
    · simp only [Option.elim]; split
      exacts [slot_other (.inr (.inr (.inr _))) rfl, slot_other (.inr (.inr (.inl (.inr _)))) rfl]
    · exact .inr ⟨.ret _, trivial, rfl⟩
/-- The clerk answers an oracle call by one query, one call or a listed value. -/
theorem answers (s₀ : Clerk Γ) : (front (V := V) (α := α) C s₀).Answers asked slotted 1 := by
  rintro (((x | z | z) | _ | _ | _) | z) s hx
  · exact ⟨_, slot_other (.inl (.oracle (.inl x))) rfl, rfl⟩
  · cases z
    case mask => exact ⟨_, slot_other (.inr (.inr (.inl (.inl (.mask ..))))) rfl, rfl⟩
    all_goals exact ⟨_, slot_other (.inl (.oracle (.inr (.inl _)))) rfl, rfl⟩
  · exact ⟨_, slot_read s.toLists z, rfl⟩
  any_goals cases hx
  exact ⟨_, slot_other (.inr (.inl z)) rfl, rfl⟩

variable {C} {𝒜 : Quantal (scheme₂ Γ) V} {q d h M : ℕ} (hN : Γ.ρ.N ≤ 20) (cnt : 𝒜.Counts q d h M)
include cnt
theorem slots_clerked (x) : ((clerked C 𝒜).tree x).Caps (fun _ => false) (Law.Plain slotted · 1) q d 0 :=
  Extract.caps_compress mark₂ (c := fun _ => false) ∅ (Extract.caps_mark
    (caps_serve _ (cnt.1.2 x) (fun _ s hf => Extract.slot_front (answers (α := Unit) C s) hf s) _) (fun y => by cases y <;> rfl) rfl)
include hN
theorem skel_clerked (a m o b : ℕ) (x) : Costs (Sum.elim (rate a m o b) fun _ => a) ((clerked C 𝒜).tree x).skel
    (a * h + (b + 20 * m + 30000000 * (a + o)) * M) := by
  refine costs_compress (w := fee a m o b) mark₂ ?_ ∅
  rw [skel_served]
  exact Costs.bind_free (Bills.serve (I := Small) (fun x _ hs => bills_clerking hs hN C x)
    (Costs.of_calls (cnt.1.2 x).skel (cnt.2 x) _ _) fun _ _ _ e => by cases e).costs fun _ => Costs.pure
/-- The slots and layers stay, and the clerk adds its classical calls. -/
theorem caps_clerked : (clerked C 𝒜).Caps slotted 1 q d (poolReads h M) := by
  have l : 1 * h + (0 + 20 * 0 + 30000000 * (1 + 0)) * M ≤ poolReads h M := by unfold poolReads; omega
  have e : mass (clerked C 𝒜).start = mass 𝒜.start := by unfold clerked; dsimp only; exact Extract.mass_empty _
  refine ⟨e.trans cnt.1.1, fun x => caps_of_skel (slots_clerked cnt x)
    (Costs.calls (Costs.of_le (fun y => ?_) ((skel_clerked hN cnt 1 0 0 0 x).mono l)))⟩
  rcases y with ((_ | z | _) | _ | _ | _) | _
  any_goals exact le_rfl
  cases z <;> exact le_rfl
/-- What the adversary behind the clerk costs in the game. -/
theorem costs_plays (ν) (a m o b : ℕ) (x) : Costs (rate a m o b) ((clerked C 𝒜).plays ν x)
    (d * (Fintype.card 𝒜.S.X * a) + (a * h + (b + 20 * m + 30000000 * (a + o)) * M)) := by
  refine costs_aside (a := a) _ (costs_shadow (slots_clerked cnt x) (fun f hf => (costs_plain (fun y hy => ?_) hf).mono (one_mul a).le)
    (skel_clerked hN cnt a m o b x) _)
  rcases y with ((_ | z | _) | _ | _ | _) | _
  any_goals exact le_rfl
  any_goals cases hy
  cases z <;> first | exact le_rfl | cases hy
theorem costs_moves (ν) (m o b : ℕ) (x) : Costs (rate 0 m o b) ((clerked C 𝒜).plays ν x) ((b + 20 * m + 30000000 * o) * M) := by
  simpa using costs_plays hN cnt ν 0 m o b x

end Glaze.Game.Quantum.Pool.Clerked
