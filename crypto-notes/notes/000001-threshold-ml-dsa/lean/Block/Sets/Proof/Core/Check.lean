import Block.Proof.Core.Check
import Block.Sets.Statement
import Block.Sets.Proof.Core.Local
import Block.Proof.Core.AlgebraKeying
import Moulin.Proof.Uniform
/-! # A check on false values, and a change of the stage of a key generation or resharing -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps}

/-- At a session that has ended or kept its shares, the keys of its rows are dead. -/
theorem agree_done (J : Joint) (p : Public) (χ : F) (ν : ℕ → Noise) {sid : ℕ} {g : Bool} {st : KeyingStage}
    (h : p.keying sid = some (g, st)) (hst : st = .kept ∨ st = .ended) (a a' : KeyingKeys) (ρ) :
    Agree p (J.plus O χ (update ν sid (a, ρ))) (J.plus O χ (update ν sid (a', ρ))) := by
  have two (j) : (update ν sid (a, ρ) j).2 = (update ν sid (a', ρ) j).2 := by
    by_cases e : j = sid
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
  refine ⟨rfl, fun j x hx => ?_, fun j x _ => ?_, fun _ _ _ => rfl⟩
  · by_cases e : j = sid
    · subst e; cases h.symm.trans hx
      refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
      rcases hst with rfl | rfl <;> trivial
    · simp only [Joint.plus, update_of_ne e]; exact .rfl' ..
  · simp only [Joint.plus, two]; exact ⟨trivial, fun _ => trivial, trivial, fun _ => .rfl' ..⟩

/-- The invariant lasts when a session that has not kept its shares moves on, and the key may be set. -/
theorem Joint.Facts.stage {J : Joint} (F : J.Facts O Q) {sid : ℕ} {g : Bool} {st st' : KeyingStage}
    (e : J.p.keying sid = some (g, st)) (live : st ≠ .kept) (k : Option Key) (l : List Pair)
    (seeded : ∀ sd, st' = .seeded sd → sd = (J.n.keying sid).sd)
    (key : k = J.p.key ∧ (g = true → st' ≠ .kept) ∨ g = true ∧ st' = .kept ∧ ∃ y ∈ k,
      J.box.key = some (⟨y.1, O (.expandA y.1), y.2⟩, Common.image (O (.expandA y.1)) J.s)) :
    Joint.Facts O Q ⟨{ J.p.stage sid g st' with key := k }, { J.n with guesses := l }, J.s, J.box⟩ := by
  have one (hg : g = true) (j s) (h : J.p.keying j = some (true, s)) : j = sid := F.single _ _ _ _ h (hg ▸ e)
  have made : J.p.made = true := by
    by_contra n
    rw [(F.blank (by simpa using n)).2.2.2.2.2 sid] at e; cases e
  have split {j x} (h : update J.p.keying sid (some (g, st')) j = some x) : j = sid ∧ x = (g, st') ∨ j ≠ sid ∧ J.p.keying j = some x := by
    by_cases c : j = sid
    · subst c; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · exact .inr ⟨c, (update_of_ne c _ _).symm.trans h⟩
  have nob (hg : g = true) (j) : J.p.batch j = none := by
    rcases hb : J.p.batch j with _ | ⟨old, k, pub, s⟩
    · rfl
    · obtain ⟨g', ho⟩ := (F.batch j old k pub s hb).1
      have := F.kept old g' _ ho (.inr rfl)
      rw [(F.gen sid st (hg ▸ e)).2.2.2.2 live] at this; cases this
  have some' (j) (b : (J.p.keying j).isSome) : (update J.p.keying sid (some (g, st')) j).isSome := by
    by_cases c : j = sid
    · subst c; rw [update_self]; rfl
    · rwa [update_of_ne c]
  refine { F with
    blank := fun h => absurd (made.symm.trans h) (by simp)
    runs := ⟨F.runs.1, fun x hx => (F.runs.2 x hx).imp_right fun ⟨j, a, b⟩ => ⟨j, a, some' j b⟩⟩
    gen := fun j s h => ?_, single := fun j s j' s' h h' => ?_, seeded := fun j g' sd h => ?_, kept := fun j g' s h c => ?_
    key := fun y hy => ?_, batch := fun j old k' pub s h => ?_ }
  · rcases split h with ⟨rfl, c⟩ | ⟨n, c⟩
    · cases c
      obtain ⟨a, b, c, d, f⟩ := F.gen j st e
      refine ⟨a, b, c, d, fun n => ?_⟩
      rcases key with ⟨rfl, -⟩ | ⟨-, c, -⟩; exacts [f live, absurd c n]
    · obtain ⟨a, b, c', d, f⟩ := F.gen j s c
      refine ⟨a, b, c', d, fun n' => ?_⟩
      rcases key with ⟨rfl, -⟩ | ⟨hg, -⟩; exacts [f n', absurd (one hg j s c) n]
  · rcases split h with ⟨a, c⟩ | ⟨-, c⟩ <;> rcases split h' with ⟨a', c'⟩ | ⟨-, c'⟩
    · exact a.trans a'.symm
    · cases c; exact a.trans (one rfl _ _ c').symm
    · cases c'; exact (one rfl _ _ c).trans a'.symm
    · exact F.single _ _ _ _ c c'
  · rcases split h with ⟨rfl, c⟩ | ⟨-, c⟩
    · cases c; exact seeded sd rfl
    · exact F.seeded j g' sd c
  · rcases key with ⟨rfl, w⟩ | ⟨-, -, y, rfl, -⟩
    · rcases split h with ⟨rfl, c'⟩ | ⟨-, c'⟩
      · cases c'
        cases g
        · exact F.kept j _ _ e (.inl rfl)
        · exact absurd (c.resolve_left (by simp)) (w rfl)
      · exact F.kept j g' s c' c
    · rfl
  · rcases key with ⟨rfl, -⟩ | ⟨-, -, y', rfl, w⟩
    · exact F.key y hy
    · cases hy; exact w
  · rcases key with ⟨rfl, -⟩ | ⟨hg, -⟩
    · obtain ⟨⟨g', ho⟩, w⟩ := F.batch j old k' pub s h
      refine ⟨⟨g', ?_⟩, w⟩
      have : old ≠ sid := by rintro rfl; cases e.symm.trans ho; exact live rfl
      exact (update_of_ne this _ _).trans ho
    · cases (nob hg j).symm.trans h
end Block.Sets.Core
