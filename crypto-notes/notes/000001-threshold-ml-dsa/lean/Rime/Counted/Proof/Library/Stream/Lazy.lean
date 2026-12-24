import Rime.Counted.Proof.Library.Stream.LazyBase
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit.Lazy
open Cost.Val Cost.Circuit.Shape Cost.Circuit.Ab

def Good (o : Option Laid) (B : Ab) (F : Need → ℕ) (N : Need → Need) : Prop :=
  ∃ x, o = some x ∧ B.Has x.out ∧ ∀ d D : Need, d.Le D → x.pre + (x.back d).1 ≤ F D ∧ (x.back d).2.Le (N D)
class Lz (L : Lent) (a g : ℕ) (c : Code) (A : Ab) (B : outParam Ab) (F : outParam (Need → ℕ)) (N : outParam (Need → Need)) : Prop where
  out : ∀ t, A.Has t → Good (lay L a g c t) B F N
variable {L : Lent} {a g : ℕ} {b c c' : Code} {A A' B B' U X Y S : Ab} {F F' G : Need → ℕ} {N N' M : Need → Need} {i k p q s s' w r n : ℕ}
theorem good_laid {u : Shape} {m : ℕ} {f : Need → ℕ × Need} (h : B.Has u) (h0 : ∀ D, m + 1 ≤ F D)
    (h1 : ∀ d D : Need, d.Le D → d ≠ .none → u.value = none → m + 1 + (f d).1 ≤ F D ∧ (f d).2.Le (N D)) : Good (laid u m f) B F N := by
  refine ⟨_, rfl, h, fun d D e => ?_⟩
  dsimp only
  cases v : u.value with
  | some _ => exact ⟨h0 D, none_le _⟩
  | none => cases d; exacts [⟨h0 D, none_le _⟩, h1 _ D e nofun v, h1 _ D e nofun v]
theorem Lz.sh (h : Lz L a g c A B F N) : Sh L a g c A B := ⟨fun t p => let ⟨x, h1, h2, _⟩ := h.out t p; ⟨x, h1, h2⟩⟩
theorem Lz.bk (h : Lz L a g c A B F N) (D : Need) : Bk L a g c A D (F D) (N D) := ⟨fun t x p e d l => by
  obtain ⟨y, h1, -, h3⟩ := h.out t p
  obtain rfl : y = x := Option.some.inj (h1.symm.trans e)
  exact h3 d D l⟩
theorem Lz.gt (h : Lz L a g c A B F N) : Gt L a g c A B (F .all) := .of h.sh (h.bk .all)
theorem back_none {t : Shape} {x : Laid} (h : lay L a g c t = some x) : x.back .none = (0, .none) := by
  have l {u m f} (e : laid u m f = some x) : x.back .none = (0, .none) := by cases e; dsimp only; split <;> first | rfl | (rename_i e; exact (e rfl).elim)
  cases c <;> simp only [lay, called, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq] at h
  case op o =>
    split at h
    · cases h
    · exact l h
    · unfold wired at h; dsimp only at h
      split at h <;> first | exact l h | cases h | (split at h <;> first | exact l h | cases h | (split at h <;> first | exact l h | cases h))
  case ite => obtain ⟨k, -, h⟩ := h; split at h <;> simp only [Option.bind_eq_some_iff] at h
              · obtain ⟨_, -, _, -, h⟩ := h; exact l h
              all_goals obtain ⟨_, -, h⟩ := h; exact l h
  case pair => obtain ⟨_, -, _, -, h⟩ := h; exact l h
  case comp => obtain ⟨_, -, _, -, h⟩ := h; exact l h
  case ask => obtain ⟨_, -, h⟩ := h; exact l h
  case keep => obtain ⟨_, -, h⟩ := h; exact l h
  all_goals exact l h
theorem Lz.of (h : Gt L a g c A B n) : Lz L a g c A B (fun _ => n) (ask · .all) := ⟨fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h.out t p
  refine ⟨x, h1, h2, fun d D e => ⟨h3 d, ?_⟩⟩
  by_cases z : d = .none
  · rw [z, back_none h1]; exact none_le _
  · exact ask_le e z (Need.le_all _)⟩

end Cost.Circuit.Lazy
