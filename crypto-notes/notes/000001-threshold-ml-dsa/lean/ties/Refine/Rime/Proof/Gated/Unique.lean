import Refine.Rime.Statement.Gated.Game
import Refine.Rime.Proof.Unique
/-! # Bound sessions: the game's readings are unique -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Common Rime.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

theorem reply_unique {i n b} {y y' : Reply φ κ} (a : ReadsReply i n b y) (a' : ReadsReply i n b y') : y = y' := by
  have early {y : Reply φ κ} (a : ReadsReply i n b y) (h : n ≠ 4) : Tie.ReadsReply i n b (plain y) := by
    cases y
    exacts [⟨a.1, nofun⟩, ⟨a.1, nofun⟩, ⟨a.1, fun _ _ e => a.2 _ _ (by cases e; rfl)⟩, absurd a.1.1.1 h]
  by_cases h : n = 4
  · subst h
    cases y <;> try exact absurd a.1.1.1 (by decide)
    · exact absurd (show 4 = 2 from a.1.1) (by decide)
    cases y' <;> try exact absurd a'.1.1.1 (by decide)
    · exact absurd (show 4 = 2 from a'.1.1) (by decide)
    rename_i e e'
    have len (e : Party (G φ κ) → List Seed) (h : ∀ j, (e j).length = BoundSessions.fourLength j) :
        ((parties (G φ κ)).map fun j => strings (e j)).map List.length = (parties (G φ κ)).map fun j => 48 * BoundSessions.fourLength j := by
      rw [List.map_map]; refine List.map_congr_left fun j _ => ?_
      simp [strings, List.length_flatMap, h j, Nat.mul_comm]
    have q : ((parties (G φ κ)).map fun j => strings (e j)) = (parties _).map fun j => strings (e' j) := by
      rw [← cuts_flatten ((parties (G φ κ)).map fun j => strings (e j)), ← cuts_flatten ((parties (G φ κ)).map fun j => strings (e' j)),
        len e a.1.1.2, len e' a'.1.1.2, ← List.flatMap_def, ← List.flatMap_def]
      exact congrArg _ (a.1.2.trans a'.1.2.symm)
    exact congrArg _ (funext fun j => (chunks_flatMap (by decide) _).symm.trans
      ((congrArg (chunks 48) (map_same q (List.mem_finRange j))).trans (chunks_flatMap (by decide) _)))
  · have := Tie.reply_unique (early a h) (early a' h)
    cases y <;> cases y' <;> first | exact absurd a.1.1.1 h | exact absurd a'.1.1.1 h | (cases this; rfl) | cases this
theorem commit_unique (hρ : ρ ∈ served) {i hd b} {y y'} (a : ReadsCommit (φ := φ) (κ := κ) i hd b y) (a' : ReadsCommit i hd b y') : y = y' := by
  obtain ⟨salt, S, hds⟩ := y
  obtain ⟨salt', S', hds'⟩ := y'
  have e := a.1.symm.trans a'.1
  simp only [commitRequest, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj (List.append_cancel_left e) (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e rfl
  obtain rfl : S = S' := Subtype.ext (setNo_same hρ e2)
  rw [members_eq, members_eq] at e
  rw [inj_B.1 e1, show hds = hds' from funext fun j => if c : j ∈ S.1 then row_same e ((mem_listOf ..).2 c) else
    (a.2.2.2 j c).trans (a'.2.2.2 j c).symm]
theorem sign_unique {i hd S b} {y y'} (a : ReadsSign (φ := φ) (κ := κ) i hd S b y) (a' : ReadsSign i hd S b y') : y = y' := by
  have e := a.1.symm.trans a'.1
  simp only [signRequest, signBytes, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj (List.append_cancel_left e) (by rw [row_length, row_length])
  exact Prod.ext (funext fun j => if c : j ∈ S.1 then row_same e1 ((mem_listOf ..).2 c) else (a.2.1 j c).trans (a'.2.1 j c).symm)
    (funext fun j => if c : j ∈ S.1.erase i then row_same e2 ((mem_listOf ..).2 c) else (a.2.2 j c).trans (a'.2.2 j c).symm)
theorem unique : Unique := fun _ _ hρ _ _ _ => ⟨fun _ _ a _ a' => reply_unique a a', fun _ _ a _ a' => commit_unique hρ a a',
  fun _ _ _ a _ a' => sign_unique a a'⟩
end Rime.Tie.Gated.Play
