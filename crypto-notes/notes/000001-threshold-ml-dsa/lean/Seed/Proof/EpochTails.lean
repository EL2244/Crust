import Seed.Proof.Phase
/-! # What the phase's simulator reads of the tails -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} {c : Core F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col]
  [Fintype F] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl]

abbrev at' (c : Core F A K G Col I V Dg Tl Root k f) (a : Finset F) (t : F → Tl → F) (b : Finset F) :
    Game F A K G Col I V Dg Tl Root k f := ⟨c, a, t, b⟩
/-- No honest round reads a true tail point: digits are posted only once the secret is set, and the simulator then has
tails of its own. -/
def Calm (τ : c.State) : Prop := (τ.secret = none → τ.shift.tail = none ∧ ∀ j, (τ.mem j).last ≠ some .digits) ∧
  ∀ a, τ.secret = some (some a) → τ.shift.tail ≠ none
theorem round_tails {τ : Types} (q : Plan F τ) (H : Tables F τ) (j : F) (s tl tl')
    {m : Member F τ} (h : m.last ≠ some .digits) (x) : Phase.round q H ⟨j, s, tl'⟩ m x = Phase.round q H ⟨j, s, tl⟩ m
        x := by
  unfold Phase.round
  cases e : m.last with
  | none => rfl
  | some l => cases l <;> first | exact absurd e h | rfl
theorem wait_last {τ : Types} {q : Plan F τ} {m n : Member F τ} {x} (h : Waits q m x n) :
    n.last = m.last ∧ m.last ≠ some .digits := by
  obtain ⟨s', t', en⟩ := noted_is (q := q) (m := m) x
  rcases h with ⟨a, -, rfl⟩ | ⟨t, a, b, rfl | ⟨_, -, -, rfl⟩⟩
  · refine ⟨?_, by rw [a]; nofun⟩
    obtain ⟨_, _, _, e, -⟩ := split_catchUp q m x
    rw [e]
  · exact ⟨by rw [en], by rw [a]; rintro ⟨⟩; cases b⟩
  · exact ⟨by rw [en], by rw [a]; rintro ⟨⟩; cases b⟩
theorem out_digits {e : w.Draws} {τ : w.State} {j x m o}
    (h : out e τ j x = some (m, o)) (hl : m.last = some .digits) : m.went := by
  rcases round_cases (Option.ite_none_right_eq_some.1 h).2 with ⟨-, rfl, -⟩ | ⟨-, a⟩ | ⟨n, s, b, ps, sl, mv, rfl, -⟩
  · cases hl
  · exact absurd ((wait_last a).1.symm.trans hl) (wait_last a).2
  · cases hl
    cases mv
    rfl
theorem Calm.step' {e : w.Draws} {τ : w.State} (h : Calm τ) (x : w.Call) :
    Calm (Game.step e τ false x) := by
  cases x
  case corrupt j =>
    simp only [Game.step]
    split_ifs
    · exact h
    · refine ⟨fun s => ?_, fun a s => ?_⟩
      · rw [clean_none (h.1 s).1]
        exact h.1 s
      · have := h.2 a s
        unfold clean
        split
        · exact this
        · exact nofun
    · exact h
  case fix t =>
    simp only [Game.step]
    split_ifs <;> exact h
  case round j x =>
    have sh := (record_same (z := e) (σ := before e τ false j x) j x).1
    have se := secret_record (z := e) (σ := before e τ false j x) j x
    simp only [Game.step]
    by_cases s0 : τ.secret = none
    swap
    · rw [before_of_ne false s0] at sh se ⊢
      exact ⟨fun s => absurd (se.symm.trans s) s0, fun a s => sh ▸ h.2 a (se.symm.trans s)⟩
    cases ho : out e τ j x with
    | none =>
      have : before e τ false j x = τ := by rw [before, ho]
      rw [this, record, ho]
      exact h
    | some o =>
      obtain ⟨m, o⟩ := o
      by_cases c : m.went
      · have eb : before e τ false j x = goOn e τ false m := by
          rw [before, ho]
          exact if_pos ⟨c, s0⟩
        rw [Calm, sh, se, eb]
        unfold goOn
        rw [if_neg Bool.false_ne_true]
        split_ifs
        · exact ⟨nofun, nofun⟩
        · exact ⟨nofun, fun _ _ => nofun⟩
      · have eb : before e τ false j x = τ := by
          rw [before, ho]
          exact if_neg fun a => c a.1
        rw [eb, record, ho]
        refine ⟨fun _ => ⟨(h.1 s0).1, fun i => ?_⟩, fun a s => absurd (s0.symm.trans s) nofun⟩
        dsimp only
        change (Function.update τ.mem j m i).last ≠ _
        by_cases hi : i = j
        · rw [hi, Function.update_self]
          exact fun l => c (out_digits ho l)
        · rw [Function.update_of_ne hi]
          exact (h.1 s0).2 i
  all_goals exact h
theorem out_tails {a b : Finset F} (t t' : F → Tl → F) {e : c.Draws} {τ : c.State} {j : F}
    (h : τ.shift.tail ≠ none ∨ (τ.mem j).last ≠ some .digits) (x) :
    out (w := at' c a t' b) e τ j x = out (w := at' c a t b) e τ j x := by
  have : Phase.round c.plan (Core.tables e τ.shift) (env (w := at' c a t' b) τ.shift j) (τ.mem j)
      (filtered (w := at' c a t b) τ x) = Phase.round c.plan (Core.tables e τ.shift)
      (env (w := at' c a t b) τ.shift j) (τ.mem j) (filtered (w := at' c a t b) τ x) := by
    rcases h with h | h
    · obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 h
      simp only [env, hT, Option.getD_some]
    · exact round_tails _ _ _ _ _ _ h _
  have hf : Fail (w := at' c a t' b) τ j x = Fail (w := at' c a t b) τ j x := rfl
  unfold out
  rw [hf]
  exact congrArg (ite _ · none) this
/-- The simulator reads the tails at 0, at exposed parties and at a party that the call exposes. -/
theorem tail_read {a b : Finset F} {t t' : F → Tl → F} {e : c.Draws} {τ : c.State} (h : Calm τ) (x : c.Call)
    (hs : (∀ j, x ≠ .erase j) → τ.secret ≠ some none)
    (h3 : ∀ j, j = 0 ∨ j ∈ τ.exposed ∨ (x = .corrupt j ∧ j ∉ τ.wiped ∧ j ∉ a) → t' j = t j) :
    reply (w := at' c a t' b) e τ false x = reply (w := at' c a t b) e τ false x ∧
      step (w := at' c a t' b) e τ false x = step (w := at' c a t b) e τ false x := by
  cases x
  case corrupt j =>
    refine ⟨rfl, ?_⟩
    by_cases hc : j ∈ τ.wiped ∪ τ.exposed ∪ a
    · simp only [step, if_pos hc]
    · have : clean (w := at' c a t' b) τ j = clean (w := at' c a t b) τ j := by
        have := h3 j (.inr (.inr ⟨rfl, fun d => hc (by simp [d]), fun d => hc (by simp [d])⟩))
        unfold clean
        cases τ.shift.tail with
        | none => rfl
        | some T => simp only [this]; rfl
      simp only [step, if_neg hc, this]
  case round j x =>
    replace hs := hs nofun
    have calm : ∀ {τ : c.State}, Calm τ → τ.secret ≠ some none →
        τ.shift.tail ≠ none ∨ (τ.mem j).last ≠ some .digits := fun {τ} h hs => by
      cases s : τ.secret with
      | none => exact .inr ((h.1 s).2 j)
      | some o =>
        cases o with
        | none => exact absurd s hs
        | some v => exact .inl (h.2 v s)
    have o1 := out_tails (a := a) (b := b) t t' (e := e) (calm h hs) x
    have mv : ∀ m, move (w := at' c a t' b) e τ m = move (w := at' c a t b) e τ m := fun m => by
      have e1 : ∀ u : Tl → F, through (insert 0 τ.exposed) (fun x => if x = 0 then u else t' x) =
          through (insert 0 τ.exposed) fun x => if x = 0 then u else t x := fun u => funext fun y =>
        Uq.through_congr (fun l hl => by
          split_ifs with l0
          · rfl
          · exact h3 l (.inr (.inl ((mem_insert.1 hl).resolve_left l0)))) y
      simp only [move, moveTo, h3 0 (.inl rfl), e1]
      rfl
    have eb : before (w := at' c a t' b) e τ false j x = before (w := at' c a t b) e τ false j x := by
      unfold before
      rw [o1]
      split
      · simp only [goOn, mv]
        rfl
      · rfl
    have o2 : out (w := at' c a t' b) e (before (w := at' c a t b) e τ false j x) j x =
        out (w := at' c a t b) e (before (w := at' c a t b) e τ false j x) j x := by
      refine out_tails t t' ?_ x
      unfold before
      split
      · split_ifs with hc
        · unfold goOn
          rw [if_neg Bool.false_ne_true]
          split_ifs
          · exact .inr ((h.1 hc.2).2 j)
          · exact .inl nofun
        · exact calm h hs
      · exact calm h hs
    refine ⟨by simp only [reply, eb, o2], ?_⟩
    simp only [step, eb, record, o2]
    cases out (w := at' c a t b) e (before (w := at' c a t b) e τ false j x) j x <;> rfl
  all_goals exact ⟨rfl, rfl⟩
end Seed.Phase.Game
