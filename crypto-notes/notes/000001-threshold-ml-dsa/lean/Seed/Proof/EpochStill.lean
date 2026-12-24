import Seed.Proof.EpochTails
/-! # Calls that are not the move read neither the target's draws nor the tails at 0 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} {c : Core F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col]
  [Fintype F] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl]

abbrev redraw (e : c.Draws) (fl : V → Bool) (fr : V → F) : c.Draws := { e with flip := fl, fresh := fr }
/-- The call makes the simulator move. -/
def Trig (e : w.Draws) (τ : w.State) (x : w.Call) : Prop := ∃ j y m o, x = .round j y ∧ out e τ j y = some (m, o) ∧
  m.went ∧ τ.secret = none ∧ #(m.out ∪ τ.exposed) ≤ f
theorem Calm.quiet {τ : c.State} (h : Calm τ) (hs : τ.secret ≠ some none) (j : F) :
    τ.shift.tail ≠ none ∨ (τ.mem j).last ≠ some .digits := by
  cases s : τ.secret with
  | none => exact .inr ((h.1 s).2 j)
  | some o =>
    cases o with
    | none => exact absurd s hs
    | some v => exact .inl (h.2 v s)
theorem before_still {e : w.Draws} {τ : w.State} {j x} (h : ¬ Trig e τ (.round j x)) :
    before e τ false j x = if τ.secret = none ∧ ∃ m o, out e τ j x = some (m, o) ∧ m.went then
      { τ with secret := some none } else τ := by
  unfold before
  split
  · rename_i m o ho
    by_cases d : m.went ∧ τ.secret = none
    · rw [if_pos d, if_pos ⟨d.2, m, o, ho, d.1⟩, goOn, if_pos (not_le.1 fun a => h ⟨j, x, m, o, rfl, ho, d.1, d.2, a⟩)]
    · rw [if_neg d, if_neg]
      rintro ⟨a, m', o', ho', b⟩
      cases ho.symm.trans ho'
      exact d ⟨b, a⟩
  · rename_i ho
    rw [if_neg]
    rintro ⟨-, m, o, ho', -⟩
    cases ho.symm.trans ho'
theorem still {a b : Finset F} {t t' : F → Tl → F} {e : c.Draws} {τ : c.State} (h : Calm τ) (x : c.Call)
    (hs : (∀ j, x ≠ .erase j) → τ.secret ≠ some none) (h0 : 0 ∉ c.base.committee) (ht : ∀ j ≠ 0, t' j = t j)
    (hx : ¬ Trig (w := at' c a t b) e τ x) (fl fr) :
    reply (w := at' c a t' b) (redraw e fl fr) τ false x = reply (w := at' c a t b) e τ false x ∧
      step (w := at' c a t' b) (redraw e fl fr) τ false x = step (w := at' c a t b) e τ false x := by
  cases x
  case corrupt j =>
    refine ⟨rfl, ?_⟩
    simp only [step]
    split_ifs with h1 h2
    · rfl
    · have : clean (w := at' c a t' b) τ j = clean (w := at' c a t b) τ j := by
        have := ht j fun d => h0 (d ▸ h2.1)
        unfold clean
        cases τ.shift.tail with
        | none => rfl
        | some T => simp only [this]; rfl
      rw [this]
    · rfl
  case round j x =>
    replace hs := hs nofun
    have o0 : ∀ τ : c.State, out (w := at' c a t' b) (redraw e fl fr) τ j x = out (w := at' c a t' b) e τ j x :=
      fun _ => rfl
    have o1 := (o0 τ).trans (out_tails (a := a) (b := b) t t' (e := e) (h.quiet hs j) x)
    have eb : before (w := at' c a t' b) (redraw e fl fr) τ false j x = before (w := at' c a t b) e τ false j x := by
      rw [before_still hx, before_still (w := at' c a t' b) fun ⟨j', y, m, o, e1, e2, e3⟩ => hx (by
        cases e1; exact ⟨j, x, m, o, rfl, o1 ▸ e2, e3⟩), o1]
    have o2 : out (w := at' c a t' b) (redraw e fl fr) (before (w := at' c a t b) e τ false j x) j x =
        out (w := at' c a t b) e (before (w := at' c a t b) e τ false j x) j x := by
      refine (o0 _).trans (out_tails t t' ?_ x)
      rw [before_still hx]
      split_ifs <;> exact h.quiet hs j
    refine ⟨by simp only [reply, eb, o2], ?_⟩
    simp only [step, eb, record, o2]
    cases out (w := at' c a t b) e (before (w := at' c a t b) e τ false j x) j x <;> rfl
  all_goals exact ⟨rfl, rfl⟩
theorem record_secret (e : w.Draws) (τ : w.State) (s j x) :
    record e { τ with secret := s } j x = { record e τ j x with secret := s } := by
  unfold record
  rw [show out e { τ with secret := s } j x = out e τ j x from rfl]
  cases out e τ j x <;> rfl
/-- Once the secret is set, only the call secret reads it. -/
theorem step_secret {e : w.Draws} {τ : w.State} (h : τ.secret ≠ none) {s} (hs : s ≠ none) {x : w.Call} (hx : x ≠
    .secret) :
    reply e { τ with secret := s } false x = reply e τ false x ∧
      step e { τ with secret := s } false x = { step e τ false x with secret := s } := by
  cases x
  case secret => exact absurd rfl hx
  case round j x =>
    simp only [reply, step]
    rw [before_of_ne false h, before_of_ne (σ := { τ with secret := s }) false hs]
    exact ⟨rfl, record_secret e τ s j x⟩
  case corrupt j =>
    refine ⟨rfl, ?_⟩
    have : (clean { τ with secret := s } j).mem = (clean τ j).mem ∧
        (clean { τ with secret := s } j).shift = (clean τ j).shift := by
      unfold clean
      dsimp only
      split <;> exact ⟨rfl, rfl⟩
    simp only [step, this]
    split_ifs <;> rfl
  case fix t =>
    refine ⟨rfl, ?_⟩
    simp only [step]
    rw [show Signed { τ with secret := s } = Signed τ from rfl]
    split_ifs <;> rfl
  all_goals exact ⟨rfl, rfl⟩
theorem shift_keeps {e : w.Draws} {τ : w.State} (h : τ.secret ≠ none) (x : w.Call) :
    (step e τ false x).shift.m = τ.shift.m ∧ (step e τ false x).shift.own = τ.shift.own := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> try first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩
  · unfold clean
    split <;> exact ⟨rfl, rfl⟩
  · rw [before_of_ne false h, (record_same _ _).1]
    exact ⟨rfl, rfl⟩
end Seed.Phase.Game
