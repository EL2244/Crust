import Seed.Proof.EpochTails
import Seed.Proof.PhaseFollow
/-! # The phase's secret is set exactly when digits have been posted -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {z : w.Draws} {σ : w.State}

/-- The answer to a call is a post of digits. -/
def showsDigits {c : Core F A K G Col I V Dg Tl Root k f} : (x : c.Call) → x.Reply → Prop
  | .round .., o => ∃ y, o = some (some y) ∧ y.2.1.step = .digits
  | _, _ => False
/-- No party has gone on, and the simulator has not moved, while the secret is not set. -/
def Early {c : Core F A K G Col I V Dg Tl Root k f} (σ : c.State) : Prop :=
  σ.secret = none → σ.shift.tail = none ∧ ∀ j, ¬ (σ.mem j).went ∧ (σ.mem j).last ≠ some .digits

theorem round_digits {τ : Types} {q : Plan F τ} {H e} {m n : Member F τ} {x o} (h : round q H e m x = some (n, o)) :
    (n.last = some .digits ↔ ∃ y, o = some y ∧ y.2.1.step = .digits) ∧ (n.last = some .digits → n.went) ∧
      (¬ m.went → n.went → (∃ s ∈ m.last, s.noted) ∧ n.last = some .digits) := by
  refine ⟨?_, ?_, fun hm hn => let r := round_goes (H' := H) (a := 0) (b := 0) h hm hn rfl rfl; ⟨r.1, r.2.1⟩⟩ <;>
    rcases round_cases h with ⟨-, rfl, rfl, -⟩ | ⟨rfl, a⟩ | ⟨n, s, b, ps, sl, mv, rfl, rfl⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun e => absurd ((wait_last a).1.symm.trans e) (wait_last a).2, nofun⟩
  · refine ⟨fun e => ⟨_, rfl, mv.basic.2.2.1.trans (Option.some.inj e)⟩, fun ⟨_, e, e'⟩ => ?_⟩
    cases e
    exact congrArg some (mv.basic.2.2.1.symm.trans e')
  · nofun
  · exact fun e => absurd ((wait_last a).1.symm.trans e) (wait_last a).2
  · intro e
    obtain rfl : s = .digits := Option.some.inj e
    cases mv
    rfl

theorem out_move {j x m o} (hn : ¬ (σ.mem j).went) (ho : out z σ j x = some (m, o)) (hm : m.went) (m' : Member F w.τ) :
    ∃ n o', out z (move z σ m') j x = some (n, o') ∧ n.last = some .digits := by
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 ho
  obtain ⟨b, e0⟩ : ∃ b, (move z σ m').mem j = lift 0 b (σ.mem j) := by
    simp only [move, moveTo, push]
    split_ifs
    · exact ⟨_, by simp only [lift, Pi.zero_apply, add_zero, Option.map_id']; rfl⟩
    · exact ⟨0, (lift_zero _).symm⟩
  obtain ⟨-, hd, o', e1⟩ := round_goes (H' := tables z (move z σ m').shift) (e' := env (move z σ m').shift j) (a := 0)
    (b := b) e hn hm rfl rfl
  refine ⟨lift 0 b m, o', ?_, hd⟩
  unfold out
  rw [if_pos ⟨c.1, c.2.1, by rw [e0]; exact c.2.2.1, fun a => c.2.2.2 (by
    unfold Fail heard at a ⊢; rw [e0] at a; exact a)⟩, e0]
  exact e1

theorem wiped_step (real : Bool) (x : w.Call) : (step z σ real x).wiped =
    match x with | .erase j => insert j σ.wiped | _ => σ.wiped := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> try rfl
  rw [(record_same _ _).2.2, (le_before real _ _).2.2.2.2]

theorem gone_step (real : Bool) (h : Early σ) (x : w.Call) : Early (step z σ real x) ∧
    ((step z σ real x).secret ≠ none ↔ σ.secret ≠ none ∨ showsDigits x (reply z σ real x)) := by
  by_cases hs : σ.secret = none
  swap
  · have := secret_step (z := z) real x hs
    exact ⟨fun a => absurd (this ▸ a) hs, ⟨fun _ => .inl hs, fun _ => this ▸ hs⟩⟩
  obtain ⟨h1, h2⟩ := h hs
  by_cases hx : ∀ j y, x ≠ .round j y
  · have e := secret_other (z := z) (σ := σ) real hx
    refine ⟨fun _ => ?_, by
      rw [e]; exact ⟨.inl, fun a => a.resolve_right (by cases x <;> first | exact id | exact absurd rfl (hx _ _))⟩⟩
    cases x <;> simp only [step, clean_none h1] <;> (try split_ifs) <;> first | exact ⟨h1, h2⟩ | exact absurd rfl (hx
        _ _)
  push Not at hx
  obtain ⟨j, y, rfl⟩ := hx
  simp only [step, reply, secret_record, Early, (record_same _ _).1]
  cases ho : out z σ j y with
  | none =>
    have : before z σ real j y = σ := by rw [before, ho]
    rw [this, ho]
    refine ⟨fun _ => ⟨h1, ?_⟩, ⟨.inl, fun a => a.resolve_right fun ⟨_, a, _⟩ => by cases a⟩⟩
    rw [record, ho]
    exact h2
  | some o =>
    obtain ⟨m, o⟩ := o
    have rd := round_digits (Option.ite_none_right_eq_some.1 ho).2
    by_cases hm : m.went
    · have e : before z σ real j y = goOn z σ real m := by rw [before, ho]; exact if_pos ⟨hm, hs⟩
      have ne : (goOn z σ real m).secret ≠ none := by unfold goOn; split_ifs <;> exact nofun
      rw [e]
      refine ⟨fun a => absurd a ne, fun _ => .inr ?_, fun _ => ne⟩
      have same : ∀ s, showsDigits (.round j y) ((out z { σ with secret := s } j y).map (·.2)) := fun s => by
        rw [show out z { σ with secret := s } j y = some (m, o) from ho]
        obtain ⟨u, a, b⟩ := rd.1.1 (rd.2.2 (h2 j).1 hm).2
        exact ⟨u, congrArg some a, b⟩
      unfold goOn
      split_ifs
      · exact same _
      · exact same _
      · obtain ⟨n, o', a, b⟩ := out_move (h2 j).1 ho hm m
        rw [a]
        obtain ⟨u, c, d⟩ := (round_digits (Option.ite_none_right_eq_some.1 a).2).1.1 b
        exact ⟨u, congrArg some c, d⟩
    · have e : before z σ real j y = σ := by rw [before, ho]; exact if_neg fun a => hm a.1
      rw [e, ho]
      refine ⟨fun _ => ⟨h1, fun i => ?_⟩, .inl, fun a => a.resolve_right fun ⟨u, a, b⟩ =>
        hm (rd.2.1 (rd.1.2 ⟨u, Option.some.inj a, b⟩))⟩
      rw [record, ho]
      change ¬ (Function.update σ.mem j m i).went ∧ (Function.update σ.mem j m i).last ≠ _
      by_cases c : i = j
      · subst c; rw [Function.update_self]; exact ⟨hm, fun a => hm (rd.2.1 a)⟩
      · rw [Function.update_of_ne c]; exact h2 i
/-- Once the secret is set, the simulator keeps its first follower and the run's own polynomials. -/
theorem frozen_step (real : Bool) (h : σ.secret ≠ none) (x : w.Call) : (step z σ real x).secret = σ.secret ∧
    (step z σ real x).shift.m = σ.shift.m ∧ (step z σ real x).shift.own = σ.shift.own := by
  refine ⟨secret_step real x h, ?_⟩
  cases x <;> simp only [step] <;> (try split_ifs) <;> try first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩
  · unfold clean
    split <;> exact ⟨rfl, rfl⟩
  · rw [before_of_ne real h, (record_same _ _).1]
    exact ⟨rfl, rfl⟩

/-! ## Before the secret is set, neither the tails nor the world matter -/
variable {c : Core F A K G Col I V Dg Tl Root k f} {a b : Finset F} {t t' : F → Tl → F} {e : c.Draws} {τ : c.State}
/-- The simulator has moved on squares that are not true. -/
def Askew (τ : c.State) : Prop := τ.secret.join ≠ none ∧
  τ.shift.m.squares.getD 0 ≠ (at' c ∅ 0 ∅).squaresOf (τ.shift.own 0)
theorem early_cases (he : Early τ) (hs : τ.secret = none) (j y) :
    (before (w := at' c a t b) e τ true j y = τ ∧ before (w := at' c a t' b) e τ false j y = τ) ∨
      ∃ m o, out (w := at' c a t b) e τ j y = some (m, o) ∧ m.went ∧
        before (w := at' c a t b) e τ true j y = goOn (w := at' c a t b) e τ true m ∧
        before (w := at' c a t' b) e τ false j y = goOn (w := at' c a t' b) e τ false m := by
  have o := out_tails (a := a) (b := b) t t' (e := e) (.inr ((he hs).2 j).2) y
  cases ho : out (w := at' c a t b) e τ j y with
  | none => exact .inl ⟨by rw [before, ho], by rw [before, o, ho]⟩
  | some mo =>
    by_cases hm : mo.1.went
    · exact .inr ⟨mo.1, mo.2, rfl, hm, by rw [before, ho]; exact if_pos ⟨hm, hs⟩,
        by rw [before, o, ho]; exact if_pos ⟨hm, hs⟩⟩
    · exact .inl ⟨by rw [before, ho]; exact if_neg fun a => hm a.1, by rw [before, o, ho]; exact if_neg fun a => hm a.1⟩
theorem goOn_ne (real : Bool) (m) : (goOn z σ real m).secret ≠ none := by
  unfold goOn
  split_ifs <;> exact nofun
theorem early_same (he : Early τ) (hs : τ.secret = none) (x : c.Call)
    (h : (step (w := at' c a t b) e τ true x).secret = none) :
    reply (w := at' c a t' b) e τ false x = reply (w := at' c a t b) e τ true x ∧
      step (w := at' c a t' b) e τ false x = step (w := at' c a t b) e τ true x := by
  cases x
  case round j y =>
    have o := out_tails (a := a) (b := b) t t' (e := e) (.inr ((he hs).2 j).2) y
    rcases early_cases (a := a) (b := b) (t := t) (t' := t') (e := e) he hs j y with ⟨e1, e2⟩ | ⟨m, -, -, -, e1, -⟩
    · refine ⟨by simp only [reply, e1, e2, o], ?_⟩
      simp only [step, e1, e2, record, o]
      cases out (w := at' c a t b) e τ j y <;> rfl
    · rw [step, secret_record, e1] at h
      exact absurd h (goOn_ne _ _)
  case corrupt j =>
    exact ⟨rfl, by simp only [step, clean_none (w := at' c a t b) (he hs).1, clean_none (w := at' c a t' b) (he hs).1]⟩
  all_goals exact ⟨rfl, rfl⟩
theorem early_back (he : Early τ) (hs : τ.secret = none) (x : c.Call)
    (h : (step (w := at' c a t' b) e τ false x).secret = none) : (step (w := at' c a t b) e τ true x).secret = none :=
        by
  by_cases hx : ∀ j y, x ≠ .round j y
  · rw [secret_other (w := at' c a t b) true hx, hs]
  push Not at hx
  obtain ⟨j, y, rfl⟩ := hx
  rw [step, secret_record] at h ⊢
  rcases early_cases (a := a) (b := b) (t := t) (t' := t') (e := e) he hs j y with ⟨e1, -⟩ | ⟨m, -, -, -, -, e2⟩
  · rw [e1, hs]
  · exact absurd (e2 ▸ h) (goOn_ne _ _)
theorem askew_false (he : Early τ) (hs : τ.secret = none) (x : c.Call)
    (h : Askew (step (w := at' c a t' b) e τ false x)) :
    FalseSquares (w := at' c a t b) (step (w := at' c a t b) e τ true x) := by
  by_cases hx : ∀ j y, x ≠ .round j y
  · exact absurd (by rw [secret_other (w := at' c a t' b) false hx, hs]; rfl) h.1
  push Not at hx
  obtain ⟨j, y, rfl⟩ := hx
  obtain ⟨h2, h3⟩ := h
  rw [step, secret_record] at h2
  rw [step, (record_same (w := at' c a t' b) _ _).1] at h3
  rcases early_cases (a := a) (b := b) (t := t) (t' := t') (e := e) he hs j y with ⟨-, e2⟩ | ⟨m, u, ho, hm, e1, e2⟩
  · exact absurd (by rw [e2, hs]; rfl) h2
  rw [e2, goOn] at h2 h3
  rw [step, e1, goOn]
  by_cases d : f < #(m.out ∪ τ.exposed)
  · exact absurd (by rw [if_pos d]; rfl) h2
  rw [if_neg d, if_neg Bool.false_ne_true] at h3
  rw [if_neg d, if_pos rfl, record, show out (w := at' c a t b) e
    { τ with secret := some (some (family (w := at' c a t b) τ m 0)) } j y = some (m, u) from ho]
  refine ⟨j, ?_⟩
  dsimp only
  rw [Function.update_self]
  refine ⟨hm, not_lt.1 d, fun ⟨W, _, p, _, q⟩ => h3 ?_⟩
  change m.squares.getD 0 = (at' c a t b).squaresOf (family (w := at' c a t b) τ m 0)
  rw [p, Option.some.inj (Option.some.inj q)]
  rfl
end Seed.Phase.Game
