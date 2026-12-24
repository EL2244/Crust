import Refine.MoulinMajorityFull.Proof.LocalBase
/-! # The replay of a chain is the run of its program, step by step -/
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {α : Type}

inductive Upto (α : Type) | done (a : α) | waits (m : Option Bytes) (k : Got → Prog Query Query.Ans α) | stop | spent
def upto (X : Tables) : Prog Query Query.Ans α → Line → Upto α × Line
  | .ret a, l => (.done a, l)
  | .draw p k, l => upto X (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .fn f, k => upto X (k (X.call f)) l
    | .ora z, k => upto X (k (X.ora z)) l
    | .trade m, k => match l.trade m with
      | (some r, l') => upto X (k r) l'
      | (none, l') => if l.stopped then (.stop, l') else match l.past with | [] => (.waits m k, l') | _ => (.stop, l')
    | .leave m, k => upto X (k ()) (l.leave m)
    | .fresh pu, k => match l.fresh pu with | (some (.fresh y), l') => upto X (k (y.map X.source)) l' | (_, l') => (.stop, l')
    | .lacks a, k => match l.lacks a with | (some (.lacks b), l') => upto X (k b) l' | (_, l') => (.stop, l')
    | .create a x, k => match l.create a x with | (some (.create b), l') => upto X (k b) l' | (_, l') => (.stop, l')
    | .filled e, k => match l.filled e with | (some (.sound b), l') => upto X (k b) l' | (_, l') => (.stop, l')
    | .dec ct, k => match l.dec X ct with | (some (.dec c), l') => upto X (k c) l' | (_, l') => (.stop, l')
    | .spent, _ => (.spent, l)

/-- A line at the start of a step: the answers so far and the host, with nothing made, sent or left. -/
def Line.start (past : List Answer) (h : Option Host) : Line := ⟨past, h, [], none, none, false⟩

theorem exec_upto (X : Tables) (p : Prog Query Query.Ans α) (l : Line) :
    exec X p l = match upto X p l with
      | (.done a, l') => (.ok a, l') | (.waits _ _, l') => (.stop, l') | (.stop, l') => (.stop, l') | (.spent, l') => (.spent, l') := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact ih _ l
  | ask q k ih =>
    cases q with
    | fn g => exact ih _ l
    | ora z => exact ih _ l
    | trade m =>
      simp only [exec, upto]
      rcases l.trade m with ⟨_ | r, l'⟩
      · by_cases hs : l.stopped = true
        · simp [hs]
        · rcases hp : l.past with _ | ⟨a, rest⟩ <;> simp [hs]
      · exact ih _ _
    | leave m => exact ih _ _
    | fresh pu =>
      simp only [exec, upto]
      rcases l.fresh pu with ⟨_ | ⟨_⟩ | ⟨s⟩ | _ | _ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | lacks a =>
      simp only [exec, upto]
      rcases l.lacks a with ⟨_ | ⟨_⟩ | _ | ⟨b⟩ | _ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | create a x =>
      simp only [exec, upto]
      rcases l.create a x with ⟨_ | ⟨_⟩ | _ | _ | ⟨b⟩ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | filled e =>
      simp only [exec, upto]
      rcases l.filled e with ⟨_ | ⟨_⟩ | _ | _ | _ | ⟨b⟩ | _, l'⟩ <;> first | rfl | exact ih _ _
    | dec ct =>
      simp only [exec, upto]
      rcases l.dec X ct with ⟨_ | ⟨_⟩ | _ | _ | _ | _ | ⟨c⟩, l'⟩ <;> first | rfl | exact ih _ _
    | spent => rfl

theorem replay_gen (X : Tables) (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (r : Got) (σ : List Answer) (h : Option Host) :
    ∀ (p : Prog Query Query.Ans α) (past : List Answer) (made : List Answer) (left : Option (Option Bytes)) (l₀ : Line),
      upto X p ⟨past, none, made, none, left, false⟩ = (.waits m k, l₀) →
      exec X p ⟨past ++ .got r :: σ, h, made, none, left, false⟩ =
        exec X (k r) { l₀ with past := σ, host := h, out := none, stopped := false } := by
  intro p
  induction p with
  | ret a => intro past made left l₀ hup; simp [upto] at hup
  | draw p k' ih => intro past made left l₀ hup; exact ih _ past made left l₀ hup
  | ask q k' ih =>
    intro past made left l₀ hup
    cases q with
    | fn g => exact ih _ past made left l₀ hup
    | ora z => exact ih _ past made left l₀ hup
    | leave m' =>
      simp only [upto, Line.leave, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.leave, Bool.false_eq_true, if_false]
      exact ih () past made (some m') l₀ hup
    | spent => simp [upto] at hup
    | trade m' =>
      simp only [upto, Line.trade, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.trade, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp only [Prod.mk.injEq, Upto.waits.injEq] at hup
        obtain ⟨⟨rfl, hk⟩, rfl⟩ := hup
        cases hk
        rfl
      · cases a with
        | got r' => exact ih r' rest made none l₀ hup
        | _ => simp at hup
    | fresh pu =>
      simp only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.fresh, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | fresh y => exact ih _ rest made left l₀ hup
        | _ => simp at hup
    | lacks a' =>
      simp only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.lacks, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | lacks b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | create a' x =>
      simp only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.create, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | create b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | filled e =>
      simp only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.filled, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | sound b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | dec ct =>
      simp only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [exec, Line.dec, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | dec c => exact ih c rest made left l₀ hup
        | _ => simp at hup

theorem upto_made (X : Tables) : ∀ (p : Prog Query Query.Ans α) (l : Line), l.host = none →
    (upto X p l).2.made = l.made ∧ (upto X p l).2.host = none := by
  intro p
  induction p with
  | ret a => intro l hl; exact ⟨rfl, hl⟩
  | draw p k' ih => intro l hl; exact ih _ l hl
  | ask q k' ih =>
    intro l hl
    obtain ⟨past, host, made, out, left, stopped⟩ := l
    simp only at hl; subst hl
    cases q with
    | fn g => exact ih _ _ rfl
    | ora z => exact ih _ _ rfl
    | spent => exact ⟨rfl, rfl⟩
    | leave m' =>
      simp only [upto, Line.leave]; split
      · exact ih _ _ rfl
      · exact ih _ _ rfl
    | trade m' =>
      simp only [upto, Line.trade]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · exact ⟨rfl, rfl⟩
        · cases a <;> first | exact ih _ _ rfl | exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | _ =>
      simp only [upto, Line.fresh, Line.lacks, Line.create, Line.filled, Line.dec, Line.onHost]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · exact ⟨rfl, rfl⟩
        · cases a <;> simp <;> first | exact ih _ _ rfl | exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

theorem replay (X : Tables) (p : Prog Query Query.Ans α) (τ σ : List Answer) (h : Option Host) (m : Option Bytes)
    (k : Got → Prog Query Query.Ans α) (l₀ : Line) (hp : upto X p (Line.start τ none) = (.waits m k, l₀)) (r : Got) :
    exec X p (Line.start (τ ++ .got r :: σ) h) = exec X (k r) { Line.start σ h with left := l₀.left } := by
  have hm := upto_made X p (Line.start τ none) rfl
  rw [hp] at hm
  rw [show Line.start (τ ++ .got r :: σ) h = ⟨τ ++ .got r :: σ, h, [], none, none, false⟩ from rfl,
    replay_gen X m k r σ h p τ [] none l₀ hp]
  obtain ⟨past, host, made, out, left, stopped⟩ := l₀
  simp only at hm
  rw [hm.1]
  rfl

theorem upto_out (X : Tables) : ∀ (p : Prog Query Query.Ans α) (l : Line), l.out = none →
    match upto X p l with | (.waits m _, l') => l'.out = some m | (_, l') => l'.out = none := by
  intro p
  induction p with
  | ret a => intro l hl; exact hl
  | draw p k' ih => intro l hl; exact ih _ l hl
  | ask q k' ih =>
    intro l hl
    obtain ⟨past, host, made, out, left, stopped⟩ := l
    simp only at hl; subst hl
    cases q with
    | fn g => exact ih _ _ rfl
    | ora z => exact ih _ _ rfl
    | spent => rfl
    | leave m' =>
      cases stopped
      · exact ih () ⟨past, host, made, none, some m', false⟩ rfl
      · exact ih () ⟨past, host, made, none, left, true⟩ rfl
    | trade m' =>
      simp only [upto, Line.trade]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · rfl
        · cases a <;> first | exact ih _ _ rfl | rfl
      · rfl
    | fresh pu =>
      simp only [upto, Line.fresh, Line.onHost]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | rfl | exact ih _ _ rfl
        · cases a <;> simp <;> exact ih _ _ rfl
      · rfl
    | lacks a' =>
      simp only [upto, Line.lacks, Line.onHost]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | rfl | exact ih _ _ rfl
        · cases a <;> simp <;> exact ih _ _ rfl
      · rfl
    | create a' x =>
      simp only [upto, Line.create, Line.onHost]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | rfl | exact ih _ _ rfl
        · cases a <;> simp <;> exact ih _ _ rfl
      · rfl
    | filled e =>
      simp only [upto, Line.filled, Line.onHost]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | rfl | exact ih _ _ rfl
        · cases a <;> simp <;> exact ih _ _ rfl
      · rfl
    | dec ct =>
      simp only [upto, Line.dec, Line.onHost]
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | rfl | exact ih _ _ rfl
        · cases a <;> simp <;> exact ih _ _ rfl
      · rfl

end Refine.MoulinMajorityFull
