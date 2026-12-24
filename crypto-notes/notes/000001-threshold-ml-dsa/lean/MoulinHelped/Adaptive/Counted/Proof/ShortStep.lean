import MoulinHelped.Adaptive.Counted.Proof.AidsCall
import MoulinHelped.Adaptive.Counted.Proof.Code.GameShort
/-! # The steps of a run in a phase of four rounds, up to its next message -/
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup} (k : Kit G)

abbrev liftFee (β : ℕ) (φ : Fees) : ℕ := big β + φ.ora + 30
abbrev beside (β : ℕ) : Cost.Rep (Stored.Links G × Stored.Side G) := Cost.both (linkedBy β) (aside β)
section
variable {k} [Bad] {w : World G} {i x : ℕ} {y : Vals} {s : State G} {l : Stored.Links G × Stored.Side G} {a : OnlineRun G}
theorem brief_ask {z g} (e : s.runs[x]? = some a) : State.fastSettle (Stored.shortHooks w i) x y (.ask z g) s l =
    Stored.up (viaIdeal (s.serve a z)) >>= fun t => State.fastSettle (Stored.shortHooks w i) x y (g t.1) t.2 l := by
  rw [State.fastSettle, e]; exact bind_map_left (m := Stored.Over G) ..
theorem brief_send {z g} (e : s.runs[x]? = some a) : State.fastSettle (Stored.shortHooks w i) x y (.send z g) s l =
    (fun t => (briefOn x a z g t.1, t.2)) <$> Stored.round w i a z y s l := by
  rw [State.fastSettle, e]; exact bind_pure_comp (m := Stored.Over G) ..
end
def Briefs (i : ℕ) (c : Code) : Prop := ∀ E β π [Lends E G k β π] δ φ [Bad] N n (w : World G) l (s : State G) (x : ℕ) y p a ww wl wx wy wn wp ws,
  n + i ≤ N → N < 2 ^ 299 → world β N w ww → beside β l wl → cnt x wx → vals y wy → upto 44 a.log.length wn →
  going β (shortKind β G) a.transcript a.party i p wp → state β n s ws → Ready s x a.transcript a.party a → a.log.length < a.transcript.past.length →
  Cost.Ex E δ (notePort β φ) (pair (pair (pair ww wl) (pair (pair wx wy) wn)) (pair wp ws)) (State.fastSettle (Stored.shortHooks w x) x y p s l)
    (Cost.both (Cost.both said (state β N)) (beside β)) c (9 * 2 ^ 38 + 142 * π + roundFee π φ + i * (520 * 2 ^ 38 + 269 * π + 2 ^ 10 * liftFee β φ))
variable {k} (h : Rounding k)
include h
theorem brief_step (next : Code) : Made (2 ^ 25 + 2 ^ 21 + next.size) fun c => ∀ i, (∀ j, i = j + 1 → Briefs k j next) → Briefs k i c :=
  ⟨_, fun i ih E β π _ δ φ _ N n w l s x y p a ww wl wx wy wn wp ws hi hn hw hl h₀ hy hm h₁ h₂ h₃ h₄ => by
    obtain ⟨e, -, -, e₃, e₄, e₅⟩ := id h₃
    have : Has _ w ww := ⟨hw⟩; have : Has _ l wl := ⟨hl⟩; have : Has _ a.log.length wn := ⟨hm⟩
    have : Has _ x wx := ⟨h₀⟩; have : Has _ y wy := ⟨hy⟩; have : Has _ p wp := ⟨h₁⟩; have : Has _ s ws := ⟨h₂⟩
    have up : ∀ v c m, Ev E v s (state β n) c m → Ev E v s (state β N) c m := fun v c m g => g.as fun _ q => q.mono (by omega)
    have gu : Ev E (pair (pair (pair ww wl) (pair (pair wx wy) wn)) (pair wp ws)) () (same (pair (pair ww wl) (pair (pair wx wy) wn))) .fst 1 :=
      ⟨_, _, rfl, rfl, le_rfl⟩
    refine' exLe (exKeep (ev_late (ev s.runs) (ev x) e) fun wa ha => ?a) ?b
    case a =>
      have : Has _ a wa := ⟨ha⟩
      refine' exFront (ev_short (ev a) (ev p)) (fun b wb g hb => ?c) (fun _ g => ?d) (fun z g wz q hz => ?e)
        (n₃ := 2 ^ 20 + 48 * 2 ^ 33 + π + roundFee π φ + i * (520 * 2 ^ 38 + 269 * π + 2 ^ 10 * liftFee β φ)) fun z g wz q hz => ?f
      case c => subst g; exact exPure (ev_pair (ev_pair ev_quiet (up _ _ _ (ev s))) (ev l))
      case d => subst g; exact exPure (ev_pair (ev_pair ev_quiet (up _ _ _ (ev s))) (ev l))
      case e =>
        subst q
        rw [brief_send e]
        refine' exMap (r := fun r u => Cost.both (Cost.both vals (state β N)) (beside β) r u ∧ r.1.2.runs = s.runs ∧ r.1.2.fast.waits = s.fast.waits)
          (Ex.from ((ev w).two ((ev x).two ((ev a).two ((ev (PartySteps.send z g)).two ((ev y).two ((up _ _ _ (ev s)).two ((ev l).two
          ((ev a.log.length).two evEnd)))))))) ?g) fun t => ev_pair (use2 (ev_three (ev x) (ev a) (Ev.soFar (s := same wz) (e := ()) rfl))
            (((ev (PartySteps.send z g)).two (ev a.log.length)).two (ev_first t.ok.1)) (s := Cost.both said (state β N)) ?h) (ev_second t.ok.1)
        case g =>
          rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, rfl, p₅, _, _, rfl, p₆, _, _, rfl, p₇, rfl⟩
          exact Made.spec h E β π δ φ N w x a z g i y s l _ _ _ _ _ _ _ _ hn p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇
        case h =>
          rintro _ _ ⟨_, _, _, rfl, p₀, p₁, rfl⟩ ⟨_, _, rfl, ⟨_, _, rfl, p₂, p₄⟩, p₃⟩
          exact (briefOn_made k).spec E β π N i x a z g a.own.2 t.a.1 _ _ _ _ _ _ p₀ p₁ hz p₂ p₄ p₃
            ⟨by rw [t.ok.2.1, e], rfl, rfl, e₃, e₄, by rw [t.ok.2.2, e₅]⟩ h₄
      case f =>
        subst q
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, q⟩ := h₁; ⟨i - 1, by have := q.1; omega⟩
        have ok : (lateKind β G).ok z := let ⟨_, _, _, _, _, _, _, _, _, _, _, q, _⟩ := h₁; q.1
        rw [brief_ask e]
        refine' exLe (exBind (Aid.ex_lift (exUse3 (ev s) (ev a) (ev_snd hz) fun _ _ _ p₀ p₁ p₂ =>
          (serve_made k).spec E β π δ (liftFee β φ) n s a z _ _ _ (by omega) p₀ p₁ p₂ ok)) fun t => ?h) ?i
        case h =>
          obtain ⟨⟨y', s'⟩, wt, ht⟩ := t
          obtain ⟨⟨o, q, q₀⟩, q₁, q₂⟩ := id ht
          obtain rfl : Answer.get z o = y' := q
          exact exUse2 gu.inRound.inRound.inRound ((going.answer (K := shortKind β G) (ev (PartySteps.ask z g))
            (⟨_, _, rfl, q₀, le_rfl⟩ : Ev E (pair _ wt) o answer (.comp .fst .snd) 3)).two
            (⟨_, _, rfl, q₁, le_rfl⟩ : Ev E (pair _ wt) s' (state β (n + 1)) (.comp .snd .snd) 3)) fun _ _ e₀ ⟨_, _, e', p₁, p₂⟩ =>
              (show _ = pair _ _ from e₀) ▸ e' ▸ ih j rfl E β π δ φ N (n + 1) w l s' x y _ a _ _ _ _ _ _ _ (by omega) hn hw hl h₀ hy hm p₁ p₂
                ⟨q₂.1 ▸ e, rfl, rfl, e₃, e₄, q₂.2 ▸ e₅⟩ h₄
        case i => rw [Nat.add_mul j 1, one_mul]; omega
    case b => generalize roundFee π φ = R; generalize liftFee β φ = F; omega, by
      have : Sized next next.size := ⟨le_rfl⟩; have : Sized (Made.code h) (2 ^ 25) := ⟨h.choose_spec.2⟩
      exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
theorem briefs_made : Made (2 ^ 26 + 2 ^ 22 + 1) (Briefs k 1) :=
  have h₀ := brief_step h (.num 0); have h₁ := brief_step h h₀.code
  ⟨h₁.code, h₁.spec 1 fun j e₁ => h₀.spec j fun _ e₃ => by omega, by
    have := h₀.choose_spec.2; have := h₁.choose_spec.2
    simp only [Made.code, Code.size, sizes] at *; omega⟩
end MoulinHelped.Adaptive.Code
