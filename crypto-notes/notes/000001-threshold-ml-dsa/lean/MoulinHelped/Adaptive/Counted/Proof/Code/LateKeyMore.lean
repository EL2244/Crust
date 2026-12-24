-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateKeyMore`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateAsk
import MoulinHelped.Adaptive.Counted.Proof.Code.LateHand
import MoulinHelped.Adaptive.Counted.Proof.Code.LateKey
open Common Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

theorem ev_record {no of ρ : ℕ} {rho : Shared.Gauss.Key} {T : Vec 6 Fq} {c₁ c₂ c₃ c₄ c₅ : Code} {m₁ m₂ m₃ m₄ m₅ : ℕ}
    (h₁ : Ev E v no cnt c₁ m₁) (h₂ : Ev E v of cnt c₂ m₂) (h₃ : Ev E v ρ (sized 257) c₃ m₃) (h₄ : Ev E v rho (sized a) c₄ m₄)
    (h₅ : Ev E v T (sized b) c₅ m₅) :
    Ev E v (⟨no, of, ρ, rho, T⟩ : KeyInfo) record (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ c₅)))) (m₁ + m₂ + m₃ + m₄ + m₅ + 4) :=
  ((h₁.two (h₂.two (h₃.two (h₄.two h₅)))).as (by
    rintro _ ⟨_, _, rfl, ⟨rfl, g₁⟩, _, _, rfl, ⟨rfl, g₂⟩, _, _, rfl, ⟨rfl, g₃⟩, _, _, rfl, ⟨rfl, -⟩, rfl, -⟩
    exact record_of (x := ⟨no, of, ρ, rho, T⟩) ⟨lt_of_size g₁, lt_of_size g₂⟩ (lt_of_size g₃))).le (by omega)
theorem wrapped_made : Made (2 ^ 9) fun c => ∀ E (ω : Omega) w, cellsP ω w → Ev E w ω (sized 600) c (2 ^ 14) :=
  ⟨_, fun E ω w h => ((Ev.written (ev_id h)).as fun _ => sized_le (by decide +kernel)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ask_weights {rid : Dig} {ω : Omega} (h : Ev E v rid (sized a) c m) (h' : Ev E v ω cellsP c' m') :
    Ev E v (Ask.weights rid ω) (asked β o) (.pair (.num 1) (.pair c (.comp wrapped_made.code c'))) (m + m' + 2 ^ 14 + 5) :=
  ((h.two (h'.comp (wrapped_made.spec E ω))).tag 1 (by rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩; rfl)).le (by simp only [Nat.size_one]; omega)
theorem keying_made (k : Kit G) : Made (2 ^ 20 + 2 ^ 19) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (rid : Dig) (no of : ℕ), t.Ok → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both (sized 520) (_root_.Cost.both cnt (_root_.Cost.both cnt any)))) (see t i, o, rid, no, of, ()) w →
    PlaysLate β E t o w (keygenFinish t i rid no of) any c (1415 * 2 ^ 38 + 2048 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o rid no of ht w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Plays.le
    · apply playFlight (ev_plain (ev_summed (calls (shifted_made.spec E (weightIn t.dealers.toFinset i) o)) ev_vals0)); intro r
      apply playHave (x := o .seedCoin) (s := vals) Ev.want; intro _
      apply playThen (playOn ((opened_made k).spec E β π t i o (· .seedCoin) .other ht)); intro x
      apply playOnce (calls (omega_made.spec E x.a)); intro ω _
      apply playOnce (calls (rhoOf_made.spec E fun l : Fin 12 => (x.a l).1)); intro rho _
      apply playAsk (ask_matrix Ev.wantCode); intro z
      apply playOnce (got_matrix z (rhoOf fun l : Fin 12 => (x.a l).1)); intro A _
      apply playAsk (ask_weights Ev.wantCode Ev.want); intro z'
      apply playOnce (got_weights z' rid fun l : Fin 12 => (x.a l).1); intro g _
      apply playThen
      · apply playHave (ev_counts 1536 0); intro _
        apply playHave (calls (tz_made.spec E (Answer.get (.matrix (rhoOf fun l : Fin 12 => (x.a l).1)) z.a) o)); intro _
        apply playHave (calls (tail_made.spec E (Answer.get (.weights rid fun l : Fin 12 => (x.a l).1) z'.a) o)); intro _
        exact playOn ((spread_made k).spec E β π t i o (1536, 0) _ _ .other ht fun j l => tail_zero _ _ _ j (le_trans (by decide) l))
      intro y
      apply playGuard (calls (lives_made.spec E y.a.1 y.a.2)); intro _
      apply playGuard (calls (tied_made.spec E (Answer.get (.weights rid fun l : Fin 12 => (x.a l).1) z'.a) r.a.1.sum y.a.2)); intro _
      apply playOnce (x := keyTagged r.a.1.sum o) (s := vals) ev_into; intro _ _
      apply playThen
      · apply playHave (ev_ends 4253 2597); intro _
        apply playOnce (calls (skip_made.spec E (4253, 2597) r.a.1.sum)); intro _ _
        apply playHave (step_tag false (of := of) (s := skip (4253, 2597) r.a.1.sum) (keyTagged_eq r.a.1.sum) Ev.want (ev_slim 4269 2629) (ev_slim 16 32)); intro _
        apply playHave (x := (0 : Vals)) (s := cellsT) Ev.blank; intro _
        apply playHave (ev_bool false); intro _
        apply playHave (ev_num 6 20); intro _
        exact playOn ((tagTest_made k).spec E β π t i o of 6 _ _ _ false 0 ht fun _ => rfl)
      intro _
      apply playHave (ev_record (no := no) (of := of) (ρ := t.committee) (rho := rhoOf fun l : Fin 12 => (x.a l).1) Ev.want Ev.want Ev.want
        Ev.wantCode (calls (total_made.spec E y.a.1))); intro _
      exact playOn (storing_made.spec G E β t o _ _ _ old_seats)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
