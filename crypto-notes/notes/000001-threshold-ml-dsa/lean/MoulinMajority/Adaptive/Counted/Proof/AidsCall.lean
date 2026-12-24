import Moulin.Counted.PhiState
import MoulinMajority.Adaptive.Counted.Proof.Code.SimFirst
import MoulinMajority.Adaptive.Counted.Proof.Plan
/-! # The calls of the book, and the aids that make one call -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code.Aid
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Simulator Safe
open Cost.Data (code)
open Moulin.Engine (nth)
open Stored (Note up)
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {v : Val} {c c' : Code} {β m m' s no : ℕ} {I : SessionId G}

/-- A call is its tag with its content. -/
theorem ex_note {x : Note G} {y : α} {r : Cost.Rep α} (t : ℕ) (h : Ev E v y r c m)
    (H : ∀ a, r y a → (notePort β φ).call x (.inl (pair (num t) a)) ∧ a.size ≤ s) (e : t < 16 := by decide) :
    Cost.Ex E δ (notePort β φ) v (call x) ((notePort β φ).reply x) (.comp .ask (.pair (.num t) c)) (m + s + (notePort β φ).fee x + 16) :=
  have : t.size ≤ 4 := Nat.size_le.2 e
  exLe (Safe.asked (s := s + 6) ((evTag t).two h) fun _ ⟨_, a, q, g, p⟩ => by
    subst q g; exact ⟨(H a p).1, by have := (H a p).2; simp only [Val.size]; omega, le_rfl⟩) (by omega)
theorem ex_fresh (h : Ev E v I rid c m) :
    Cost.Ex E δ (notePort β φ) v (call (Note.fresh I)) (streams I.1) (.comp .ask (.pair (.num 3) c)) (m + 2 ^ 30 + φ.show + 16) :=
  ex_note (x := .fresh I) 3 h fun a p => ⟨⟨a, rfl, p⟩, p.2.1.2⟩
theorem ex_coins (h : Ev E v I rid c m) :
    Cost.Ex E δ (notePort β φ) v (call (Note.coins I)) (maybe (coinsAt I.1)) (.comp .ask (.pair (.num 4) c)) (m + 2 ^ 30 + φ.sec + 16) :=
  ex_note (x := .coins I) 4 h fun a p => ⟨⟨a, rfl, p⟩, p.2.1.2⟩
theorem ex_marked (h : Ev E v no cnt c m) :
    Cost.Ex E δ (notePort (G := G) β φ) v (call (Note.marked no)) (maybe moved) (.comp .ask (.pair (.num 7) c)) (m + 301 + φ.sec + 16) :=
  ex_note (x := .marked no) 7 h fun a p => ⟨⟨a, rfl, p⟩, p.2⟩
theorem ex_mark {y : Moved G} (h : Ev E v no cnt c m) (h' : Ev E v y moved c' m') : Cost.Ex E δ (notePort β φ) v (call (Note.mark no y)) any
    (.comp .ask (.pair (.num 6) (.pair c (.pair c' (.num 0))))) (m + (m' + 1 + 1) + 1 + (2 ^ 40 + 304) + φ.sec + 16) :=
  ex_note (x := .mark no y) 6 (h.two (h'.two evEnd)) (by
    rintro _ ⟨a, _, rfl, p, b, _, rfl, p', rfl⟩
    exact ⟨⟨a, b, rfl, p, p'⟩, by have := p.2; have := p'.2.2.2.1; simp only [Val.size, Nat.size_zero]; omega⟩)
theorem ex_bump {o : OutputShares} (h : Ev E v no cnt c m) (h' : Ev E v o keep c' m') (e : Quiet o) : Cost.Ex E δ (notePort (G := G) β φ) v
    (call (Note.bump no o)) any (.comp .ask (.pair (.num 8) (.pair c (.pair c' (.num 0))))) (m + (m' + 1 + 1) + 1 + (2 ^ 38 + 304) + φ.sec + 16) :=
  ex_note (x := .bump no o) 8 (h.two (h'.two evEnd)) (by
    rintro _ ⟨a, _, rfl, p, b, _, rfl, p', rfl⟩
    exact ⟨⟨a, b, rfl, p, p', e⟩, by have := p.2; have := p'.1; simp only [Val.size, Nat.size_zero]; omega⟩)

abbrev oraCode : Code := .comp (.comp .ask .id) (.pair (.num 0) .snd)
theorem ex_lift {p : Box.X α} {r} (h : Cost.Ex E δ (oraPort β (big β + φ.ora + 30)) v p r c m) :
    Cost.Ex E δ (notePort (G := G) β φ) v (up (viaIdeal p)) r (viaCode c .id oraCode) (m + 7) :=
  ex_up (lift_via β (J := boxPort β φ) (fun t => Vias.of (fun _ _ g => by cases g.1) fun z u g => by
    obtain rfl := Sum.inl.inj g.1
    exact ⟨_, (Simulator.ex_ora (w := pair (num 0) (code z)) ⟨rfl, rfl, g.2⟩).after (v := pair t (code z)) (c' := .pair (.num 0) .snd) rfl,
      by simp only [oraPort, Nat.size_zero]; omega⟩) p v r c m h)
theorem dithers_made : Made (2 ^ 9) fun c => ∀ (G : Setup) [Fair G] E δ β φ (I : SessionId G) j wI, rid I wI → j ∈ seats I.1 →
    Cost.Ex E δ (notePort β φ) (pair wI (code j)) (Stored.dithers I j) diths c (2 ^ 31 + φ.sec) :=
  ⟨_, fun G _ E δ β φ I j wI h e => by
    refine exLe (exMap (ex_coins (ev_fst' h)) fun o =>
      Ev.caseOption (·.elim 0 fun ω : Coins G => nth (ω.dith j)) (ev_snd o.ok) (noDith_made.spec E _) fun ω =>
        (atSeats.get (s := fun e => diths (nth e)) ((ev_snd ω.ok).place 0 fun _ p => p.1.1) (fetch (r := seat) ⟨rfl, seat_size j⟩) e).as fun _ => id) ?_
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Aid
