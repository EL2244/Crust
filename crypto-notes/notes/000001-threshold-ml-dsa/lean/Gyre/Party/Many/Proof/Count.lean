import Gyre.Party.Many.Proof.CountMove
/-! # The counts of the translator

One bound on the weight of the translator's run gives all four counts: the typed calls of the translator and the parties below
it, the translator's own typed calls, its moves, and its reads of the private table. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Gyre.Engine (Setup Party)
open Gyre.Records.Typed (In)
open Gyre.Records.Typed.Tally (Within hon hon_le asks_answer)
open Gyre.Party.Bridge (Costs parsed)

section General
variable {p : Setup} {Q' σ α : Type} {R' : Q' → Type}
/-- A host that keeps an invariant and answers each move within its weight serves a bounded adversary within its budget. -/
theorem costs_frames {w : Q' → ℕ} {h : (x : Move p) → σ → Prog Q' R' (x.Reply × σ)} {I : σ → Prop} {u cH cD cO}
    (hh : ∀ x s, I s → Costs w (h x s) (weighBy u cH cD cO x) fun r => I r.2) (P : Prog (Move p) Move.Reply α) :
    ∀ (Q a F : ℕ) (s : σ), I s → P.Calls (· matches .hash _) Q → P.Calls (fun x => !(x matches .hash _)) a → Frames u P F →
      Costs w (P.serve h s) (cH * Q + cD * F + cO * a) fun _ => True := by
  induction P with
  | ret _ => intros; trivial
  | draw l k ih => intro Q a F s hs hQ ha hF b; exact ih b Q a F s hs (hQ b) (ha b) (hF b)
  | ask x k ih =>
    intro Q a F s hs hQ ha hF
    obtain ⟨q1, hQ⟩ := hQ
    obtain ⟨a1, ha⟩ := ha
    cases x
    case hash y =>
      exact ((hh _ s hs).bind fun r hr => ih r.1 (Q - 1) a F r.2 hr (hQ r.1) (ha r.1) (hF r.1)).mono
        (by have : Q - 1 + 1 = Q := Nat.sub_add_cancel q1
            simp only [weighBy]; nlinarith) fun _ h => h
    case deliver n b =>
      exact ((hh _ s hs).bind fun r hr => ih r.1 Q (a - 1) _ r.2 hr (hQ r.1) (ha r.1) (hF.2 r.1)).mono
        (by have := Nat.sub_add_cancel hF.1
            have : a - 1 + 1 = a := Nat.sub_add_cancel a1
            simp only [weighBy]; nlinarith) fun _ h => h
    all_goals
      exact ((hh _ s hs).bind fun r hr => ih r.1 Q (a - 1) F r.2 hr (hQ r.1) (ha r.1) (hF r.1)).mono
        (by have : a - 1 + 1 = a := Nat.sub_add_cancel a1
            simp only [weighBy]; nlinarith) fun _ h => h
end General

variable {p : Setup} {κ : Fixed} {K : ℕ} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {𝒜 : Adversary p} {Q a F G : ℕ}
theorem costs_inner (W : Wt p κ K) (h : Bounded 𝒜 Q a F G) (keys) :
    Costs W.w (inner κ K wide H E Ends 𝒜 keys) (W.cI * Q + unitCost W * F + moveCost W * a) fun _ => True :=
  costs_frames (I := DeskOK) (fun x s hs => (sc_answerM κ K wide H E Ends keys x).mono (by cases x <;> exact le_rfl) s hs) _ Q a F _
    (fun _ h => by cases h) (h _).1 (h _).2.1 (h _).2.2.1
/-- Where digests are free, the frames bound the cost. -/
theorem costs_parsed (W : Wt p κ K) (free : W.cI = 0) (h : Bounded 𝒜 Q a F G) (keys) :
    Costs W.w (inner κ K wide H E Ends 𝒜 keys) (W.cI * Q + (frameCost W + 128 * W.cB) * G + moveCost W * a) fun _ => True :=
  costs_frames (I := DeskOK) (sc_answerBy κ K wide H E Ends (fun n last b => sc_framesT κ K wide H E Ends
    (cost := fun fuel b => (frameCost W + 128 * W.cB) * parsed fuel b) (pays_frames κ K free) _ n last b) keys)
    _ Q a G _ (fun _ h => by cases h) (h _).1 (h _).2.1 (h _).2.2.2
/-- The private table costs nothing to the game below. -/
theorem costs_translator {w : Calls p κ K → ℕ} {n : ℕ} {keys}
    (h : Costs (Sum.elim w fun _ => 0) (inner κ K wide H E Ends 𝒜 keys) n fun _ => True) :
    Costs w (translator κ K wide H E Ends 𝒜 keys) n fun _ => True := by
  haveI : Bridge.Width := ⟨wide⟩
  refine Costs.map (Costs.map (Costs.serve (fun x T => ?_) h _))
  rcases x with x | x
  · exact Costs.map (Costs.call x le_rfl)
  · simp only [keeps]
    split
    · trivial
    · exact Costs.map (Costs.sample _ _)
/-- A typed call weighs one, and a move weighs the calls of the parties below. -/
def wServed (p : Setup) (κ : Fixed) (K : ℕ) : Wt p κ K where
  w := Sum.elim (Sum.elim (fun _ => 1) hon) fun _ => 0
  cA := 1; cP := 0; cI := 1; cB := 7 * p.N + 2 ^ 17; cS := 0; cC := 2
  hI _ := le_rfl
  hAP := le_rfl
  hB _ := hon_le
  hS _ := (if_pos trivial).le
  hC _ := (if_pos trivial).le
  hP _ := le_rfl
def wOwn (p : Setup) (κ : Fixed) (K : ℕ) : Wt p κ K where
  w := Sum.elim (fun x => (Sum.isLeft x).toNat) fun _ => 0
  cA := 1; cP := 0; cI := 1; cB := 0; cS := 0; cC := 0
  hI _ := le_rfl
  hAP := le_rfl
  hB _ _ := le_rfl
  hS _ := le_rfl
  hC _ := le_rfl
  hP _ := le_rfl
def wMoves (p : Setup) (κ : Fixed) (K : ℕ) : Wt p κ K where
  w := Sum.elim (fun x => (Sum.isRight x).toNat) fun _ => 0
  cA := 0; cP := 0; cI := 0; cB := 1; cS := 1; cC := 1
  hI _ := le_rfl
  hAP := le_rfl
  hB _ _ := le_rfl
  hS _ := le_rfl
  hC _ := le_rfl
  hP _ := le_rfl
def wPrivate (p : Setup) (κ : Fixed) (K : ℕ) : Wt p κ K where
  w := fun x => (Sum.isRight x).toNat
  cA := 0; cP := 1; cI := 1; cB := 0; cS := 0; cC := 0
  hI _ := le_rfl
  hAP := le_rfl
  hB _ _ := le_rfl
  hS _ := le_rfl
  hC _ := le_rfl
  hP _ := le_rfl
theorem le_callsOf {u m : ℕ} (hu : u ≤ 2 ^ 23 + 32 * p.N) (hm : m ≤ 2 ^ 23 + 32 * p.N) :
    1 * Q + u * F + m * a ≤ callsOf p Q a F := by
  unfold callsOf
  nlinarith [Nat.mul_le_mul_right F hu, Nat.mul_le_mul_right a hm]

theorem counts (wide : Bool) : Counts wide := fun p κ K H E Ends 𝒜 Q a F G h => by
  haveI : Bridge.Width := ⟨wide⟩
  refine ⟨fun keys => ⟨?_, ?_, ?_⟩, fun keys => ?_⟩
  · refine Costs.calls (φ := fun _ => True) (Costs.serve (fun x s => Costs.of_calls (asks_answer _ _ _ _ _ keys x s))
      (costs_translator ((costs_inner (wServed p κ K) h keys).mono (le_callsOf ?_ ?_) fun _ h => h)) _)
    all_goals simp only [unitCost, frameCost, moveCost, wServed]; omega
  · refine Costs.calls (costs_translator ((costs_inner (wOwn p κ K) h keys).mono (le_callsOf ?_ ?_) fun _ h => h))
    all_goals simp only [unitCost, frameCost, moveCost, wOwn]; omega
  · refine Costs.calls (costs_translator ((costs_parsed (wMoves p κ K) rfl h keys).mono ?_ fun _ h => h))
    simp only [frameCost, moveCost, wMoves, movesOf]; omega
  · refine Costs.calls ((costs_inner (wPrivate p κ K) h keys).mono (le_callsOf ?_ ?_) fun _ h => h)
    all_goals simp only [unitCost, frameCost, moveCost, wPrivate]; omega
end Gyre.Party.Many
