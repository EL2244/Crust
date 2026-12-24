import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndStopCount
import Rime.Mldsa87.Proof.EndStopRare
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn} {α β : Type}

theorem calls_lower {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n := by
  have := calls_via (k := 1) (c' := onSide c) (r := fun z => (call (Sum.inr z) : Prog (Empty ⊕ Z) (Two Nothing V) _)) h
    fun z => calls_call _ (by simp)
  rw [one_mul] at this
  exact this
theorem mid_steps : (mid T O).Steps Call.isOra (onSide watch) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ _ _ => trivial, fun x s hx _ => spends_of ?_ (leaves_true _), fun a s _ => calls_lower ?_⟩
  · refine calls_lower ?_
    have := calls_via (k := 1) (answer_count (O := O) s.slots x s (by simpa using hx)) (calls_route (Cn := Cn) s.slots)
    rw [one_mul] at this
    exact this
  · have := calls_via (k := 1) (ending_count (O := O) s.slots a s) (calls_route (Cn := Cn) s.slots)
    rw [mul_zero] at this
    exact Law.calls_mono this (Nat.zero_le 1)
theorem mid_own (tl : Tools) (B : Caller ρ T) (N : ℕ) (hN : Sends Call.isOra B N) :
    (mid T O).Own Call.isOra (onSide watch) B (mine ρ N) := by
  have u := tl.owns _ _ _ _ _ _ _ _ (mid T O) Call.isOra (onSide watch) B N hN
  exact u.2.2 _ _ (by unfold mine; nlinarith) (u.1 _ 1 mid_steps)
variable (Cn) in
def rare : (z : Cell ρ T) → Set (z.Ans Cn)
  | .seed (some d, _, mu) => {s | Shared d mu s}
  | _ => ∅
theorem rare_mass (fresh : Lemmas.OneRound.Lat.Fresh) :
    ∀ z : Cell ρ T, watch z → (Cell.law (Cn := Cn) z).toOuterMeasure (rare Cn z) ≤ .ofReal (ρ.K ^ 2 / 2 ^ 536) := by
  intro z hz
  cases z with
  | seed x =>
    obtain ⟨o, tk, mu⟩ := x
    cases o with
    | none => simp [watch] at hz
    | some d => exact shared_mass fresh d mu
  | _ => simp [watch] at hz
theorem mid_rare (G : Given) (B : Caller ρ T) (v : Gains) (N : ℕ) (hv : v.Bounds Call.isOra B) (hN : Sends Call.isOra B N) :
    ((mid T O).logged Call.isOra watch fun _ _ l => ∃ a ∈ l, a.2 ∈ rare Cn a.1).chance B ≤ shared ρ v N := by
  have c := (G.tools.collides _ _ _ _ (mid T O) Call.isOra watch B).2 v 2 (mine ρ N) mid_profile hv
  exact c.2 (rare Cn) _ (by positivity) (rare_mass G.fresh) (mid_own G.tools B N hN)
end Rime.Mldsa87.Ideal.Stopping
