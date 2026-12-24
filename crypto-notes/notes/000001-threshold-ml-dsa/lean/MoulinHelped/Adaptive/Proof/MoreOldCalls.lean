import MoulinHelped.Adaptive.Proof.MoreLagDefs
import MoulinHelped.Adaptive.Proof.MoreSigner
/-! # Which calls the steps make -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {i j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

section
variable {Q β γ : Type} {R : Q → Type} {K : Q → Prop}
/-- Each call of the program meets K. -/
def Asks (K : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks K (k b)
  | .ask c k => K c ∧ ∀ a, Asks K (k a)
theorem Asks.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Asks K p) (hf : ∀ a, Asks K (f a)) : Asks K (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem Asks.map {p : Prog Q R β} (h : Asks K p) (f : β → γ) : Asks K (f <$> p) := h.bind (f := fun a => pure (f a)) fun _ => trivial
theorem asks_call {c : Q} (h : K c) : Asks K (call c : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem asks_each : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (∀ i, Asks K (f i)) → Asks K (each n f)
  | 0, _, _ => trivial
  | n + 1, f, h => by
    simp only [each]
    exact (h 0).bind fun _ => (asks_each n _ fun i => h i.succ).bind fun _ => trivial
theorem Goes.asks {κ : Type} {B : (c : Q) → κ → PMF (R c × κ)} {p : Prog Q R β} {l τ b l'} (h : Goes B p l τ b l') (a : Asks K p) : ∀ e ∈ τ, K e.1 := by
  induction h with
  | ret => exact fun _ h => nomatch h
  | ask _ _ ih => exact fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ a.1) (ih (a.2 _) e)
end
/-- The call names an attempt of six rounds, or a block from m on, or neither. -/
def Fits (Sx : ℕ → ℕ → Prop) (m : ℕ) (c : IdealSigner.Call) : Prop := Touch (fun b i => Sx (b / 8) (4 * (b % 8) + i)) c ∧ New m c
variable {m : ℕ} {a : OnlineRun G} {x : Step}
theorem asks_via {β : Type} (p : X β) : Asks (Fits Sx m) (viaIdeal p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨⟨trivial, trivial⟩, ih⟩
theorem six_at {no k : ℕ} (lt : k < 32) (h : Sx no k) :
    Sx ((8 * no + k / 4) / 8) (4 * ((8 * no + k / 4) % 8) + (Fin.ofNat 4 k).val) := by
  have e₁ : (8 * no + k / 4) / 8 = no := by omega
  have e₂ : 4 * ((8 * no + k / 4) % 8) + (Fin.ofNat 4 k).val = k := by simp only [Fin.ofNat]; omega
  rwa [e₁, e₂]
theorem asks_step {key : KeyInfo} {req : List ℕ × Bytes} {σ : OutputShares} {M : Mat} (h : ∀ k, Names req.1 x k → Sx a.own.1 k) :
    Asks (Fits Sx m) (Sim.step key a req σ x M) := by
  unfold Sim.step
  refine (asks_each _ _ fun k => ?_).bind fun _ => trivial
  cases x with
  | other | commit | release | tag => trivial
  | w A img =>
    dsimp only; split_ifs with e
    · refine Asks.map (asks_call ?_) _
      exact ⟨six_at k.2 (h k e), trivial⟩
    · trivial
  | testValue c =>
    dsimp only
    rcases e : c k with _ | v
    · trivial
    · refine Asks.map (asks_call ?_) _
      exact ⟨six_at k.2 (h k (by simp [Names, e])), trivial⟩
  | accept c =>
    dsimp only
    rcases e : c k with _ | v
    · trivial
    · refine Asks.map (asks_call ?_) _
      exact ⟨six_at k.2 (h k (by simp [Names, e])), trivial⟩
theorem asks_pull {L : List (Moved G)} (h : ∀ k, Names (a.transcript.past.getD 1 {}).request.1 x k → Sx a.own.1 k) : Asks (Fits Sx m) (pull a L x) := by
  unfold pull
  split
  · split
    · dsimp only
      split_ifs
      · exact (asks_via _).bind fun _ => asks_step h
      · exact asks_step h
    · trivial
  · trivial
theorem asks_opening [Bad] (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (c : Coins G) :
    Asks (Fits Sx (8 * w.committed.length)) (Sim.opening w a κ k c) := by
  unfold Sim.opening
  dsimp only
  split
  · split
    · refine Asks.bind (asks_call ?_) fun _ => Asks.bind (asks_call ?_) fun _ => Asks.bind (asks_call ?_) fun _ =>
        Asks.bind (asks_call ?_) fun _ => Asks.bind (asks_call ?_) fun _ => trivial
      all_goals exact ⟨trivial, trivial⟩
    · refine (asks_each _ _ fun _ => Asks.map (asks_call ?_) _).bind fun _ => trivial
      exact ⟨trivial, Nat.le_add_right _ _⟩
    · trivial
  · trivial
end MoulinHelped.Adaptive.More
