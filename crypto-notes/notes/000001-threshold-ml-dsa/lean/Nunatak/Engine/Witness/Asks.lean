import Nunatak.Engine.Statement.Bound
import Nunatak.Engine.Witness.Reaches.Paths
/-! # Asks that the dealer refuses count in the bound

The budget's `requests` counts each ask to join, adopt or deal, whatever its answer. In the model the dealer reads the seeds of
a request before it tests the tags, so an ask with false tags on a new request adds keys to those that `keyTerm` pays for. -/
noncomputable section
namespace Nunatak.Engine.Asks
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Reaches
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The two terms for keys are part of the bound on slips. -/
theorem keys_le (F : Field₂) (b : Budget) : 2 * keyTerm b ≤ slipBound F b := by
  have hr : 0 ≤ roundSound F :=
    add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hd : 0 ≤ dealerTerm F b := by
    unfold dealerTerm; generalize roundSound F = r at hr; generalize (Fintype.card F.E - 2 ^ 16 : ℕ) = m; positivity
  have hs : 0 ≤ signerTerm F b := by unfold signerTerm; generalize hiddenSound F = x; positivity
  have a1 : (0 : ℝ) ≤ b.runs ^ 2 / 2 ^ 257 := by positivity
  have a2 : (0 : ℝ) ≤ b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512 := by positivity
  have a3 : (0 : ℝ) ≤ b.parts / 2 ^ 256 := by positivity
  have a4 : (0 : ℝ) ≤ b.bodies / Fintype.card F.E := by positivity
  simp only [slipBound, kindBound]
  linarith
/-- **The bound grows with the asks.** At `2^64` asks to join, adopt or deal it is at least `2^-61` at `2^128` calls of the digest or
the MAC and at least 10 at `2^192`, and at `2^126` such asks it is at least 1 with no call of these oracles by the forger. -/
theorem sizes (F : Field₂) (b : Budget) :
    (b.requests = 2 ^ 64 → b.keys = 2 ^ 128 → 1 / 2 ^ 61 ≤ slipBound F b) ∧
    (b.requests = 2 ^ 64 → b.keys = 2 ^ 192 → 10 ≤ slipBound F b) ∧ (b.requests = 2 ^ 126 → b.keys = 0 → 1 ≤ slipBound F b) := by
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩ <;>
  · refine le_trans ?_ (keys_le F b)
    unfold keyTerm; rw [h₁, h₂]; norm_num

section Steps
variable {Q α : Type} {R : Q → Type} {o : (x : Q) → R x}
theorem path_pure {P : α → Prop} {a : α} : Reaches.Path o P (pure a : Prog Q R α) ↔ P a := .rfl
theorem path_call {x : Q} {P : R x → Prop} : Reaches.Path o P (call x) ↔ P (o x) := .rfl
theorem path_sample {P : α → Prop} {l : PMF α} : Reaches.Path o P (sample l : Prog Q R α) ↔ ∃ a ∈ l.support, P a := .rfl
theorem all_pure {P : α → Prop} {a : α} : All o P (pure a : Prog Q R α) ↔ P a := .rfl
theorem all_call {x : Q} {P : R x → Prop} : All o P (call x) ↔ P (o x) := .rfl
theorem all_sample {P : α → Prop} {l : PMF α} : All o P (sample l : Prog Q R α) ↔ ∀ a, P a := .rfl
theorem all_ite {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : All o P p) (h' : All o P p') :
    All o P (if c then p else p') := by split <;> assumption
end Steps

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M)
  (key : Party → PairKey) (roles : Roles) (n₁ n₂ t₁ t₂ : B32)
/-- An ask to deal one nonce and one attempt, with any strings and tags. -/
def ask : RAsk F M := .deal ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ t₁ t₂
/-- That ask as the first of the game with random seeds, beside a corrupt first signer. -/
def first := engine (Hook.random W ⟨roles 1, true⟩ a s piece Fpr key) a.2 ⟨roles 1, true⟩ piece (.inr (ask roles n₁ n₂ t₁ t₂))
  (RState.init F M, RandState.init)
/-- **A refused ask counts and adds keys.** No program that makes the ask keeps to a budget of no request. Whatever the oracles
answer, the dealer refuses it with positive chance, and whenever it refuses, the game has noted two keys of the hidden seed. -/
theorem refused_counts (o : (x : W.Q ⊕ Call F M) → Two W.R (Call.Reply F M) x) :
    (∀ {R : FAsk F M W → Type} {α : Type} (k : R (.inr (ask roles n₁ n₂ t₁ t₂)) → Prog (FAsk F M W) R α),
      ¬ (Prog.ask (.inr (ask roles n₁ n₂ t₁ t₂)) k).Calls FAsk.isRequest 0) ∧
    Reaches.Path o (·.1 = none) (first W a s piece Fpr key roles n₁ n₂ t₁ t₂) ∧
    All o (fun r => r.1 = none → r.2.2.hiddenKeys.length = 2) (first W a s piece Fpr key roles n₁ n₂ t₁ t₂) := by
  have hc : ¬ (⟨roles 1, true⟩ : Corruption).At roles 0 := fun h => by simp [Corruption.At, Corruption.role] at h
  have hp : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces, cap]
  have h0 : ¬ hiddenKey ⟨roles 1, true⟩ (roles (lacking 0)) := fun h => absurd (roles.injective (h rfl)) (by decide)
  have h1 : hiddenKey ⟨roles 1, true⟩ (roles (lacking 1)) := fun _ => rfl
  have h2 : ¬ hiddenKey ⟨roles 1, true⟩ (roles (lacking 2)) := fun h => absurd (roles.injective (h rfl)) (by decide)
  refine ⟨fun k h => absurd h.1 (by simp [ask, FAsk.isRequest]), ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_ne t₂
    simp only [first, ask, engine]
    rw [if_pos ⟨hc, hp⟩]
    simp only [Hook.seedsZ, Hook.seeds, Hook.fetch, Hook.random, if_neg h0, if_pos h1, if_neg h2, List.foldlM_nil, path_bind, path_map,
      RandState.init, path_pure, path_call, path_sample]
    refine ⟨{ (Classical.arbitrary (Seed F M)) with requestTag := fun _ => t }, PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [if_neg fun h => ht (by simpa using h.2.symm)]
    exact rfl
  · simp only [first, ask, engine]
    rw [if_pos ⟨hc, hp⟩]
    simp only [Hook.seedsZ, Hook.seeds, Hook.fetch, Hook.random, if_neg h0, if_pos h1, if_neg h2, List.foldlM_nil, all_bind, all_map,
      RandState.init, all_pure, all_call, all_sample]
    intro v
    refine all_ite (All.seq (all_true o _) fun _ _ h => nomatch h) fun _ => ?_
    simp [pieceLackedBy, keysOf]
end Nunatak.Engine.Asks
