import MoulinHelped.Witness.Fast.DuoPathStart
import MoulinHelped.Witness.Runs.MoreKey
open Common MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Witness (hon PathN)

def StartOfKeyed : Prop := ∀ (G : Setup) (g : Oracles) (ρ : ℕ) (mk : Task G) (T : Table G) (δ : Row → ℕ → Pair) (n : ℕ)
    (key : KeyInfo) (w : World G) (s : State G) (xs : List (Move G)) (K : Size), G.Ok → mk = .keygen ρ → 0 < G.maxBatches →
    2 * #(hon mk) ≤ G.maxRuns → PathN g Play.init xs (w, (s, false)) → More.Keyed g mk T δ n key w s →
    Start (.batch (G.members ρ) key K) key w s ∧ (∃ u : ℕ → Vals, ∀ x ∈ s.stored, x.2.1 = key → x.2.2 = curve (G.f ρ) u (G.point x.1)) ∧
      (∀ y ∈ w.committed, y.2 = 0) ∧ s.attemptsSpent = 0 ∧ key.committee = ρ

def BatchReadyC : Prop := ∀ (G : Setup) (g : Oracles) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (t : Task G)
    (w₀ : World G) (s₀ : State G) (u : ℕ → Vals) (hne : (hon t).Nonempty), G.Ok → t = .batch S key K → t.Ok → K.slots = 0 →
    K.attempts = 4 → Start t key w₀ s₀ → (∀ x ∈ s₀.stored, x.2.1 = key → x.2.2 = curve (G.f key.committee) u (G.point x.1)) →
    (∀ y ∈ w₀.committed, y.2 = 0) →
    ∃ (xs : List (Move G)) (z₁ : Play G) (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (s : State G)
      (D : Transcript G) (said : Response G), PathN g (w₀, (s₀, false)) xs z₁ ∧
      (said, (w, (s, false))) ∈ (step Task.plan (at' Task.plan g) (.online (.next c r p)) z₁).support ∧
      D.task = t ∧ s.attemptsSpent = s₀.attemptsSpent ∧ (∀ x ∈ s₀.stored, x ∈ s.stored) ∧
      (∃ a pool, s.runs[c]? = some a ∧ a.party = (hon t).max' hne ∧ a.transcript = D ∧ a.result = some (some pool) ∧
        (a.party ∉ t.signers → said = .sent { sum := depositShare t a.party pool a.own.2 })) ∧
      ∀ j ∈ hon t, ∃ (i : ℕ) (a : OnlineRun G) (pool : ReadyBatch), s.runs[i]? = some a ∧ a.party = j ∧ a.transcript = D ∧
        a.result = some (some pool) ∧ pool.key = key ∧ pool.image 0 ≠ none
end MoulinHelped.Fast.Witness
