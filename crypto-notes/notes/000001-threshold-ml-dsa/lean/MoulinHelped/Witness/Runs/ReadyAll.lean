import MoulinHelped.Witness.Runs.LateHalf
import MoulinHelped.Witness.Runs.ReadyEnter
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

abbrev tb (key : KeyInfo) : Task (trio 1) := .batch univ key 4
theorem tb_holders (key : KeyInfo) : (tb key).holders = univ := rfl
@[simp] theorem size_tries (n : ℕ) : (no_index (OfNat.ofNat n : Size)).attempts = n := rfl
@[simp] theorem size_k (n : ℕ) : (no_index (OfNat.ofNat n : Size)).slots = 0 := rfl
@[simp] theorem size_keepers (n : ℕ) : (no_index (OfNat.ofNat n : Size)).signers = {1, 2, 3} := rfl
theorem tb_enough (key : KeyInfo) : (tb key).Enough :=
  ⟨show max 3 (2 * 1 + 1) ≤ #(univ : Finset (Fin 3)) by decide, show #({1, 2, 3} : Finset ℕ) = 3 by decide, by decide⟩

structure BatchEarly (key : KeyInfo) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
    (κ : Party (trio 1) → PrepResult (trio 1)) : Prop where
  dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support
  long : 1 < N
  calm : Calm (tb key) T δ r N
  done : ∀ j, after (tb key) j (L (tb key) T δ r N) = .done (κ j)
  nonce : ∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 6

structure BatchLate (g : Oracles) (key : KeyInfo) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
    (κ : Party (trio 1) → PrepResult (trio 1)) (P : List (SessionId (trio 1) × (Party (trio 1) → OutputShares))) (s₀ : State (trio 1)) (M : ℕ) : Prop where
  calm : LCalm g (tb key) univ (keepB T δ r univ key 4 P (N - 1) κ s₀)
    (fun j => batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) M
  ends : ∀ j, ∃ p, lq g (tb key) univ (keepB T δ r univ key 4 P (N - 1) κ s₀)
    (fun j => batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) M j = .done (some p)

theorem lookup_none {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) (h : ∀ p ∈ l, p.1 ≠ a) : l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have hb : (a == p.1) = false := by simpa using Ne.symm hp
    simp only [List.lookup, hb]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem lrun_done {g : Oracles} {t : Task (trio 1)} {S : Finset (Party (trio 1))} {own : Party (trio 1) → OutputShares}
    {no : Party (trio 1) → ℕ} {D₀ : Transcript (trio 1)} {q₀ : Party (trio 1) → PostCommit (trio 1) (Option ReadyBatch)} {M : ℕ} {j : Party (trio 1)}
    {p : ReadyBatch} (h : lq g t S own q₀ M j = .done (some p)) : (lrun g t S own no D₀ q₀ M j).result = some (some p) := by
  cases M with
  | zero => simp only [lrun, h, settleRun]; rfl
  | succ M => simp only [lrun, h, settleRun]; rfl

theorem lrun_ready {G} {g : Oracles} {t : Task G} {S : Finset (Party G)} {own : Party G → OutputShares} {no : Party G → ℕ} {D₀ : Transcript G}
    {q₀ : Party G → PostCommit G (Option ReadyBatch)} {M : ℕ} {j : Party G} {p : ReadyBatch}
    (hfly : ∀ n < M, ∃ f k, lq g t S own q₀ n j = .send f k) (h : lq g t S own q₀ M j = .done (some p)) :
    (lrun g t S own no D₀ q₀ M j).own = (no j, update (own j) .part (depositShare D₀.task j p (own j))) := by
  cases M with
  | zero => simp only [lrun, h, settleRun, OnlineRun.ready, Option.elim]
  | succ M =>
    obtain ⟨f, k, hf⟩ := hfly M (Nat.lt_succ_self M)
    have ho := lrun_own g t S own no D₀ q₀ hf
    have hs := (lrun_seat g t S own no D₀ q₀ M j).1
    simp only [lrun, h, settleRun, OnlineRun.ready, Option.elim, ho, hs]
    cases M <;> rfl

end MoulinHelped.Witness
