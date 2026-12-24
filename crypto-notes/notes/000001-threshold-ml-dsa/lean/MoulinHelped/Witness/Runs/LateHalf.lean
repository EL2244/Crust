import MoulinHelped.Witness.Runs.LateLock
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

structure LHalf (d : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (s : State G) : Prop where
  runs : ∀ j ∈ S, s.runs[d j]? = some (lrun g t S own no D₀ q₀ (if j ∈ D' then n + 1 else n) j)
  tags : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ f k, lq g t S own q₀ m i = .send f k → i ∈ f.echo →
    (i, Dl g t S own D₀ q₀ m, (f.body (own i)).entry) ∈ s.tags
  recs : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ key sh, Ask.store key sh ∈ (lateAt g t S own q₀ m i).1 →
    (i, key, sh (own i)) ∈ s.stored
  reports : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ key, Ask.report key ∈ (lateAt g t S own q₀ m i).1 →
    (i, key) ∈ s.reports

structure LCalm (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ S, ∃ f k, lq g t S own q₀ n j = .send f k ∧ f.echo ⊆ S ∧ (f.spread = true ↔ lateSpread S (lq g t S own q₀ n))
  echo : ∀ n < N, ∀ i ∈ S, ∀ j ∈ S, ∀ fi ki fj kj, lq g t S own q₀ n i = .send fi ki → lq g t S own q₀ n j = .send fj kj →
    fi.echo = fj.echo
  entry : ∀ n < N, ∀ i ∈ S, ∀ f k, lq g t S own q₀ n i = .send f k → ∀ j ∈ S,
    (f.body (own i)).entry j = lateGot t S own (lq g t S own q₀ n) j i
  noask : ∀ n ≤ N, ∀ j ∈ S, ∀ x k, lq g t S own q₀ n j ≠ .ask x k

theorem settleRun_fields (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) :
    (settleRun a p).party = a.party ∧ (settleRun a p).own.1 = a.own.1 ∧ (settleRun a p).transcript = a.transcript := by
  cases p with
  | done b => exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem settleRun_own (a : OnlineRun G) {p : PostCommit G (Option ReadyBatch)} (hp : ∀ b, p ≠ .done (some b)) : (settleRun a p).own = a.own := by
  cases p with
  | done b => cases b with
    | none => rfl
    | some b => exact absurd rfl (hp b)
  | _ => rfl

theorem lrun_seat (n : ℕ) (j : Party G) : (lrun g t S own no D₀ q₀ n j).party = j ∧ (lrun g t S own no D₀ q₀ n j).own.1 = no j ∧
    (lrun g t S own no D₀ q₀ n j).transcript = Dl g t S own D₀ q₀ n := by
  induction n with
  | zero => simp only [lrun]; exact settleRun_fields _ _
  | succ n ih =>
    simp only [lrun]
    exact ⟨(settleRun_fields _ _).1.trans ih.1, (settleRun_fields _ _).2.1.trans ih.2.1, (settleRun_fields _ _).2.2⟩

theorem lq_fly_prev {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lq g t S own q₀ (n + 1) j = .send f k) : ∃ f' k', lq g t S own q₀ n j = .send f' k' := by
  simp only [lq, lateAt] at h ⊢
  generalize (lateAt g t S own q₀ n j).2 = p at h ⊢
  cases p with
  | send f' k' => exact ⟨f', k', rfl⟩
  | _ => cases h

theorem lrun_own {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lq g t S own q₀ n j = .send f k) : (lrun g t S own no D₀ q₀ n j).own = (no j, own j) := by
  induction n generalizing f k with
  | zero => simp only [lrun]; rw [settleRun_own _ fun b hb => by rw [h] at hb; cases hb]
  | succ n ih =>
    obtain ⟨f', k', h'⟩ := lq_fly_prev g t S own q₀ h
    simp only [lrun]
    rw [settleRun_own _ fun b hb => by rw [h] at hb; cases hb]
    exact ih h'

theorem lrun_fly {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lq g t S own q₀ n j = .send f k) : (lrun g t S own no D₀ q₀ n j).wait = some k ∧
      (lrun g t S own no D₀ q₀ n j).log.head? = some (f, f.body (own j)) := by
  cases n with
  | zero => simp [lrun, h, settleRun]
  | succ n =>
    obtain ⟨f', k', h'⟩ := lq_fly_prev g t S own q₀ h
    simp [lrun, h, settleRun, lrun_own g t S own no D₀ q₀ h']

theorem logged_recs (a : OnlineRun G) : ∀ (l : List Ask) (s : State G),
    (∀ x ∈ s.stored, x ∈ (logged s a l).stored) ∧ (∀ key sh, Ask.store key sh ∈ l → (a.party, key, sh a.own.2) ∈ (logged s a l).stored) ∧
    (∀ x ∈ s.reports, x ∈ (logged s a l).reports) ∧ (∀ key, Ask.report key ∈ l → (a.party, key) ∈ (logged s a l).reports)
  | [], s => ⟨fun _ h => h, fun _ _ h => by simp at h, fun _ h => h, fun _ h => by simp at h⟩
  | x :: l, s => by
    obtain ⟨h1, h2, h3, h4⟩ := logged_recs a l (afterAsk s a x)
    refine ⟨fun y hy => h1 y ?_, fun key sh h => ?_, fun y hy => h3 y ?_, fun key h => ?_⟩
    · cases x <;> simp [afterAsk, hy]
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact h1 _ (by simp [afterAsk])
      · exact h2 key sh h
    · cases x <;> simp [afterAsk, hy]
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact h3 _ (by simp [afterAsk])
      · exact h4 key h

theorem Dl_t (n : ℕ) : (Dl g t S own D₀ q₀ n).task = D₀.task := by
  cases n <;> rfl
end MoulinHelped.Witness
