import MoulinHelped.Witness.Runs.WaveLock
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

structure LHalfW (d : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (s : State G) : Prop where
  runs : ∀ j ∈ S, s.runs[d j]? = some (lrunW g t S own no D₀ q₀ (if j ∈ D' then n + 1 else n) j)
  tags : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ f k, lqW g t S own q₀ m i = .send f k → i ∈ f.echo →
    (i, DlW g t S own D₀ q₀ m, (f.body (own i)).entry) ∈ s.tags
  recs : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ key sh, Ask.store key sh ∈ (lateAtW g t S own q₀ m i).1 →
    (i, key, sh (own i)) ∈ s.stored
  reports : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ key, Ask.report key ∈ (lateAtW g t S own q₀ m i).1 →
    (i, key) ∈ s.reports

structure LCalmW (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ S, ∃ f k, lqW g t S own q₀ n j = .send f k ∧ f.echo ⊆ S ∧ (f.spread = true ↔ lateSpread S (lqW g t S own q₀ n))
  echo : ∀ n < N, ∀ i ∈ S, ∀ j ∈ S, ∀ fi ki fj kj, lqW g t S own q₀ n i = .send fi ki → lqW g t S own q₀ n j = .send fj kj →
    fi.echo = fj.echo
  entry : ∀ n < N, ∀ i ∈ S, ∀ f k, lqW g t S own q₀ n i = .send f k → ∀ j ∈ S,
    (f.body (own i)).entry j = lateGot t S own (lqW g t S own q₀ n) j i
  noask : ∀ n ≤ N, ∀ j ∈ S, ∀ x k, lqW g t S own q₀ n j ≠ .ask x k

theorem lrunW_seat (n : ℕ) (j : Party G) : (lrunW g t S own no D₀ q₀ n j).party = j ∧ (lrunW g t S own no D₀ q₀ n j).own.1 = no j ∧
    (lrunW g t S own no D₀ q₀ n j).transcript = DlW g t S own D₀ q₀ n := by
  induction n with
  | zero => simp only [lrunW]; exact settleRun_fields _ _
  | succ n ih =>
    simp only [lrunW]
    exact ⟨(settleRun_fields _ _).1.trans ih.1, (settleRun_fields _ _).2.1.trans ih.2.1, (settleRun_fields _ _).2.2⟩

theorem lqW_fly_prev {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lqW g t S own q₀ (n + 1) j = .send f k) : ∃ f' k', lqW g t S own q₀ n j = .send f' k' := by
  simp only [lqW, lateAtW] at h ⊢
  generalize (lateAtW g t S own q₀ n j).2 = p at h ⊢
  cases p with
  | send f' k' => exact ⟨f', k', rfl⟩
  | _ => cases h

theorem lrunW_own {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lqW g t S own q₀ n j = .send f k) : (lrunW g t S own no D₀ q₀ n j).own = (no j, own j) := by
  induction n generalizing f k with
  | zero => simp only [lrunW]; rw [settleRun_own _ fun b hb => by rw [h] at hb; cases hb]
  | succ n ih =>
    obtain ⟨f', k', h'⟩ := lqW_fly_prev g t S own q₀ h
    simp only [lrunW]
    rw [settleRun_own _ fun b hb => by rw [h] at hb; cases hb]
    exact ih h'

theorem lrunW_fly {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lqW g t S own q₀ n j = .send f k) : (lrunW g t S own no D₀ q₀ n j).wait = some k ∧
      (lrunW g t S own no D₀ q₀ n j).log.head? = some (f, f.body (own j)) := by
  cases n with
  | zero => simp [lrunW, h, settleRun]
  | succ n =>
    obtain ⟨f', k', h'⟩ := lqW_fly_prev g t S own q₀ h
    simp [lrunW, h, settleRun, lrunW_own g t S own no D₀ q₀ h']

theorem loggedW_recs (a : OnlineRun G) : ∀ (l : List Ask) (s : State G),
    (∀ x ∈ s.stored, x ∈ (loggedW g s a l).stored) ∧ (∀ key sh, Ask.store key sh ∈ l → (a.party, key, sh a.own.2) ∈ (loggedW g s a l).stored) ∧
    (∀ x ∈ s.reports, x ∈ (loggedW g s a l).reports) ∧ (∀ key, Ask.report key ∈ l → (a.party, key) ∈ (loggedW g s a l).reports) ∧
    (∀ x ∈ s.sessions, x ∈ (loggedW g s a l).sessions)
  | [], s => ⟨fun _ h => h, fun _ _ h => by simp at h, fun _ h => h, fun _ h => by simp at h, fun _ h => h⟩
  | x :: l, s => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := loggedW_recs a l (s.served a x (x.at g))
    refine ⟨fun y hy => h1 y ?_, fun key sh h => ?_, fun y hy => h3 y ?_, fun key h => ?_, fun y hy => h5 y ?_⟩
    · cases x <;> simp [State.served, hy]
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact h1 _ (by simp [State.served])
      · exact h2 key sh h
    · cases x <;> simp [State.served, hy]
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact h3 _ (by simp [State.served])
      · exact h4 key h
    · cases x <;> simp [State.served, hy]

theorem DlW_t (n : ℕ) : (DlW g t S own D₀ q₀ n).task = D₀.task := by
  cases n <;> rfl
end MoulinHelped.Witness
