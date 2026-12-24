import MoulinHelped.Witness.Runs.LateRounds
import MoulinHelped.Witness.Runs.SignsWave
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

def LoadsAt (s : State G) (d : Party G → ℕ) (own : Party G → ℕ × OutputShares) (p : Party G → ReadyBatch) (D₀ : Transcript G) (j : Party G) : Prop :=
  ∃ a, s.runs[d j]? = some a ∧ a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j))

def waveDg (D₀ : Transcript G) (ts : List ℕ) (m : Bytes) : Transcript G := ⟨D₀.task, { request := (ts, m) } :: D₀.past⟩

theorem waves_list (d : Party G → ℕ) (hd : Function.Injective d) (own : Party G → ℕ × OutputShares) (p : Party G → ReadyBatch)
    (D₀ : Transcript G) (ts : List ℕ) (m : Bytes) (hts : ts ≠ [] ∧ ts.Pairwise (· < ·)) (hp : ∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (s : State G), l.Nodup → (∀ j ∈ l, LoadsAt s d own p D₀ j) →
    s.attemptsSpent + l.length * ts.length ≤ G.maxAttempts →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.runs.length = s.runs.length + l.length ∧
      (∀ x ∈ s.tags, x ∈ s'.tags) ∧ (∀ x ∈ s.sessions, x ∈ s'.sessions) ∧ s'.stored = s.stored ∧ s'.reports = s.reports ∧
      (∀ j ∈ l, j ∈ D₀.task.parties → (j, waveDg D₀ ts m, (0 : Party G → MoulinMajority.Vals)) ∈ s'.tags) ∧
      (∀ j ∈ l, ((p j).key.keyNo, waveDg D₀ ts m, m, muAt g (p j) m) ∈ s'.sessions) ∧
      (∀ i, i < s.runs.length → (∀ j ∈ l, i ≠ d j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ k (hk : k < l.length), ∃ a, a.party = l[k] ∧ a.transcript = D₀ ∧ a.own = own l[k] ∧
        s'.runs[s.runs.length + k]? = some (waveRun a (p l[k]) ts m (muAt g (p l[k]) m)))
  | [], s, _, _, _ => ⟨[], s, .nil _, by simp, fun _ h => h, fun _ h => h, rfl, rfl, by simp, by simp, fun _ _ _ => rfl,
      fun k hk => absurd hk (by simp)⟩
  | j :: l, s, hnd, hl, hmet => by
    obtain ⟨a, ha, hseat, hdg, hown, hkept⟩ := hl j List.mem_cons_self
    have hts' : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, (p j).image τ ≠ none) ∧
        s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts := by
      refine ⟨hts.1, hts.2, hp j, ?_⟩
      simp only [List.length_cons] at hmet
      split_ifs <;> nlinarith
    obtain ⟨y, s₁, hfix, hlen, htg, hwv, hrec, hrep, hent, htag, hmet1, hother, hnew⟩ := wave_step g s (d j) a ha (p j) hkept ts m hts'
    have hp₁ := Path.single g (after_mem g w s b _ y s₁ hfix)
    have hl₁ : ∀ i ∈ l, LoadsAt s₁ d own p D₀ i := by
      intro i hi
      obtain ⟨a', ha', h1, h2, h3, h4⟩ := hl i (List.mem_cons_of_mem _ hi)
      have hij : d i ≠ d j := fun h => (List.nodup_cons.1 hnd).1 (hd h ▸ hi)
      have hlt : d i < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
      exact ⟨a', by rw [hother _ hij hlt, ha'], h1, h2, h3, h4⟩
    obtain ⟨xs, s', hp, hlen', htg', hwv', hrec', hrep', htag', hent', hother', hruns'⟩ :=
      waves_list d hd own p D₀ ts m hts hp w b l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by rw [hmet1]; simp only [List.length_cons] at hmet; split_ifs <;> nlinarith)
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, by rw [hlen', hlen]; simp; omega, fun x hx => htg' x (htg x hx),
      fun x hx => hwv' x (hwv x hx), hrec'.trans hrec, hrep'.trans hrep, fun i hi ho => ?_, fun i hi => ?_,
      fun i hi hne => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · have := htg' _ (htag (by rw [hseat, hdg]; exact ho))
        rw [hseat, hdg] at this; exact this
      · exact htag' i hi ho
    · rcases List.mem_cons.1 hi with rfl | hi
      · have := hwv' _ hent; rw [hdg] at this; exact this
      · exact hent' i hi
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · cases k with
      | zero =>
        refine ⟨a, hseat, hdg, hown, ?_⟩
        have hne : ∀ j' ∈ l, s.runs.length ≠ d j' := by
          intro j' hj' h
          obtain ⟨a', ha', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
          have : d j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
          omega
        rw [Nat.add_zero, hother' s.runs.length (by omega) hne, hnew]
        rfl
      | succ k =>
        obtain ⟨a', h1, h2, h3, h4⟩ := hruns' k (by simpa using hk)
        refine ⟨a', h1, h2, h3, ?_⟩
        rw [show s.runs.length + (k + 1) = s₁.runs.length + k by rw [hlen]; omega]
        exact h4
end MoulinHelped.Witness
