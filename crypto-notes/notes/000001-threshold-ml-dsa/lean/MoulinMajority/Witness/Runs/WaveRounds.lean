import MoulinMajority.Witness.Runs.LateRounds
import MoulinMajority.Witness.Runs.WaveMove
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)
  (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

def KeepsW (s s' : State G) : Prop :=
  (∀ x ∈ s.tags, x ∈ s'.tags) ∧ (∀ x ∈ s.sessions, x ∈ s'.sessions) ∧ (∀ x ∈ s.stored, x ∈ s'.stored) ∧ (∀ x ∈ s.reports, x ∈ s'.reports)

theorem KeepsW.refl (s : State G) : KeepsW s s := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem KeepsW.trans {s s' s'' : State G} (h : KeepsW s s') (h' : KeepsW s' s'') : KeepsW s s'' :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => h'.2.1 x (h.2.1 x hx), fun x hx => h'.2.2.1 x (h.2.2.1 x hx),
    fun x hx => h'.2.2.2 x (h.2.2.2 x hx)⟩

theorem late_listW (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmW g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalfW g t S own no D₀ q₀ d n D' s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ KeepsW s s'
  | [], D', s, _, _, hs => ⟨[], s, .nil _, by simpa using hs, KeepsW.refl s⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁, k1, k2, k3, k4⟩ := late_halfW g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hk⟩ := late_listW hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, ?_, KeepsW.trans ⟨k1, k2, k3, k4⟩ hk⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

theorem LHalfW.next {d : Party G → ℕ} {n : ℕ} {s : State G} (h : LHalfW g t S own no D₀ q₀ d n S s) :
    LHalfW g t S own no D₀ q₀ d (n + 1) ∅ s :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, fun i hi m hm => h.tags i hi m (by simpa [hi] using hm),
    fun i hi m hm => h.recs i hi m (by simpa [hi] using hm), fun i hi m hm => h.reports i hi m (by simpa [hi] using hm)⟩

theorem late_roundsW (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmW g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalfW g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d (n + k) ∅ s' ∧ KeepsW s s'
  | 0, n, s, _, hs => ⟨[], s, .nil _, hs, KeepsW.refl s⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hk₁⟩ := late_listW g t S own no D₀ q₀ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalfW.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs', hk'⟩ := late_roundsW hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], KeepsW.trans hk₁ hk'⟩
end MoulinMajority.Witness
