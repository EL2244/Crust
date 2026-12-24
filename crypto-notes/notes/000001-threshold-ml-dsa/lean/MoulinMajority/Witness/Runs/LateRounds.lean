import MoulinMajority.Witness.Runs.LateMove
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (δ : Row → ℕ → Pair) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)
  (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem after_mem (w : World G) (s : State G) (b : Bool) (x : OnlineMove G) (y : x.Reply) (s' : State G)
    (h : fixed g (State.answer realHooks x s) = PMF.pure (y, s')) :
    ((y, w, (s', b)) : (Move.online x : Move G).Reply × World G × (later G g).σ) ∈
      (step Task.plan (at' Task.plan g) (.online x) (w, (s, b))).support := by
  have hy : (y, s') ∈ (fixed g (State.answer realHooks x s)).support := by rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_,
    (PMF.mem_support_map_iff _ _ _).2 ⟨(y, s'), hy, rfl⟩, rfl⟩, rfl⟩

theorem late_list (T : Table G) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalm g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, .nil _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_half g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs'⟩ := late_list T hP hδ hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, ?_⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

theorem LHalf.next {d : Party G → ℕ} {n : ℕ} {s : State G} (h : LHalf g t S own no D₀ q₀ d n S s) :
    LHalf g t S own no D₀ q₀ d (n + 1) ∅ s :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, fun i hi m hm => h.tags i hi m (by simpa [hi] using hm),
    fun i hi m hm => h.recs i hi m (by simpa [hi] using hm), fun i hi m hm => h.reports i hi m (by simpa [hi] using hm)⟩

theorem late_rounds (T : Table G) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalm g t S own q₀ N) (w : World G) (b : Bool) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s'
  | 0, n, s, _, hs => ⟨[], s, .nil _, hs⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁⟩ := late_list g δ t S own no D₀ q₀ T hP hδ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalf.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs'⟩ := late_rounds T hP hδ hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end MoulinMajority.Witness
