import MoulinMajority.Witness.Runs.First
import MoulinMajority.Witness.Runs.PassRound
import MoulinMajority.Witness.Runs.Rounds
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem early_path (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (ht : t.Ok) {N : ℕ} (hN : 1 < N) (hcalm : Calm t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ t.parties, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ t.parties, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #t.parties ≤ G.maxRuns)
    (hcap : ∀ j ∈ t.parties, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, b.own.1.named = fun _ => none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ t.parties, (r 0).nonces j = .inl (numbered t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #t.parties)
    (he : Enters g t T δ r w₀.committed (N - 1) κ (t.parties.sort (· ≤ ·)) s₀ s') :
    ∃ xs w', Path Task.plan g (w₀, (s₀, b)) xs (w', (s', b)) ∧
      Half t T δ r (numbered t w₀.runs.length) (N - 1) t.parties w' ∧ w'.runs.length = w₀.runs.length + #t.parties ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) := by
  have hsort : ∀ j ∈ t.parties.sort (· ≤ ·), j ∈ t.parties := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := starts g t T δ r hP hδ hC ht (s₀, b) hs (t.parties.sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #t.parties := by rw [hr₁]; simp
  have hw₁ : Half t T δ r (numbered t w₀.runs.length) 0 ∅ w₁ := first_half t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := rounds g t T δ r hP hδ hC (numbered t w₀.runs.length) (numbered_inj t _) ⟨_, ht.2.1.choose_spec⟩
    hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, hp₃, hw₃, hl₃, hq₃, -, ht₃⟩ := round_pass g t T δ r hP hδ hC (numbered t w₀.runs.length) (numbered_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b (t.parties.sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨_ ++ (xs₂ ++ xs₃), w₃, Path.append g hp₁ (Path.append g hp₂ hp₃), by simpa using hw₃, by rw [hl₃, hl₂, hlen₁], ?_⟩
  have hne : (t.parties.sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact ht.2.1.card_pos.ne' this
  rw [hq₃ hne, hq₂, hpa₁]
end MoulinMajority.Witness
