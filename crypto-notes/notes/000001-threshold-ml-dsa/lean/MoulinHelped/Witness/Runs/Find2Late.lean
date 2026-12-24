import MoulinHelped.Witness.Runs.Find2State
import MoulinHelped.Witness.Runs.KeyValTop2
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (g : Oracles)

theorem lcalm_keyX (S : Finset (Party G)) (hS : S ⊆ t.parties) (hSC : t.parties ⊆ S ∪ G.corrupt) (own : Party G → OutputShares) (D₀ : Transcript G) (M : ℕ)
    (hfly : ∀ n < M, ∀ j ∈ S, ∃ f k, lq g t S own (keyQ t D₀) n j = .send f k)
    (hnew : t.receivers = ∅ := by first | rfl | assumption) : LCalmX g t S own (keyQ t D₀) M := by
  have halign : ∀ n < M, ∀ i ∈ S, ∀ j ∈ S, ∀ fi ki fj kj, lq g t S own (keyQ t D₀) n i = .send fi ki →
      lq g t S own (keyQ t D₀) n j = .send fj kj → fi.echo = fj.echo ∧ fi.spread = fj.spread :=
    fun n _ i _ j _ _ _ _ _ hi hj => align_key t g S own D₀ n i j hi hj
  have hc1 : ∀ n j f k, lq g t S own (keyQ t D₀) n j = .send f k → Calm1L t f := by
    intro n j f k h
    have := (lateAt_every t g S own D₀ n j).1
    rw [h] at this; exact this.1
  have hiff : ∀ n < M, ∀ j ∈ S, ∀ f k, lq g t S own (keyQ t D₀) n j = .send f k →
      (f.spread = true ↔ lateSpread S (lq g t S own (keyQ t D₀) n)) := by
    intro n hn j hj f k h
    refine ⟨fun hs => ⟨j, hj, f, k, h, hs⟩, fun ⟨j', hj', m, k', h', hs'⟩ => ?_⟩
    rw [← (halign n hn j' hj' j hj m k' f k h' h).2]; exact hs'
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj fi ki fj kj h1 h2 => (halign n hn i hi j hj fi ki fj kj h1 h2).1,
    fun n hn i hi f k hf j hj => ?_, fun n _ j _ x k => (lateAt_every t g S own D₀ n j).2 x k⟩
  · obtain ⟨f, k, h⟩ := hfly n hn j hj
    refine ⟨f, k, h, ?_, hiff n hn j hj f k h⟩
    exact (hc1 n j f k h).1.trans hSC
  · have hC1 := hc1 n i f k hf
    by_cases hsp : lateSpread S (lq g t S own (keyQ t D₀) n)
    · have hs : f.spread = true := (hiff n hn i hi f k hf).2 hsp
      rw [hC1.2.1 hs (own i) j (hS hj)]
      simp only [lateGot, if_pos hsp, lateView, honest, formReply, hf]
      simp [hsp]
    · have hs : f.spread = false := by
        cases h : f.spread
        · rfl
        · exact absurd ((hiff n hn i hi f k hf).1 h) hsp
      rw [hC1.2.2 hs (own i) j i]
      simp only [lateGot, if_neg hsp, lateView, honest, formReply, hf]
      simp [hsp, hS hi]

theorem hon_union (t : Task G) : t.parties ⊆ hon t ∪ G.corrupt := by
  intro x hx
  by_cases h : x ∈ G.corrupt
  · exact mem_union_right _ h
  · exact mem_union_left _ (mem_sdiff.2 ⟨hx, h⟩)

theorem key_late_ofX {T : Table quad} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast quad} {N : ℕ} {κ : Party quad → PrepResult quad}
    {wd : Party quad → MoulinMajority.Vals} {key : KeyInfo} (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support)
    (hnf : ∀ n < 9, ∀ j ∈ hon (Task.keygen 0 : Task quad), lq g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd)
      (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) n j ≠ .fail)
    (hstore : ∀ j ∈ hon (Task.keygen 0 : Task quad), ∃ m ≤ 9, ∃ sh, Ask.store key sh ∈
      (lateAt g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1)
    (hrep : ∀ j ∈ hon (Task.keygen 0 : Task quad), ∃ m ≤ 9, Ask.report key ∈
      (lateAt g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1)
    (hhome : key.committee = 0) : KeyLateX g T δ r N κ wd 9 key :=
  ⟨hwd, lcalm_keyX (.keygen 0) g _ sdiff_subset (hon_union _) _ _ 9
    (fun n hn j hj => fly_of_nofail (.keygen 0) g _ _ _ hn j (hnf n hn j hj)), hstore, hrep, hhome⟩
end MoulinHelped.Witness
