import MoulinHelped.Witness.Fast.DuoPathLoad
import MoulinHelped.Witness.Runs.Find2LateX
import MoulinHelped.Witness.Runs.Load2
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (lq lateAt lateGot lateView lateSpread batchQ batchQ_shape LCalmX Calm1L Served Kinds Dones EveryL)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)
  (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lcalm_ofQX (M : ℕ) (hSo : S ⊆ t.parties) (hoS : t.parties ⊆ S ∪ G.corrupt) (hq : ∀ j, EveryL (Calm1L t) Witness.Served (q₀ j))
    (hfly : ∀ n < M, ∀ j ∈ S, ∃ f k, lq g t S own q₀ n j = .send f k)
    (halign : ∀ n < M, ∀ i ∈ S, ∀ j ∈ S, ∀ fi ki fj kj, lq g t S own q₀ n i = .send fi ki →
      lq g t S own q₀ n j = .send fj kj → fi.echo = fj.echo ∧ fi.spread = fj.spread) :
    LCalmX g t S own q₀ M := by
  have hc1 : ∀ n j f k, lq g t S own q₀ n j = .send f k → Calm1L t f := by
    intro n j f k h
    have := (lateAt_everyQ t g S own q₀ hq n j).1
    rw [h] at this; exact this.1
  have hiff : ∀ n < M, ∀ j ∈ S, ∀ f k, lq g t S own q₀ n j = .send f k →
      (f.spread = true ↔ lateSpread S (lq g t S own q₀ n)) := by
    intro n hn j hj f k h
    refine ⟨fun hs => ⟨j, hj, f, k, h, hs⟩, fun ⟨j', hj', m, k', h', hs'⟩ => ?_⟩
    rw [← (halign n hn j' hj' j hj m k' f k h' h).2]; exact hs'
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj fi ki fj kj h1 h2 => (halign n hn i hi j hj fi ki fj kj h1 h2).1,
    fun n hn i hi f k hf j hj => ?_, fun n _ j _ x k => (lateAt_everyQ t g S own q₀ hq n j).2 x k⟩
  · obtain ⟨f, k, h⟩ := hfly n hn j hj
    exact ⟨f, k, h, (hc1 n j f k h).1.trans hoS, hiff n hn j hj f k h⟩
  · have hC1 := hc1 n i f k hf
    by_cases hsp : lateSpread S (lq g t S own q₀ n)
    · have hs : f.spread = true := (hiff n hn i hi f k hf).2 hsp
      rw [hC1.2.1 hs (own i) j (hSo hj)]
      simp only [lateGot, if_pos hsp, lateView, honest, formReply, hf]
      simp [hsp]
    · have hs : f.spread = false := by
        cases h : f.spread
        · rfl
        · exact absurd ((hiff n hn i hi f k hf).1 h) hsp
      rw [hC1.2.2 hs (own i) j i]
      simp only [lateGot, if_neg hsp, lateView, honest, formReply, hf]
      simp [hsp, hSo hi]

theorem batch_lateC (hG : G.Ok) (key : KeyInfo) (ht : t.Ok)
    (hSo : S ⊆ t.parties) (hoS : t.parties ⊆ S ∪ G.corrupt) (hne : ∃ j ∈ S, True) (hcard : t.f + 1 ≤ #t.parties) (D₀ : Transcript G)
    (told : ℕ → Option (ℕ → Moulin.Fp)) {A : ℕ → Vals} (hA : ∀ j ∈ t.parties, own j .key - own j .keyMask = curve t.f A (G.point j)) :
    LCalmX g t S own (fun j => batchQ t key D₀ told j) 2 ∧
      ∀ j, ∃ p, lq g t S own (fun j => batchQ t key D₀ told j) 2 j = .done (some p) := by
  have hq : ∀ j, EveryL (Calm1L t) Witness.Served (batchQ t key D₀ told j) :=
    fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk : ∀ j, Kinds [(t.parties, true), (t.parties, false)] (batchQ t key D₀ told j) :=
    fun j => Kinds.map _ (kinds_loading _ j _ _ _)
  have hd : ∀ j, Dones (fun b => ∃ p, b = some p) (batchQ t key D₀ told j) :=
    fun j => Dones.map some (fun a => ⟨a, rfl⟩) _
  have hnf : ∀ n ≤ 2, ∀ j, lq g t S own (fun j => batchQ t key D₀ told j) n j ≠ .fail := by
    intro n hn j
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨F, K', hFK, -⟩ := batchQ_shape t key D₀ told j
      rw [lq_zero_of_fly g t S own _ hFK]; intro h; cases h
    · obtain ⟨c, k, -, -, h1, -⟩ := load_oneC g t S own key D₀ told hne hA j
      rw [h1]; intro h; cases h
    · exact load_twoC g t S own key D₀ told hG ht hcard hne hA j
  refine ⟨lcalm_ofQX g t S own _ 2 hSo hoS hq
    (fun n hn j _ => fly_of_nofailQ t g _ _ _ hq hk S (by simpa using hn) j (hnf n hn.le j))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofQ t g _ _ _ hq hk S n i j hi hj),
    fun j => done_of_nofailQ t g _ _ _ hq hk hd S j (hnf 2 le_rfl j)⟩
end MoulinHelped.Fast.Witness
