import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Toss.Cap
import MoulinUnaided.Whole.Crs
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.KeyStore (Covered)
variable {G : Setup} {D : Finset (Fin 256)} {t : Moulin.Engine.Task G} {i j : Party G}

def Name.at : Name G → Fin 128 | .inl x => x | .inr y => y.2.2
theorem at_of (t : Moulin.Engine.Task G) (j : Party G) : (Name.of D t j).at = rank j := by
  unfold Name.of
  split
  · split <;> rfl
  · rfl
theorem rank_val (hG : G.Ok) (j : Party G) : (rank j).val = G.point j - 1 := by
  have := hG.1 j
  simp only [rank, Fin.val_ofNat]
  omega
theorem rank_place (hG : G.Ok) (j : Party G) : (rank j).castLE (by decide) = place false j := by
  have := hG.1 j
  refine Fin.ext ?_
  simp only [Fin.val_castLE, rank_val hG, place, Fin.val_ofNat, Bool.false_eq_true, if_false]
  omega
theorem rank_inj (hG : G.Ok) (ρ : ℕ) : Set.InjOn (rank (G := G)) (G.on ρ) := fun i hi j hj e => by
  refine (hG.2 ρ).1.injOn hi hj ?_
  have h1 := hG.1 i; have h2 := hG.1 j
  have := congrArg Fin.val e
  rw [rank_val hG, rank_val hG] at this
  omega
theorem old_home (ht : t.Ok) : ∃ ρ, t.old ⊆ G.on ρ ∧ (t.moment = none → t.old = G.on ρ) := by
  obtain ⟨k⟩ := t
  cases k with
  | make r => exact ⟨r, Subset.rfl, fun _ => rfl⟩
  | batch => exact ⟨_, ht.2.1, nofun⟩
  | hand => exact ⟨_, ht.2.1, nofun⟩
theorem named : Named := fun G D hG => by
  let e := Fintype.equivFin (Name G)
  have planted (n : Name G) : e n ∈ (naming D G).N.C ↔ n.HasTrapdoor D :=
    (mem_filter (p := fun n => (e.symm n).HasTrapdoor D)).trans (by rw [e.symm_apply_apply]; exact and_iff_right (mem_univ _))
  refine ⟨fun B hB => ?_, fun t ht => ?_⟩
  · rcases mem_union.1 hB with h | h <;> obtain ⟨x, -, rfl⟩ := mem_image.1 h <;>
      exact card_image_le.trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  obtain ⟨ρ, sub, all⟩ := old_home ht
  have home {j} (hj : j ∈ t.old) : G.home j = ρ := (mem_filter.1 (sub hj)).2
  obtain ⟨h, hh⟩ := Maj.Toss.Cap.old_honest hG ht
  have apart {c} (hc : c ∈ t.old ∩ G.C) : rank c ∈ univ.erase (rank h) := mem_erase.2 ⟨fun q => (mem_sdiff.1 hh).2
    (rank_inj hG ρ (sub (mem_inter.1 hc).1) (sub (mem_sdiff.1 hh).1) q ▸ (mem_inter.1 hc).2), mem_univ _⟩
  have row (n : ℕ) : ∃ B ∈ (naming D G).cover, ∀ c ∈ t.old ∩ G.C, e (.row n c) ∈ B :=
    ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ (if q : n < G.R then some ⟨n, q⟩ else none, rank h))), fun c hc =>
      mem_image.2 ⟨rank c, apart hc, by simp only [Name.row, decide_eq_true (mem_inter.1 hc).2, e]⟩⟩
  refine ⟨fun i hi j hj q => rank_inj hG ρ (sub hi) (sub hj) ?_, fun c hc => (planted _).2 ?_, fun j hj q => ?_, ?_⟩
  · rw [← at_of (D := D) t, ← at_of (D := D) t, e.injective q]
  · unfold Name.of
    split
    · split
      · next cov =>
        rw [Name.HasTrapdoor, rank_place hG]
        exact cov.1 c (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, (mem_inter.1 hc).2⟩)
      · exact decide_eq_true (mem_inter.1 hc).2
    · exact decide_eq_true (mem_inter.1 hc).2
  · have m : j ∈ t.old \ G.C := (mem_sort _).1 (List.mem_of_mem_head? hj)
    have q := (planted _).1 q
    unfold Name.of at q
    split at q
    · next none =>
      split at q
      · next cov =>
        rw [Name.HasTrapdoor, rank_place hG] at q
        exact cov.2 rfl j (by rw [home (mem_sdiff.1 m).1, ← all none]; exact hj) q
      · exact (mem_sdiff.1 m).2 (of_decide_eq_true q)
    · exact (mem_sdiff.1 m).2 (of_decide_eq_true q)
  · cases hm : t.moment with
    | some n =>
      obtain ⟨B, hB, q⟩ := row n
      exact ⟨B, hB, fun c hc => by simpa only [naming, Name.of, hm] using q c hc⟩
    | none =>
      by_cases cov : Covered (G := G) D false ρ
      · exact ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_univ (rank h))), fun c hc => mem_image.2 ⟨rank c, apart hc, by
          simp only [naming, Name.of, hm, home (mem_inter.1 hc).1, if_pos cov]⟩⟩
      · obtain ⟨B, hB, q⟩ := row G.R
        exact ⟨B, hB, fun c hc => by simpa only [naming, Name.of, hm, home (mem_inter.1 hc).1, if_neg cov] using q c hc⟩
end MoulinUnaided.Whole.CrsLayer
