import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Core
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.CompiledSpec
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.TossBase
-- A copy of `MoulinUnaided.Proof.EngineWire.Names`, cut to what is used here, with no constant changed.
/-! # Names of matrices, and fresh rows -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup}

/-- Fresh matrices at the points of the parties in the list. -/
def afresh (f : Matrices → ENNReal) : List (Party G) → Matrices → ENNReal
  | [], u => f u
  | j :: l, u => mean matrix fun y => afresh f l fun k => if G.point j = k + 1 then y else u k
theorem mean_plant (f : Matrices → ENNReal) (a : ℕ) (l : List (Party G)) (u) (T : Rows G) (nd : (l.map (row a)).Nodup) (h : ∀ j ∈ l, T (row a j) = none) :
    mean (plant a l u T) (fun r => f r.1) = afresh f l u := by
  induction l generalizing u T with
  | nil => rw [plant, mean_pure, afresh]
  | cons j l ih =>
    rw [plant, afresh, value_none_t (h j List.mem_cons_self), mean_bind, mean_map]
    refine mean_congr _ fun y _ => ih _ _ (List.nodup_cons.1 nd).2 fun i hi => ?_
    exact (update_of_ne (fun e => (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨i, hi, e⟩)) ..).trans (h i (List.mem_cons_of_mem _ hi))
theorem mean_afresh (f : Matrices → ENNReal) (l : List (Party G)) :
    mean (each 128 fun _ => matrix) (afresh f l) = mean (each 128 fun _ => matrix) f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [← ih]
    show mean _ (fun u : Matrices => mean matrix fun y => afresh f l fun k => if G.point j = k + 1 then y else u k) = _
    by_cases h : ∃ k : Fin 128, G.point j = k + 1
    · obtain ⟨k, hk⟩ := h
      rw [mean_each_update _ k (afresh f l), mean_comm]
      refine mean_congr _ fun y _ => mean_congr _ fun u _ => congrArg _ (funext fun i => ?_)
      rw [update_apply]
      exact if_congr ⟨fun e => Fin.ext (by omega), fun e => e ▸ hk⟩ rfl rfl
    · refine mean_congr _ fun u _ => ?_
      rw [← mean_const matrix (afresh f l u)]
      exact mean_congr _ fun y _ => congrArg _ (funext fun k => if_neg fun e => h ⟨k, e⟩)
theorem plants : Plants := fun _ a l T nd h f =>
  (mean_congr _ fun u _ => mean_plant f a l u T nd h).trans (mean_afresh f l)

variable (L : Limits)
theorem slot_parts (a k : ℕ) (b : Prop) : (slot L a k b).divNat = Fin.ofNat _ a ∧ (slot L a k b).modNat.divNat = Fin.ofNat 128 k ∧
    ((slot L a k b).modNat.modNat = 1 ↔ b) := by
  have h1 := finProdFinEquiv.left_inv (Fin.ofNat (L.tries + 1) a, finProdFinEquiv (Fin.ofNat 128 k, if b then (1 : Fin 2) else 0))
  have h2 := finProdFinEquiv.left_inv (Fin.ofNat 128 k, if b then (1 : Fin 2) else 0)
  have h3 : (slot L a k b).modNat = finProdFinEquiv (Fin.ofNat 128 k, if b then (1 : Fin 2) else 0) := congrArg Prod.snd h1
  refine ⟨congrArg Prod.fst h1, h3 ▸ congrArg Prod.fst h2, ?_⟩
  rw [h3, show Fin.modNat (finProdFinEquiv _) = (if b then (1 : Fin 2) else 0) from congrArg Prod.snd h2]
  split_ifs with h <;> simp [h]
/-- The signers of a task lie in one committee and one slot. -/
theorem one_slot {t : Task G} (ht : t.Ok) : ∃ a ρ, ∀ j ∈ t.old, (naming L G).name t j = slot L a (G.point j - 1) (j ∈ G.C) ∧ j ∈ G.on ρ := by
  obtain ⟨ρ | ⟨P, home, no, K⟩ | ⟨P, home, no, ρ⟩⟩ := t
  · exact ⟨0, ρ, fun j hj => ⟨if_pos hj, hj⟩⟩
  all_goals exact ⟨no, home, fun j hj => ⟨if_pos (ht.2.1 hj), ht.2.1 hj⟩⟩
theorem index_inj (hG : G.Ok) {ρ} {i j : Party G} (hi : i ∈ G.on ρ) (hj : j ∈ G.on ρ)
    (e : Fin.ofNat 128 (G.point i - 1) = Fin.ofNat 128 (G.point j - 1)) : i = j := by
  have := congrArg Fin.val e
  have := hG.1 i; have := hG.1 j
  exact (hG.2 ρ).1.injOn hi hj (by simp only [Fin.val_ofNat] at *; omega)
theorem honest_old (hG : G.Ok) {t : Task G} (ht : t.Ok) : ∃ i ∈ t.old, i ∉ G.C := by
  have key {P : Finset (Party G)} {ρ} (h : P ⊆ G.on ρ) (h' : G.t ρ ≤ #P) : ∃ i ∈ P, i ∉ G.C := by
    by_contra! c
    have := card_le_card (show P ⊆ G.on ρ ∩ G.C from fun i hi => mem_inter.2 ⟨h hi, c i hi⟩)
    have := (hG.2 ρ).2.2.2.1
    omega
  obtain ⟨ρ | ⟨P, home, no, K⟩ | ⟨P, home, no, ρ⟩⟩ := t
  exacts [key subset_rfl (ht.1 ρ rfl), key ht.2.1 ht.2.2.1, key ht.2.1 ht.2.2.1]
theorem mem_such {α : Type} {p : α → Prop} {_ : DecidablePred p} {s : Finset α} {a} : a ∈ s.filter p ↔ a ∈ s ∧ p a := mem_filter
theorem names : Names := fun G L hG => by
  refine ⟨fun B hB => ?_, fun t ht => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
    refine le_trans (card_le_card_of_injOn (t := univ.erase x.2) (fun y => y.modNat.divNat)
      (fun y hy => mem_erase.2 ⟨(mem_such.1 hy).2.2.1, mem_univ _⟩) fun y hy z hz e => ?_) (by simp)
    have a := (mem_such.1 hy).2; have b := (mem_such.1 hz).2
    exact finProdFinEquiv.symm.injective (Prod.ext (a.1.trans b.1.symm)
      (finProdFinEquiv.symm.injective (Prod.ext e (a.2.2.trans b.2.2.symm))))
  obtain ⟨a, ρ, h⟩ := one_slot L ht
  refine ⟨fun i hi j hj e => ?_, fun c hc => ?_, fun i hi e => ?_, ?_⟩
  · rw [(h i hi).1, (h j hj).1] at e
    exact index_inj hG (h i hi).2 (h j hj).2 (by rw [← (slot_parts L a _ (i ∈ G.C)).2.1, e, (slot_parts ..).2.1])
  · exact mem_such.2 ⟨mem_univ _, (h c (mem_inter.1 hc).1).1 ▸ (slot_parts ..).2.2.2 (mem_inter.1 hc).2⟩
  · have m := mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hi))
    exact m.2 ((slot_parts L a _ _).2.2.1 ((h i m.1).1 ▸ (mem_such.1 e).2))
  · obtain ⟨i, hi, good⟩ := honest_old hG ht
    refine ⟨_, mem_image_of_mem _ (mem_univ (Fin.ofNat _ a, Fin.ofNat 128 (G.point i - 1))), fun c hc => mem_such.2 ⟨mem_univ _, ?_⟩⟩
    obtain ⟨hc, bad⟩ := mem_inter.1 hc
    rw [(h c hc).1]
    exact ⟨(slot_parts ..).1, fun e => good (index_inj hG (h c hc).2 (h i hi).2 ((slot_parts L a _ _).2.1.symm.trans e) ▸ bad), (slot_parts ..).2.2.2 bad⟩
end MoulinUnaided.EngineWire
