import Graupel.Proof.StockRateKey
noncomputable section
namespace Graupel.Proof.Sign.Stock
open Classical Finset Function
open scoped symmDiff

set_option maxRecDepth 20000

@[irreducible] def K : Finset (Fin 256) := univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127
theorem K_def : K = univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127 := by unfold K; rfl
theorem mem_K {k : Fin 256} : k ∈ K ↔ 1 ≤ k.val ∧ k.val ≤ 127 := by rw [K_def]; simp
theorem card_K : #K = 127 := by rw [K_def]; decide +kernel
theorem K_ne {k : Fin 256} (h : k ∈ K) : k ≠ 0 := by
  rintro rfl; simp [mem_K] at h
theorem K_neg {k : Fin 256} (h : k ∈ K) : -k ∉ K := by
  rw [mem_K] at h ⊢
  have e : ((-k : Fin 256) : ℕ) = (256 - k) % 256 := Fin.val_neg' k
  omega

def edge (k : Fin 256) (a : Ix) : Finset Ix := {back k a, back 0 a}
theorem back_back (k : Fin 256) (a : Ix) : back k (back k a) = a := Prod.ext rfl (sub_sub_cancel k a.2)
theorem back_ne {k : Fin 256} (h : k ≠ 0) (a : Ix) : back k a ≠ back 0 a := fun e =>
  h (by have := congrArg Prod.snd e; simpa [back] using this)
theorem card_edge {k : Fin 256} (h : k ≠ 0) (a : Ix) : #(edge k a) = 2 := card_pair (back_ne h a)
theorem mem_edge {k : Fin 256} {a w : Ix} : w ∈ edge k a ↔ a = back k w ∨ a = back 0 w := by
  simp only [edge, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact .inl (back_back k a).symm
    · exact .inr (back_back 0 a).symm
  · rintro (rfl | rfl)
    · exact .inl (back_back k w).symm
    · exact .inr (back_back 0 w).symm
open Fin.CommRing in
theorem edge_inj {k k' : Fin 256} (hk : k ∈ K) (hk' : k' ∈ K) {a a' : Ix} (h : edge k a = edge k' a') :
    k = k' ∧ a = a' := by
  have m0 : back 0 a ∈ edge k' a' := h ▸ (by simp [edge])
  have mk : back k a ∈ edge k' a' := h ▸ (by simp [edge])
  simp only [edge, mem_insert, mem_singleton, Prod.ext_iff, back] at m0 mk
  have k0 := K_ne hk
  rcases m0 with ⟨p, e0⟩ | ⟨p, e0⟩ <;> rcases mk with ⟨_, e1⟩ | ⟨_, e1⟩
  · exact absurd (by linear_combination e1 - e0 : k = 0) k0
  · exact absurd (show -k ∈ K by rwa [show -k = k' by linear_combination e0 - e1]) (K_neg hk)
  · exact ⟨by linear_combination e1 - e0, Prod.ext p (by linear_combination -e0)⟩
  · exact absurd (by linear_combination e1 - e0 : k = 0) k0

@[irreducible] def Tq : Finset (Fin 256 × Ix × Ix) := K ×ˢ (univ.filter fun p : Ix × Ix => p.1 ≠ p.2)
theorem Tq_def : Tq = K ×ˢ (univ.filter fun p : Ix × Ix => p.1 ≠ p.2) := by unfold Tq; rfl
theorem mem_Tq {t : Fin 256 × Ix × Ix} : t ∈ Tq ↔ t.1 ∈ K ∧ t.2.1 ≠ t.2.2 := by rw [Tq_def]; simp
def odd (t : Fin 256 × Ix × Ix) : Finset Ix := edge t.1 t.2.1 ∆ edge t.1 t.2.2

theorem card_union_le {e f : Finset Ix} (he : #e = 2) (hf : #f = 2) (d : ¬Disjoint e f) : #(e ∆ f) ≤ 2 := by
  obtain ⟨w, we, wf⟩ := not_disjoint_iff.1 d
  have u := card_union_add_card_inter e f
  have i1 : 1 ≤ #(e ∩ f) := Finset.card_pos.2 ⟨w, mem_inter.2 ⟨we, wf⟩⟩
  have s : e ∆ f ⊆ (e ∪ f).erase w := fun x hx => by
    rw [mem_symmDiff] at hx
    rw [mem_erase, mem_union]
    constructor
    · rintro rfl; tauto
    · tauto
  have := card_le_card s
  rw [card_erase_of_mem (mem_union_left _ we)] at this
  omega
theorem odd_cases {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) :
    (#(odd t) = 4 ∧ Disjoint (edge t.1 t.2.1) (edge t.1 t.2.2)) ∨
      (#(odd t) ≤ 2 ∧ ¬Disjoint (edge t.1 t.2.1) (edge t.1 t.2.2)) := by
  have k0 := K_ne (mem_Tq.1 ht).1
  by_cases d : Disjoint (edge t.1 t.2.1) (edge t.1 t.2.2)
  · refine .inl ⟨?_, d⟩
    rw [odd, d.symmDiff_eq_sup, sup_eq_union, card_union_of_disjoint d, card_edge k0, card_edge k0]
  · exact .inr ⟨card_union_le (card_edge k0 _) (card_edge k0 _) d, d⟩
theorem odd_nonempty {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) : (odd t).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  have := symmDiff_eq_bot.1 (h.trans bot_eq_empty.symm)
  exact (mem_Tq.1 ht).2 (edge_inj (mem_Tq.1 ht).1 (mem_Tq.1 ht).1 this).2

theorem fiber_le {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) :
    #{u ∈ Tq | odd u = odd t} ≤ if #(odd t) = 4 then 6 else 508 := by
  have inj : Set.InjOn (fun u : Fin 256 × Ix × Ix => edge u.1 u.2.1) ({u ∈ Tq | odd u = odd t} : Finset _) := by
    intro u hu v hv e
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Tq] at hu hv
    obtain ⟨k1, a1⟩ := edge_inj hu.1.1 hv.1.1 e
    have e2 : edge u.1 u.2.2 = edge v.1 v.2.2 := by
      rw [← symmDiff_symmDiff_cancel_left (edge u.1 u.2.1) (edge u.1 u.2.2),
        ← symmDiff_symmDiff_cancel_left (edge v.1 v.2.1) (edge v.1 v.2.2)]
      change edge u.1 u.2.1 ∆ odd u = edge v.1 v.2.1 ∆ odd v
      rw [hu.2, hv.2]
      exact congrArg (· ∆ odd t) e
    obtain ⟨_, b1⟩ := edge_inj hu.1.1 hv.1.1 e2
    exact Prod.ext k1 (Prod.ext a1 b1)
  rw [← card_image_of_injOn inj]
  have inF {u : Fin 256 × Ix × Ix} (hu : u ∈ ({u ∈ Tq | odd u = odd t} : Finset _)) : u ∈ Tq ∧ odd u = odd t :=
    mem_filter.1 hu
  split_ifs with h4
  · refine (card_le_card (t := powersetCard 2 (odd t)) fun e he => ?_).trans (by rw [card_powersetCard, h4]; rfl)
    obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    obtain ⟨uT, uO⟩ := inF hu
    have k0 := K_ne (mem_Tq.1 uT).1
    rw [mem_powersetCard]
    refine ⟨?_, card_edge k0 _⟩
    rcases odd_cases uT with ⟨_, d⟩ | ⟨c, _⟩
    · rw [← uO, odd, d.symmDiff_eq_sup]; exact subset_union_left
    · rw [uO, h4] at c; omega
  · have c2 : #(odd t) ≤ 2 := by rcases odd_cases ht with ⟨c, _⟩ | ⟨c, _⟩ <;> omega
    let g (x : Fin 256 × Ix × Bool) : Finset Ix := edge x.1 (if x.2.2 then back x.1 x.2.1 else back 0 x.2.1)
    refine (card_le_card (t := (K ×ˢ odd t ×ˢ (univ : Finset Bool)).image g) fun e he => ?_).trans
      (card_image_le.trans ?_)
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      obtain ⟨uT, uO⟩ := inF hu
      have k0 := K_ne (mem_Tq.1 uT).1
      have meet : ∃ w ∈ edge u.1 u.2.1, w ∈ odd t := by
        by_contra no
        simp only [not_exists, not_and] at no
        have sub : edge u.1 u.2.1 ⊆ edge u.1 u.2.2 := fun w hw => by
          have := no w hw
          rw [← uO, odd, mem_symmDiff] at this
          tauto
        have := eq_of_subset_of_card_le sub (by rw [card_edge k0, card_edge k0])
        exact (mem_Tq.1 uT).2 (edge_inj (mem_Tq.1 uT).1 (mem_Tq.1 uT).1 this).2
      obtain ⟨w, wu, wO⟩ := meet
      rw [mem_image]
      rcases mem_edge.1 wu with e | e
      · exact ⟨(u.1, w, true), by simp [(mem_Tq.1 uT).1, wO], by simp [g, e]⟩
      · exact ⟨(u.1, w, false), by simp [(mem_Tq.1 uT).1, wO], by simp [g, e]⟩
    · rw [card_product, card_product, card_K, card_univ, Fintype.card_bool]
      nlinarith

theorem near {k : Fin 256} {a b : Ix} (ne : b ≠ a) (d : ¬Disjoint (edge k a) (edge k b)) :
    b = back 0 (back k a) ∨ b = back k (back 0 a) := by
  obtain ⟨w, wa, wb⟩ := not_disjoint_iff.1 d
  have wa' : w = back k a ∨ w = back 0 a := by simpa [edge] using wa
  rcases mem_edge.1 wb with rfl | rfl <;> rcases wa' with rfl | rfl
  · exact absurd (back_back k a) ne
  · exact .inr rfl
  · exact .inl rfl
  · exact absurd (back_back 0 a) ne
theorem near_le (k : Fin 256) (a : Ix) : #{b | b ≠ a ∧ ¬Disjoint (edge k a) (edge k b)} ≤ 2 := by
  refine (card_le_card (t := {back 0 (back k a), back k (back 0 a)}) fun b hb => ?_).trans card_le_two
  simp only [mem_filter, mem_univ, true_and] at hb
  rcases near hb.1 hb.2 with rfl | rfl <;> simp
end Graupel.Proof.Sign.Stock
