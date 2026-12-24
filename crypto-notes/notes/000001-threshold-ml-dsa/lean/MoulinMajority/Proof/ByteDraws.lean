import MoulinMajority.Proof.ByteWords
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open scoped ENNReal

def swapVal (a b r : ℕ) : ℕ := if r = a then b else if r = b then a else r

theorem swapVal_swapVal (a b r : ℕ) : swapVal a b (swapVal a b r) = r := by
  unfold swapVal; split_ifs <;> omega

theorem swapVal_lt {a b r n : ℕ} (ha : a < n) (hb : b < n) : swapVal a b r < n ↔ r < n := by
  unfold swapVal; split_ifs <;> omega

theorem high_lt {n c y s : ℕ} (hy : y < n * c) (hs : s < n) : n * (y / n) + s < n * c := by
  have n0 : 0 < n := by omega
  have : y / n < c := by rw [Nat.div_lt_iff_lt_mul n0]; rw [mul_comm]; exact hy
  nlinarith

def swapWord (bits w : ℕ) (hd : 2 ^ bits ∣ 256 ^ w) (a b : ℕ) (B : Fin w → Fin 256) : Fin w → Fin 256 :=
  let x := (finFunctionFinEquiv B).val
  finFunctionFinEquiv.symm ⟨2 ^ bits * (x / 2 ^ bits) + swapVal (a % 2 ^ bits) (b % 2 ^ bits) (x % 2 ^ bits), by
    have hs : swapVal (a % 2 ^ bits) (b % 2 ^ bits) (x % 2 ^ bits) < 2 ^ bits :=
      (swapVal_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))).2 (Nat.mod_lt _ (by positivity))
    obtain ⟨c, hc⟩ := hd
    have hx : x < 2 ^ bits * c := hc ▸ (finFunctionFinEquiv B).2
    exact (high_lt hx hs).trans_eq hc.symm⟩

theorem word_eq (bits w : ℕ) (B : Fin w → Fin 256) : wordOf bits w B = (finFunctionFinEquiv B).val % 2 ^ bits := by
  rw [wordOf, finFunctionFinEquiv_apply]

theorem word_swap (bits w : ℕ) (hd : 2 ^ bits ∣ 256 ^ w) (a b : ℕ) (B : Fin w → Fin 256) :
    wordOf bits w (swapWord bits w hd a b B) = swapVal (a % 2 ^ bits) (b % 2 ^ bits) (wordOf bits w B) := by
  rw [word_eq, word_eq, swapWord, Equiv.apply_symm_apply]
  dsimp only
  have hs : swapVal (a % 2 ^ bits) (b % 2 ^ bits) ((finFunctionFinEquiv B).val % 2 ^ bits) < 2 ^ bits :=
    (swapVal_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))).2 (Nat.mod_lt _ (by positivity))
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem swap_swap (bits w : ℕ) (hd : 2 ^ bits ∣ 256 ^ w) (a b : ℕ) (B : Fin w → Fin 256) :
    swapWord bits w hd a b (swapWord bits w hd a b B) = B := by
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  have hs : swapVal (a % 2 ^ bits) (b % 2 ^ bits) ((finFunctionFinEquiv B).val % 2 ^ bits) < 2 ^ bits :=
    (swapVal_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))).2 (Nat.mod_lt _ (by positivity))
  have p : 0 < 2 ^ bits := by positivity
  conv_lhs => rw [swapWord, Equiv.apply_symm_apply]
  dsimp only
  rw [swapWord, Equiv.apply_symm_apply]
  dsimp only
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, swapVal_swapVal, Nat.mul_add_div p, Nat.div_eq_of_lt hs, add_zero]
  exact Nat.div_add_mod _ _

variable (m bits w : ℕ) {N : ℕ}
def keptOfN (U : Fin N → Fin w → Fin 256) : List (ℕ × ℕ) :=
  ((List.finRange N).map fun i => (wordOf bits w (U i), i.val)).filter (·.1 < m)

theorem keptOf_is (U : Fin nWords → Fin w → Fin 256) : keptOf m bits w U = keptOfN m bits w U := rfl

def keptAt (U : Fin N → Fin w → Fin 256) : List (Fin N) :=
  (List.finRange N).filter fun i => decide (wordOf bits w (U i) < m)

theorem keptOf_eq (U : Fin N → Fin w → Fin 256) :
    keptOfN m bits w U = (keptAt m bits w U).map fun i => (wordOf bits w (U i), i.val) := by
  unfold keptOfN keptAt
  rw [List.filter_map]
  rfl

theorem keptAt_nodup (U : Fin N → Fin w → Fin 256) : (keptAt m bits w U).Nodup := (List.nodup_finRange _).filter _

variable {m bits w} {D : ℕ}
def valAt (v : Fin D → Fin m) (k : ℕ) : ℕ := if h : k < D then (v ⟨k, h⟩).val else 0

theorem valAt_lt (hm0 : 0 < m) (v : Fin D → Fin m) (k : ℕ) : valAt v k < m := by
  unfold valAt; split_ifs with h
  · exact (v _).2
  · exact hm0

def swapAll (hd : 2 ^ bits ∣ 256 ^ w) (v v' : Fin D → Fin m) (U : Fin N → Fin w → Fin 256) :
    Fin N → Fin w → Fin 256 := fun i =>
  if wordOf bits w (U i) < m ∧ (keptAt m bits w U).idxOf i < D then
    swapWord bits w hd (valAt v ((keptAt m bits w U).idxOf i)) (valAt v' ((keptAt m bits w U).idxOf i)) (U i)
  else U i

theorem good_swapAll (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m)
    (U : Fin N → Fin w → Fin 256) (i : Fin N) :
    wordOf bits w (swapAll hd v v' U i) < m ↔ wordOf bits w (U i) < m := by
  unfold swapAll
  split_ifs with h
  · rw [word_swap, Nat.mod_eq_of_lt ((valAt_lt hm0 v _).trans_le hm), Nat.mod_eq_of_lt ((valAt_lt hm0 v' _).trans_le hm)]
    exact swapVal_lt (valAt_lt hm0 v _) (valAt_lt hm0 v' _)
  · rfl

theorem keptAt_swapAll (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m)
    (U : Fin N → Fin w → Fin 256) : keptAt m bits w (swapAll hd v v' U) = keptAt m bits w U := by
  unfold keptAt
  exact List.filter_congr fun i _ => by simp only [good_swapAll hd hm hm0]

theorem swapAll_swapAll (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m)
    (U : Fin N → Fin w → Fin 256) : swapAll hd v v' (swapAll hd v v' U) = U := by
  funext i
  have hk := keptAt_swapAll hd hm hm0 v v' U
  have hg := good_swapAll hd hm hm0 v v' U i
  have e2 : swapAll hd v v' (swapAll hd v v' U) i =
      if wordOf bits w (swapAll hd v v' U i) < m ∧ (keptAt m bits w U).idxOf i < D then
        swapWord bits w hd (valAt v ((keptAt m bits w U).idxOf i)) (valAt v' ((keptAt m bits w U).idxOf i)) (swapAll hd v v' U i)
      else swapAll hd v v' U i := by
    show (if _ then _ else _) = _
    simp only [hk]
  rw [e2]
  by_cases h : wordOf bits w (U i) < m ∧ (keptAt m bits w U).idxOf i < D
  · rw [if_pos ⟨hg.2 h.1, h.2⟩]
    have e1 : swapAll hd v v' U i = swapWord bits w hd (valAt v ((keptAt m bits w U).idxOf i))
        (valAt v' ((keptAt m bits w U).idxOf i)) (U i) := if_pos h
    rw [e1, swap_swap]
  · rw [if_neg (fun h' => h ⟨hg.1 h'.1, h'.2⟩)]
    exact if_neg h
variable (m bits w) in
def drawsOf (U : Fin N → Fin w → Fin 256) (k : ℕ) : ℕ := ((keptOfN m bits w U).getD k 0).1

theorem length_keptOf (U : Fin N → Fin w → Fin 256) : (keptOfN m bits w U).length = (keptAt m bits w U).length := by
  rw [keptOf_eq, List.length_map]

theorem draws_at (U : Fin N → Fin w → Fin 256) (k : ℕ) (hk : k < (keptAt m bits w U).length) :
    drawsOf m bits w U k = wordOf bits w (U ((keptAt m bits w U).get ⟨k, hk⟩)) := by
  unfold drawsOf
  rw [keptOf_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map, List.get_eq_getElem]

theorem good_at (U : Fin N → Fin w → Fin 256) (k : ℕ) (hk : k < (keptAt m bits w U).length) :
    wordOf bits w (U ((keptAt m bits w U).get ⟨k, hk⟩)) < m := by
  have := List.get_mem (keptAt m bits w U) ⟨k, hk⟩
  unfold keptAt at this
  exact of_decide_eq_true (List.mem_filter.1 this).2

theorem swap_draws (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m)
    (U : Fin N → Fin w → Fin 256) (k : ℕ) (hk : k < (keptAt m bits w U).length) (h21 : k < D) :
    drawsOf m bits w (swapAll hd v v' U) k = swapVal (valAt v k) (valAt v' k) (drawsOf m bits w U k) := by
  have hK := keptAt_swapAll hd hm hm0 v v' U
  have hk' : k < (keptAt m bits w (swapAll hd v v' U)).length := by rw [hK]; exact hk
  rw [draws_at _ k hk', draws_at _ k hk]
  have e : (keptAt m bits w (swapAll hd v v' U)).get ⟨k, hk'⟩ = (keptAt m bits w U).get ⟨k, hk⟩ := by
    simp only [List.get_eq_getElem]; exact List.getElem_of_eq hK hk'
  rw [e]
  have hi : (keptAt m bits w U).idxOf ((keptAt m bits w U).get ⟨k, hk⟩) = k := by
    rw [List.get_eq_getElem]; exact (keptAt_nodup m bits w U).idxOf_getElem k hk
  have hg := good_at U k hk
  have e2 : swapAll hd v v' U ((keptAt m bits w U).get ⟨k, hk⟩) =
      swapWord bits w hd (valAt v k) (valAt v' k) (U ((keptAt m bits w U).get ⟨k, hk⟩)) := by
    unfold swapAll; rw [if_pos ⟨hg, by rw [hi]; exact h21⟩, hi]
  rw [e2, word_swap, Nat.mod_eq_of_lt ((valAt_lt hm0 v _).trans_le hm), Nat.mod_eq_of_lt ((valAt_lt hm0 v' _).trans_le hm)]
theorem swapVal_left (a b : ℕ) : swapVal a b a = b := by unfold swapVal; simp
theorem swapVal_right (a b : ℕ) : swapVal a b b = a := by unfold swapVal; split_ifs <;> omega
theorem valAt_eq (v : Fin D → Fin m) (k : Fin D) : valAt v k = (v k : ℕ) := by
  unfold valAt; rw [dif_pos k.2]

variable (m bits w) in
def evSet (v : Fin D → Fin m) : Finset (Fin N → Fin w → Fin 256) :=
  univ.filter fun U => ¬ (keptAt m bits w U).length < D ∧ ∀ k : Fin D, drawsOf m bits w U k = (v k : ℕ)

theorem swap_ev (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m)
    (U : Fin N → Fin w → Fin 256) (hU : U ∈ evSet m bits w v) : swapAll hd v v' U ∈ evSet m bits w v' := by
  obtain ⟨h1, h2⟩ := (mem_filter.1 hU).2
  refine mem_filter.2 ⟨mem_univ _, by rw [keptAt_swapAll hd hm hm0]; exact h1, fun k => ?_⟩
  rw [swap_draws hd hm hm0 v v' U k (by omega) k.2, h2 k, valAt_eq, valAt_eq, swapVal_left]

theorem swap_ev' (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m)
    (U : Fin N → Fin w → Fin 256) (hU : U ∈ evSet m bits w v') : swapAll hd v v' U ∈ evSet m bits w v := by
  obtain ⟨h1, h2⟩ := (mem_filter.1 hU).2
  refine mem_filter.2 ⟨mem_univ _, by rw [keptAt_swapAll hd hm hm0]; exact h1, fun k => ?_⟩
  rw [swap_draws hd hm hm0 v v' U k (by omega) k.2, h2 k, valAt_eq, valAt_eq, swapVal_right]

theorem card_ev (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v v' : Fin D → Fin m) :
    #(evSet (N := N) m bits w v) = #(evSet (N := N) m bits w v') :=
  Finset.card_bij (fun U _ => swapAll hd v v' U) (fun U hU => swap_ev hd hm hm0 v v' U hU)
    (fun U₁ _ U₂ _ e => by rw [← swapAll_swapAll hd hm hm0 v v' U₁, e, swapAll_swapAll hd hm hm0 v v' U₂])
    (fun U' hU' => ⟨swapAll hd v v' U', swap_ev' hd hm hm0 v v' U' hU', swapAll_swapAll hd hm hm0 v v' U'⟩)
theorem card_ns (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v : Fin D → Fin m) :
    #(univ.filter fun U : Fin N → Fin w → Fin 256 => ¬ (keptAt m bits w U).length < D) =
      Fintype.card (Fin D → Fin m) * #(evSet (N := N) m bits w v) := by
  let f : (Fin N → Fin w → Fin 256) → Fin D → Fin m := fun U k => ⟨drawsOf m bits w U k % m, Nat.mod_lt _ hm0⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  have fib : ∀ v' : Fin D → Fin m, ((univ.filter fun U : Fin N → Fin w → Fin 256 =>
      ¬ (keptAt m bits w U).length < D).filter fun U => f U = v') = evSet m bits w v' := by
    intro v'
    ext U
    simp only [mem_filter, mem_univ, true_and, evSet]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k => ?_⟩
      have hk : (k : ℕ) < (keptAt m bits w U).length := by omega
      have lt : drawsOf m bits w U k < m := by rw [draws_at U k hk]; exact good_at U k hk
      have := congrArg (fun g => (g k : ℕ)) h2
      simpa [f, Nat.mod_eq_of_lt lt] using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, funext fun k => Fin.ext ?_⟩
      simp only [f, h2 k, Nat.mod_eq_of_lt (v' k).2]
  simp only [fib]
  rw [sum_congr rfl fun v' _ => card_ev hd hm hm0 v' v, sum_const, card_univ, smul_eq_mul]
end MoulinMajority.Byte
