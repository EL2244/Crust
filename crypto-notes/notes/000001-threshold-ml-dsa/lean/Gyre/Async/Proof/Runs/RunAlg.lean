import Gyre.Async.Statement.Model.Arithmetic
import Gyre.Async.Statement.Model.Kings

set_option linter.unusedSectionVars false

namespace Gyre.Async
namespace JoinRun

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

section Decode

variable (c : Ctx K A P)

theorem take_nodes {js : List ℕ} (hn : js.Nodup) (hN : ∀ l ∈ js, l ≤ c.I.N) (f : ℕ) :
    (js.take (f + 1)).Nodup ∧ (∀ l ∈ js.take (f + 1), l ≤ c.I.N) :=
  ⟨hn.sublist (List.take_sublist _ _), fun l hl => hN l (List.mem_of_mem_take hl)⟩

theorem onDeg_of_isPoly {f m : ℕ} {js : List ℕ} {vec : ℕ → List A} {G : ℕ → ℕ → A}
    (hn : js.Nodup) (hN : ∀ l ∈ js, l ≤ c.I.N) (hl : f + 1 ≤ js.length) (hG : ∀ k < m, IsPoly K f (G k))
    (hv : ∀ h ∈ js, (vec h).length = m ∧ ∀ k < m, (vec h).getD k 0 = G k h) : c.onDeg f m js vec = true := by
  obtain ⟨hn', hN'⟩ := take_nodes c hn hN f
  have hlen : f < (js.take (f + 1)).length := by simp [List.length_take]; omega
  unfold Ctx.onDeg
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  intro j hj
  refine ⟨(hv j hj).1, fun k hk => ?_⟩
  have e : (fun h => (vec h).getD k 0) = fun h => if h ∈ js then G k h else (vec h).getD k 0 := by
    funext h; split_ifs with hh
    · exact (hv h hh).2 k hk
    · rfl
  rw [(hv j hj).2 k hk, interp_congr c.I (v' := G k) (fun h hh => (hv h (List.mem_of_mem_take hh)).2 k hk),
    interp_of_isPoly c.I hn' hN' (hG k hk) hlen]

theorem atZero_of_isPoly {f m : ℕ} {js : List ℕ} {vec : ℕ → List A} {G : ℕ → ℕ → A}
    (hn : js.Nodup) (hN : ∀ l ∈ js, l ≤ c.I.N) (hl : f + 1 ≤ js.length) (hG : ∀ k < m, IsPoly K f (G k))
    (hv : ∀ h ∈ js, ∀ k < m, (vec h).getD k 0 = G k h) : c.atZero f m js vec = (List.range m).map fun k => G k 0 := by
  obtain ⟨hn', hN'⟩ := take_nodes c hn hN f
  have hlen : f < (js.take (f + 1)).length := by simp [List.length_take]; omega
  unfold Ctx.atZero
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < m := List.mem_range.1 hk
  rw [interp_congr c.I (v' := G k) (fun h hh => hv h (List.mem_of_mem_take hh) k hk'),
    interp_of_isPoly c.I hn' hN' (hG k hk') hlen]

end Decode

section Kings

variable (c : Ctx K A P)

theorem sum_pairs_antisymm {G : List ℕ} (hn : G.Nodup) (T : ℕ → ℕ → A) (hT : ∀ a b, a ≠ b → T a b = - T b a) :
    (G.map fun h => ((G.filter fun l => decide (l ≠ h)).map fun l => T h l).sum).sum = 0 := by
  classical
  have e : (G.map fun h => ((G.filter fun l => decide (l ≠ h)).map fun l => T h l).sum).sum =
      ∑ p ∈ (G.toFinset ×ˢ G.toFinset).filter (fun p => p.1 ≠ p.2), T p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product, ← List.sum_toFinset _ hn]
    refine Finset.sum_congr rfl fun h _ => ?_
    have : (G.filter fun l => decide (l ≠ h)).toFinset = G.toFinset.filter (fun l => l ≠ h) := by
      ext l; simp
    rw [← List.sum_toFinset _ (hn.filter _), this, Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => by
      by_cases hl : l = h
      · simp [hl]
      · simp [hl, Ne.symm hl]
  rw [e]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p hp _ => ?_) (fun p hp => ?_)
    (fun p _ => rfl)
  · have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    rw [hT p.1 p.2 hne]; simp
  · have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    intro h; exact hne (Prod.ext_iff.1 h).1.symm
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    simp only [Finset.mem_product] at h1
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.2, h1.1⟩, fun e => h2 e.symm⟩

theorem pads_cancel (s : Sid P A) (st : Step) (v : ℕ) {G : List ℕ} (hn : G.Nodup) (keyOf : ℕ → ℕ → ℕ → A)
    (hkey : ∀ a ∈ G, ∀ b ∈ G, keyOf a (min a b) (max a b) = keyOf b (min a b) (max a b)) :
    (G.map fun h => ((G.filter fun l => decide (l ≠ h)).map fun l =>
      c.padAt Faults.none s st (keyOf h) h v (min h l, max h l)).sum).sum = 0 := by
  have e : (G.map fun h => ((G.filter fun l => decide (l ≠ h)).map fun l =>
      c.padAt Faults.none s st (keyOf h) h v (min h l, max h l)).sum) =
      G.map fun h => ((G.filter fun l => decide (l ≠ h)).map fun l =>
        (if h ∈ G ∧ l ∈ G then c.padAt Faults.none s st (keyOf h) h v (min h l, max h l) else 0)).sum := by
    refine List.map_congr_left fun h hh => congrArg List.sum (List.map_congr_left fun l hl => ?_)
    rw [if_pos ⟨hh, (List.mem_filter.1 hl).1⟩]
  rw [e]
  refine sum_pairs_antisymm hn _ fun a b hab => ?_
  by_cases hm : a ∈ G ∧ b ∈ G
  · rw [if_pos hm, if_pos ⟨hm.2, hm.1⟩]
    unfold Ctx.padAt
    have hk := hkey a hm.1 b hm.2
    rw [min_comm b a, max_comm b a]
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have h1 : min a b = a := min_eq_left h.le
      have h2 : max a b = b := max_eq_right h.le
      simp only [h1, h2] at hk ⊢
      simp [Ne.symm hab, hk, Faults.none]
    · have h1 : min a b = b := min_eq_right h.le
      have h2 : max a b = a := max_eq_left h.le
      simp only [h1, h2] at hk ⊢
      simp [hab, hk, Faults.none]
  · rw [if_neg hm, if_neg (fun h => hm ⟨h.2, h.1⟩), neg_zero]

theorem sumParts_true (s : Sid P A) (st : Step) (ds : List ℕ) (k L : ℕ) (xs : ℕ → List A) (keyOf : ℕ → ℕ → ℕ → A)
    (Q : ℕ → ℕ → A) (hn : (groupIn Faults.none s.f ds k).Nodup)
    (hN : ∀ l ∈ groupIn Faults.none s.f ds k, l ≤ c.I.N) (hlen : (groupIn Faults.none s.f ds k).length = 2 * s.f + 1)
    (hxs : ∀ h ∈ groupIn Faults.none s.f ds k, (xs h).length = L ∧ ∀ v < L, (xs h).getD v 0 = Q v h)
    (hQ : ∀ v < L, IsPoly K (2 * s.f) (Q v))
    (hkey : ∀ a ∈ groupIn Faults.none s.f ds k, ∀ b ∈ groupIn Faults.none s.f ds k,
      keyOf a (min a b) (max a b) = keyOf b (min a b) (max a b)) :
    sumParts (groupIn Faults.none s.f ds k) (kingVals ds L k).length
      (fun h => c.partVals Faults.none s st ds k h (xs h) (keyOf h)) = (kingVals ds L k).map fun v => Q v 0 := by
  set G := groupIn Faults.none s.f ds k with hGdef
  refine List.ext_getElem (by simp [sumParts]) fun i h1 h2 => ?_
  simp only [sumParts, List.getElem_map, List.getElem_range]
  have hi : i < (kingVals ds L k).length := by simpa [sumParts] using h1
  set v := (kingVals ds L k)[i] with hv
  have hvL : v < L := by
    have := List.getElem_mem hi
    simp only [kingVals, List.mem_filter, List.mem_range] at this
    exact this.1
  have e : ∀ h ∈ G, (c.partVals Faults.none s st ds k h (xs h) (keyOf h)).getD i 0 =
      c.I.w G h 0 • Q v h + ((G.filter fun l => decide (l ≠ h)).map fun l =>
        c.padAt Faults.none s st (keyOf h) h v (min h l, max h l)).sum := by
    intro h hh
    rw [List.getD_eq_getElem _ _ (by simp [Ctx.partVals, (hxs h hh).1, hi])]
    simp only [Ctx.partVals, (hxs h hh).1, List.getElem_map, ← hv, (hxs h hh).2 v hvL, padPairs, List.map_map]
    simp [Function.comp_def, hGdef, Faults.none]
  rw [List.map_congr_left e, List.sum_map_add, pads_cancel c s st v hn keyOf hkey, add_zero]
  have := interp_of_isPoly c.I hn hN (hQ v hvL) (by omega) 0
  simpa [Nodes.interp] using this

theorem count_mod {m : ℕ} (hm : 0 < m) : ∀ v, ((List.range v).filter fun u => decide (u % m = v % m)).length = v / m := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v < m
    · rw [Nat.div_eq_of_lt hv, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u hu
      have hu' := List.mem_range.1 hu
      simp [Nat.mod_eq_of_lt (hu'.trans hv), Nat.mod_eq_of_lt hv, hu'.ne]
    · have hv' : m ≤ v := by omega
      have hsplit : List.range v = List.range (v - m) ++ (List.range m).map ((v - m) + ·) := by
        conv_lhs => rw [show v = (v - m) + m by omega]
        exact List.range_add
      have hmod : (v - m) % m = v % m := by
        conv_rhs => rw [show v = (v - m) + m by omega]
        rw [Nat.add_mod_right]
      have key : ∀ d < m, ((v - m) + d) % m = v % m ↔ d = 0 := by
        intro d hd
        rw [← hmod]
        constructor
        · intro h
          have h1 : Nat.ModEq m ((v - m) + d) ((v - m) + 0) := by simpa [Nat.ModEq] using h
          have h2 := Nat.ModEq.add_left_cancel' (v - m) h1
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hd] using h2
        · rintro rfl; simp
      have htail : ((List.range m).map ((v - m) + ·)).filter (fun u => decide (u % m = v % m)) = [v - m] := by
        rw [List.filter_map]
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [List.range_succ_eq_map, List.filter_cons_of_pos (by simpa using hmod), List.filter_map,
          List.filter_eq_nil_iff.2]
        · simp
        · intro d hd
          have hd' := List.mem_range.1 hd
          simp only [Function.comp_apply, decide_eq_true_eq]
          rw [key (d + 1) (by omega)]
          omega
      rw [hsplit, List.filter_append, List.length_append, htail, List.length_singleton]
      have h1 := ih (v - m) (by omega)
      rw [hmod] at h1
      rw [h1]
      have : v / m = (v - m) / m + 1 := by
        conv_lhs => rw [show v = (v - m) + m by omega]
        rw [Nat.add_div_right _ hm]
      omega

theorem joinSums_true (ds : List ℕ) (hn : ds.Nodup) (hne : ds ≠ []) (len : ℕ) (X : ℕ → A) :
    joinSums ds len (fun k => (kingVals ds len k).map X) = (List.range len).map X := by
  have hm : 0 < ds.length := List.length_pos_of_ne_nil hne
  refine List.ext_getElem (by simp [joinSums]) fun v h1 h2 => ?_
  simp only [joinSums, List.getElem_map, List.getElem_range]
  have hv : v < len := by simpa [joinSums] using h1
  have hk : ∀ u, kingOf ds u = kingOf ds v ↔ u % ds.length = v % ds.length := by
    intro u
    simp only [kingOf, List.getD_eq_getElem _ _ (Nat.mod_lt _ hm)]
    exact hn.getElem_inj_iff
  have hf : kingVals ds len (kingOf ds v) =
      (List.range len).filter fun u => decide (u % ds.length = v % ds.length) := by
    unfold kingVals
    exact List.filter_congr fun u _ => by simp [hk u]
  have hsplit : List.range len = List.range v ++ (List.range (len - v)).map (v + ·) := by
    conv_lhs => rw [show len = v + (len - v) by omega]
    exact List.range_add
  obtain ⟨r, hr⟩ : ∃ r, len - v = r + 1 := ⟨len - v - 1, by omega⟩
  have hlist : kingVals ds len (kingOf ds v) =
      ((List.range v).filter fun u => decide (u % ds.length = v % ds.length)) ++
        (v :: (((List.range r).map (v + 1 + ·)).filter fun u => decide (u % ds.length = v % ds.length))) := by
    rw [hf, hsplit, List.filter_append, hr, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.filter_cons_of_pos (by simp)]
    congr 2
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp_apply]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hlist, List.getElem?_append_right (by rw [count_mod hm v])]
  simp [count_mod hm v]

end Kings

end JoinRun
end Gyre.Async
