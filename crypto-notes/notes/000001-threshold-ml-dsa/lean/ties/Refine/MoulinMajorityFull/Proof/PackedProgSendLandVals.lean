import Refine.MoulinMajorityFull.Proof.PackedProgReadyKind
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCounts
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def posS (t : MoulinMajority.Task G) (n j : ℕ) : ℕ := if n = 3 then 2 * j else if n = 6 then j - polysPerVector t else if n = 11 then 0 else j

theorem posS_eq (ht : Ok t) (r : Broadcast G) {n j : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) (hj : j ≤ openedIn t n) :
    sideSum t.slots 0 ((opensIn t r n).take j) = posS t n j := by
  induction j with
  | zero => simp [sideSum, posS]
  | succ j ih =>
    have hj' : j < (opensIn t r n).length := by rw [(sides_round ht r h3 h11).2]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, sideSum_eq, List.map_append, List.sum_append,
      ← sideSum_eq, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, opensIn, List.getElem_map,
      List.getElem_range]
    rw [kindAt_eq ht r h3 h11 (by omega)]
    unfold kindOf posS
    by_cases e3 : n = 3
    · subst e3; simp [sideOf, replyOf]; ring
    by_cases e5 : n = 5
    · subst e5; by_cases hb : j < polysPerVector t <;> simp [hb, sideOf, replyOf]
    by_cases e6 : n = 6
    · subst e6; by_cases hb : j < polysPerVector t <;> simp [hb, sideOf, replyOf] <;> omega
    by_cases e11 : n = 11
    · subst e11; by_cases h2 : 2 * attemptGroups t ≤ j <;> simp [h2, sideOf, replyOf]
    simp [e3, e5, e6, e11, sideOf, replyOf]

theorem flat_take_prefix (l : List Reveal) (i : ℕ) :
    flat (l.take i) = (flat l).take (flat (l.take i)).length := by
  have e : flat l = flat (l.take i) ++ flat (l.drop i) := by
    conv_lhs => rw [← List.take_append_drop i l]
    simp only [flat, List.flatMap_append]
  rw [e, List.take_left' rfl]
theorem kind_of_show {l : List Reveal} {r : Broadcast G} {n : ℕ} (hflat : flat l = opensIn t r n) {i : ℕ}
    (hi : i < l.length) {y : ℕ} (hy : y < (l[i]).covers.val.length) :
    kindAt t r n ((flat (l.take i)).length + y) = (l[i]).kind := by
  have hpre := flat_take_succ l hi
  have hlen : (flat (l.take i)).length + y < (flat l).length := by
    have := flat_take_le l (i + 1); rw [hpre] at this; simp at this; omega
  have e1 : (flat l)[(flat (l.take i)).length + y] = ((l[i]).kind, ((l[i]).covers.val[y]).val) := by
    have hlt : (flat (l.take i)).length + y < (flat (l.take (i + 1))).length := by rw [hpre]; simp; omega
    have a1 : (flat (l.take (i + 1)))[(flat (l.take i)).length + y]'hlt = ((l[i]).kind, ((l[i]).covers.val[y]).val) := by
      simp only [hpre]; rw [List.getElem_append_right (by omega)]; simp
    have a2 := List.getElem_of_eq (flat_take_prefix l (i + 1)) hlt
    rw [List.getElem_take] at a2
    rw [← a2, a1]
  have e2 : (flat l)[(flat (l.take i)).length + y] = (kindAt t r n ((flat (l.take i)).length + y),
      coverOf t r n ((flat (l.take i)).length + y)) := by
    simp only [hflat, opensIn, List.getElem_map, List.getElem_range]
  rw [e1] at e2
  exact (congrArg Prod.fst e2).symm

theorem partW_words {V' : Dealt} {n s L : ℕ} (toS : List field.Fp)
    (hs : toS.map fpOf = (List.range (gives t false n)).map fun g => V' false (place t false n + g))
    (hb : s + L ≤ gives t false n) (hL : 0 < L) :
    (partW toS s L).map fpOf = (List.range L).map fun x => V' false (place t false n + s + x) := by
  have hlen : toS.length = gives t false n := by simpa using congrArg List.length hs
  have hne : toS ≠ [] := by intro e; rw [e] at hlen; simp at hlen; omega
  unfold partW
  rw [if_neg hne]
  apply List.ext_getElem (by simp; omega)
  intro x h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
  have := List.getElem_of_eq hs (by simp; omega : s + x < (toS.map fpOf).length)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [this, Nat.add_assoc]
theorem fp_zero_val : fpOf field.Fp.ZERO = 0 := by
  simp [fpOf, field.Fp.ZERO]

theorem kindOf_square {n j : ℕ} (h : kindOf t n j = .Square) : n = 3 := by
  unfold kindOf at h; split_ifs at h <;> first | assumption | cases h
theorem kindOf_mixed {n j : ℕ} (h : kindOf t n j = .Mixed) : n = 5 ∧ j < polysPerVector t := by
  unfold kindOf at h; split_ifs at h with h1 h2 <;> first | exact h2 | cases h
theorem kindOf_masked {n j : ℕ} (h : kindOf t n j = .Masked) :
    n ≠ 3 ∧ n ≠ 11 ∧ ¬ (n = 5 ∧ j < polysPerVector t) ∧ ¬ (n = 6 ∧ j < polysPerVector t) := by
  unfold kindOf at h; split_ifs at h with h1 h2 h3 h4 <;> first | exact ⟨h1, h4, h2, h3⟩ | cases h

theorem lfold_vals (ht : Ok t) {r : Broadcast G} {n : ℕ} {seat : Bool} {V' : Dealt} (h3 : 3 ≤ n) (h11 : n ≤ 11)
    (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (fl : List (Usize × Reveal × packed.program.Ends)) (hE : ∀ x ∈ fl, EndsOk x.2.1.kind x.2.2)
    (hflat : flat (fl.map (·.2.1)) = opensIn t r n)
    (hs : toS.map fpOf = if seat then (List.range (gives t false n)).map (fun g => V' false (place t false n + g)) else [])
    (hz : seat = false → V' = 0)
    (hroot : ∀ i (hi : i < fl.length), (fl[i]).2.2 = .Roots → (flat ((fl.map (·.2.1)).take i)).length = 0)
    (hpos : ∀ x ∈ fl, 0 < x.2.1.covers.val.length) :
    ∀ i ≤ fl.length, ((lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.2.2.2.2.1).map fpOf =
      (List.range (flat ((fl.map (·.2.1)).take i)).length).map (landedAt t V' r n) := by
  intro i hi
  induction i with
  | zero => simp [lfold, flat]
  | succ i ih =>
    have hi' : i < fl.length := by omega
    have ih' := ih (by omega)
    have hF : (sendOf fl).getD i (0, 0, .Receives) = ((fl[i]).1.val, (fl[i]).2.1.covers.val.length, (fl[i]).2.2) := by
      simp [sendOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hcnt := (lfold_counts t.slots toS clr rds cl rd fl hE i (by omega)).1
    have hft := flat_take_succ (fl.map (·.2.1)) (j := i) (by simpa using hi')
    simp only [List.getElem_map] at hft
    set P := (flat ((fl.map (·.2.1)).take i)).length with hPd
    set L := (fl[i]).2.1.covers.val.length with hLd
    have hpre : flat ((fl.map (·.2.1)).take i) = (opensIn t r n).take P := by
      rw [flat_take_prefix, hflat]
    have hPL : P + L ≤ openedIn t n := by
      have := flat_take_le (fl.map (·.2.1)) (i + 1)
      rw [hft, hflat, (sides_round ht r h3 h11).2] at this; simp at this; omega
    have hsP : (lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.1 = posS t n P := by
      rw [hcnt, hpre, posS_eq ht r h3 h11 (by omega)]
    have hkind : ∀ y < L, kindAt t r n (P + y) = (fl[i]).2.1.kind := fun y hy => by
      have := kind_of_show (l := fl.map (·.2.1)) hflat (by simpa using hi') (y := y) (by simpa using hy)
      simpa using this
    have hk0 : ∀ y < L, kindOf t n (P + y) = (fl[i]).2.1.kind := fun y hy => by
      rw [← kindAt_eq ht r h3 h11 (by omega)]; exact hkind y hy
    have hLpos : 0 < L := hpos _ (List.getElem_mem hi')
    have hadd : ∀ w : List field.Fp, (lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) (i + 1)).2.2.2.2.2.2.1 =
        (lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.2.2.2.2.1 ++
        (match (fl[i]).2.2 with
          | .Roots | .Receives | .Mixed _ => partW toS (lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.1 L
          | _ => List.replicate L field.Fp.ZERO) := by
      intro _
      simp only [lfold, hF]
      generalize lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i = st
      obtain ⟨a, b, c, d, e, f, g, hh⟩ := st
      cases (fl[i]).2.2 <;> rfl
    rw [hadd [], List.map_append, ih', hft, List.length_append, List.length_map, List.range_add, List.map_append, List.map_map]
    congr 1
    rw [hsP]
    have hEi := hE _ (List.getElem_mem hi')
    have hg3 : gives t false 3 = 2 * roots t := by simp [gives]
    have hg410 : ∀ e, 4 ≤ e → e ≤ 10 → gives t false e = zeroed t e + (if e = 5 then polysPerVector t else 0) := by
      intro e h4 h10
      unfold gives
      rw [if_neg (by omega), if_neg (by simp), if_neg (by omega), if_pos (by simp; omega)]
    have hsh : ∀ e, openedIn t e = Packed.ahead t e + zeroed t e + if e = 11 then 242 * attemptGroups t else 0 := fun e => rfl
    have hz3 : zeroed t 3 = roots t := by simp [zeroed]
    have ha : ∀ e, Packed.ahead t e = if e = 5 ∨ e = 6 then polysPerVector t else 0 := fun e => rfl
    have hzero : ∀ κ, (κ = .Nx ∨ κ = .Tie ∨ κ = .Good) → (fl[i]).2.1.kind = κ →
        (List.replicate L field.Fp.ZERO).map fpOf = (List.range L).map (landedAt t V' r n ∘ (P + ·)) := by
      intro κ hκ hk
      apply List.ext_getElem (by simp)
      intro x h1 h2
      simp only [List.length_map, List.length_range] at h2
      simp only [List.getElem_map, List.getElem_replicate, List.getElem_range, Function.comp_apply, fp_zero_val, landedAt,
        hkind x h2, hk]
      rcases hκ with rfl | rfl | rfl <;> rfl
    have hland : ∀ s, s + L ≤ gives t false n → (∀ x < L, landedAt t V' r n (P + x) = V' false (place t false n + s + x)) →
        (partW toS s L).map fpOf = (List.range L).map (landedAt t V' r n ∘ (P + ·)) := by
      intro s hb hx
      cases seat
      · have hV := hz rfl
        rw [if_neg (by simp)] at hs
        have hnil : toS = [] := by simpa using hs
        apply List.ext_getElem (by simp [partW, hnil])
        intro x h1 h2
        simp only [List.length_map, List.length_range] at h2
        simp only [partW, hnil, if_true, List.getElem_map, List.getElem_replicate, List.getElem_range, Function.comp_apply,
          fp_zero_val, hV]
        unfold landedAt; split <;> simp
      · rw [if_pos rfl] at hs
        rw [partW_words toS hs hb hLpos]
        exact List.map_congr_left fun x hx' => (hx x (List.mem_range.1 hx')).symm
    generalize hen : (fl[i]).2.2 = e at hEi
    generalize hkn : (fl[i]).2.1.kind = κ at hEi hk0 hkind
    rcases hEi with hf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases κ <;> cases e <;> simp only [EndsFit] at hf
      ·
        have hn3 : n = 3 := kindOf_square (hk0 0 hLpos)
        subst hn3
        have hP0 : P = 0 := by rw [hPd]; exact hroot i hi' hen
        apply hland (posS t 3 P)
        · have e1 : posS t 3 P = 0 := by unfold posS; rw [if_pos rfl, hP0]
          have e2 : openedIn t 3 = roots t := by rw [hsh, ha, hz3]; simp
          rw [e1, hg3]; omega
        · intro x hx
          have e1 : posS t 3 P = 0 := by unfold posS; rw [if_pos rfl, hP0]
          rw [e1]
          unfold landedAt
          rw [hkind x hx]
          simp only [hP0, Nat.zero_add, Nat.add_zero]
      ·
        have h5 : n = 5 ∧ P + (L - 1) < polysPerVector t := kindOf_mixed (hk0 (L - 1) (by omega))
        obtain ⟨rfl, hB⟩ := h5
        have e1 : posS t 5 P = P := by simp [posS]
        apply hland (posS t 5 P)
        · have e2 : openedIn t 5 = polysPerVector t + zeroed t 5 := by rw [hsh, ha]; simp
          rw [hg410 5 (by omega) (by omega), if_pos rfl, e1]
          have := hPL; omega
        · intro x hx
          rw [e1]
          unfold landedAt
          rw [hkind x hx]
          simp only [if_neg (by omega : ¬ (5 = 6)), Nat.sub_zero, Nat.add_assoc]
      · exact hzero .Nx (.inl rfl) hkn
      · exact hzero .Tie (.inr (.inl rfl)) hkn
    ·
      have hm : 4 ≤ n ∧ n ≤ 10 ∧ (n = 6 → polysPerVector t ≤ P) := by
        obtain ⟨a3, a11, -, a6⟩ := kindOf_masked (hk0 0 hLpos)
        refine ⟨by omega, by omega, fun e6 => ?_⟩
        by_contra hc; exact a6 ⟨e6, by omega⟩
      apply hland (posS t n P)
      · rw [hg410 n hm.1 hm.2.1]
        rw [hsh, ha] at hPL
        simp only [posS]
        split_ifs at hPL ⊢ <;> omega
      · intro x hx
        unfold landedAt
        rw [hkind x hx]
        simp only [posS]
        split_ifs with h6 h6' h6'' <;> first | omega | (congr 1; omega) | skip
    · exact hzero .Good (.inr (.inr rfl)) hkn
end Refine.MoulinMajorityFull.Packed
