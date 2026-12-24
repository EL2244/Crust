import Refine.MoulinMajorityFull.Proof.PackedProgLandOutAt
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutCount
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutCountS
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutNew
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.countersAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) :
    (landFold c to_s.val clear.val (reads.val.map (·.val)) j).2.2.1 =
        sideSum t.slots 0 ((opensIn t (γ 3) n).take (flat ((c.in_transit.val.map (·.2.1)).take j)).length) ∧
      (landFold c to_s.val clear.val (reads.val.map (·.val)) j).2.2.2.2.1 =
        sideSum t.slots 2 ((opensIn t (γ 3) n).take (flat ((c.in_transit.val.map (·.2.1)).take j)).length) := by
  have hcnt := lfold_counts t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) c.in_transit.val ctx.hE j (by omega)
  have hlf : landFold c to_s.val clear.val (reads.val.map (·.val)) j = lfold t.slots to_s.val clear.val (reads.val.map (·.val))
      (c.clear.val.map (fun e => (e.1.val, e.2.val)), c.reads.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
      (sendOf c.in_transit.val) j := by unfold landFold; rw [ctx.kk0]
  have hpre : flat ((c.in_transit.val.map (·.2.1)).take j) = (opensIn t (γ 3) n).take (flat ((c.in_transit.val.map (·.2.1)).take j)).length := by
    rw [← ctx.hflat]; exact flat_take_prefix _ j
  rw [hlf, hcnt.1, hcnt.2.2.1, ← hpre]
  exact ⟨rfl, rfl⟩

theorem LandCtx.wordsLands
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) (hL : (c.in_transit.val[j]).2.2 = .Receives) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  have I := ctx.hI0
  have ht := I.okT
  obtain ⟨hO, he, hcl, hdef⟩ := ctx.outAt hj
  have hkind : (c.in_transit.val[j]).2.1.kind = .Masked := (ends_kind (ctx.hE _ (List.getElem_mem hj))).2.1 hL
  set len := (c.in_transit.val[j]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take j)).length with hj0d
  have hpos : 0 < len := ctx.hpos _ (List.getElem_mem hj)
  obtain ⟨hwithin⟩ : j0 + len ≤ openedIn t n ∧ True := by
    refine ⟨?_, trivial⟩
    have hjl : j < (c.in_transit.val.map (·.2.1)).length := by simpa using hj
    have := flat_take_le (c.in_transit.val.map (·.2.1)) (j + 1)
    rw [flat_take_succ _ hjl, ctx.hflat, (sides_round ht (γ 3) I.round.1 ctx.hn).2] at this
    simpa using this
  obtain ⟨-, hk0⟩ := ctx.covAt hj (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk0
  obtain ⟨h3, h5, h6⟩ := kindAt_masked hk0
  have h11 : n ≠ 11 := by
    intro e; subst e
    rw [kindAt_eq ht (γ 3) (by omega) le_rfl (by omega)] at hk0
    simp [kindOf] at hk0; split_ifs at hk0
  have h4 : 4 ≤ n := by have := I.round.1; omega
  have h10 : n ≤ 10 := by have := ctx.hn; omega
  have hs := (ctx.countersAt hj).1
  rw [sideSum_plain ht (γ 3) h4 h10 j0 (by omega)] at hs
  unfold OutAt at hO
  rw [he] at hO
  simp only [latEntry, hL] at hO
  rw [hcl] at hO hdef
  rw [hkind]
  cases seat
  · rw [hO, hdef]; rfl
  · simp only [if_true, Bool.true_eq_false, false_or, reduceCtorEq, or_self, and_false, if_false] at hO ⊢
    unfold wordsP
    rw [hO, hs]
    have hgv := ctx.hs
    rw [if_pos rfl] at hgv
    have hg : gives t false n = zeroed t n + if n = 5 then polysPerVector t else 0 := by
      unfold gives
      rw [if_neg (by omega), if_neg (by simp), if_neg h3, if_pos (by simp; omega)]
    have hsh : openedIn t n = Packed.ahead t n + zeroed t n := by
      unfold openedIn; rw [if_neg h11]; simp
    have hB6 : n = 6 → polysPerVector t ≤ j0 := fun e => by by_contra hc; exact h6 ⟨e, by omega⟩
    have hmin : (if n = 6 then min j0 (polysPerVector t) else 0) = if n = 6 then polysPerVector t else 0 := by
      split_ifs with e
      · exact min_eq_right (hB6 e)
      · rfl
    rw [hmin]
    have hbound : (j0 - if n = 6 then polysPerVector t else 0) + len ≤ gives t false n := by
      rw [hg]; unfold Packed.ahead at hsh
      by_cases e6 : n = 6
      · subst e6
        rw [if_pos rfl, if_neg (by decide)]
        rw [if_pos (.inr rfl)] at hsh
        have := hB6 rfl; omega
      · by_cases e5 : n = 5
        · subst e5
          rw [if_neg (by decide), if_pos rfl]
          rw [if_pos (.inl rfl)] at hsh
          omega
        · rw [if_neg e6, if_neg e5]
          rw [if_neg (by omega)] at hsh
          omega
    rw [partW_words to_s.val hgv hbound hpos]
    unfold outsOf
    refine List.map_congr_left fun y hy => ?_
    congr 1
    split_ifs with e
    · have := hB6 e; omega
    · omega
theorem LandCtx.wordsBits
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) (hB : (c.in_transit.val[j]).2.2 = .Bits) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  have I := ctx.hI0
  have ht := I.okT
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  obtain ⟨hO, he, hcl, hdef⟩ := ctx.outAt hj
  have hkind : (c.in_transit.val[j]).2.1.kind = .Good := (ends_kind (ctx.hE _ (List.getElem_mem hj))).2.2.1 hB
  set len := (c.in_transit.val[j]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take j)).length with hj0d
  have hpos : 0 < len := ctx.hpos _ (List.getElem_mem hj)
  obtain ⟨hwithin⟩ : j0 + len ≤ openedIn t n ∧ True := by
    refine ⟨?_, trivial⟩
    have hjl : j < (c.in_transit.val.map (·.2.1)).length := by simpa using hj
    have := flat_take_le (c.in_transit.val.map (·.2.1)) (j + 1)
    rw [flat_take_succ _ hjl, ctx.hflat, (sides_round ht (γ 3) I.round.1 ctx.hn).2] at this
    simpa using this
  obtain ⟨-, hk0'⟩ := ctx.covAt hj (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk0'
  have hn11 : n = 11 := by
    by_contra h
    exact good_before ht (γ 3) I.round.1 (by have := ctx.hn; omega) (by omega) hk0'
  subst hn11
  have hgood : ∀ z < len, j0 + z < 2 * attemptGroups t := by
    intro z hz
    have := (ctx.covAt hj hz).2
    rw [hkind, kindAt_eq ht (γ 3) (by omega) le_rfl (by omega)] at this
    have hko : kindOf t 11 (j0 + z) = if 2 * attemptGroups t ≤ j0 + z then .Tie else .Good := by simp [kindOf]
    rw [hko] at this
    by_contra hc; rw [if_pos (by omega)] at this; cases this
  have hc := (ctx.countersAt hj).2
  rw [sideSum_round_take (γ 3) (by omega) fun i hi => by
    rw [kindAt_eq ht (γ 3) (by omega) le_rfl (by omega)]
    have hko : kindOf t 11 i = if 2 * attemptGroups t ≤ i then .Tie else .Good := by simp [kindOf]
    rw [hko]; split_ifs <;> simp [sideOf, replyOf]] at hc
  unfold OutAt at hO
  rw [he] at hO
  simp only [latEntry, hB] at hO
  rw [hcl] at hO hdef
  rw [hkind]
  cases seat
  · rw [hO, hdef]; rfl
  · simp only [if_true, Bool.true_eq_false, reduceCtorEq, or_self, and_false, if_false, false_or] at hO ⊢
    unfold wordsP
    rw [hO, hc]
    have hcw := ctx.hc
    rw [if_pos rfl] at hcw
    have hlc : clear.val.length = t.slots * openedIn t 11 := by simpa using congrArg List.length hcw
    have hlt : t.slots * j0 + t.slots * len ≤ t.slots * openedIn t 11 := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hwithin
    have hlen1 : (clearPts clear.val (t.slots * j0) (t.slots * len)).length = (outsOf t V' γ .Good 11 j0 len).length := by
      simp only [clearPts, outsOf, List.length_map, List.length_take, List.length_drop, List.length_range, hlc]
      omega
    refine List.ext_getElem hlen1 fun y h1 h2 => ?_
    simp only [outsOf, List.length_map, List.length_range] at h2
    have hyk : y / t.slots < len := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at h2
    have hdm : t.slots * (j0 + y / t.slots) + y % t.slots = t.slots * j0 + y := by
      have := Nat.div_add_mod y t.slots; rw [Nat.mul_add]; omega
    simp only [clearPts, List.getElem_map, List.getElem_take, List.getElem_drop, outsOf, List.getElem_range]
    have hw := List.getElem_of_eq hcw (by simp; omega : t.slots * j0 + y < (clear.val.map fpOf).length)
    simp only [List.getElem_map, List.getElem_range] at hw
    rw [hw]
    have h1' : (1 : Affine) V' = 1 := rfl
    simp only [MoulinMajority.read, got, if_pos (hgood _ hyk), AffineMap.coe_add, Pi.add_apply, AffineMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, h1', mul_one, hdm]
    simp
theorem LandCtx.wordsRoots
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) (hR : (c.in_transit.val[j]).2.2 = .Roots) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  have I := ctx.hI0
  have ht := I.okT
  obtain ⟨hO, he, hcl, hdef⟩ := ctx.outAt hj
  have hkind : (c.in_transit.val[j]).2.1.kind = .Square := (ends_kind (ctx.hE _ (List.getElem_mem hj))).1 hR
  have hpos : 0 < (c.in_transit.val[j]).2.1.covers.val.length := ctx.hpos _ (List.getElem_mem hj)
  obtain ⟨-, hk0⟩ := ctx.covAt hj (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk0
  have hn3 := kindAt_square hk0
  subst hn3
  have hF0 : 0 < c.in_transit.val.length := by omega
  have hsq0 : (c.in_transit.val[0]).2.1.kind = .Square := by
    have h0 := ctx.hpos _ (List.getElem_mem hF0)
    have := (ctx.covAt hF0 (z := 0) h0).2
    rw [← this]; simp [kindAt]
  have hj0 : j = 0 := square_once ctx.hcons I.squares.2 hj hF0 hkind hsq0
  subst hj0
  have hwithin : (c.in_transit.val[0]).2.1.covers.val.length ≤ openedIn t 3 := by
    have hjl : 0 < (c.in_transit.val.map (·.2.1)).length := by simpa using hF0
    have := flat_take_le (c.in_transit.val.map (·.2.1)) (0 + 1)
    rw [flat_take_succ _ hjl, ctx.hflat, (sides_round ht (γ 3) I.round.1 ctx.hn).2] at this
    simpa [flat] using this
  have hs0 : (landFold c to_s.val clear.val (reads.val.map (·.val)) 0).2.2.1 = 0 := by simp [landFold, lfold]
  unfold OutAt at hO
  rw [he] at hO
  simp only [latEntry, hR, hs0, Nat.zero_add, Nat.sub_self] at hO
  rw [hcl] at hO hdef
  simp only [Nat.add_zero] at hO hdef
  rw [hkind]
  simp only [List.take_zero, Nat.add_zero]
  cases seat
  · rw [hO, hdef]; rfl
  · simp only [if_true, Bool.true_eq_false, reduceCtorEq, or_self, and_false, if_false] at hO ⊢
    unfold wordsP
    rw [hO]
    have hgv := ctx.hs
    rw [if_pos rfl] at hgv
    have hg3 : gives t false 3 = 2 * roots t := by simp [gives]
    have hs3 : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
    rw [partW_words to_s.val hgv (by omega) (by omega)]
    simp [outsOf, flat]
end Refine.MoulinMajorityFull.Packed
