import Honest.FRowB
/-! The challenge, its keys and the response. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq}
  {P : Place → SP} {q : Req} {L : List (Sig.NP Int)}

theorem g_one : (1 : FP) ≠ 0 := fun z => absurd (cast_ne (z := 1) (by omega) (by omega) (cast_one.trans z)) (by omega)
theorem g_two : (-1 : FP) ≠ 1 := fun z => by
  have c : ((2 : Int) : FP) = 2 := Lean.Grind.Ring.intCast_ofNat 2
  have e : ((2 : Int) : FP) = 0 := by rw [c]; grind
  exact absurd (cast_ne (by omega) (by omega) e) (by omega)
/-- The first bit that is not 0 gives the challenge at which one side alone accepts. -/
theorem g_find (A : Nat → Prop) (n : Nat) (B β : Nat → FP) (hB : ∀ j, j < n → B j = (if A (2 * j) then 1 else 0) - if A (2 * j + 1) then 1 else 0)
    (hβ : ∀ j, j < n → (∀ u, u < j → B u = 0) → β j = B j) (p : Nat → Bool) (hp : ∀ g, p g = true ↔ A g ∧ ¬ A (g + 1 - 2 * (g % 2)))
    (p' : Nat → Bool) (hp' : ∀ j, p' j = true ↔ β j ≠ 0) (f : Nat → Nat) (hf : ∀ j, (β j = 1 → f j = 2 * j) ∧ (β j ≠ 1 → f j = 2 * j + 1)) :
    ((List.range n).find? p').map f = (List.range (2 * n)).find? p ∧ ∀ g, (List.range (2 * n)).find? p = some g →
      g < 2 * n ∧ (∀ u, u < g / 2 → B u = 0) ∧ B (g / 2) = if g % 2 = 0 then 1 else -1 := by
  have z : ∀ j, j < n → (!p (2 * j)) = true → (!p (2 * j + 1)) = true → B j = 0 := fun j hj a b => by
    have a' : ¬ (A (2 * j) ∧ ¬ A (2 * j + 1)) := fun y => by
      rw [(hp _).2 (by rw [show 2 * j + 1 - 2 * (2 * j % 2) = 2 * j + 1 by omega]; exact y)] at a; cases a
    have b' : ¬ (A (2 * j + 1) ∧ ¬ A (2 * j)) := fun y => by
      rw [(hp _).2 (by rw [show 2 * j + 1 + 1 - 2 * ((2 * j + 1) % 2) = 2 * j by omega]; exact y)] at b; cases b
    rw [hB j hj]
    by_cases u : A (2 * j) <;> by_cases v : A (2 * j + 1)
    · rw [if_pos u, if_pos v]; grind
    · exact absurd ⟨u, v⟩ a'
    · exact absurd ⟨v, u⟩ b'
    · rw [if_neg u, if_neg v]; grind
  have off : ∀ j, β j = 0 → (!p' j) = true := fun j e => by
    cases c : p' j with
    | false => rfl
    | true => exact absurd e ((hp' j).1 c)
  have two : ∀ g, (List.range (2 * n)).find? p = some g →
      g < 2 * n ∧ (∀ u, u < g / 2 → B u = 0) ∧ B (g / 2) = if g % 2 = 0 then 1 else -1 := fun g e => by
    obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.1 e
    have hg := List.mem_range.1 h2
    have h1 := (hp g).1 h1
    refine ⟨hg, fun u hu => z u (by omega) (h3 _ (by omega)) (h3 _ (by omega)), ?_⟩
    rw [hB _ (by omega)]
    by_cases c : g % 2 = 0
    · rw [show g + 1 - 2 * (g % 2) = 2 * (g / 2) + 1 by omega] at h1
      rw [if_pos c, if_neg h1.2, show 2 * (g / 2) = g by omega, if_pos h1.1]; grind
    · rw [show g + 1 - 2 * (g % 2) = 2 * (g / 2) by omega] at h1
      rw [if_neg c, if_neg h1.2, show 2 * (g / 2) + 1 = g by omega, if_pos h1.1]; grind
  refine ⟨?_, two⟩
  cases e : (List.range (2 * n)).find? p with
  | none =>
    have no := List.find?_range_eq_none.1 e
    have zz : ∀ j, j < n → B j = 0 := fun j hj => z j hj (no _ (by omega)) (no _ (by omega))
    rw [List.find?_range_eq_none.2 fun j hj => off j ((hβ j hj fun u hu => zz u (by omega)).trans (zz j hj))]; rfl
  | some g =>
    obtain ⟨t1, t2, t3⟩ := two g e
    have eb := (hβ (g / 2) (by omega) t2).trans t3
    have o1 := g_one
    have o2 := g_two
    have ne : β (g / 2) ≠ 0 := by
      rw [eb]; split
      · exact o1
      · intro y; apply o1; grind
    rw [List.find?_range_eq_some.2 ⟨(hp' _).2 ne, List.mem_range.2 (by omega), fun j hj =>
      off j ((hβ j (by omega) fun u hu => t2 u (by omega)).trans (t2 j hj))⟩]
    show some (f (g / 2)) = some g
    by_cases c : g % 2 = 0
    · rw [if_pos c] at eb; rw [(hf _).1 eb]; exact congrArg some (by omega)
    · rw [if_neg c] at eb; rw [(hf _).2 (by rw [eb]; exact o2)]; exact congrArg some (by omega)
theorem g_sum {f : Nat} {G : List Place} (n : Nat) {s : Nat → Place → FP} {v : Nat → FP} (h : ∀ j, j < n → Fit ptP f G (s j) (v j)) :
    Fit ptP f G (fun i => Sig.sumTo n fun j => s j i) (Sig.sumTo n v) := by
  induction n with
  | zero => simp only [Sig.sumTo_zero]; exact Fit.const _ _ _ _
  | succ n ih => simp only [Sig.sumTo_succ]; exact (ih fun j hj => h j (by omega)).add (h n (by omega))
theorem g_share (h : Ready o U hd k x d a rs wh P) {z : Nat × FP} (hz : z.1 < 160) :
    Fit ptP (U.par hd).f (U.par hd).S (fun i => bShare (P i).out z) (bShare (lowOf a) z) := by
  unfold bShare
  refine g_sum 122 fun j hj => ?_
  have b : E2E.side z.1 + 1 + j < 673664 := by unfold E2E.side base; omega
  by_cases c : rowL.Admits z.2.val (2 ^ 27 * j : Nat)
  · simp only [if_pos c]; rw [lowOf_p b]; exact h.fit.1 _ b
  · simp only [if_neg c]; exact Fit.const _ _ _ _
/-- The shares of b_j. -/
theorem g_bits (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) (j : Nat) :
    Fit ptP (U.par hd).f (U.par hd).S (fun i => bOf ((opens (U.par hd) x d rs q L).map (bShare (P i).out)) j)
      (bOf ((rows (U.par hd) rs q.I L).map (bitOf x d)) j) := by
  obtain ⟨-, -, -, r1, -, r⟩ := rows_facts h hq hL
  have one : ∀ g, Fit ptP (U.par hd).f (U.par hd).S (fun i => ((opens (U.par hd) x d rs q L).map (bShare (P i).out)).getD g 0)
      (((rows (U.par hd) rs q.I L).map (bitOf x d)).getD g 0) := fun g => by
    unfold opens
    rw [← r1, List.zip_map']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases e : (rows (U.par hd) rs q.I L)[g]? with
    | none => exact Fit.const _ _ _ _
    | some z =>
      have hz := r z (List.mem_of_getElem? e)
      have b := b_value (x := x) h.draw.2 h.draw.1 (c := z.1) hz.2.1 hz.2.2 z.2.2
      have s := g_share h (z := (z.2.1, vOf x d z)) hz.2.1
      rw [show bShare (lowOf a) (z.2.1, vOf x d z) = bitOf x d z from b] at s
      exact s
  exact (one _).sub (one _)
/-- While all earlier bits are 0, the coordinator reads b_j and K_j(b_j). -/
theorem g_step (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) {m : Place → Bytes} (hm : ∀ i ∈ q.X3, m i = outOf (ans3 o (U.par hd) x d rs q L (P i))) :
    let B := bOf ((rows (U.par hd) rs q.I L).map (bitOf x d))
    ∀ j, j < (nonces q.I).length → (∀ u, u < j → B u = 0) → bitAt o (U.par hd) q m j = B j ∧
      ∀ l ∈ q.X3, keyUp o (U.par hd) q m (j + 1) l = keyO (P l).out (phNo q.I) j (B j) := by
  intro B
  have sub : q.X3 ⊆ (U.par hd).S := fun _ y => hq.form.2.2.2.2.2.1 (hq.form.2.2.2.2.1 (hq.form.2.2.2.1 y))
  have n3 := (kits_facts h hq).2.1
  have many := hq.many.1
  have step : ∀ j, j < (nonces q.I).length → (∀ l ∈ q.X3, j ≠ 0 → keyUp o (U.par hd) q m j l = keyO (P l).out (phNo q.I) (j - 1) 0) →
      (∀ l ∈ q.X3, ∀ e, e < 10 → (keyUp o (U.par hd) q m j l).getD e 0 = lsum (List.range j) fun u => xiAt (P l).out (phNo q.I) (20 * u + 10 + e)) →
      bitAt o (U.par hd) q m j = B j ∧ ∀ l ∈ q.X3, keyUp o (U.par hd) q m (j + 1) l = keyO (P l).out (phNo q.I) j (B j) := fun j hj k1 k2 => by
    have pr : ∀ i ∈ q.X3, partIn o (U.par hd) (m i) j (keyUp o (U.par hd) q m j i) =
        partAt ((U.par hd).partySlot i) (P i).out (phNo q.I) j (bOf ((opens (U.par hd) x d rs q L).map (bShare (P i).out)) j) := fun i hi => by
      rw [hm i hi]; exact part_read h hq hL (sub hi) hj (k1 i hi)
    have ft := g_bits h hq hL j
    refine ⟨?_, fun l hl => ?_⟩
    · unfold bitAt
      rw [interp_congr (w := fun i => bOf ((opens (U.par hd) x d rs q L).map (bShare (P i).out)) j) fun i hi => by rw [pr i hi]; rfl]
      exact (Fit.eq_interp (h.grp.dp.subset hq.nodup.2.2 sub) (by omega) (ft.subset sub)).symm
    · rw [keyUp]; unfold keyO
      refine PB.Alg.tab_congr fun e he => ?_
      rw [k2 l hl e he, row_zero h.ok.1.1 (z := fun i => (P i).out) hq.form.1.2.2.2.2.1 (show j < 3 by omega) h.pairs ⟨hq.nodup.2.2, sub, many⟩ ft pr hl he,
        lsum_range_succ]
      show _ + (B j * _ + _) = _
      grind
  intro j
  induction j with
  | zero =>
    refine fun hj _ => step 0 hj (fun _ _ c => absurd rfl c) fun l _ e he => ?_
    rw [keyUp, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos he]; rfl
  | succ j ih =>
    intro hj z
    have k := (ih (by omega) fun u hu => z u (by omega)).2
    rw [z j (by omega)] at k
    refine step (j + 1) hj (fun l hl _ => k l hl) fun l hl e he => ?_
    rw [k l hl]; unfold keyO
    rw [PB.Alg.tab_getD, if_pos he]
    grind
theorem chalIx_sel (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) {m : Place → Bytes} (hm : ∀ i ∈ q.X3, m i = outOf (ans3 o (U.par hd) x d rs q L (P i))) :
    chalIxOf o (U.par hd) q m = selected x d (rows (U.par hd) rs q.I L) ∧ ∀ g, selected x d (rows (U.par hd) rs q.I L) = some g →
      g < L.length ∧ ∀ i ∈ q.X3, keyUp o (U.par hd) q m (g / 2 + 1) i = keyOf (P i).out (phNo q.I) g := by
  have r0 := (rows_facts h hq hL).1
  have st := g_step h hq hL hm
  have F := g_find (fun g => Accepts x d ((rows (U.par hd) rs q.I L).getD g (0, 0, 0))) (nonces q.I).length
    (bOf ((rows (U.par hd) rs q.I L).map (bitOf x d))) (bitAt o (U.par hd) q m)
    (fun j hj => by unfold bOf; rw [bit_getD (by omega), bit_getD (by omega)]; rfl) (fun j hj z => (st j hj z).1)
    (fun g => decide (Accepts x d ((rows (U.par hd) rs q.I L).getD g (0, 0, 0)) ∧
      ¬ Accepts x d ((rows (U.par hd) rs q.I L).getD (g + 1 - 2 * (g % 2)) (0, 0, 0)))) (fun _ => decide_eq_true_iff)
    (fun j => decide (bitAt o (U.par hd) q m j ≠ 0)) (fun _ => decide_eq_true_iff)
    (fun j => 2 * j + if bitAt o (U.par hd) q m j = 1 then 0 else 1) fun j => ⟨fun c => by simp only [if_pos c, Nat.add_zero], fun c => by simp only [if_neg c]⟩
  unfold chalIxOf selected
  rw [r0, hL]
  refine ⟨F.1, fun g hg => ?_⟩
  obtain ⟨t1, t2, t3⟩ := F.2 g hg
  refine ⟨t1, fun i hi => ?_⟩
  rw [(st (g / 2) (by omega) t2).2 i hi, t3]; rfl
theorem resp_val (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) {m : Said} (hm : ∀ i ∈ q.X3, m.m3 i = outOf (ans3 o (U.par hd) x d rs q L (P i))) {g : Nat}
    (hg : selected x d (rows (U.par hd) rs q.I L) = some g) (h4 : q.bit = true → ∀ i ∈ q.X3, m.m4 i = shutOf o q (P i) (.encResp g (L.getD g 0)))
    {n : Nat} (hn : n < 1792) : let e := (nonces q.I).getD (g / 2) 0
    response o (U.par hd) rs q m g n = (a.q (3840 * e + n) + ypub (U.par hd) rs.cs rs.h e n) +
      (toq (L.getD g 0) * polysQ x (n / 256)).coeff (n % 256) + ((offs (shiftAt o (psiOf o (U.par hd) rs q m) g) n : Int) : Fq) := by
  intro e
  obtain ⟨n1, ks⟩ := (chalIx_sel h hq hL hm).2 g hg
  have sub : q.X3 ⊆ (U.par hd).S := fun _ y => hq.form.2.2.2.2.2.1 (hq.form.2.2.2.2.1 (hq.form.2.2.2.1 y))
  have sub' : q.lockers g ⊆ (U.par hd).S := fun _ y => sub (List.mem_filter.1 y).1
  have many := hq.many.2 g (by omega)
  have un : ∀ i ∈ q.lockers g, (nat (num (cut (unlock o (U.par hd) q m i g) (64 + 3 * n) 3)) : Fq) =
      (zShare (P i).out (P i).share.sec e (L.getD g 0)).getD n 0 := fun i hi => by
    obtain ⟨i3, ib⟩ := List.mem_filter.1 hi
    have u : unlock o (U.par hd) q m i g = xorB (shutOf o q (P i) (.encResp g (L.getD g 0)))
        ((tab 85 fun c => o.H (encRespPt g (keyOf (P i).out (phNo q.I) g) c)).flatMap bytesOf) := by
      unfold unlock
      dsimp only
      rw [ks i i3]
      by_cases c : (q.lk i).testBit g = true
      · rw [if_pos c, hm i i3]; exact congrArg (xorB · _) (encResp_cut h hq hL (sub i3) n1 c)
      · rw [if_neg c, h4 ((Bool.or_eq_true_iff.1 ib).resolve_left c) i i3]
    rw [u]
    exact (encResp_open (H := o.H) (g := g) (x := keyOf (P i).out (phNo q.I) g) (z := zShare (P i).out (P i).share.sec e (L.getD g 0))
      (PB.Alg.tab_len _ _)).2 n hn
  unfold response
  rw [interp_congr un, ← Fit.eq_interp (S := q.lockers g) (h.grp.dq.subset (hq.nodup.2.2.sublist List.filter_sublist) sub') (by omega)
    ((z_fit (o := fun i => (P i).out) h.fit.2 h.key.2.2.2 e (L.getD g 0) hn).subset sub')]
  show _ + ypub _ _ _ e n + _ = _
  grind
end
end Threshold.Moulin.Hon
