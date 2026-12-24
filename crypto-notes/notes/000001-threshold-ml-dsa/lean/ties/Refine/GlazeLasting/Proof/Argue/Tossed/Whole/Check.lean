import Refine.GlazeLasting.Proof.Argue.Tossed.Whole.Solved
import Refine.GlazeLasting.Proof.Argue.Tossed.Whole.Tree
/-! # The verifier accepts what the prover gives -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample ups)
open Polynomial (C X)
open scoped Polynomial
open GlazeJoined GlazeJoined.Whole

theorem own_sizes {H} {S : Sizes} {ctx c γ} (h : Own H S ctx c γ) : c.root.length = S.hash ∧ c.test.length = S.tests * S.span := by
  rw [h]
  exact ⟨short_length .., by rw [under, Sealed.test, flat_length _ _ S.span fun _ _ => by simp, List.length_range]⟩

theorem front_checks {H} {S : Sizes} {pairs c off laws l T u T' B a w} (f : Fine S) (hx : Good S c.sealed w)
    (hp : ∀ r ∈ pairs, r.1 < S.rows ∧ r.2 < S.rows) (hl : ∀ k < S.mixes, valueOn 26 S.rows pairs (fun p => w p + off p) (laws.getD k 0) = 0)
    (e : front H S pairs c off laws l T = some (some (u, T'))) (hs : Says B a u) :
    ∃ E, (E.length = S.points ∧ E.Nodup ∧ ∀ x ∈ E, 2 ^ 20 ≤ x.val) ∧ checkFront H S pairs off laws l T B (some a) =
      some (some (E, E.flatMap (fun y => (List.range S.columns).map (sumAt S c y)), E.flatMap (maskedAt S c), T', some (a + u.length))) ∧
      u.length = 32 + 44 * (S.mixes * S.degree + S.points * (S.columns - S.mixes + S.layers * S.positions)) := by
  unfold front at e
  dsimp only at e
  split at e
  · cases e
  rename_i n hn
  obtain ⟨E, hE, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  have gE := points_good hE
  have sl := (sent_facts f).1
  have ql : ∀ y ∈ (List.range S.mixes).map (mixAt S pairs c off laws), y.length = S.degree := by
    intro y m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp [mixAt, coeffs]
  have l3 := flat_length E (fun y => S.sent.map (sumAt S c y)) (S.columns - S.mixes) fun _ _ => by simp [sl]
  have l4 := flat_length E (maskedAt S c) (S.layers * S.positions) fun _ _ => by rw [maskedAt, flat_length _ _ S.positions fun _ _ => by simp]; simp
  rw [bitsF_flat] at hs ⊢
  obtain ⟨hs, s4⟩ := hs.split; obtain ⟨hs, s3⟩ := hs.split; obtain ⟨s1, s2⟩ := hs.split
  have r1 := s1.softs (readF B S.degree) _ _ (fun y m _ h => h.readF (ql y m).symm) (n := S.mixes) (by simp)
  have r2 := s2.readN (least_good hn).1
  have r3 := s3.readF (n := S.points * (S.columns - S.mixes)) (by rw [l3, gE.1])
  have r4 := s4.readF (n := S.points * S.layers * S.positions) (by rw [l4, gE.1, mul_assoc])
  simp only [List.length_append, bits_len, ← add_assoc] at r2 r3 r4 ⊢
  have sv : solved S pairs off ((List.range S.mixes).map (mixAt S pairs c off laws)) E laws (E.flatMap fun y => S.sent.map (sumAt S c y)) =
      E.flatMap fun y => (List.range S.columns).map (sumAt S c y) := solved_eq f hx hp hl E gE.1
  refine ⟨E, gE, ?_, ?_⟩
  · simp only [checkFront, r1, r2, r3, r4, (least_good hn).2, hE, sv, not_true, if_false, Option.map_some]
  · rw [flat_length _ bitsF (44 * S.degree) fun y m => by rw [bitsF_length, ql y m], bitsF_length, bitsF_length, l3, l4, gE.1, List.length_map,
      List.length_range]
    ring

theorem back_checks {H} {S : Sizes} {ctx c γ E P B a} (f : Fine S) (hx : c.sealed.Sized S) (hc : Own H S ctx c γ)
    (gE : E.length = S.points ∧ E.Nodup ∧ ∀ x ∈ E, 2 ^ 20 ≤ x.val) (gP : P.length = S.positions ∧ P.Pairwise (· < ·) ∧ ∀ p ∈ P, p < 2 ^ 13)
    (hs : Says B a (back H S ctx c P)) :
    checkBack H S ctx c.root c.test γ E (E.flatMap fun y => (List.range S.columns).map (sumAt S c y)) (E.flatMap (maskedAt S c)) P B (some a) =
      some ((wanted 13 P).length, some (a + (back H S ctx c P).length)) ∧
    (back H S ctx c P).length = 44 * (S.positions * S.layers * 26) + 8 * ((wanted 13 P).length * S.hash) := by
  have fs := f.facts
  have cap : c.cap = (List.range 256).flatMap (grown H S (c.sealed.leaf H S ctx) 5) := by
    have e := congrArg Held.cap (show c = under H S c.sealed (capOf H S ctx c.sealed) γ from hc)
    dsimp only [under] at e
    rwa [capOf_eq] at e
  have root : c.root = grown H S (c.sealed.leaf H S ctx) 13 0 := by
    have top := grown_cap H S (c.sealed.leaf H S ctx) 8 0 (by norm_num) le_rfl
    rw [show 8 + 5 = 13 from rfl, ← capOf_eq, ← rootOf_eq] at top
    exact (congrArg Held.root hc).trans top
  have test : c.test = c.sealed.test S γ := congrArg Held.test hc
  have nodes : (wanted 13 P).map (sentNode H S ctx c) = (wanted 13 P).map fun x => grown H S (c.sealed.leaf H S ctx) x.1 x.2 :=
    List.map_congr_left fun x m => by
      obtain ⟨h1, h2, -⟩ := mem_wanted gP.2.1 gP.2.2 m
      rw [sentNode_eq]
      dsimp only
      split_ifs with q
      · rfl
      · rw [cap, grown_cap H S _ _ _ (by rwa [show 8 - (x.1 - 5) = 13 - x.1 by omega]) (by omega), Nat.sub_add_cancel (by omega)]
  have nl : ∀ y ∈ (wanted 13 P).map (sentNode H S ctx c), y.length = S.hash := by
    rw [nodes]; intro y m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; exact grown_length _ _ _ (fun _ => short_length ..) _ _
  have ol (p : ℕ) : (openedAt S c p).length = S.layers * 26 := by rw [openedAt, flat_length _ _ 26 fun _ _ => by simp]; simp
  have l6 := flat_length P (openedAt S c) (S.layers * 26) fun _ _ => ol _
  rw [back, bytes_flat] at hs ⊢
  obtain ⟨s6, s7⟩ := hs.split
  have r6 := s6.readF (n := S.positions * (S.layers * 26)) (by rw [l6, gP.1])
  have r7 := s7.softs (readB B S.hash) _ _ (fun y m _ h => h.readB (nl y m).symm) (n := (wanted 13 P).length) (by simp)
  have lv : (P.zipIdx.map fun x : ℕ × ℕ => (x.1, treeLeaf H S ctx x.1 (leafValues S γ E c.test (E.flatMap fun y => (List.range S.columns).map (sumAt S c y))
      (E.flatMap (maskedAt S c)) (part (P.flatMap (openedAt S c)) (x.2 * (S.layers * 26)) (S.layers * 26)) (point 13 x.1)))) =
      P.map fun i => (i, grown H S (c.sealed.leaf H S ctx) 0 i) := zipIdx_map _ _ _ fun k hk => by
    rw [part_flat _ _ _ (fun _ _ => ol _) k hk, test]
    exact congrArg (fun v => (P[k], treeLeaf H S ctx P[k] v)) (leaf_eq f hx E gE γ _)
  have tree := root_true (treeNode H S) (grown H S (c.sealed.leaf H S ctx)) (fun _ _ => rfl) P gP.2.1 gP.2.2
    (fun e => by have := fs.positions; rw [e] at gP; simp at gP; omega)
  rw [← nodes, ← root] at tree
  refine ⟨?_, ?_⟩
  · simp only [checkBack, r6, r7, lv, tree, if_true, List.length_map, List.length_append, add_assoc]
  · rw [List.length_append, flat_length _ bytesToBits (8 * S.hash) fun y m => by rw [bytes_bits, nl y m], bitsF_length, l6, gP.1, List.length_map]
    ring

/-- What sealing gives is good for the values that it seals. -/
theorem sealing_good {S : Sizes} (f : Fine S) {w g i x} (h : sealing S w g i = some x) (hw : w.length = 26 * S.rows) : Good S x.1 (w.getD · 0) := by
  have fs := f.facts
  rw [sealing_eq] at h
  obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sz, er, em⟩ := restDraw_sized S h (polyDraw_sized S e)
  simp only [polyDraw, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨⟨b, j⟩, -, ⟨R, j'⟩, e2, ⟨K, j''⟩, e3, rfl⟩ := e
  refine ⟨sz, fun k hk => ?_, fun r hr c hc => ?_⟩
  · have all := Glaze.Argument.draws_all (Q := fun m => ∑ h ∈ range 26, eval m ((h + 1 : ℕ) : F) = 0) (fun _ r q => by
      obtain ⟨⟨m, _⟩, q1, q⟩ := Option.bind_eq_some_iff.1 q
      cases q
      have := many_length q1
      obtain _ | ⟨m0, m⟩ := m
      · simp at this
      simp only [List.set_cons_zero, List.getD_cons_zero, Glaze.Argument.eval_cons, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat,
        mul_sub, mul_div_cancel₀ _ width_ne]
      ring) e3
    rw [em, List.getD_eq_getElem _ _ (by rw [← em, sz.masks.1]; exact hk)]
    exact all _ (List.getElem_mem _)
  · obtain ⟨n, all⟩ := each_all (Q := fun r v => ∃ t, v = coeffs S.layer (through S.layer (part w (26 * r) 26 ++ t))) (fun _ _ r q => by
      obtain ⟨⟨m, _⟩, -, q⟩ := Option.bind_eq_some_iff.1 q
      cases q; exact ⟨m, rfl⟩) e2
    obtain ⟨t, e⟩ := all r (n ▸ hr)
    have := fs.layer; have := fs.points
    obtain ⟨d, hd⟩ : ∃ d, S.layer = d + 1 := ⟨S.layer - 1, by omega⟩
    have pl : (part w (26 * r) 26).length = 26 := by rw [part, List.length_take, List.length_drop]; omega
    rw [er, add_comm 1 r, List.getD_cons_succ, List.getD_eq_getElem _ _ (n ▸ hr), e, hd, eval_coeffs (by omega), eval_through (by omega) _ (by omega),
      List.getD_append _ _ _ _ (by omega), part, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

end Refine.GlazeLasting.Argue.Tossed.Whole
