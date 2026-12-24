import Refine.GlazeJoined.Proof.Model.Block
import Refine.GlazeJoined.Proof.Model.Rows
/-! # The key check of the text is that of the model -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Aeneas Aeneas.Std Rust glaze_joined Classical Finset
open _root_.Glaze.Game (Row polyOf)
open _root_.Glaze.Game.Joined (Line lines)
open _root_.JointTest (polyMul conjugate)
open Fips204 (R)
open Mldsa (intProduct)
open Glaze (ip rounded)
open Glaze.Listed

theorem cos_table : ∀ v < 512, (Glaze.Rotation.cossin (2 ^ 39 * v)).1 = (Glaze.Game.Spec.cossin (2 ^ 39 * v)).1 := by decide +kernel
theorem cos_eq (t z : Fin 128) : cosine t z = Row.cosine t z := cos_table _ (Nat.mod_lt _ (by norm_num))
theorem tail_sum (f : ℕ → ℤ) : ∑ t ∈ Ico 1 128, f t = ∑ t : Fin 128 with t ≠ 0, f t := by
  rw [sum_Ico_eq_sum_range, sum_filter, Fin.sum_univ_succ, sum_range]
  simp only [ne_eq, not_true, if_false, zero_add, Fin.succ_ne_zero, not_false_eq_true, if_true, Fin.val_succ, add_comm]
theorem atRoot_eq (g : ℕ → ℤ) (G : Fin 128 → ℤ) (h : ∀ t : Fin 128, g t = G t) (z : Fin 128) : atRoot g z = Row.atRoot G z := by
  rw [atRoot, Row.atRoot, tail_sum (fun t => g t * cosine t z), show g 0 = G 0 from h 0]
  simp only [h, cos_eq]
theorem product_eq (a b : R) (k : Fin 256) : (intProduct a b)[k] = polyMul (fun i => a[i]) (fun i => b[i]) k := by
  simp only [intProduct, polyMul, Fin.getElem_fin, Vector.getElem_ofFn]
theorem polyMul_comm (a b : Fin 256 → ℤ) (k : Fin 256) : polyMul a b k = polyMul b a k := by
  unfold polyMul
  refine sum_equiv (Equiv.subLeft k) (by simp) fun e _ => ?_
  have : k - e ≤ k ↔ e ≤ k := by simp only [Fin.le_def, Fin.sub_def]; omega
  simp only [Equiv.subLeft_apply, sub_sub_cancel, this]
  split_ifs <;> ring
theorem sq_eq (a : R) : Glaze.sq a.toList = ∑ i : Fin 256, a[i] ^ 2 := by
  rw [Glaze.sq, ← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by rw [List.length_map, Vector.length_toList, List.length_ofFn]) fun i _ _ => by
    rw [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn]; rfl
theorem lifted (x : ℤ) : max (rounded x 64) (2 ^ 44) = max ((x + 2 ^ 63) / 2 ^ 64) (2 ^ 44) := by
  unfold rounded
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]; simp

/-- The numbers that the check reads, for a line. -/
def numbersAt (L : Line) : Glaze.Listed.Row := let x := L.follow
  { l := 5, k := 6, tau := 49, spread := 4476, b := x.b, half := x.half, v₁ := L.reduced 0, v₂ := L.reduced 2, v₀ := L.reduced 1, scale := x.scale, smooth := 1183 }
theorem facts : ∀ L ∈ lines, ∀ c ∈ allRows, c.1[0]! = L.number → c.1[1]! = 65 ∧ c.1.take 11 = [(L.number : ℤ), 65, 7200, 1475, L.T, L.N, L.T', 11, L.dev₁, L.dev₂, L.dev₀] ∧
    L.cell = 4092 ∧ L.dev₀ ≠ 0 ∧ 1 ≤ L.D ∧ L.D ≤ 2520 ∧ ⌊1000 * L.width.1⌋ = 7200 ∧ ⌊1000 * L.width.2⌋ = 1475 ∧
    (L.T, L.N, L.T') ∈ [(7, 10, 7), (13, 19, 13), (17, 25, 17), (17, 25, 25)] := by decide +kernel

variable (L : Line) (y : List R) (x : Common.Pair) (h1 : ∀ i, x.1 i = (y[i.val / 256]!)[i.val % 256]!) (h2 : ∀ i, x.2 i = (y[5 + i.val / 256]!)[i.val % 256]!)
include h1 h2
theorem polyOf_eq (j : Fin 11) (k : Fin 256) : polyOf x j k = (y[j.val]!)[k] := by
  have a (n : ℕ) : (k.val + 256 * n) / 256 = n := by omega
  have b (n : ℕ) : (k.val + 256 * n) % 256 = k := by omega
  unfold polyOf
  split_ifs with h
  · rw [h1]; simp [finProdFinEquiv, a, b]
  · rw [h2]; simp [finProdFinEquiv, a, b, show 5 + (j.val - 5) = j by omega]
theorem gamma_eq (t : Fin 128) : (gamma (numbersAt L) y L.D)[t.val]! = L.gamma x t := by
  have one (j : Fin 11) (i : Fin 256) : polyMul (polyOf x j) (conjugate (polyOf x j)) i = (intProduct (Glaze.Nonce.adjoint y[j.val]!) y[j.val]!)[i] := by
    rw [product_eq, polyMul_comm]
    refine congrFun (congrArg₂ polyMul (funext fun e => ?_) (funext fun e => ?_)) i
    · simp only [conjugate, Glaze.Nonce.adjoint, polyOf_eq y x h1 h2, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
    · exact polyOf_eq y x h1 h2 j e
  rw [getElem!_pos _ _ (by omega), gamma, Vector.getElem_ofFn, Row.gamma, Fin.sum_univ_three]
  have cls (p : Fin 3) (a b : ℕ) (hb : b ≤ 11) (h : ∀ j : Fin 11, Row.sort j = p ↔ a ≤ j.val ∧ j.val < b) (f : ℕ → ℤ) :
      ∑ j : Fin 11 with Row.sort j = p, f j = ∑ j ∈ Ico a b, f j :=
    sum_bij (fun j _ => j.val) (fun j hj => mem_Ico.2 ((h j).1 (mem_filter.1 hj).2)) (fun _ _ _ _ e => Fin.ext e)
      (fun j hj => ⟨⟨j, by have := mem_Ico.1 hj; omega⟩, mem_filter.2 ⟨mem_univ _, (h _).2 (mem_Ico.1 hj)⟩, rfl⟩) fun _ _ => rfl
  simp only [one]
  rw [cls 0 0 5 (by omega) (by decide) fun j => (intProduct (Glaze.Nonce.adjoint y[j]!) y[j]!)[t.castLE (show 128 ≤ 256 by norm_num)],
    cls 1 5 6 (by omega) (by decide) fun j => (intProduct (Glaze.Nonce.adjoint y[j]!) y[j]!)[t.castLE (show 128 ≤ 256 by norm_num)],
    cls 2 6 11 (by omega) (by decide) fun j => (intProduct (Glaze.Nonce.adjoint y[j]!) y[j]!)[t.castLE (show 128 ≤ 256 by norm_num)]]
  rfl
omit h1 h2 in
theorem kappa_eq (g : ℕ → ℤ) (G : Fin 128 → ℤ) (h : ∀ t : Fin 128, g t = G t) :
    kappa (numbersAt L) g = Glaze.KeyCheck.selfAdjoint (List.ofFn (Glaze.Game.Joined.kappa L.toRow L.follow.scale G)) := by
  have cov : cover (numbersAt L) = L.cover := by rw [cover, reserve, Row.cover, max_comm]; rfl
  have tg (z : Fin 128) : target (numbersAt L) g z = L.follow.scale / 2 ^ 20 *
      (max ((Row.atRoot G z / 2 ^ 48 * L.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76 := by
    rw [target, lifted, atRoot_eq g G h, cov]; rfl
  unfold kappa Glaze.Game.Joined.kappa
  extract_lets least T near κ least'
  have ct (t : Fin 128) : Glaze.Listed.cut (numbersAt L) g t = κ t := by
    simp only [Glaze.Listed.cut, κ, near, T, sum_range, tg, cos_eq, add_comm (2 ^ 86 : ℤ), Fin.val_eq_zero_iff]
  have ls : least = least' := by
    refine le_antisymm (le_inf' _ _ fun z _ => ?_) (le_inf' _ _ fun z hz => ?_)
    · refine (inf'_le _ (mem_range.2 z.isLt)).trans_eq ?_
      rw [atRoot_eq _ κ ct, tg]
    · refine (inf'_le _ (mem_univ (⟨z, mem_range.1 hz⟩ : Fin 128))).trans_eq ?_
      rw [← atRoot_eq _ κ ct]; exact congrArg (_ - 2 ^ 16 * ·) (tg ⟨z, _⟩).symm
  refine congrArg _ (List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun i hi _ => ?_)
  have hi : i < 128 := by rwa [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, ls]
  by_cases e : i = 0
  · subst e; rw [if_pos rfl, if_pos (show (⟨0, hi⟩ : Fin 128) = 0 from rfl), ← ct]; simp only; ring
  · rw [if_neg e, if_neg (fun q => e (congrArg Fin.val q)), ← ct]
omit h1 h2 in
theorem adjoint_eq (κ : Fin 128 → ℤ) (t : Fin 256) : (Glaze.KeyCheck.selfAdjoint (List.ofFn κ))[t] = Glaze.Game.selfAdjoint κ t := by
  simp only [Glaze.KeyCheck.selfAdjoint, Glaze.Game.selfAdjoint, Fin.getElem_fin, Vector.getElem_ofFn]
  split_ifs with a b
  · exact ofFn_get κ ⟨t, a⟩
  · rfl
  · exact congrArg (- ·) (ofFn_get κ ⟨256 - t, by omega⟩)
omit h1 h2 in
theorem verdict_eq (γ κ : R) (G κ' : Fin 128 → ℤ) (g : ∀ t : Fin 128, γ[t.val]! = G t) (e : κ = Glaze.KeyCheck.selfAdjoint (List.ofFn κ')) :
    (if ¬ K4 (numbersAt L) (γ[·]!) then (.error .Upper : Except glaze.key.KeyCheck (R × R)) else if (29524 : ℤ) < |κ[0]!| then .error .Range
      else if ¬ Glaze.KeyCheck.K3 (numbersAt L).toRow κ then .error .Pad else .ok (κ, γ)).toOption.map (·.1.toList.take 128) =
    (let f := L.follow; let room := 2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * G 0
     let k := Glaze.Game.selfAdjoint κ'; let M := ∑ t, k t ^ 2; let left := f.b ^ 2 - 49 * M
     if (0 ≤ room ∧ 4476 * (2 * ∑ t with t ≠ 0, G t ^ 2).sqrt ≤ 100 * room) ∧ |κ' 0| ≤ 29524 ∧
      0 ≤ left ∧ 4476 ^ 2 * (∑ t, polyMul k k t ^ 2 - M ^ 2) ≤ (100 * left) ^ 2 then some κ' else none).map List.ofFn := by
  extract_lets f room k M left
  have ek (t : Fin 256) : κ[t] = k t := by rw [e, adjoint_eq]
  clear e
  have k4 : K4 (numbersAt L) (γ[·]!) ↔ 0 ≤ room ∧ 4476 * (2 * ∑ t with t ≠ 0, G t ^ 2).sqrt ≤ 100 * room := by
    have r : Glaze.Listed.room (numbersAt L) (γ[·]!) = room := by rw [Glaze.Listed.room, show γ[0]! = G 0 from g 0]; rfl
    rw [K4, r, tail_sum fun t => γ[t]! ^ 2]; simp only [g]; rfl
  have k1 : κ[0]! = κ' 0 := by rw [getElem!_pos _ _ (by norm_num)]; exact (ek 0).trans rfl
  have k3 : Glaze.KeyCheck.K3 (numbersAt L).toRow κ ↔ 0 ≤ left ∧ 4476 ^ 2 * (∑ t, polyMul k k t ^ 2 - M ^ 2) ≤ (100 * left) ^ 2 := by
    simp only [Glaze.KeyCheck.K3, sq_eq, product_eq, ek]; rfl
  have tk : κ.toList.take 128 = List.ofFn κ' := List.ext_getElem (by rw [List.length_take, Vector.length_toList, List.length_ofFn]; rfl) fun i _ hi => by
    have hi : i < 128 := by rwa [List.length_ofFn] at hi
    rw [List.getElem_take, Vector.getElem_toList, List.getElem_ofFn]
    exact (ek ⟨i, by omega⟩).trans (dif_pos hi)
  rw [k1]
  by_cases a : K4 (numbersAt L) (γ[·]!)
  · by_cases b : 29524 < |κ' 0|
    · rw [if_neg (not_not.2 a), if_pos b, if_neg (fun q => absurd q.2.1 (not_le.2 b))]; rfl
    · by_cases c : Glaze.KeyCheck.K3 (numbersAt L).toRow κ
      · rw [if_neg (not_not.2 a), if_neg b, if_neg (not_not.2 c), if_pos ⟨k4.1 a, not_lt.1 b, k3.1 c⟩]; exact congrArg some tk
      · rw [if_neg (not_not.2 a), if_neg b, if_pos c, if_neg (fun q => c (k3.2 q.2.2))]; rfl
  · rw [if_pos a, if_neg (fun q => a (k4.2 q.1))]; rfl
theorem check_eq : (Glaze.Listed.check (numbersAt L) y L.D).toOption.map (·.1.toList.take 128) = (L.keyCheck x).map List.ofFn := by
  have g := gamma_eq L y x h1 h2
  rw [Glaze.Listed.check, Line.keyCheck]
  exact verdict_eq L _ _ _ _ g (kappa_eq L _ _ g)

theorem long_eq (hy : y.length = 11) : Glaze.sq ((y.take 5).flatMap (·.toList)) = ∑ i, x.1 i ^ 2 ∧ Glaze.sq ((y.drop 5).flatMap (·.toList)) = ∑ i, x.2 i ^ 2 := by
  have flat (z : List R) (n : ℕ) (hz : z.length = n) : Glaze.sq (z.flatMap (·.toList)) = ∑ i : Fin (n * 256), (z[i.val / 256]!)[i.val % 256]! ^ 2 := by
    subst hz
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Glaze.sq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj : j < z.length := by simpa using hj
    rw [List.getElem_map, List.getElem_ofFn, Function.comp, ← Glaze.sq, sq_eq]
    refine sum_congr rfl fun c _ => ?_
    have a : (c.val + 256 * j) / 256 = j := by omega
    have b : (c.val + 256 * j) % 256 = c := by omega
    simp [finProdFinEquiv, a, b, hj]
  refine ⟨(flat _ 5 (by simp [hy])).trans (sum_congr rfl fun i _ => ?_), (flat _ 6 (by simp [hy])).trans (sum_congr rfl fun i _ => ?_)⟩
  · rw [h1, List.getElem!_eq_getElem?_getD (l := y.take 5), List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD]
  · rw [h2, List.getElem!_eq_getElem?_getD (l := y.drop 5), List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]

omit h1 h2 in
theorem checks' : Checks := by
  intro L hL r f rest x hn hf hs hl h1 h2
  obtain ⟨-, -, -, -, e1, e2⟩ := (rows' L hL).2 r f hn hf
  clear e1 e2
  obtain ⟨nb, -, -, -, sc⟩ := ((rows' L hL).2 r f hn hf).2
  obtain ⟨hr, hnum, -, -⟩ := hn
  obtain ⟨a, c, cell, d0, D1, D2, w1, w2, tn⟩ := facts L hL _ hr.1 (by simp [columns, hnum])
  obtain ⟨g0, z⟩ := agree L hL _ hr.1 (by simp [columns, hnum])
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  simp only [columns, w, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, Nat.cast_inj] at c
  obtain ⟨-, fm, rfl, rfl, cT, cN, cS, -, c1, c2, c0⟩ := c
  have fm : r.core.format = .MlDsa65 := by cases h : r.core.format <;> simp_all [Glaze.Centred.formatOf]
  obtain ⟨⟨s1, -, -, -, s5, -, -, -, s9, -⟩, -⟩ := hf.check
  have get (i : ℕ) : (rest.x.val.map ip)[i]! = ip rest.x.val[i]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases rest.x.val[i]? with
    | some _ => rfl
    | none => decide +kernel
  have row : rowOf f.check = numbersAt L := by
    simp only [Glaze.pairs, variances, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at s9 sc
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5, p6⟩ := s9
    have hb : f.check.b.val = L.follow.b := s5.trans (congrArg Numbers.b nb)
    simp only [rowOf, Glaze.KeyCheck.rowOf, numbersAt, s1, fm, hb, sc.1, sc.2.2, p1, p2, p3, p4, p5, p6, Row.reduced, cell, c1, c2, c0, cS, d0]
    simp [Glaze.Steering.spreadOf, Glaze.setOf, Mldsa.par, d0]
  have ck := check_eq L (rest.x.val.map ip) x (by simpa only [get] using h1) (by simpa only [get] using h2)
  obtain ⟨l1, l2⟩ := long_eq (rest.x.val.map ip) x (by simpa only [get] using h1) (by simpa only [get] using h2) (by simpa using hl)
  have thin : Thin r (rest.x.val.map ip) rest.scale.val ↔ ¬ L.Long x := by
    have gs : groupSize r = 0 := by rw [groupSize, show ints r.groups.val = [0, 0] from z]; rfl
    have rv : restVariance r = (List.lookup (L.T, L.N, L.T') [((7, 10, 7), 1856), ((13, 19, 13), 2246), ((17, 25, 17), 2402), ((17, 25, 25), 353)]).getD 1000 := by
      rw [restVariance, gs, if_neg (lt_irrefl _), cT, cN, cS]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at tn
      rcases tn with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> rfl
    simp only [Thin, Line.Long, fm, w, rv, hs, w1, w2, not_and_or, not_le, ← l1, ← l2]
    rfl
  unfold passed verdict
  rw [row, if_pos ⟨hl, by omega, by omega⟩, hs]
  rcases hc : Glaze.Listed.check (numbersAt L) (rest.x.val.map ip) L.D with e | y <;> rw [hc] at ck <;> rcases hk : L.keyCheck x with _ | κ <;>
    rw [hk] at ck <;> simp only [Except.toOption, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ck
  · rfl
  · rw [hs] at thin
    show Option.map _ (Except.toOption (if Thin r _ L.D then .error glaze.key.KeyCheck.Length else .ok y.1)) = _
    by_cases q : L.Long x
    · rw [if_neg (fun t => thin.1 t q), Option.filter_some, if_pos (decide_eq_true q)]; exact congrArg some ck
    · rw [if_pos (thin.2 q), Option.filter_some, if_neg (by simpa using q)]; rfl

end Refine.GlazeJoined.Model
