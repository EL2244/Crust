import Refine.GlazeDealer.Statement
import Refine.Glaze.Proof.Shape.InGame
import Refine.Glaze.Proof.Carried.Early.Tail
import Fips204.Proof.Derived.Values
/-! # Pieces, shares and keys of the game at T = N -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset
open Common (Pair)
open Fips204 (R Rq)
open _root_.Glaze.Game (Row rows Party PieceSet)
open Play (Flat pairOf checkRow)
local notation "adj" => Glaze.Game.selfAdjoint
variable {ρ : Row}

/-- The set without party i. -/
def without (e : ρ.T = ρ.N) (i : Party ρ) : PieceSet ρ := ⟨univ.erase i, by rw [card_erase_of_mem (mem_univ _), card_fin, e]⟩
theorem eq_without (e : ρ.T = ρ.N) {U : PieceSet ρ} {i} (h : i ∉ U.1) : U = without e i :=
  Subtype.ext (eq_of_subset_of_card_le (fun j hj => mem_erase.2 ⟨fun c => h (c ▸ hj), mem_univ _⟩) ((without e i).2.trans U.2.symm).le)
theorem without_bijective (e : ρ.T = ρ.N) (pos : 0 < ρ.N) : Function.Bijective (without e) := by
  refine ⟨fun i j h => by_contra fun n => ?_, fun U => ?_⟩
  · have : j ∈ (without e i).1 := mem_erase.2 ⟨Ne.symm n, mem_univ _⟩
    rw [h] at this; exact notMem_erase _ _ this
  · obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := univ) (by rw [U.2, card_fin]; omega)
    exact ⟨i, (eq_without e hi).symm⟩
theorem one_scale (e : ρ.T = ρ.N) : ρ.D = 1 := by simp [Row.D, Row.m, e]
theorem held_share (e : ρ.T = ρ.N) (D : Glaze.Game.Deal ρ) (i) : (D.heldBy i).share univ i = D.piece (without e i) := by
  rw [Glaze.Game.Deal.share, sum_eq_single (without e i) (fun U hU n => absurd (eq_without e (mem_filter.1 hU).2) n)
    fun n => (n (mem_filter.2 ⟨mem_univ _, notMem_erase i univ⟩)).elim]
  have : (univ \ (without e i).1) = {i} := by ext j; simp [without]
  rw [this, one_scale e, card_singleton, Nat.div_one, one_smul]
  exact if_neg (notMem_erase i univ)
theorem held_twice (D : Glaze.Game.Deal ρ) (i) : (D.heldBy i).heldBy i = D.heldBy i := by
  simp only [Glaze.Game.Deal.heldBy]
  congr 1 <;> funext U <;> split <;> rfl
theorem rest_eq (e : ρ.T = ρ.N) (d) (D : Glaze.Game.Deal ρ) (i) : (rules ρ d).rest D univ i = D.piece (without e i) := by
  rw [Glaze.Game.Dealer.rest, held_share e]; exact sub_zero _

theorem flat_pairOf (y : List R) : Flat y (pairOf y) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem flat_polys (x : Pair) : Flat (Play.polys x) x := by
  have := flat_pairOf (Play.polys x); rwa [Play.pairOf_polys] at this
theorem polys_pairOf {y : List R} (h : y.length = 11) : Play.polys (pairOf y) = y := by
  refine List.ext_getElem (by simp [Play.polys, h]) fun j h1 h2 => Vector.ext fun c hc => ?_
  have hj : j < 11 := h ▸ h2
  simp only [Play.polys, List.getElem_ofFn, Vector.getElem_ofFn, Glaze.Game.Spec.poly, Glaze.Game.Spec.flat,
    finProdFinEquiv, Equiv.coe_fn_mk, pairOf]
  by_cases a : c + 256 * j < 5 * 256
  · erw [dif_pos a]
    rw [show (c + 256 * j) / 256 = j by omega, show (c + 256 * j) % 256 = c by omega, getElem!_pos y j h2, getElem!_pos _ c hc]
  · erw [dif_neg a]
    rw [show 5 + (c + 256 * j - 5 * 256) / 256 = j by omega, show (c + 256 * j - 5 * 256) % 256 = c by omega, getElem!_pos y j h2,
      getElem!_pos _ c hc]
theorem adjoint_half (l : List ℤ) : KeyCheck.selfAdjoint l = .ofFn (adj fun t => (KeyCheck.selfAdjoint l)[t.val]!) := by
  have get (t : ℕ) (h : t < 128) : (KeyCheck.selfAdjoint l)[t]! = l[t]! := by
    rw [getElem!_pos _ t (by omega), KeyCheck.selfAdjoint, Vector.getElem_ofFn, if_pos h]
  refine Vector.ext fun t ht => ?_
  rw [Vector.getElem_ofFn, Glaze.Game.selfAdjoint]
  conv_lhs => rw [KeyCheck.selfAdjoint, Vector.getElem_ofFn]
  dsimp only
  split_ifs with a b
  · exact (get t a).symm
  · rfl
  · rw [get _ (by omega)]

theorem check_half {σ x D κ g} (ok : Listed.check σ x D = .ok (κ, g)) : κ = .ofFn (adj fun t => κ[t.val]!) := by
  simp only [Listed.check] at ok
  split_ifs at ok
  rw [← (Prod.mk.inj (Except.ok.inj ok)).1, Listed.kappa]; exact adjoint_half _
/-- A piece that the check passes passes the check of the game. -/
theorem passes_of (hρ : ρ ∈ rows) (e : ρ.T = ρ.N) {r d} (hr : IsRow r) (D : Derives r d) (S : Play.Same ρ r d) (x : Pair)
    (ok : (Listed.check (Listed.rowOf d) (Play.polys x) 1).isOk) : ρ.Passes x ((rules ρ d).shape x) := by
  obtain ⟨⟨κ, g⟩, ok⟩ : ∃ y, Listed.check (Listed.rowOf d) (Play.polys x) 1 = .ok y := by
    cases h : Listed.check (Listed.rowOf d) (Play.polys x) 1 with
    | ok y => exact ⟨y, rfl⟩
    | error _ => rw [h] at ok; cases ok
  have sh : (rules ρ d).shape x = fun t => κ[t.val]! := by simp only [rules, ok]
  have eκ := check_half ok
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := S
  have fm : d.format = .MlDsa65 := D.format.1.trans s1
  have cell : d.cell.val = 8184 := by rw [D.format.2.2, s2]; rfl
  have v := D.variances
  have w := D.wide
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, s3, if_true, s4, s5, s6, cell] at v w
  have er : KeyCheck.rowOf d = checkRow ρ d.half_b2.val := by
    simp only [KeyCheck.rowOf, checkRow, fm, v, s8]; rfl
  have es : realScale d = ρ.scale := by rw [realScale, Row.scale, s7]; push_cast; ring
  obtain ⟨rin, n1, n2, -⟩ := Listed.atRows r d (.inl hr) D
  have el : Listed.rowOf d = ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ := by
    simp only [Listed.rowOf, er, fm, w]; rfl
  obtain ⟨k1, -, -, pass⟩ := Listed.passes _ _ _ _ g (realScale d) rin (by rw [el]; simp [Play.polys, checkRow]) one_pos ok n1 n2
  rw [sh]
  refine ⟨Play.short_of (eκ ▸ k1), ?_⟩
  rw [← Play.same_model ρ hρ d.half_b2.val _ x (flat_polys x) _ _ rfl, ← eκ, one_scale e, ← es]
  revert pass; generalize Listed.rowOf d = z at el; subst el
  intro ⟨p1, p2, p3, p4, p5⟩
  have em : Listed.model ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ (Play.polys x) 1 κ (realScale d) =
      KeyCheck.model (checkRow ρ d.half_b2.val) (Play.polys x) 1 κ (realScale d)
        (max (1200 ^ 2 / (((checkRow ρ d.half_b2.val).v₂.1 : ℝ) / (checkRow ρ d.half_b2.val).v₂.2))
          (32 * 1183 ^ 2 / (((checkRow ρ d.half_b2.val).v₁.1 : ℝ) / (checkRow ρ d.half_b2.val).v₁.2))) := by
    refine Play.checked_ext (A := Listed.model ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ _ _ _ _) rfl rfl (funext fun j => ?_) rfl ?_ rfl
    · simp only [Listed.model, KeyCheck.model, ite_self]
    · simp only [Listed.model, KeyCheck.model]; rw [max_comm]; norm_num
  rw [em] at p1 p2 p3 p4 p5
  have c : (((checkRow ρ d.half_b2.val).tau : ℤ) : ℝ) = 49 ∧ (((checkRow ρ d.half_b2.val).spread : ℤ) : ℝ) / 100 = 44.76 := by norm_num [checkRow]
  rw [c.1, c.2] at p4 p5
  exact ⟨p1, p2, p3, p4, p5.trans (sub_le_sub_left (by norm_num) _)⟩

/-- The deal of the game on the pieces x. -/
def gameDeal (e : ρ.T = ρ.N) (pos : 0 < ρ.N) (x : List (List R)) : Glaze.Game.Deal ρ :=
  ⟨fun U => pairOf x[((Equiv.ofBijective _ (without_bijective e pos)).symm U).val]!, 0⟩
theorem gameDeal_piece (e : ρ.T = ρ.N) (pos x i) : (gameDeal e pos x).piece (without e i) = pairOf x[i.val]! :=
  congrArg (fun j : Party ρ => pairOf x[j.val]!) ((Equiv.ofBijective _ (without_bijective e pos)).symm_apply_apply i)
/-- The key of the standard on the sum of the pieces. -/
def summed (rho : Common.Rho) (A : Vector (Vector Rq 5) 6) (x : List (List R)) : Fips204.Derived.Key :=
  ⟨rho, A, .ofFn fun j => total 0 none x j, .ofFn fun j => total 0 none x (5 + j)⟩
theorem summed_t (rho A x) : (summed rho A x).t = image A (total 0 none x) := by
  rw [Fips204.Derived.Key.t, Fips204.matrixVectorNTT_intt]; rfl
theorem summed_s (e : ρ.T = ρ.N) (pos) (rho A) {x : List (List R)} (h : x.length = ρ.N) : (gameDeal e pos x).secret = (summed rho A x).s := by
  have sum (f : List R → ℤ) : (x.map f).sum = ∑ i : Party ρ, f x[i.val]! := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp [h]) fun i h1 _ => by
      rw [List.getElem_map, List.getElem_ofFn, getElem!_pos x i (by simpa using h1)])
  rw [Glaze.Game.Deal.secret, ← (without_bijective e pos).sum_comp]
  simp only [gameDeal_piece]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
    simp only [gameDeal, Pi.zero_apply, sub_zero, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, pairOf, Fips204.Derived.Key.s, summed, Fips204.toVec,
      total, Fin.getElem_fin, Vector.getElem_ofFn, sum, Option.elim, mul_zero, Fin.coe_divNat, Fin.coe_modNat] <;>
    exact sum_congr rfl fun i _ => getElem!_pos (_ : R) (c.val % 256) (Nat.mod_lt _ (by norm_num))

end Refine.Glaze.Dealer
