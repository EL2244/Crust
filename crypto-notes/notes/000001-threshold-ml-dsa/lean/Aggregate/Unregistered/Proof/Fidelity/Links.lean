import Aggregate.Circuit.Proof.Fidelity.DigestJoin
import Aggregate.Unregistered.Proof.Fidelity.LinkWeight
import Aggregate.Unregistered.Proof.Inner.FrontLink
import Aggregate.Unregistered.Statement.Fidelity.Link
open Aggregate.Circuit Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Unregistered Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.Inner.Any

open Finset hiding toList
open Aggregate.Circuit.Rounds
open scoped Classical

namespace Aggregate.Iop.Fidelity.Link.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

theorem shows_of {Z : Digested} {cw : List (Lc R)} (h : Top.Any.IsDigest σ Z cw) :
    Shows φ σ Fields.β Z.l.view cw := by
  obtain ⟨w, hw, h⟩ := h
  have key : ∀ i < 2928, at' φ σ cw i = algebraMap K E4 (w i) := fun i hi => by
    change φ (ev σ (cw.getD i [])) = _
    rw [hw.2 i hi, φ.commutes]
  intro k hk x hx hc
  have hc' : (7 ≤ x / 16 ∧ x / 16 ≤ 14) ∨ (20 ≤ x / 16 ∧ x / 16 ≤ 24) := by
    simpa only [IsClear, mem_union, mem_Icc] using hc
  rw [wordOf_tower, show Z.l.view.clear k x = Z.l.clear k x from rfl, h k hk x hx hc]
  by_cases h1 : x / 16 < 15
  · rw [if_pos h1, if_pos (by omega), key _ (by omega)]
  · rw [if_neg h1, if_neg (show ¬ x / 16 < 20 by omega)]
    split_ifs with h11
    · rw [key _ (by omega)]
    · exact map_zero _

theorem extension_vals {n : ℕ} {ps pj : List (Lc R)} {s j : ℕ → E4} (hs : Top.Vals φ σ ps 6 s)
    (hj : Top.Vals φ σ pj n j) {wt wt' : ℕ → ℕ → E4} (h : ∀ b < 64, ∀ x < 2 ^ n, wt b x = wt' b x) :
    extension n wt (at' φ σ ps) (at' φ σ pj) =
      ∑ b ∈ range 64, ∑ x ∈ range (2 ^ n), eqv 6 s b * eqv n j x * wt' b x :=
  sum_congr rfl fun b hb => sum_congr rfl fun x hx => by
    rw [eqv_vals hs, eqv_vals hj, h b (mem_range.1 hb) x (mem_range.1 hx)]

theorem keep_eval (T : Top.Tied X φ lb) (l : Links R) (q : ℕ) (ps pj : List (Lc R)) :
    Spec X σ (linkEval X.O l q ps pj) fun _ => True :=
  match q with
  | 0 => (spec_eqEval _ _).mono fun _ _ _ => trivial
  | 1 => (keep_weight _ _ _).bind fun _ => (spec_prod _).mono fun _ _ _ _ => trivial
  | 2 => (spec_eqEval _ _).mono fun _ _ _ => trivial
  | _ + 3 => (v_weight (φ := φ) T.laws (tied_shifts T) _ _ _).mono fun _ _ _ => trivial

theorem closed_congr {E : Type} [Field E] (x : E) {a a' : ℕ → E} (ps pj : ℕ → E) (h : ∀ i < 13, a i = a' i) :
    closedWeight x a ps pj = closedWeight x a' ps pj := by
  simp (disch := norm_num) only [closedWeight, h]

theorem pt_congr {E : Type} [Field E] (x : E) (n : ℕ) (rows : List Row) {cs cs' cw cw' : ℕ → E}
    (h : ∀ i < n, cs i = cs' i) (h' : ∀ i < 13, cw i = cw' i) :
    pt x n rows cs cw = pt x n rows cs' cw' := by
  have e : ∀ {m : ℕ} {a b : ℕ → E}, (∀ i < m, a i = b i) →
      Each.eqN m a = Each.eqN m b := fun h => funext fun j =>
    prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
  rw [pt, pt, e h, e h']

theorem links_ok {G : Type} (T : Top.Tied X φ lb) (Z : Digested) (Y : Top.Any.Parts R (Links R) G)
    (hn : 4 ≤ Z.pins.n) (hp : Y.pushLinks = pushLinks X.O Z.pins.n) (he : Y.linkEval = linkEval X.O) :
    Top.Any.LinksOk X φ σ Y Z := by
  intro l a cw
  rw [hp, he]
  refine monoT (bindT (t_chal steps) fun u => bindT (liftT (spec_point (φ := φ) u Z.pins.n)) fun p =>
    bindT (liftT (spec_value (φ := φ) (β := Fields.β) cw p)) fun v => bindT (t_chal steps) fun u' =>
    bindT (liftT (spec_scope (spec_squares (φ := φ) (12 + Z.pins.n) u'))) fun c =>
    bindT (liftT spec_hintE) fun pv => pureT _) ?_
  rintro h1 m _ _ ⟨u, m₁, hu, p, _, ⟨hp, rfl⟩, v, _, ⟨hv, rfl⟩, u', m₂, hu', c, _, ⟨hc, rfl⟩, pv, _, ⟨-, rfl⟩,
    rfl, rfl⟩
  obtain ⟨ws, -, hs, hw⟩ := (hu.append hu').words (φ := φ)
  have w0 : elems X φ ws 0 = Walk.val φ σ u := congrFun hw 0
  have w1 : elems X φ ws 1 = Walk.val φ σ u' := congrFun hw 1
  have cs : Top.Vals φ σ (c.drop 13) Z.pins.n fun i => Walk.val φ σ u' ^ 2 ^ (13 + i) :=
    ⟨by rw [List.length_drop, hc.1]; omega, fun i hi => ((V.vals_drop φ c 13 i).trans (hc.2 _ (by omega))).symm⟩
  have cw' : Top.Vals φ σ (c.take 13) 13 fun i => Walk.val φ σ u' ^ 2 ^ i :=
    ⟨by rw [List.length_take, hc.1]; omega, fun i hi => ((V.vals_take φ c 13 i).trans ((if_pos hi).trans (hc.2 _ (by omega)))).symm⟩
  have hβ : ∀ b : Fin 64, Fields.β b = xK ^ (b : ℕ) := β_apply
  rw [← w0] at hp
  refine ⟨ws, hs, w1 ▸ cs, w1 ▸ cw', fun l₀ l₂ h0 h2 hZ hP => ⟨![_, _, _, _], rfl, fun q => ?_⟩⟩
  fin_cases q
  · obtain ⟨hrow, hval, b, w, hb, hw, hwt⟩ := h0
    refine ⟨hrow, rfl, rfl, hval, fun ps pj hj => ?_⟩
    refine (v_eqPoint (φ := φ) 14 l.bit _ ps pj).mono fun c _ hc s j hs hj' => ?_
    rw [hc hb.1 hs.1 hj]
    refine extension_vals hs hj' fun i hi x hx => ?_
    rw [eqv_vals hb]
    refine Eq.trans (congrArg _ (congrFun (eqv_ag fun k hk => ?_) x)) (hwt i hi x hx).symm
    have h8 : (l.word.take 8).length = 8 := by simp [hw.1]
    rw [at'_eq, V.vals_append, V.vals_append, List.length_append, h8, List.length_replicate, V.vals_take,
      V.vals_replicate, V.vals_drop, val_one h1]
    simp only [XLink.cat, XLink.frm]
    split_ifs <;> first | omega | rfl | exact (hw.2 _ (by omega)).symm
  · refine ⟨hp.1, rfl, rfl, hv _ _ Z.l.view hn hp (shows_of hZ), fun ps pj hj => ?_⟩
    refine (v_clearWeight (φ := φ) T.laws (tied_shifts T) (tied_basis T) p ps pj hj).mono
      fun c _ hc s j hs hj' => ?_
    have e1 := (Any.Fr.link_weights K E4 Fields.β _ Z.l 0 (elems X φ ws 0) (at' φ σ ps) (at' φ σ pj) hβ).1
    have e2 := FrontProof.link_weight K E4 Fields.β _ Z.l.view (elems X φ ws 0) (at' φ σ ps)
      (fun k => if k < 8 then at' φ σ pj k else at' φ σ pj 12) hβ
    rw [hc _ _ Z.l.view hp, extension, show (2 : ℕ) ^ 9 = 512 from rfl, e2]
    refine Eq.trans ?_ (e1.symm.trans (extension_vals hs hj' fun _ _ _ _ => rfl))
    rw [show (fun k => if 4 + k < 8 then at' φ σ pj (4 + k) else at' φ σ pj 12) =
        fun k => if k < 4 then at' φ σ pj (4 + k) else at' φ σ pj 12 from funext fun k => if_congr (by omega) rfl rfl,
      prod_congr (s₁ := range 4) rfl fun k hk => by rw [if_pos (show k < 8 by have := mem_range.1 hk; omega)]]
  · obtain ⟨hrow, hval, b, w, hb, hw, hwt⟩ := h2
    refine ⟨hrow, rfl, rfl, hval, fun ps pj hj => ?_⟩
    refine (v_eqPoint (φ := φ) 12 a.bit a.word ps pj).mono fun c _ hc s j hs hj' => ?_
    rw [hc hb.1 hs.1 hj]
    exact extension_vals hs hj' fun i hi x hx => by rw [eqv_vals hb, eqv_vals hw]; exact (hwt i hi x hx).symm
  · obtain ⟨s₀, w₀, g1, g2, g3⟩ := hP
    refine ⟨w1 ▸ cs, rfl, rfl, Eq.trans (pt_congr _ _ _ (fun i hi => ?_) fun i hi => ?_) g3.symm, fun ps pj hj => ?_⟩
    · rw [w1]; exact (cs.2 i hi).trans (g1.2 i hi).symm
    · rw [w1]; exact (cw'.2 i hi).trans (g2.2 i hi).symm
    refine (v_weight (φ := φ) T.laws (tied_shifts T) (c.take 13) ps pj).mono fun r _ hr s j hs hj' => ?_
    have e := (Any.Fr.link_weights K E4 Fields.β _ Z.l Z.pins.n (elems X φ ws 1) (at' φ σ ps) (at' φ σ pj) hβ).2.2
    rw [hr, show X.wd 2 = xK from (tied_pow T (i := 1) (by norm_num)).trans (pow_one _),
      closed_congr _ _ _ (a' := fun i => elems X φ ws 1 ^ 2 ^ i) fun i hi => by rw [w1]; exact (cw'.2 i hi).symm]
    exact e.symm.trans (extension_vals hs hj' fun _ _ _ _ => rfl)

theorem links_all : LinksStmt := fun _ _ _ _ _ _ _ _ Y Z T hn hp he =>
  ⟨links_ok T Z Y hn hp he, fun l q ps pj => he ▸ keep_eval T l q ps pj⟩

end Aggregate.Iop.Fidelity.Link.Any
