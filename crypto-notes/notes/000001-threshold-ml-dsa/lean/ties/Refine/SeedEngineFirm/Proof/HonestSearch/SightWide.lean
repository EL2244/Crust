import Refine.SeedEngineFirm.Proof.HonestSearch.SightPrimes
import Refine.SeedEngine.Proof.Honest.WideTerms
/-! # Values modulo a power of two, and all rings -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}
open Refine.SeedEngineFirm.Honest.Rows (Lane Flat Point)
open Honest.Rows (laneL getD_mem)
open Bridge (AtZ)
variable {P : Plan} {m : ℕ} {n : Usize} (hm : Degree m) (p : 1 ≤ n.val) (le : n.val ≤ 22)

/-- Points in n bits, with the points in 22 bits over them. -/
def lifts : Subring (Lam n.val × Lam 22) := graph (.id _) (SeedEngine.Proof.down le) (embedL hm (show 1 ≤ 22 by omega)).range
include p in
theorem lifts_along (f : ℕ → ℕ) : (along (zetaL m n.val) m f, along (zetaL m 22) m f) ∈ lifts hm le :=
  mem_graph.2 ⟨by rw [RingHom.id_apply, along_map, down_zeta hm p], (Wide.img_iff hm _).1 ⟨f, rfl⟩⟩
theorem lifts_nat (a : ℕ) : ((a : Lam n.val), (a : Lam 22)) ∈ lifts hm le := natCast_mem (lifts hm le) a
include p in
theorem lifts_eq {s y} (h : (s, y) ∈ lifts hm le) : ∃ f, (∀ d, f d < 2 ^ 22) ∧ s = along (zetaL m n.val) m f ∧ y = along (zetaL m 22) m f := by
  obtain ⟨a, b⟩ := Wide.coords_facts hm (by omega) ((Wide.img_iff hm _).2 (mem_graph.1 h).2)
  refine ⟨_, a, (show s = SeedEngine.Proof.down le y from h.1).trans ?_, b.symm⟩
  conv_lhs => rw [← b, along_map, down_zeta hm p]
include p in
theorem lifts_lift {h : ℕ} (hh : n.val ≤ h) {l : List (Lam h)} (hl : ∀ y ∈ l, Wide.Img m h y) (i : ℕ) :
    (((Vec.two h l).ls n.val).getD i 0, (lifted m 22 (.two h l)).getD i 0) ∈ lifts hm le := by
  by_cases c : i < l.length
  · simp only [Vec.ls, lifted, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem c, Option.map_some, Option.getD_some]
    rw [show readAt (genL n.val) l[i] = along (zetaL m n.val) m ((coordsZ m h l[i])[·]!) by
      conv_lhs => rw [← (Wide.coords_facts hm (p.trans hh) (hl _ (List.getElem_mem c))).2, readAt_point hm p hh]]
    exact lifts_along hm p le _
  · rw [List.getD_eq_default _ _ (by simpa [Vec.ls] using c), List.getD_eq_default _ _ (by simpa [lifted] using c)]
    exact zero_mem _
theorem along_first {R : Type} [CommRing R] (z : R) (h : 0 < m) (a : ℕ) : along z m ([a][·]!) = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [SeedEngine.along, sum_range_succ']
theorem zeros_l (t σ but U a k) : (zerosAt t σ but U a).l k = (∏ s ∈ (Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ but), (a.l k - slotZ t k s)) *
    ∏ j ∈ SeedEngine.members U, (a.l k - SeedEngine.pointZ (degreeOf t) k j) := rfl
theorem units_eq (p : 1 ≤ n.val) (le : n.val ≤ 22) : units n.val = if 16 < n.val then 2 else 1 := by unfold units upto; split <;> omega
variable (hP : Valid P.terms) (A : Algebra (deadL (deg P)) P)
include A in
theorem coords_along {f : ℕ → ℕ} (h : ∀ d, f d < 2 ^ 22) : (deadL (deg P)).Coords ((List.range (deg P)).map f) (along (zetaL (deg P) 22) (deg P) f) ∧
    (deadL (deg P)).coords (along (zetaL (deg P) 22) (deg P) f) = (List.range (deg P)).map f :=
  have c : (deadL (deg P)).Coords ((List.range (deg P)).map f) (along (zetaL (deg P) 22) (deg P) f) :=
    ⟨by simp [deadL], fun _ m => let ⟨_, _, e⟩ := List.mem_map.1 m; e ▸ h _, along_congr _ fun i hi => by rw [bang_range _ hi]⟩
  ⟨c, A.coords _ _ c⟩
def bundledZ : Bundled (deadL (deg P)) P (.Z n) (Lam n.val) :=
  have hm : Degree (deg P) := (degree_of hP).1
  have m0 := degree_pos hm
  have wide : (deadL (deg P)).Wide := rfl
  have vec {pl c d v} (hp : pl ≤ deg P) (h : IsVec (deg P) pl (.Z n) c d v) (t : v.There) :
      AtZ n.val c v ((laneL n (.inl rfl)).get v) ∧ ∀ i, ((laneL n (.inl rfl)).get v i, (deadL (deg P)).lane (.Z n) v i) ∈ lifts hm le := by
    obtain ⟨a, k, -, rfl, ⟨-, k1, -⟩, -⟩ := h.z t
    refine ⟨⟨_, _, rfl, k1, Wide.own_range (by simp [pointsZ])⟩, fun i => lane_small (C := deadL (deg P)) (ring := .Z n) id _ i ▸ lifts_lift hm p le k1 (fun y hy => ?_) i⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact (Wide.img_iff hm (p.trans k1)).2 (sum_mem fun _ _ => mul_mem (natCast_mem _ _) (pow_mem (show zetaL _ k ∈ (embedL hm (p.trans k1)).range from ⟨_, embedL_gen hm _⟩) _))
  have zeros (σ but U) {a : Batch.Weights} (h : SeedEngine.Proof.down le (a.l 22) = a.l n.val) :
      SeedEngine.Proof.down le ((zerosAt P.terms σ but U a).l 22) = (zerosAt P.terms σ but U a).l n.val := by
    rw [zeros_l, zeros_l]
    simp only [map_mul, map_prod, map_sub, h, Gather.slot_down hm p le, SeedEngine.pointZ, digits_map, down_zeta (m := degreeOf P.terms) hm p]
  have holder (j) : SeedEngine.Proof.down le ((holderAt (deg P) j).l 22) = (holderAt (deg P) j).l n.val := by
    show SeedEngine.Proof.down le (SeedEngine.pointZ _ 22 j) = SeedEngine.pointZ _ _ j
    rw [SeedEngine.pointZ, digits_map, down_zeta hm p, SeedEngine.pointZ]
  let F := Honest.Rows.onZ hm 22#usize (by decide) (by decide)
  { A := laneL n (.inl rfl), G := lifts hm le, At := AtZ n.val, flat := fun y => (prZ (deg P) n.val y : ℕ), reads := Bridge.readsZ n
    un := AtZ.ls, congr := fun ⟨k, l, a, b, c⟩ e => ⟨k, l, a, b, c.trans (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))⟩
    has := fun h => ⟨_, _, Lane.at_has (A := laneL n (.inl rfl)) h, le_rfl, map_readAt_self _⟩
    exact := fun h => absurd rfl (h n), dot := nofun, total := nofun
    same := fun {s a b} ha hb => by
      obtain ⟨f, lt, z, e⟩ := lifts_eq hm p le (sub_mem ha hb)
      rw [if_neg (show ¬ IsWhole (.Z n) from id), Dead.Agree, show a - b = _ from e, (coords_along A lt).2]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      rw [if_pos wide, show bitsOf (.Z n) = n.val from rfl, ← coordsZ_along hm p f (List.mem_range.1 hi), ← show s - s = _ from z, sub_self]
      simpa [SeedEngine.along] using coordsZ_along hm p (fun _ => 0) (List.mem_range.1 hi)
    small := fun _ _ _ h => let ⟨_, lt, _, e⟩ := lifts_eq hm p le h; e ▸ ⟨_, (coords_along A lt).1⟩
    point := vec le_rfl, shown := vec m0
    inside := fun {c v f} a h i hi => by
      have := lifts_lift hm p le le_rfl (l := (List.range c).map f) (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        obtain ⟨_, k⟩ := h j (List.mem_range.1 hj)
        obtain ⟨g, -, e, -⟩ := lifts_eq hm p le k
        exact ⟨g, e⟩) i
      rw [Vec.ls_two, range_get _ hi] at this
      rw [lane_small (ring := .Z n) id, show v = .two n.val ((List.range c).map f) from a]
      exact this
    weight := fun U j s hU hj => by
      have d {k} (h : n.val ≤ k) : SeedEngine.Proof.down h (weightZ P.terms k U j s) = weightZ P.terms n.val U j s := by
        have := (degree_of hP).2
        have := hP.2.2.2.2.1
        exact (Gather.weight_down hm p h (by unfold deg; omega) hU hj _).trans (by rw [Gather.slot_down hm p h]; rfl)
      refine ⟨⟨(d le).symm, weight_in F rfl U j s⟩, ?_⟩
      rintro c _ f ⟨k, l, rfl, h, e⟩
      refine ⟨k, _, rfl, h, ?_⟩
      have := congrArg (List.map (weightZ P.terms n.val U j s * ·)) e
      simp only [List.map_map, Function.comp_def, ← down_eq h, map_mul] at this ⊢
      exact (List.map_congr_left fun y _ => by rw [← d h]; rfl).trans this
    first := fun {c v f} a => by
      rw [if_neg nofun, Vec.first, a.ls]
      simp [Lane.At, laneL, numbersOf, ← List.map_eq_flatMap, Function.comp_def]
    add := fun ha hb => by
      obtain ⟨f, -, rfl, -⟩ := lifts_eq hm p le ha
      obtain ⟨g, -, rfl, -⟩ := lifts_eq hm p le hb
      exact Wide.pr_add hm p ⟨_, rfl⟩ ⟨_, rfl⟩
    cut := fun ha => by
      obtain ⟨f, lt, rfl, rfl⟩ := lifts_eq hm p le ha
      rw [flatOf, if_pos (.inr ⟨n, rfl⟩), A.numbers wide, Dead.coordinate, if_neg (show ¬ (deadL (deg P)).cls = 0 from nofun), if_pos wide, (coords_along A lt).2, bang_range _ m0,
        prZ_along hm p]
      exact lifts_nat hm le _
    pad := fun setup key rid g r B c s i e er np ec hi => by
      have w := wide_words (setup := setup) (key := key) (s := spotAt P rid g r c i B) (by simp [spotAt, e, classAt, classOf])
      have u := units_eq p le
      have u0 : 0 < units n.val := by rw [u]; split <;> omega
      have o : offsets P c i B = (padAt c.loads c.i B + i, units n.val, s.count.val) := by
        simp [offsets, e, np, ec, plainCount, er, Nat.mul_div_cancel_left _ u0]
      simp only [valueAt', keyValue, w, Option.map_some, Option.getD_some]
      simp only [spotAt, o, e, Nat.div_self u0, List.range_one, List.map_singleton, show classAt (.Z n) = .Wide from rfl]
      rw [show ∀ a, (deadL (deg P)).ofCoords [a] = a from along_first _ m0, bang_range _ u0]
      simp only [Lane.get, laneL, padOf, numbersOf, Vec.ls_two, show classAt (.Z n) = .Wide from rfl]
      convert lifts_nat hm le _ using 2
      simp only [List.bind_eq_flatMap, List.pure_def, List.map_id', ← List.map_eq_flatMap, List.map_map, range_get _ hi, Function.comp_def, SeedEngineFirm.wideAt]
      congr 1
      split
      · rw [bang_range _ (by rw [u, if_pos ‹_›]; omega), mul_comm]; simp
      · simp
    F := Honest.Rows.onZ hm n p (by omega), lanes := rfl, planes := (if_pos (.inr ⟨n, rfl⟩)).symm
    root := fun b _ => pow_mem (show (zetaL _ _, zetaL _ 22) ∈ lifts hm le from ⟨(down_zeta hm p le).symm, _, embedL_gen hm _⟩) b
    within := fun h => let ⟨f, _, e, _⟩ := lifts_eq hm p le h; (Wide.img_iff hm p).1 ⟨f, e⟩
    zeros := fun σ U j => ⟨(zeros σ none U (holder j)).symm, zeros_in F (t := P.terms) rfl σ none U ((F.sites _ rfl).1 j)⟩
    indicator := fun σ j s hσ hs => ⟨by
      have un : IsUnit ((zerosAt P.terms σ (some s) 0 (slotAt P.terms s)).l 22) := by
        rw [zeros_l]
        refine IsUnit.mul (IsUnit.prod_iff.2 fun a ha => ?_) (by simp [SeedEngine.members])
        obtain ⟨a1, a2⟩ := mem_filter.1 ha
        exact Wide.slotsZ_apart hP (by omega) hs ((mem_Ico.1 a1).2.trans_le hσ) fun e => a2 (e ▸ rfl)
      show _ * Ring.inverse _ = SeedEngine.Proof.down le (_ * Ring.inverse _)
      rw [map_mul, map_unit_inverse _ un]
      exact congrArg₂ (· * Ring.inverse ·) (zeros _ _ _ (holder j)).symm (zeros _ _ _ (Gather.slot_down hm p le s)).symm, indicator_in F (t := P.terms) rfl σ j s⟩
    cover := fun setup key rid g r B c i e pk h0 _ => by
      have w := wide_words (setup := setup) (key := key) (s := spotAt P rid g r c i B) (by simp [spotAt, e, classAt, classOf])
      have u := units_eq p le
      have u0 : 0 < units n.val := by rw [u]; split <;> omega
      have o : offsets P c i B = (coverAt (deg P) c.loads c.i + (c.first + i) % c.load.count, units n.val * deg P, c.load.count) := by
        simp [offsets, e, pk]
      simp only [valueAt', keyValue, w, Option.map_some, Option.getD_some]
      simp only [spotAt, o, e, Nat.mul_div_cancel_left _ u0, show classAt (.Z n) = .Wide from rfl]
      simp only [Lane.get, laneL, coverRow, e, Vec.ls_two, range_get _ (Nat.mod_lt _ h0)]
      convert lifts_along hm p le _ using 2
      refine along_congr _ fun d hd => congrArg Nat.cast ?_
      have := Nat.le_mul_of_pos_left (deg P) u0
      rw [bang_range _ hd, bang_range _ (by omega), SeedEngineFirm.wideAt]
      split
      · rw [bang_range _ (by rw [u, if_pos ‹_›]; omega), mul_comm _ (2 ^ 16)]
        exact congrArg₂ (· + ·) (congrArg _ (by ring)) (congrArg _ (congrArg _ (by ring)))
      · rw [add_zero]; congr 1; ring }

/-- Each ring of places of this class is seen so, and the rings of bundles are seen as such. -/
theorem seen {Q : Prop} (L : Laws C P I) (h : FirmOk P) (hb : firmBits P = 0 ∨ firmBits P = 22) {ring : Ring} (hr : FirmRing (firmBits P) ring)
    (hc : classOf ring = C.cls) (k : ∀ (S : Type) [CommRing S] (V : Sight C P ring S),
      (LaneRing ring ∨ (∃ n, ring = .Z n) → ∃ B : Bundled C P ring S, B.toSight = V) → Q) : Q := by
  have hP := h.toFramed.terms
  have A := L.toAlgebra
  have K := L.known
  clear L
  cases K <;> rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, p, ⟨rfl, le⟩ | ⟨rfl, e⟩⟩ <;> first | (cases hc; done) | skip
  · exact k _ _ fun _ => ⟨bundledBit hP A, rfl⟩
  · exact k _ (exactK A).sight (by simp [LaneRing])
  · exact k _ _ fun _ => ⟨bundledQ hP A, rfl⟩
  · exact k _ (exactF A).sight (by simp [LaneRing])
  · exact k _ _ fun _ => ⟨bundledS hP A, rfl⟩
  · exact k _ (exactP A).sight (by simp [LaneRing])
  · exact k _ _ fun _ => ⟨bundledZ p (le.trans h.rings.1) hP A, rfl⟩
  · exact k _ (exactL A (by omega)).sight (by simp [LaneRing])

end Refine.SeedEngineFirm.Dispute
