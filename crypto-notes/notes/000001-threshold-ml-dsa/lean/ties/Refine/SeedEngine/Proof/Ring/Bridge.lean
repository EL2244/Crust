import Refine.SeedEngine.Statement.CheckOn
import Refine.SeedEngine.Proof.Ring.Fit
import Refine.SeedEngine.Proof.Images
import Refine.SeedEngine.Proof.Ring.StarAt
/-! # The store as the ring over 2^n reads it is the memory -/
noncomputable section
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Rings Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
variable {n : ℕ} {P : Plan} {f : Folds} {s : store.Store} {x : Mem}

theorem degree_plan (P : Plan) : Degree (deg P) := by unfold deg degreeOf degree Degree; split_ifs <;> simp
theorem under_mod {h : ℕ} {l : List U64} (u : Under h l) (i : ℕ) : (nats l)[i]! % 2 ^ h = (nats l)[i]! := by
  refine Nat.mod_eq_of_lt ?_
  by_cases c : i < l.length
  · rw [getElem!_pos (nats l) i (by simpa using c)]; simpa [nats] using u _ (List.getElem_mem c)
  · rw [getElem!_neg (nats l) i (by simpa using c)]; exact Nat.two_pow_pos h
theorem lift_whole {h : ℕ} (p : 1 ≤ h) {l : List lam.Lam} (u : ∀ a ∈ l, Under h a.val) : (l.map (elL h)).map (readAt (genL n)) = l.map (elL n) := by
  rw [List.map_map]
  exact List.map_congr_left fun a ha => (readAt_along p _ _).trans (along_congr _ fun i _ => by rw [under_mod (u a ha)])
theorem point_vec (hs : Stands P s x) {w : ℕ} (hw : w < P.nodes.val.length) : ∃ d, s.points.val[w]? = some d ∧
    IsVec (deg P) (deg P) (node P w).ring (node P w).count.val d (x.points w) :=
  ⟨_, List.getElem?_eq_getElem (hs.points.1 ▸ hw), hs.points.2 w _⟩
theorem public_vec (hs : Stands P s x) {u : ℕ} (hu : u < P.publics.val.length) (hn : ¬ IsPicks (shown P u)) :
    ∃ d, s.publics.val[u]? = some d ∧ IsVec (deg P) 1 (shown P u).ring (shown P u).count.val d (x.publics u) :=
  ⟨_, List.getElem?_eq_getElem (hs.publics.1 ▸ hu), (hs.publics.2 u (hs.publics.1 ▸ hu)).resolve_right fun c => hn c.1⟩

theorem seen_eq (h1 : 1 ≤ n) (hs : Stands P s x) : Wide.seen n P s = seenOf P x n := by
  have hm := degree_plan P
  unfold Wide.seen seenOf
  congr 1 <;> funext w <;> split_ifs with hw
  · obtain ⟨d, e, v⟩ := point_vec hs hw
    rw [e]
    generalize x.points w = y at v
    generalize (node P w).ring = r at v
    cases d <;> cases y <;> simp only [IsVec] at v
    case None.none => cases r <;> rfl
    case Wide.sized l y =>
      obtain ⟨⟨k, rfl, k1, kh, -⟩, -, u, e⟩ := v
      obtain ⟨h, y⟩ := y
      dsimp only at *
      subst e
      simp only [pointsG, pointsZ, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      rw [Function.comp, Function.comp, laneG, intoL_along hm h1]
      exact along_congr _ fun c hc => by rw [coordsZ_along hm (k1.trans kh) _ hc, under_mod u]
    case L.sized l y =>
      obtain ⟨⟨k, rfl, -, p, -⟩, -, u, e⟩ := v
      obtain ⟨h, y⟩ := y
      dsimp only at *
      subst e
      exact (lift_whole p u).symm
    all_goals obtain ⟨rfl, -⟩ := v; rfl
  · rw [List.getElem?_eq_none (by rw [hs.points.1]; omega)]
  · rw [List.getElem?_eq_getElem (hs.publics.1 ▸ hw)]
    rcases (hs.publics.2 w (hs.publics.1 ▸ hw)).symm with ⟨c, l, e, -, v⟩ | v
    · rw [c.2, e, v]; rfl
    generalize s.publics.val[w]'_ = d at v
    generalize x.publics w = y at v
    generalize (shown P w).ring = r at v
    cases d <;> cases y <;> simp only [IsVec] at v
    case None.none => cases r <;> rfl
    case Wide.sized l y =>
      obtain ⟨⟨k, rfl, k1, kh, -⟩, ll, u, e⟩ := v
      obtain ⟨h, y⟩ := y
      dsimp only at *
      subst e
      simp only [Vec.ls, pointsZ, List.map_map]
      refine List.ext_getElem (by simp [ll]) fun i hi _ => ?_
      have hi : i < l.val.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Function.comp, along, Finset.sum_range_one, pow_zero, mul_one, Nat.zero_mul, Nat.zero_add]
      rw [readAt_cast (k1.trans kh), under_mod u, getElem!_pos (nats l.val) i (by simpa using hi)]
      simp [nats]
    case L.sized l y =>
      obtain ⟨⟨k, rfl, -, p, -⟩, -, u, e⟩ := v
      obtain ⟨h, y⟩ := y
      dsimp only at *
      subst e
      exact (lift_whole p u).symm
    all_goals obtain ⟨rfl, -⟩ := v; rfl
  · rw [List.getElem?_eq_none (by rw [hs.publics.1]; omega)]

theorem vec_Z {m planes count d v} {k : Usize} (h : IsVec m planes (.Z k) count d v) (t : v.There) : ∃ l b, d = .Wide l ∧ k.val ≤ b ∧
    l.val.length = planes * count ∧ v = .two b (pointsZ m b planes count l.val) := by
  cases d <;> cases v <;> simp only [IsVec] at h
  case None.none => exact absurd rfl t
  case Wide.sized l y =>
    obtain ⟨⟨k', e, -, kh, -⟩, ll, -, e'⟩ := h
    obtain ⟨b, y⟩ := y
    cases e
    exact ⟨l, b, rfl, kh, ll, by rw [e']⟩
  case L.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  all_goals cases h.1
theorem vec_L {m planes count d v} {k : Usize} (h : IsVec m planes (.L k) count d v) (t : v.There) : ∃ l, d = .L l ∧ l.val.length = count ∧
    v.ls n = l.val.map (elL n) := by
  cases d <;> cases v <;> simp only [IsVec] at h
  case None.none => exact absurd rfl t
  case L.sized l y =>
    obtain ⟨⟨_, -, -, p, -⟩, ll, u, e⟩ := h
    obtain ⟨b, y⟩ := y
    dsimp only at *
    subst e
    exact ⟨l, rfl, ll, lift_whole p u⟩
  case Wide.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  all_goals cases h.1
theorem has_points (hs : Stands P s x) {w c : ℕ} {k : Usize} (h : IsWire P w (.Z k) c) (t : (x.points w).There) : Wide.HasPoints P s w := by
  obtain ⟨d, e, v⟩ := point_vec hs h.1
  obtain ⟨l, -, rfl, -, ll, -⟩ := vec_Z (h.2.1 ▸ v) t
  exact ⟨l, k, e, h.2.1, ll⟩
theorem has_values (hs : Stands P s x) {u c : ℕ} {k : Usize} (h : IsShown P u (.Z k) c) (t : (x.publics u).There) : Wide.HasValues P s u := by
  obtain ⟨d, e, v⟩ := public_vec hs h.1 h.2.2.2
  obtain ⟨l, -, rfl, -, ll, -⟩ := vec_Z (h.2.1 ▸ v) t
  exact ⟨l, k, e, h.2.1, by simpa using ll⟩
theorem pointsZ_getD {m b planes count i : ℕ} (l : List U64) (h : i < count) :
    (pointsZ m b planes count l).getD i 0 = along (zetaL m b) planes fun c => (nats l)[c * count + i]! := by
  simp [pointsZ, List.getD_eq_getElem?_getD, h]
theorem starOf_getD {R : Type} [CommRing R] {count i : ℕ} (u v : List R) (h : i < count) :
    (starOf count u v).getD i 0 = starAt (v.length / 256) (u.getD · 0) (v.getD · 0) (i / 256) (i % 256) := by
  rw [starOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem kept (hs : Stands P s x) {i : ℕ} (hl : LineFit n P f i) (t : ∀ w ∈ reads (line P i).form, (x.points w).There)
    (fresh : Fresh x (line P i)) : Wide.Kept P s (line P i) := fun e he es => by
  obtain ⟨-, ⟨k, ring, k1, -⟩, -, -, -, -, -, st⟩ := hl
  obtain ⟨G, p, -, eG, ca, cb⟩ := st _ es
  have hm := degree_plan P
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨e1, l, k', count, e2, ll, e3⟩ := hs.stars.get hj (hs.stars.length_eq ▸ hj)
  have e4 := fresh _ (List.get_mem ..) _ es e1.symm
  simp only [List.get_eq_getElem] at e1 e2 e3 e4
  generalize s.stars.val[j] = e at *
  have r (w : Wire) (hw : w = e.1.1 ∨ w = e.1.2) : w.val ∈ reads (line P i).form := by
    rcases hw with rfl | rfl <;> simp [reads, starWires, es]
  obtain ⟨d1, p1, v1⟩ := point_vec hs ca.1
  obtain ⟨d2, p2, v2⟩ := point_vec hs cb.1
  rw [ca.2.1, ca.2.2, ring] at v1
  rw [cb.2.1, cb.2.2, ring] at v2
  obtain ⟨u, b1, rfl, k2, -, y1⟩ := vec_Z v1 (t _ (r _ (.inl rfl)))
  obtain ⟨v, b2, rfl, k3, -, y2⟩ := vec_Z v2 (t _ (r _ (.inr rfl)))
  rw [e3, ring, y1, y2] at e4
  simp only [starred, Vec.ls, map_pointsZ hm k1 k2, map_pointsZ hm k1 k3] at e4
  obtain ⟨rfl, e5⟩ := Sigma.mk.inj (Vec.sized.inj e4)
  have e5 := eq_of_heq e5
  obtain rfl : count = (line P i).count.val := by simpa [pointsZ, starOf] using congrArg List.length e5
  refine ⟨l, e2, ll, fun u' v' q1 q2 a ha => ?_⟩
  obtain rfl : u' = u := by simpa [p1] using q1.symm
  obtain rfl : v' = v := by simpa [p2] using q2.symm
  have e6 := congrArg (·.getD a 0) e5
  dsimp only at e6 ⊢
  rw [pointsZ_getD _ ha, starOf_getD _ _ ha] at e6
  rw [ring, Wide.low, ca.2.2, cb.2.2]
  refine embedL_inj hm k1 ?_
  rw [laneG, embedL_along, starAt_map, e6, show (pointsZ (deg P) k.val (deg P) (256 * p) v'.val).length = 256 * p by simp [pointsZ]]
  rw [Nat.mul_div_cancel_left _ (show 0 < 256 by norm_num)]
  exact starAt_congr (G := G) (by omega) (fun j hj => by rw [pointsZ_getD _ hj, laneG, embedL_along])
    (fun j hj => by rw [pointsZ_getD _ hj, laneG, embedL_along]) _

theorem _root_.Refine.SeedEngine.Batch.Check.WideOk.on (h : WideOk P f n) : WideOn P f n := ⟨h.ring, h.small.2.1, h.levels, h.last⟩
section
variable (hf : WideOn P f n) (hs : Stands P s x)
include hf hs
theorem rows_there (h : RowsThere P f x) : Wide.RowsThere P f s := by
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · have hi' : i ∈ order f := List.mem_append_left _ hi
    have lo := hf.ring.lines i hi
    obtain ⟨t1, t2, t3⟩ := h.1 i hi'
    have ⟨_, ⟨k, ring, _⟩, _, _, fw, ww, sh, st⟩ := lo
    rw [ring] at fw ww sh st
    refine ⟨fun w hw => has_points hs (fw w hw) (t1 w (List.mem_append_left _ hw)), fun a ha => has_points hs (ww a ha) (t2 a ha),
      fun u hu => has_values hs (sh u hu) (t3 u hu), fun a ha => ?_, kept hs lo.fit t1 (h.2.2.1 i hi')⟩
    obtain ⟨G, p, -, -, ca, cb⟩ := st a ha
    have es : (line P i).form.star = some a := ha
    exact ⟨has_points hs ca (t1 _ (by simp [reads, starWires, es])), has_points hs cb (t1 _ (by simp [reads, starWires, es]))⟩
  · obtain ⟨k, ring, -⟩ := hf.ring.ring.1
    obtain ⟨⟨hw, r, c⟩, -⟩ := hf.last a ha
    obtain ⟨d, e, v⟩ := point_vec hs hw
    rw [r, c, ring] at v
    obtain ⟨l, rfl, ll, -⟩ := vec_L (n := n) v (h.2.1 a ha)
    exact ⟨l, e, List.ne_nil_of_length_pos (by omega)⟩
theorem groups_there {l : ℕ} (hl : l < f.blocks.val.length) (h : GroupsThere P f x l) : Wide.GroupsThere P f s l := fun l0 w hw => by
  have t := h ⟨List.ne_nil_of_length_pos (by omega), .inl l0⟩ w hw
  obtain ⟨i, hi, p, hp, e⟩ := hw
  obtain ⟨-, ⟨k, ring, -⟩, -, -, fw, -⟩ := hf.ring.lines i hi
  exact has_points hs (ring ▸ fw w (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simpa using e⟩))) t
theorem open_there (hP : Batch.Regular P) (h : OpenThere P f x) : Wide.OpenThere P f s := fun a ha u hu => by
  obtain ⟨-, ⟨hp, -, r, c, -⟩, -⟩ := hf.last a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, pub, -⟩ := hP.steps _ hp
  obtain ⟨⟨hu', ru, cu, np⟩, -⟩ := pub u hu
  obtain ⟨d, e, v⟩ := public_vec hs hu' np
  rw [ru, cu, r, c] at v
  have t := h a ha
  rw [shownAt, show (step P a.2.val).public = some u from hu] at t
  obtain ⟨l, rfl, ll, -⟩ := vec_L (n := n) v t
  exact ⟨l, e, List.ne_nil_of_length_pos (by omega)⟩
end
theorem vec_of_lams {m planes c : ℕ} {k : Usize} (h1 : 1 ≤ k.val) (h41 : k.val ≤ 41) {d y} (h : Wide.IsLams k.val d y) (hc : y.length = c) :
    IsVec m planes (.L k) c d (.two k.val y) := by
  obtain ⟨l, rfl, h⟩ := h
  refine ⟨⟨k, rfl, rfl, h1, h41⟩, h.length_eq.trans hc, ?_⟩
  clear hc
  generalize l.val = a at h
  induction h with
  | nil => simp
  | cons e _ ih => exact ⟨List.forall_mem_cons.2 ⟨e.1, ih.1⟩, by rw [List.map_cons, e.2, ih.2]⟩

end Refine.SeedEngine.Polys.Ring
