import Refine.GyreHelpedBatch.Proof.LevelsBase
import Refine.GyreHelped.Proof.Links
/-! # Dealing in forms -/
noncomputable section
namespace Refine.GyreHelpedBatch.Forms
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open Refine.GyreHelped.Hand (nats_at nats_len strings_at)

/-- A row weighs the value and the seeds' points: on any of these it gives P. -/
def Weighs {M : ℕ} (row : List U32) (c : List (Fin M)) (P : Fq → (Fin M → Fq) → Fq) : Prop :=
  ∃ w₀ w, Holds row (w₀ :: c.map w) ∧ ∀ v st, w₀ * v + (c.map fun a => w a * st a).sum = P v st
/-- The tables of a dealer with the seeds c at level l. -/
structure IsForm {M : ℕ} (f : levels.Form) (l : ℕ) (c : List (Fin M)) : Prop where
  seeds : nats f.seeds.val = c.map (·.val)
  lengths : f.share.val.length = M ∧ f.level.val.length = M
  rows : ∀ b : Fin M, if b ∈ c then f.share.val[b.val]!.val = [] else
    Weighs f.share.val[b.val]!.val c (fun v st => (Deal.sharePoly c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt b)) ∧
    Weighs f.level.val[b.val]!.val c (fun v st => (Deal.levelPoly l c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt b))

theorem share_inj {M : ℕ} (hM : M ≤ 1024) : Function.Injective fun o : Option (Fin M) => o.elim 0 helperPt
  | none, none, _ => rfl
  | none, some a, h => absurd h.symm (Deal.helperPt_ne_zero hM a)
  | some a, none, h => absurd h (Deal.helperPt_ne_zero hM a)
  | some _, some _, h => congrArg some (Deal.helper_inj hM h)
theorem level_inj {M l : ℕ} (hM : M ≤ 1024) (hl : l ≤ 1024) : Function.Injective (Sum.elim (lanePt (κ := l)) (helperPt (M := M)))
  | .inl _, .inl _, h => congrArg _ (Deal.lane_inj hl h)
  | .inl s, .inr a, h => absurd h.symm (Deal.helper_ne_lane hM hl a s)
  | .inr a, .inl s, h => absurd h (Deal.helper_ne_lane hM hl a s)
  | .inr _, .inr _, h => congrArg _ (Deal.helper_inj hM h)
theorem sum_getD {α : Type} (l : List α) (f g : α → Fq) :
    ∑ i ∈ range l.length, (l.map f).getD i 0 * (l.map g).getD i 0 = (l.map fun b => f b * g b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.map_cons, List.length_cons, sum_range_succ']; simp only [List.getD_cons_succ, ih]; simp [add_comm]
theorem share_eq {M : ℕ} {c : List (Fin M)} (d : (none :: c.map some).Nodup) (t v : Fq) (st : Fin M → Fq) :
    weight (fun o : Option (Fin M) => o.elim 0 helperPt) (none :: c.map some) t none * v + (c.map fun a =>
      (weight (fun o : Option (Fin M) => o.elim 0 helperPt) (none :: c.map some) t ∘ some) a * st a).sum =
      (Deal.sharePoly c.toFinset (fun _ => v) (fun a _ => st a) 0).eval t := by
  have := weight_sum (fun o : Option (Fin M) => o.elim 0 helperPt) d t fun o => o.elim v st
  rw [List.map_cons, List.sum_cons, List.map_map] at this
  rw [show (none :: c.map some).toFinset = insertNone c.toFinset by ext (_ | a) <;> simp] at this
  exact this
theorem level_eq {M l : ℕ} {c : List (Fin M)} (d : ((List.finRange l).map Sum.inl ++ c.map Sum.inr).Nodup) (t v : Fq) (st : Fin M → Fq) :
    let w := weight (Sum.elim lanePt helperPt) ((List.finRange l).map Sum.inl ++ c.map Sum.inr) t
    ((List.finRange l).map (w ∘ Sum.inl)).sum * v + (c.map fun a => (w ∘ Sum.inr) a * st a).sum =
      (Deal.levelPoly l c.toFinset (fun _ => v) (fun a _ => st a) 0).eval t := by
  intro w
  have := weight_sum (Sum.elim lanePt helperPt) d t (Sum.elim (fun _ => v) st)
  rw [List.map_append, List.sum_append, List.map_map, List.map_map] at this
  rw [← List.sum_map_mul_right]
  have e : ((List.finRange l).map Sum.inl ++ c.map Sum.inr : List (Fin l ⊕ Fin M)).toFinset = univ.disjSum c.toFinset := by
    ext (a | a) <;> simp
  rw [e] at this
  exact this
variable [Wide]
theorem at_row_spec {M : ℕ} {c : List (Fin M)} {P} (row : Slice U32) (h : Weighs row.val c P) (hc : Small c) {a x} (ha : Is a x)
    (s : Slice U32) {st} (hs : Holds s.val (c.map st)) : levels.at_row row a s ⦃ r => Is r (P x st) ⦄ := by
  have := Wide.max
  unfold GyreHelped.Small at hc
  obtain ⟨w₀, w, h, e⟩ := h
  have lr : row.val.length = c.length + 1 := by simpa using h.length
  have ls : s.val.length = c.length := by simpa using hs.length
  unfold levels.at_row levels.at_row_loop
  step with slice_get row 0#usize (by simp [lr]) as ⟨y, hy⟩
  step with mul_is (show Is y w₀ from hy ▸ h.get (i := 0) (by simp)) ha as ⟨z, hz⟩
  refine index_loop _ (fun k r => Is r (w₀ * x + ∑ i ∈ range k, (c.map w).getD i 0 * (c.map st).getD i 0)) _ _ _ _ (by simp)
    (by simpa using hz) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < c.length := by simpa [ls] using hi
    simp only [levels.at_row_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩
    step with slice_get row j (by omega) as ⟨u, hu⟩
    step with slice_get s i (by omega) as ⟨v, hv⟩
    step with mul_is (show Is u ((c.map w).getD i.val 0) by
      have := h.getD (i := j.val) (by omega)
      rwa [← hu, show j.val = i.val + 1 by omega, List.getD_cons_succ] at this) (hv ▸ hs.getD (by omega)) as ⟨p, hp⟩
    step with add_is hr hp as ⟨r', hr'⟩
    exact ⟨_, rfl, by rwa [sum_range_succ, ← add_assoc]⟩
  · intro it it' r en hr
    simp only [levels.at_row_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show s.len.val = c.length by simpa using ls, sum_getD, e] at hr
theorem level_row_spec {x y : List Fq} (row : Slice U32) (l : Usize) (h : Holds row.val (x ++ y)) (hl : l.val = x.length)
    (hs : Small (x ++ y)) : levels.level_row row l ⦃ r => Holds r.val (x.sum :: y) ⦄ := by
  have := Wide.max
  have lr := h.length
  unfold GyreHelped.Small at hs
  rw [List.length_append] at lr hs
  unfold levels.level_row levels.level_row_loop0 levels.level_row_loop1
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine WP.spec_bind (index_loop _ (fun k r => Is r (x.take k).sum) (fun r => Is r x.sum) _ _ _ (by simp) rfl ?_ ?_) fun f hf => ?_
  · intro i it it' r hi en hr
    simp only [levels.level_row_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get row i (by omega) as ⟨u, hu⟩
    have := h.get (i := i.val) (by simp; omega)
    rw [List.getElem_append_left (by omega), ← hu] at this
    step with add_is hr this as ⟨r', hr'⟩
    exact ⟨_, rfl, by rwa [List.sum_take_succ _ _ (by omega)]⟩
  · intro it it' r en hr
    simp only [levels.level_row_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hl, List.take_length] at hr⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity U32 b) f (by simp; omega) as ⟨o, ho⟩
  rw [with_capacity_val, List.nil_append] at ho
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => l.val ≤ k ∧ Holds r.val (x.sum :: y.take (k - l.val))) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by rw [ho, Nat.sub_self]; exact show [f.val] = [_] by rw [hf]⟩ ?_ ?_
  · rintro i it it' r hi en ⟨h1, h2⟩
    have hi : i.val < x.length + y.length := by simpa [lr] using hi
    have l2 := h2.length
    rw [List.length_cons, List.length_take] at l2
    simp only [levels.level_row_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get row i (by omega) as ⟨u, hu⟩
    have := h.get (i := i.val) (by simp; omega)
    rw [List.getElem_append_right (by omega), ← hu] at this
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hr', show i.val + 1 - l.val = i.val - x.length + 1 by omega, List.take_add_one, List.getElem?_eq_getElem (by omega), ← List.cons_append]
    exact (hl ▸ h2).push this
  · rintro it it' r en ⟨_, h2⟩
    simp only [levels.level_row_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp; omega)] at h2

theorem form_spec {M : ℕ} {c : List (Fin M)} (m l : Usize) (seeds : alloc.vec.Vec Usize) (hm : m.val = M) (hM : M ≤ 128) (hl : l.val ≤ 128)
    (hc : c.Nodup) (hs : nats seeds.val = c.map (·.val)) : levels.Form.new m l seeds ⦃ f => IsForm f l c ⦄ := by
  have := Wide.max
  have ls := nats_len hs
  have lc : c.length ≤ M := by simpa using hc.length_le_card
  unfold levels.Form.new
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity U32 a) 0#u32 (by simp; omega) as ⟨n1, h1⟩
  rw [with_capacity_val, List.nil_append] at h1
  have l0 (v : alloc.vec.Vec U32) (hv : v.val = []) : levels.Form.new_loop0 ⟨0#usize, l⟩ v ⦃ r => Holds r.val (ofFn (lanePt (κ := l))) ⦄ := by
    unfold levels.Form.new_loop0
    refine spec_mono (push_loop _ (fun j r => Is r (-(j : Fq))) _ v hv ?_ ?_) fun r h => holds_ofFn h.1 fun j => h.2 j j.2
    · intro i it it' x hi e hx
      simp only [levels.Form.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with lane_spec i (by omega) as ⟨p, hp⟩
      step as ⟨x', hx'⟩
      exact ⟨p, x', hp, hx', rfl⟩
    · intro it it' x e
      simp [levels.Form.new_loop0.body, e]
  step with l0 _ (with_capacity_val _) as ⟨n2, h2⟩
  have l1 : levels.Form.new_loop1 ⟨0#usize, seeds.len⟩ seeds n1 n2 ⦃ u v => Holds u.val (0 :: c.map helperPt) ∧
      Holds v.val (ofFn (lanePt (κ := l)) ++ c.map helperPt) ⦄ := by
    unfold levels.Form.new_loop1
    refine index_loop _ (fun k (x : alloc.vec.Vec U32 × alloc.vec.Vec U32) => Holds x.1.val (0 :: (c.take k).map helperPt) ∧
      Holds x.2.val (ofFn (lanePt (κ := l)) ++ (c.take k).map helperPt)) _ _ _ _ (by simp) ⟨by rw [h1]; rfl, by simpa using h2⟩ ?_ ?_
    · rintro i it it' ⟨u, v⟩ hi e ⟨g1, g2⟩
      have hi : i.val < c.length := by simpa [ls] using hi
      have lu := g1.length
      have lv := g2.length
      simp only [List.length_cons, List.length_map, List.length_take, List.length_append, List.length_ofFn] at lu lv
      simp only [levels.Form.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with vec_get seeds i (by omega) as ⟨y, hy⟩
      have hy : y.val = (c)[i.val].val := hy ▸ nats_at hs hi
      step with point_spec y (by have := (c)[i.val].2; omega) as ⟨p, hp⟩
      step as ⟨u', hu⟩
      step with vec_get seeds i (by omega) as ⟨z, hz⟩
      have hz : z.val = (c)[i.val].val := hz ▸ nats_at hs hi
      step with point_spec z (by have := (c)[i.val].2; omega) as ⟨p', hp'⟩
      step as ⟨v', hv⟩
      refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only <;> rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
      · rw [hu, ← List.cons_append]; exact g1.push (by rwa [hy] at hp)
      · rw [hv, ← List.append_assoc]; exact g2.push (by rwa [hz] at hp')
    · rintro it it' ⟨u, v⟩ e g
      simp only [levels.Form.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [ls])] at g
  step with l1 as ⟨n3, n4, h3, h4⟩
  let c₁ : List (Option (Fin M)) := none :: c.map some
  let c₂ : List (Fin l ⊕ Fin M) := (List.finRange l).map .inl ++ c.map .inr
  have d₁ : c₁.Nodup := List.nodup_cons.2 ⟨by simp, hc.map (Option.some_injective _)⟩
  have d₂ : c₂.Nodup := List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective, hc.map Sum.inr_injective, by simp⟩
  have l2 (u v : alloc.vec.Vec (alloc.vec.Vec U32)) (hu : u.val = []) (hv : v.val = []) :
      levels.Form.new_loop2 ⟨0#usize, m⟩ l seeds n3 n4 u v ⦃ x y => IsForm ⟨seeds, x, y⟩ l c ⦄ := by
    unfold levels.Form.new_loop2
    refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U32)) =>
      x.1.val.length = k ∧ x.2.val.length = k ∧ ∀ b : Fin M, b.val < k → if b ∈ c then x.1.val[b.val]!.val = [] else
      Weighs x.1.val[b.val]!.val c (fun v st => (Deal.sharePoly c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt b)) ∧
      Weighs x.2.val[b.val]!.val c (fun v st => (Deal.levelPoly l c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt b)))
      _ _ _ _ (by simp) ⟨by simp [hu], by simp [hv], by simp⟩ ?_ ?_
    · rintro i it it' ⟨x, y⟩ hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have iM : i.val < M := hm ▸ hi
      have keep {x' y' : alloc.vec.Vec (alloc.vec.Vec U32)} {r s} (hx : x'.val = x.val ++ [r]) (hy : y'.val = y.val ++ [s])
          (new : if (⟨i.val, iM⟩ : Fin M) ∈ c then r.val = [] else
            Weighs r.val c (fun v st => (Deal.sharePoly c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt ⟨i.val, iM⟩)) ∧
            Weighs s.val c (fun v st => (Deal.levelPoly l c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt ⟨i.val, iM⟩))) :
          x'.val.length = i.val + 1 ∧ y'.val.length = i.val + 1 ∧ ∀ b : Fin M, b.val < i.val + 1 → if b ∈ c then x'.val[b.val]!.val = [] else
            Weighs x'.val[b.val]!.val c (fun v st => (Deal.sharePoly c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt b)) ∧
            Weighs y'.val[b.val]!.val c (fun v st => (Deal.levelPoly l c.toFinset (fun _ => v) (fun a _ => st a) 0).eval (helperPt b)) := by
        refine ⟨by simp [hx, g1], by simp [hy, g2], fun b hb => ?_⟩
        rw [hx, hy]
        by_cases d : b.val < i.val
        · rw [get_left _ _ (by omega), get_left _ _ (by omega)]; exact g3 b d
        · obtain rfl : b = ⟨i.val, iM⟩ := Fin.ext (show b.val = i.val by omega)
          rw [get_right _ _ (by simp [g1]), get_right _ _ (by simp [g2])]
          simpa only [g1, g2, Nat.sub_self, List.getElem!_cons_zero] using new
      simp only [levels.Form.new_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.index_slice_index]
      step with is_seeded_spec (c := c) seeds.deref (by rwa [deref_val]) ⟨i.val, iM⟩ i rfl as ⟨s, hs'⟩
      split
      · rename_i d
        step as ⟨x', hx⟩
        step as ⟨y', hy⟩
        exact ⟨_, rfl, keep hx hy (by rw [if_pos (hs'.1 d)]; rfl)⟩
      · rename_i d
        step with point_spec i (by omega) as ⟨p, hp⟩
        step with weights_one (share_inj (M := M) (by omega)) d₁ (by simp [c₁, GyreHelped.Small]; omega) p n3
          (by simpa [c₁, Function.comp_def] using h3) hp as ⟨u, u1, u2⟩
        step with vec_get u 0#usize (by simp [u1]) as ⟨r, hr⟩
        rw [clone_vec _ fun _ => rfl]
        simp only [bind_tc_ok]
        step as ⟨x', hx⟩
        step with point_spec i (by omega) as ⟨p', hp'⟩
        step with weights_one (level_inj (M := M) (l := l) (by omega) (by omega)) d₂ (by simp [c₂, GyreHelped.Small]; omega) p' n4
          (by simpa [c₂, Function.comp_def, List.ofFn_eq_map] using h4) hp' as ⟨w, w1, w2⟩
        step with vec_get w 0#usize (by simp [w1]) as ⟨r', hr'⟩
        rw [show c₂.map _ = _ from List.map_append] at w2
        step with level_row_spec r'.deref l (by rw [deref_val, hr']; exact w2) (by simp) (by simp [GyreHelped.Small]; omega) as ⟨s', hs''⟩
        step as ⟨y', hy⟩
        refine ⟨_, rfl, keep hx hy ?_⟩
        rw [if_neg fun k => d (hs'.2 k)]
        exact ⟨⟨_, _, by rw [hr]; simp only [c₁, List.map_cons, List.map_map] at u2; exact u2, share_eq d₁ _⟩,
          ⟨_, _, by simp only [List.map_map] at hs''; exact hs'', level_eq d₂ _⟩⟩
    · rintro it it' ⟨x, y⟩ e ⟨g1, g2, g3⟩
      simp only [levels.Form.new_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hs, ⟨g1.trans hm, g2.trans hm⟩, fun b => g3 b (hm ▸ b.2)⟩
  step with l2 _ _ (with_capacity_val _) (with_capacity_val _) as ⟨x, y, h⟩
  exact h

variable [X : Streams] {O : Oracles}
/-- One stream for each seed, each at place k of its values. -/
def Stand {M : ℕ} (l : List X.Stream) (c : List (Fin M)) (F : Fin M → ℕ → Fq) (k : ℕ → ℕ) : Prop :=
  l.length = c.length ∧ ∀ t (h : t < l.length) (h' : t < c.length), Yields X l[t] fun n => F (c)[t] (n + k t)
omit [Wide] in
theorem Stand.push {M : ℕ} {l : List X.Stream} {c : List (Fin M)} {F t s} (ht : t < c.length) (h : Stand l (c.take t) F fun _ => 0)
    (hs : Yields X s fun n => F (c)[t] (n + 0)) : Stand (l ++ [s]) (c.take (t + 1)) F fun _ => 0 := by
  have hl := h.1
  rw [List.length_take] at hl
  refine ⟨by simp; omega, fun u a b => ?_⟩
  by_cases d : u < t
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    have := h.2 u (by omega) (by simp; omega)
    rwa [List.getElem_take] at this
  · obtain rfl : u = t := by simp at a; omega
    rw [List.getElem_append_right (by omega), List.getElem_take]
    simpa using hs
omit [Wide] in
theorem Stand.set {M : ℕ} {l : List X.Stream} {c : List (Fin M)} {F u t s} (ht : t < c.length)
    (h : Stand l c F fun j => if j < t then u + 1 else u) (hs : Yields X s fun n => F (c)[t] (n + (u + 1))) :
    Stand (l.set t s) c F fun j => if j < t + 1 then u + 1 else u := by
  refine ⟨by simpa using h.1, fun j a b => ?_⟩
  rw [List.getElem_set]
  beta_reduce
  by_cases d : t = j
  · subst d; rwa [if_pos rfl, if_pos (Nat.lt_succ_self _)]
  · rw [if_neg d, if_congr (show j < t + 1 ↔ j < t by omega) rfl rfl]
    exact h.2 j (by simpa using a) b
theorem draw_both {M : ℕ} {c : List (Fin M)} {F G u} (h : Usize) (hh : h.val = c.length) (a b : alloc.vec.Vec hash.Stream)
    (s l : alloc.vec.Vec U32) (ha : Stand a.val c F fun _ => u) (hb : Stand b.val c G fun _ => u) (hs : s.val.length = c.length)
    (hl : l.val.length = c.length) : levels.deal_loop2_loop0 ⟨0#usize, h⟩ a b s l ⦃ a' b' s' l' => (Stand a'.val c F fun _ => u + 1) ∧
      (Stand b'.val c G fun _ => u + 1) ∧ Holds s'.val (c.map (F · u)) ∧ Holds l'.val (c.map (G · u)) ⦄ := by
  unfold levels.deal_loop2_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec hash.Stream × alloc.vec.Vec hash.Stream × alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    (Stand x.1.val c F fun j => if j < k then u + 1 else u) ∧ (Stand x.2.1.val c G fun j => if j < k then u + 1 else u) ∧
    (x.2.2.1.val.length = c.length ∧ x.2.2.2.val.length = c.length) ∧
    ∀ t (ht : t < c.length), t < k → Is x.2.2.1.val[t]! (F (c)[t] u) ∧ Is x.2.2.2.val[t]! (G (c)[t] u)) _ _ _ _ (by simp)
    ⟨by simpa using ha, by simpa using hb, ⟨hs, hl⟩, by simp⟩ ?_ ?_
  · rintro t it it' ⟨a, b, s, l⟩ ht e ⟨g1, g2, ⟨g3, g4⟩, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    have := g1.1
    have := g2.1
    simp only [levels.deal_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨o, back, ho, hback⟩
    have st := g1.2 t.val (by omega) (by omega)
    beta_reduce at st
    rw [if_neg (lt_irrefl _), ← ho] at st
    step with Yields.next (f := F (c)[t.val]) st as ⟨y, o', hy, st'⟩
    step as ⟨_, back1, _, hback1⟩
    step as ⟨p, back2, hp, hback2⟩
    have su := g2.2 t.val (by omega) (by omega)
    beta_reduce at su
    rw [if_neg (lt_irrefl _), ← hp] at su
    step with Yields.next (f := G (c)[t.val]) su as ⟨z, p', hz, su'⟩
    step as ⟨_, back3, _, hback3⟩
    refine ⟨_, rfl, ?_, ?_, by simp [hback1, g3], by simp [hback3, g4], fun j hj lt => ?_⟩ <;> dsimp only
    · rw [hback, alloc.vec.Vec.set_val_eq]; exact g1.set (by omega) st'
    · rw [hback2, alloc.vec.Vec.set_val_eq]; exact g2.set (by omega) su'
    · rw [hback1, hback3, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, get_set (by omega), get_set (by omega)]
      split_ifs with d
      · subst d; exact ⟨hy, hz⟩
      · exact g5 j hj (by omega)
  · rintro it it' ⟨a, b, s, l⟩ e ⟨g1, g2, ⟨g3, g4⟩, g5⟩
    simp only [levels.deal_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨g1.1, fun t p p' => ?_⟩, ⟨g2.1, fun t p p' => ?_⟩, holds_iff.2 ⟨by simpa using g3, fun t ht => ?_⟩,
      holds_iff.2 ⟨by simpa using g4, fun t ht => ?_⟩⟩
    · simpa only [if_pos (show t < h.val by omega)] using g1.2 t p p'
    · simpa only [if_pos (show t < h.val by omega)] using g2.2 t p p'
    · rw [List.getElem_map]; exact (g5 t (by simpa using ht) (by simp at ht; omega)).1
    · rw [List.getElem_map]; exact (g5 t (by simpa using ht) (by simp at ht; omega)).2
omit X in
theorem fill_both {M l : ℕ} {c : List (Fin M)} {f : levels.Form} (hf : IsForm f l c) (hc : Small c) (m : Usize) (hm : m.val = M)
    (values : Slice U32) {v} (hv : Holds values.val v) (i : Usize) (hi : i.val < v.length) (small : v.length < 2 ^ 30)
    (points : alloc.vec.Vec (alloc.vec.Vec U32)) (s r : alloc.vec.Vec U32) {F G} (hs : Holds s.val (c.map F)) (hr : Holds r.val (c.map G))
    (P : Fin M → ℕ → Deal.Form → Fq)
    (e1 : ∀ b, (Deal.sharePoly c.toFinset (fun _ => v.getD i.val 0) (fun a _ => F a) 0).eval (helperPt b) = P b i.val .share)
    (e2 : ∀ b, (Deal.levelPoly l c.toFinset (fun _ => v.getD i.val 0) (fun a _ => G a) 0).eval (helperPt b) = P b i.val (.level l))
    (hp : Rows points.val (ofFn fun b => if b ∈ c then [] else inTurn l i.val (P b))) :
    levels.deal_loop2_loop1 ⟨0#usize, m⟩ f.share f.level values points s r i ⦃ o =>
      Rows o.val (ofFn fun b => if b ∈ c then [] else inTurn l (i.val + 1) (P b)) ⦄ := by
  have := Wide.max
  have lv := hv.length
  obtain ⟨l1, l2⟩ := hf.lengths
  unfold levels.deal_loop2_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U32)) => o.val.length = M ∧ ∀ b : Fin M,
    Holds o.val[b.val]!.val (if b ∈ c then [] else inTurn l (if b.val < k then i.val + 1 else i.val) (P b))) _ _ _ _ (by simp)
    ⟨by simpa using hp.length, fun b => by simpa using hp.ofFn_get b⟩ ?_ ?_
  · rintro j it it' o hj e ⟨g1, g2⟩
    have jM : j.val < M := hm ▸ hj
    have row := hf.rows ⟨j.val, jM⟩
    have old := g2 ⟨j.val, jM⟩
    simp only [levels.deal_loop2_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
      alloc.vec.Vec.index_slice_index]
    step with vec_get f.share j (by omega) as ⟨w, hw⟩
    step as ⟨b, hb⟩
    by_cases d : (⟨j.val, jM⟩ : Fin M) ∈ c
    · rw [if_pos d] at row
      rw [if_pos (by rw [hb, hw]; simpa using row)]
      refine (spec_ok _).2 ⟨_, rfl, g1, fun b => ?_⟩
      by_cases k : b ∈ c
      · simpa only [if_pos k] using g2 b
      · have : b.val ≠ j.val := fun q => k (by rwa [show b = ⟨j.val, jM⟩ from Fin.ext q])
        rw [if_congr (show b.val < j.val + 1 ↔ b.val < j.val by omega) rfl rfl]; exact g2 b
    · rw [if_neg d] at row old
      rw [if_neg (lt_irrefl _)] at old
      have lo := old.length
      rw [inTurn_length] at lo
      rw [if_neg (by
        obtain ⟨_, _, h, _⟩ := row.1
        have := h.length
        rw [hb, hw]
        intro k
        simp_all)]
      step as ⟨x, back, hx, hback⟩
      rw [← getElem!_pos] at hx
      step with vec_get f.share j (by omega) as ⟨w1, hw1⟩
      step with slice_get values i (by omega) as ⟨y, hy⟩
      step with at_row_spec w1.deref (by rw [deref_val, hw1]; exact row.1) hc (hy ▸ hv.getD (by omega)) s.deref (by rwa [deref_val]) as ⟨p, hp⟩
      step with alloc.vec.Vec.push_spec x p (by rw [hx]; dsimp only at lo; omega) as ⟨x1, hx1⟩
      have : j.val < (back x1).val.length := by simp [hback, g1, jM]
      step as ⟨x2, back1, hx2, hback1⟩
      step with vec_get f.level j (by omega) as ⟨w2, hw2⟩
      step with slice_get values i (by omega) as ⟨y', hy'⟩
      step with at_row_spec w2.deref (by rw [deref_val, hw2]; exact row.2) hc (hy' ▸ hv.getD (by omega)) r.deref (by rwa [deref_val]) as ⟨p', hp'⟩
      have ex : x2 = x1 := by simp [hx2, hback]
      step with alloc.vec.Vec.push_spec x2 p' (by rw [ex, hx1, hx, List.length_append, List.length_singleton]; dsimp only at lo; omega) as ⟨x3, hx3⟩
      refine ⟨_, rfl, by simp [hback1, hback, g1], fun b => ?_⟩
      rw [hback1, hback, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set, get_set (by omega)]
      by_cases k : b.val = j.val
      · obtain rfl : b = ⟨j.val, jM⟩ := Fin.ext k
        rw [if_pos rfl, if_neg d, if_pos (Nat.lt_succ_self _), inTurn_succ, hx3, ex, hx1, hx]
        exact (old.push (e1 _ ▸ hp)).push (e2 _ ▸ hp')
      · rw [if_neg k, if_congr (show b.val < j.val + 1 ↔ b.val < j.val by omega) rfl rfl]; exact g2 b
  · rintro it it' o e ⟨g1, g2⟩
    simp only [levels.deal_loop2_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rows_ofFn g1 fun b => by simpa only [if_pos (show b.val < m.val from hm ▸ b.2)] using g2 b⟩

theorem deal_spec (hX : Draws X O) {M l : ℕ} {c : List (Fin M)} {f : levels.Form} (hf : IsForm f l c) (hc : c.Nodup) (hM : M ≤ 128)
    (keys : Slice (Array U8 32#usize)) {key} (hk : Strings keys.val (ofFn key)) (run : Array U8 64#usize) (a : Usize) (ha : a.val < 2 ^ 32)
    (values : Slice U32) {v} (hv : Holds values.val v) (small : v.length < 2 ^ 30) :
    levels.deal f keys run a values ⦃ d => Rows d.points.val (ofFn fun b : Fin M => if b ∈ c then [] else inTurn l v.length fun u g =>
      (Deal.formPoly c.toFinset (v.getD · 0) (fun j => formStream O (key j) (bytes run.val) a j) u g).eval (helperPt b)) ⦄ := by
  have := Wide.max
  have lv := hv.length
  have ls := nats_len hf.seeds
  have lc : c.length ≤ M := by simpa using hc.length_le_card
  obtain ⟨l1, l2⟩ := hf.lengths
  obtain ⟨k1, k2⟩ := strings_at hk
  generalize hst : (fun j : Fin M => formStream O (key j) (bytes run.val) a j) = st
  unfold levels.deal
  have l0 (x y : alloc.vec.Vec hash.Stream) (hx : x.val = []) (hy : y.val = []) : levels.deal_loop0 ⟨0#usize, f.seeds.len⟩ f.seeds keys run a x y
      ⦃ x y => (Stand x.val c (fun j n => st j (Deal.place .share n)) fun _ => 0) ∧
        Stand y.val c (fun j n => st j (Deal.place (.level l) n)) fun _ => 0 ⦄ := by
    unfold levels.deal_loop0
    refine index_loop _ (fun k (z : alloc.vec.Vec hash.Stream × alloc.vec.Vec hash.Stream) =>
      (Stand z.1.val (c.take k) (fun j n => st j (Deal.place .share n)) fun _ => 0) ∧
        Stand z.2.val (c.take k) (fun j n => st j (Deal.place (.level l) n)) fun _ => 0) _ _ _ _ (by simp)
      ⟨⟨by simp [hx], by simp⟩, by simp [hy], by simp⟩ ?_ ?_
    · rintro t it it' ⟨x, y⟩ ht e ⟨g1, g2⟩
      have ht : t.val < c.length := by simpa [ls] using ht
      have := g1.1
      have := g2.1
      simp only [List.length_take] at *
      simp only [levels.deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with vec_get f.seeds t (by omega) as ⟨j, hj⟩
      have hj : j.val = (c)[t.val].val := hj ▸ nats_at hf.seeds ht
      have := (c)[t.val].2
      step with slice_get keys j (by omega) as ⟨k, hk⟩
      step with stream_spec hX k run a j ha (by omega) .Share l as ⟨s, hs⟩
      step as ⟨x', hx'⟩
      step with slice_get keys j (by omega) as ⟨k', hk'⟩
      step with stream_spec hX k' run a j ha (by omega) .Level l as ⟨s', hs'⟩
      step as ⟨y', hy'⟩
      rw [hk, hj, k2] at hs
      rw [hk', hj, k2] at hs'
      exact ⟨_, rfl, hx' ▸ g1.push ht (hst ▸ hs), hy' ▸ g2.push ht (hst ▸ hs')⟩
    · rintro it it' ⟨x, y⟩ e g
      simp only [levels.deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [ls])] at g
  step with l0 _ _ (with_capacity_val _) (with_capacity_val _) as ⟨x, y, hx, hy⟩
  have l1' (p : alloc.vec.Vec (alloc.vec.Vec U32)) (hp : p.val = []) : levels.deal_loop1 ⟨0#usize, f.share.len⟩ f.share values p ⦃ r =>
      r.val.length = M ∧ ∀ j < M, r.val[j]!.val = [] ⦄ := by
    unfold levels.deal_loop1
    refine spec_mono (push_loop _ (fun _ (r : alloc.vec.Vec U32) => r.val = []) _ p hp ?_ ?_) fun r h => by simpa [l1] using h
    · intro i it it' z hi e hz
      have hi : i.val < M := by simpa [l1] using hi
      simp only [levels.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with vec_get f.share i (by omega) as ⟨w, hw⟩
      step as ⟨b, hb⟩
      split
      · step as ⟨z', hz'⟩
        exact ⟨_, z', rfl, hz', rfl⟩
      · step as ⟨n, hn⟩
        step as ⟨z', hz'⟩
        exact ⟨_, z', rfl, hz', rfl⟩
    · intro it it' z e
      simp [levels.deal_loop1.body, e]
  step with l1' _ (with_capacity_val _) as ⟨p, p1, p2⟩
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  generalize hP : (fun (b : Fin M) u g => (Deal.formPoly c.toFinset (v.getD · 0) st u g).eval (helperPt b)) = P
  have l2' : levels.deal_loop2 ⟨0#usize, values.len⟩ f.share f.level values f.share.len f.seeds.len x y p s r ⦃ o _ _ =>
      Rows o.val (ofFn fun b => if b ∈ c then [] else inTurn l v.length (P b)) ⦄ := by
    unfold levels.deal_loop2
    refine index_loop _ (fun k (z : alloc.vec.Vec hash.Stream × alloc.vec.Vec hash.Stream × alloc.vec.Vec (alloc.vec.Vec U32) ×
        alloc.vec.Vec U32 × alloc.vec.Vec U32) => (Stand z.1.val c (fun j n => st j (Deal.place .share n)) fun _ => k) ∧
      (Stand z.2.1.val c (fun j n => st j (Deal.place (.level l) n)) fun _ => k) ∧
      Rows z.2.2.1.val (ofFn fun b => if b ∈ c then [] else inTurn l k (P b)) ∧ z.2.2.2.1.val.length = c.length ∧
      z.2.2.2.2.val.length = c.length) _ _ _ _ (by simp)
      ⟨hx, hy, rows_ofFn p1 fun b => by rw [p2 b b.2]; simp [inTurn, Holds, nats], by simp [hs, ls], by simp [hr, ls]⟩ ?_ ?_
    · rintro i it it' ⟨x, y, p, s, r⟩ hi e ⟨g1, g2, g3, g4, g5⟩
      have hi : i.val < v.length := by simpa [lv] using hi
      simp only [levels.deal_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with draw_both f.seeds.len (by simpa using ls) x y s r g1 g2 g4 g5 as ⟨x', y', s', r', f1, f2, f3, f4⟩
      step with fill_both hf (by unfold GyreHelped.Small; omega) f.share.len (by simpa using l1) values hv i hi small p s' r' f3 f4 P
        (fun b => hP ▸ rfl) (fun b => hP ▸ rfl) g3 as ⟨p', hp'⟩
      exact ⟨_, rfl, f1, f2, hp', by simpa using f3.length, by simpa using f4.length⟩
    · rintro it it' ⟨x, y, p, s, r⟩ e g
      simp only [levels.deal_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have := g.2.2.1
      rwa [show values.len.val = v.length by simpa using lv] at this
  step with l2' as ⟨o, s', r', ho⟩
  simp only [wipe_list (d := 0#u32) (inst := zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => rfl), bind_tc_ok]
  subst hP
  exact (spec_ok _).2 ho

omit X in
theorem dealsForms : DealsForms := fun X O hX run a ha => ⟨fun m h holder helps hm hh hj => seeded_spec m h a holder helps hm hh ha hj,
  fun m l h start seeds keys key values v hm hh _ hl hs hk hv small => by
    have nd : (cycle m start h).Nodup := cycle_nodup (by omega) hh.le
    step with form_spec m l seeds rfl hm hl nd hs as ⟨f, hf⟩
    refine spec_mono (deal_spec hX hf nd hm keys hk run a ha values hv small) fun d hd => ?_
    simp only [cycle_toFinset hh.le, mem_cycle hh.le] at hd
    exact hd,
  fun key b hb => ⟨fun what l => stream_spec hX key run a b ha hb what l, fun what l values _ plus hv => pad_spec hX key run a b ha hb what l values plus hv,
    fun n l hn => from_streams_spec hX key run a b ha hb n l hn⟩⟩
end Refine.GyreHelpedBatch.Forms
