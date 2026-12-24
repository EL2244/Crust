import Aggregate.Circuit.Proof.Fidelity.OpenGrp
import Aggregate.Circuit.Proof.Fidelity.OpenSets
open Aggregate.Iop.Fields

open Classical
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

local notation "val" => Walk.val

theorem vals_of_map {a b : List (Lc R)} (h : a.map (val φ σ) = b.map (val φ σ)) :
    a.length = b.length ∧ vals φ σ a = vals φ σ b := by
  refine ⟨by simpa using congrArg List.length h, funext fun i => ?_⟩
  have e : ∀ l : List (Lc R), vals φ σ l i = (l.map (val φ σ)).getD i 0 := fun l => by
    rw [← V.val_nil φ (σ := σ), List.getD_map]; rfl
  rw [e, e, h]

noncomputable def ys (φ : R →ₐ[K] E4) (σ : ℕ → K) (d : Drawn R) : List E4 := (d.ms.map (tv φ σ)).map (·.2.2)

variable (φ σ) in
def FixedOk (t : Tape R) (g0 g1 : Red R) (f : Fixed R) : Prop :=
  (ys φ σ t.b0.d).reverse = f.r0.map (val φ σ) ∧ (ys φ σ t.b1.d).reverse = f.r1.map (val φ σ) ∧
    (ys φ σ t.b2).reverse = f.r2.map (val φ σ) ∧ f.col0.map (val φ σ) = g0.col.map (val φ σ) ∧
    f.col1.map (val φ σ) = g1.col.map (val φ σ)

theorem spec_fixed (t : Tape R) (g0 g1 : Red R) : Spec X σ (fixed X.O t g0 g1) (FixedOk φ σ t g0 g1) := by
  refine (spec_each _ _ _ fun a _ => V.fix φ a).bind fun tab => .pure fun _ h => ?_
  have hm : ∀ {l r : List (Lc R)}, List.Forall₂ (fun a w => val φ σ w = val φ σ a) l r →
      r.map (val φ σ) = l.map (val φ σ) := fun h => by
    induction h with
    | nil => rfl
    | cons a _ ih => simp [a, ih]
  have e : tab.map (val φ σ) = ys φ σ t.b0.d ++ (ys φ σ t.b1.d ++ (ys φ σ t.b2 ++
      (g0.col.map (val φ σ) ++ g1.col.map (val φ σ)))) := by
    rw [hm h]; simp [ys, tv, Function.comp_def]
  have l : ∀ d : Drawn R, (ys φ σ d).length = d.ms.length := fun d => by simp [ys]
  simp only [FixedOk, List.map_reverse, List.map_take, List.map_drop, e, List.take_left' (l _),
    List.drop_left' (l _), List.take_left' (List.length_map _), List.drop_left' (List.length_map _),
    and_self]

variable (φ σ) in
structure ScalesOk (f : Fixed R) (fin : List (Lc R)) (k : Scales R) : Prop where
  lo0 : LowOk φ σ f.col0 (k.los.getD 0 [])
  loA : LowOk φ σ f.r0 (k.los.getD 1 [])
  lo1 : LowOk φ σ f.col1 (k.los.getD 2 [])
  loB : LowOk φ σ f.r1 (k.los.getD 3 [])
  gv : val φ σ k.gv = Open.ext f.r2.length (vals φ σ fin) (vals φ σ f.r2)
  len : k.q.length = f.pt.length
  q : ∀ b < f.pt.length, vals φ σ f.pt b ≠ 0 ∧ vals φ σ f.pt b * vals φ σ k.q b = 1 + vals φ σ f.pt b
  igv : val φ σ k.gv ≠ 0 ∧ val φ σ k.igv * val φ σ k.gv = 1
  top : val φ σ f.top ≠ 0 ∧ val φ σ f.top ≠ 1 ∧ val φ σ f.top * val φ σ k.x = 1 + val φ σ f.top
  d : val φ σ k.d = val φ σ k.gv * val φ σ k.x
  id : val φ σ k.id * (val φ σ k.gv * val φ σ k.x) = 1

theorem spec_scales (HR : RoundClaims X σ) (f : Fixed R) (fin : List (Lc R)) :
    Spec X σ (scales X.O f fin) (ScalesOk φ σ f fin) := by
  refine (spec_each _ _ _ fun r _ => spec_low φ r).bind fun los =>
    (spec_scope (spec_fold φ HR _ _ _)).bind fun gv =>
    (V.eachAt _ (fun p c => val φ σ p ≠ 0 ∧ val φ σ p * val φ σ c = 1 + val φ σ p) _ fun p _ =>
      (V.inv φ p).bind fun i => .pure fun h1 h => ⟨h.1, ?_⟩).bind fun q =>
    (V.inv φ _).bind fun igv => (V.inv φ _).bind fun i => (V.inv φ _).bind fun ix =>
    (V.mul φ _ _).bind fun d => (V.mul φ _ _).bind fun id =>
      .pure fun h1 hid hd hix hi higv hq hgv hl => ?_
  · rw [V.val_compl φ h1, h.2, mul_add, mul_inv_cancel₀ h.1]; ring
  rcases hl with _ | ⟨l0, _ | ⟨lA, _ | ⟨l1, _ | ⟨lB, _ | ⟨lC, _ | _⟩⟩⟩⟩⟩
  have two := V.two φ X
  have hx : val φ σ f.top * val φ σ (compl X.O i) = 1 + val φ σ f.top := by
    rw [V.val_compl φ h1, hi.2, mul_add, mul_inv_cancel₀ hi.1]; ring
  refine ⟨l0, lA, l1, lB, hgv.2 lC, hq.1, fun b hb => ?_, ⟨higv.1, ?_⟩, ⟨hi.1, fun e => hix.1 ?_, hx⟩, hd, ?_⟩
  · rw [V.vals_getElem φ hb, V.vals_getElem φ (hq.1 ▸ hb)]; exact hq.2 b hb _
  · rw [higv.2, inv_mul_cancel₀ higv.1]
  · rw [e] at hx; linear_combination hx + two
  · rw [hid, higv.2, hix.2]
    have := higv.1; have := hix.1
    field_simp

theorem spec_sampled (b : Commit R) (own : List (Lc R)) (d u : Lc R) :
    Spec X σ (sampled X.O b own d u) fun a => own ≠ [] → val φ σ a = (val φ σ d * (val φ σ u * val φ σ b.d.gamma +
      ∏ i ∈ range own.length, (vals φ σ own i + val φ σ b.z ^ 2 ^ (own.length - 1 - i))) + val φ σ b.v) *
        val φ σ b.d.gamma :=
  (V.mul φ _ _).bind fun _ => (spec_sample φ _ _).bind fun _ => (V.mul φ _ _).bind fun _ =>
    (V.mul φ _ _).mono fun _ _ h h3 h2 h1 ho => by rw [h, V.val_add, h3, V.val_add, h1, h2 ho]

theorem spec_claims (ms : List (Lc R × Lc R × Lc R)) (t x : Lc R) : Spec X σ (claims X.O ms t x) fun c =>
    val φ σ c = after (ms.map (tv φ σ)) (val φ σ t + val φ σ x) := by
  rw [claims, ← V.val_add (X := X)]
  generalize add X.O t x = a
  induction ms generalizing a with
  | nil => exact .pure fun _ => rfl
  | cons m ms ih =>
    refine Spec.bind (spec_flush.bind fun _ => (V.nextClaim φ a m.1 m.2.1 m.2.2).mono fun _ _ h _ => h)
      fun b => (ih b).mono fun _ _ h hb => ?_
    rw [h, hb]; rfl

variable (X σ) in
def Done (salt : ℕ → Lc R) (s : QuerySet R) (c : Open.Code) (q₀ : ℕ) (fld : ℕ → ℕ) (qs : List (Qv R)) : Prop :=
  qs.length = c.queries ∧ ∀ j < c.queries, c.pos j (fld (q₀ + j)) < 2 ^ s.depth ∧
    spelled σ (qs.getD j {}).bits = c.pos j (fld (q₀ + j)) ∧ ∀ i : Fin s.trees.length,
      (rowAt σ qs i j).length = s.trees[i].wd ∧
        Opens X (fun l => vk σ (salt l)) (vk σ s.tag) s.dl s.dn s.steps (s.trees[i].cap.map (List.map (vk σ)))
          (c.pos j (fld (q₀ + j))) (rowAt σ qs i j) (((qs.getD j {}).kids.getD i []).map (List.map (vk σ)))

noncomputable def summed (c : Open.Code) (q₀ : ℕ) (fld : ℕ → ℕ) (g u : E4) (q y : ℕ → E4) : E4 :=
  (List.range c.queries).foldl (fun a j => g * a +
    (∏ b ∈ range c.n, (q b + algebraMap K E4 (cm (c.pos j (fld (q₀ + j)) >>> b))) + y j)) u

theorem summed_congr {c : Open.Code} {q₀ fld g u q} {y y' : ℕ → E4} (h : ∀ j < c.queries, y j = y' j) :
    summed c q₀ fld g u q y = summed c q₀ fld g u q y' :=
  List.foldl_ext _ _ _ fun a j hj => by rw [h j (List.mem_range.1 hj)]

theorem Checked.done {salt} {s : QuerySet R} {c q g u y r xs} (h : Checked X φ σ salt s c q g u y r xs)
    {q₀ fld} (hx : ∀ j < c.queries, xs j = c.pos j (fld (q₀ + j))) :
    Done X σ salt s c q₀ fld r.2.2 ∧ val φ σ r.1 = summed c q₀ fld g u (vals φ σ q) y := by
  obtain ⟨-, h2, h3, h4⟩ := h
  refine ⟨⟨h2, fun j hj => ?_⟩, h4.trans (List.foldl_ext _ _ _ fun a j hj => by
    rw [hx j (List.mem_range.1 hj)])⟩
  obtain ⟨a, b, -, d⟩ := h3 j hj
  rw [← hx j hj]
  exact ⟨a, b, fun i => ⟨(d i).1, (d i).2 ⟨_, hx j hj⟩⟩⟩

variable (X φ σ) in
noncomputable def added (s : QuerySet R) (lo hi : List (Lc R)) (qs : List (Qv R)) (j : ℕ) : E4 :=
  ∑ i : Fin s.trees.length, φ (rowSum X σ s.words s.trees[i] lo hi (rowAt σ qs i j))

def Coded (s : QuerySet R) (c : Open.Code) : Prop :=
  s.n = c.n ∧ s.depth = c.n + c.rate ∧ s.fam = c.queries.bitIndices.reverse ∧ c.n + c.rate ≤ 32

theorem free_length (d q : ℕ) : (freeBits d q.bitIndices.reverse).length = q ∧
    (fixedBits d q.bitIndices.reverse).length = q := by
  simp only [freeBits, fixedBits, List.length_map, strata_count, and_self]

theorem spec_oneSet (L : Laws X lb) (HP : PathClaims X σ) (HI : IndexClaims X σ) (HQ : QueryClaim X σ)
    (salt) (S : Sched) (hb : ∀ x < 2 ^ 32, omega X S.basis x = cm x) (s : QuerySet R)
    (c : Open.Code) (hc : Coded s c) (loose : Bool) (i : Lc R) (r lo q : List (Lc R)) (d : Drawn R) :
    Spec X σ (oneSet X.O salt S s loose i r lo q d) fun o => ∃ hi, HighOk φ σ loose i r hi ∧
      Done X σ salt s c 0 (fldOf X σ d.words c.queries) o.2 ∧ val φ σ o.1 = summed c 0
        (fldOf X σ d.words c.queries) (val φ σ d.gamma) 0 (vals φ σ q) (added X φ σ s lo hi o.2) := by
  refine spec_flush.bind fun _ => (spec_high (φ := φ) _ _ _).bind fun hi =>
    (spec_checked (φ := φ) HQ HP salt hb s c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 lo hi q _ _).bind fun o =>
    spec_flush.bind fun _ => (HI.bindIndex _ _ _ _).bind fun _ => .pure fun _ hB _ ⟨xs, h⟩ hh _ =>
      ⟨hi, hh, ?_⟩
  have := h.done (q₀ := 0) (fld := fldOf X σ d.words c.queries) fun j hj => by
    rw [zero_add, ← h.1]
    exact pos_of_bound L hB (fun q hq => (h.2.2.1 q (h.1 ▸ hq)).2.2.1) c hj (h.1 ▸ hj)
      (by simp [hc.2.1, hc.2.2.1]) (by simp [hc.2.1, hc.2.2.1])
  rw [V.val_nil] at this
  exact this

theorem spec_twoSets (L : Laws X lb) (HP : PathClaims X σ) (HI : IndexClaims X σ) (HQ : QueryClaim X σ)
    (salt) (S : Sched) (hb : ∀ x < 2 ^ 32, omega X S.basis x = cm x) (s s' : QuerySet R)
    (c c' : Open.Code) (hc : Coded s c) (hc' : Coded s' c') (f : Fixed R) (k : Scales R) (d : Drawn R) :
    Spec X σ (twoSets X.O salt S s s' f k d) fun o => ∃ hi hi', HighOk φ σ false k.id f.r0 hi ∧
      HighOk φ σ S.g1.loose k.igv f.col1 hi' ∧
      let fld := fldOf X σ d.words (c.queries + c'.queries)
      Done X σ salt s c 0 fld o.2.1 ∧ Done X σ salt s' c' c.queries fld o.2.2 ∧
      val φ σ o.1 = summed c' c.queries fld (val φ σ d.gamma) (summed c 0 fld (val φ σ d.gamma) 0
        (vals φ σ k.q) (added X φ σ s (k.los.getD 1 []) hi o.2.1) * val φ σ k.x) (vals φ σ k.q)
        (added X φ σ s' (k.los.getD 2 []) hi' o.2.2) := by
  refine spec_flush.bind fun _ => (spec_high (φ := φ) _ _ _).bind fun hi =>
    (spec_checked (φ := φ) HQ HP salt hb s c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 _ hi _ _ _).bind fun o =>
    spec_flush.bind fun _ => (spec_high (φ := φ) _ _ _).bind fun hi' => (V.mul φ _ _).bind fun u =>
    (spec_checked (φ := φ) HQ HP salt hb s' c' hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2 _ hi' _ _ _).bind fun o' =>
    spec_flush.bind fun _ => (HI.bindIndex _ _ _ _).bind fun _ =>
      .pure fun _ hB _ ⟨xs', h'⟩ hu hh' _ ⟨xs, h⟩ hh _ => ⟨hi, hi', hh, hh', ?_⟩
  intro fld
  have hl : (o.2.1 ++ o'.2.1).length = c.queries + c'.queries := by rw [List.length_append, h.1, h'.1]
  have hF : ∀ q < (o.2.1 ++ o'.2.1).length, Fields X σ ((o.2.1 ++ o'.2.1).getD q [])
      (if q < c.queries then xs q else xs' (q - c.queries)) := fun q hq => by
    split_ifs with h0
    · rw [List.getD_append _ _ _ _ (h.1 ▸ h0)]; exact (h.2.2.1 q h0).2.2.1
    · rw [List.getD_append_right _ _ _ _ (by rw [h.1]; omega), h.1]
      exact (h'.2.2.1 _ (by omega)).2.2.1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc.2.1, hc.2.2.1, hc'.2.1,
    hc'.2.2.1] at hB
  have a := h.done (q₀ := 0) (fld := fld) fun j hj => by
    have := pos_of_bound L hB hF c hj (q := j) (by omega)
      (List.getD_append _ _ _ _ ((free_length _ _).1.symm ▸ hj))
      (List.getD_append _ _ _ _ ((free_length _ _).2.symm ▸ hj))
    rw [if_pos hj, hl] at this
    rwa [zero_add]
  have b := h'.done (q₀ := c.queries) (fld := fld) fun j hj => by
    have := pos_of_bound L hB hF c' hj (q := c.queries + j) (by omega)
      (by rw [List.getD_append_right _ _ _ _ (by rw [(free_length _ _).1]; omega), (free_length _ _).1]; simp)
      (by rw [List.getD_append_right _ _ _ _ (by rw [(free_length _ _).2]; omega), (free_length _ _).2]; simp)
    rwa [if_neg (by omega), hl, Nat.add_sub_cancel_left] at this
  refine ⟨a.1, b.1, ?_⟩
  rw [b.2, hu, a.2, V.val_nil]; rfl

end Aggregate.Iop.Fidelity.Opening
