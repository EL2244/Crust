import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Proof.Batch.Timing
import Refine.MoulinHelped.Proof.Engine.Assign
import Refine.MoulinHelped.Proof.Engine.Relations
import Refine.MoulinHelped.Proof.Points
import Rust.MoulinMajority.Funs.Engine
import MoulinHelped.Proof.Packed.Base
open Refine.Moulin Moulin MoulinHelped
/-! # The engine while a program writes its claims -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
variable {G : Setup}

/-- The code's sizes are those of the plan. -/
structure SizesAre (s : engine.Sizes) (P : Plan) : Prop where
  (signs : s.signs.val = P.signs) (masks : s.masks.val = P.masks) (kept : nats s.kept.val = [P.kept, P.keptModQ])
  (first : s.first.val = P.firstKeptMask) (products : s.products.val = P.products)
/-- The party multiplies: it is a dealer, and no follower. -/
def Deals (role : Role) (t : MoulinHelped.Task G) (i : Party G) : Prop := role ≠ .follower ∧ i ∈ t.dealers
/-- A party's points of the dealt values mod P. -/
def ptsOf (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (b : Bool) (n : ℕ) : Fp := (t.plan.points t i o b n).1
theorem held_eq (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) : t.plan.eval t i o = fun x : Affine => x (ptsOf t i o) := rfl
theorem points_congr (P : Plan) (t : MoulinHelped.Task G) (i : Party G) {o o' : PartyState G} (hk : o'.streams = o.streams) (hh : o'.received = o.received) :
    P.points t i o' = P.points t i o := by
  obtain ⟨k, h, d⟩ := o; obtain ⟨k', h', d'⟩ := o'; cases hk; cases hh; rfl
/-- The claims l as the relations hold them. The code adds μ j to the mask of claim j and to its linear part. -/
def pendOf (l : List (Relation Affine)) (a : Bool → ℕ) (μ : ℕ → Affine) : List Pending :=
  (List.range l.length).map fun j => ⟨(l.getD j ⟨[], 0, none⟩).pairs, (l.getD j ⟨[], 0, none⟩).v + μ j, maskAt l a j + μ j⟩
/-- The engine holds the points of both deals. -/
structure Dealt (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) : Prop where
  sizes : SizesAre e.sizes t.plan
  some : 0 < (t.plan.count t false).1 ∧ (t.plan.count t false).1 ≤ 2 ^ 22 ∧ 0 < (t.plan.count t true).1 ∧ (t.plan.count t true).1 ≤ 2 ^ 22
  plain : if Deals role t i then HoldsBoth (e.work.plain, e.plain_q) (t.plan.count t false) (t.plan.points t i o false)
    else (show alloc.vec.Vec U64 from e.work.plain).val = [] ∧ (show alloc.vec.Vec U32 from e.plain_q).val = []
  kept : if role ≠ .follower then HoldsBoth e.kept (t.plan.count t true) (t.plan.points t i o true)
    else (show alloc.vec.Vec U64 from e.kept.1).val = [] ∧ (show alloc.vec.Vec U32 from e.kept.2).val = []
  claim : e.claim = none
/-- The claims seen have opened. In this round, whose masks start at a, a dealer has written the claims l and the products
cur of the next one. sent says that the round's sum has left. -/
structure EngineAt (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (seen : List OpenedRelation) (a : Bool → ℕ)
    (l : List (Relation Affine)) (μ : ℕ → Affine) (cur : List (Affine × Affine)) (sent : Bool) : Prop extends Dealt role e t i o where
  few : seen.length ≤ 2 ^ 22
  writing : Deals role t i → Writing e.work.relations (ptsOf t i o) seen (pendOf l a μ) cur sent ∧
    e.work.next.val = a false + masksIn false l ∧ e.next_kept.val = a true + masksIn true l
  idle : ¬ Deals role t i → (show alloc.vec.Vec U64 from e.work.relations.waiting).val = []

variable {role : Role} {e : engine.Engine} {t : MoulinHelped.Task G} {i : Party G} {o o' : PartyState G} {seen : List OpenedRelation} {a : Bool → ℕ}
  {l : List (Relation Affine)} {μ : ℕ → Affine} {cur : List (Affine × Affine)} {sent : Bool}
theorem Dealt.congr (h : Dealt role e t i o) (hk : o'.streams = o.streams) (hh : o'.received = o.received) : Dealt role e t i o' :=
  ⟨h.sizes, h.some, by rw [points_congr _ t i hk hh]; exact h.plain, by rw [points_congr _ t i hk hh]; exact h.kept, h.claim⟩
theorem EngineAt.congr (h : EngineAt role e t i o seen a l μ cur sent) (hk : o'.streams = o.streams) (hh : o'.received = o.received) :
    EngineAt role e t i o' seen a l μ cur sent :=
  ⟨h.toDealt.congr hk hh, h.few, by
    have : ptsOf t i o' = ptsOf t i o := by unfold ptsOf; rw [points_congr _ t i hk hh]
    rw [this]; exact h.writing, h.idle⟩
/-- A party that does not multiply stands at any claims. -/
theorem EngineAt.idly (h : EngineAt role e t i o seen a l μ cur sent) (hd : ¬ Deals role t i) (l' μ' cur' sent') :
    EngineAt role e t i o seen a l' μ' cur' sent' := ⟨h.toDealt, h.few, fun d => absurd d hd, h.idle⟩
/-- Before the first claim of a round, μ is free. -/
theorem EngineAt.fresh (h : EngineAt role e t i o seen a [] μ cur sent) (μ') : EngineAt role e t i o seen a [] μ' cur sent :=
  ⟨h.toDealt, h.few, h.writing, h.idle⟩
theorem Dealt.plainP (h : Dealt role e t i o) (hd : Deals role t i) :
    Fps (show alloc.vec.Vec U64 from e.work.plain).val (t.plan.count t false).1 (ptsOf t i o false) := by
  have := h.plain; rw [if_pos hd] at this; exact this.1.fps
theorem Dealt.keptP (h : Dealt role e t i o) (hr : role ≠ .follower) :
    Fps (show alloc.vec.Vec U64 from e.kept.1).val (t.plan.count t true).1 (ptsOf t i o true) := by
  have := h.kept; rw [if_pos hr] at this; exact this.1.fps
theorem Dealt.keptQ (h : Dealt role e t i o) (hr : role ≠ .follower) :
    HoldsQ (show alloc.vec.Vec U32 from e.kept.2).val (t.plan.count t true).2 (t.plan.points t i o true) := by
  have := h.kept; rw [if_pos hr] at this; exact this.2
theorem Dealt.kept_nil (h : Dealt .follower e t i o) :
    (show alloc.vec.Vec U64 from e.kept.1).val = [] ∧ (show alloc.vec.Vec U32 from e.kept.2).val = [] := by
  have := h.kept; rwa [if_neg (by simp)] at this
theorem Dealt.deals_in (h : Dealt role e t i o) : engine.Engine.deals_in e ⦃ b => b = decide (Deals role t i) ⦄ := by
  unfold engine.Engine.deals_in
  simp only [secret_deref, bind_tc_ok]
  step as ⟨b, hb⟩
  by_cases d : Deals role t i
  · have l := (h.plainP d).1; have := h.some.1
    have : b = false := by rw [hb]; exact List.isEmpty_eq_false_iff.2 (List.ne_nil_of_length_pos (by rw [l]; exact this))
    simp [this, d]
  · have := h.plain; rw [if_neg d] at this
    have : b = true := by rw [hb]; exact List.isEmpty_iff.2 this.1
    simp [this, d]

theorem maskAt_snoc (l : List (Relation Affine)) (c : Relation Affine) (a : Bool → ℕ) {j : ℕ} (h : j < l.length) : maskAt (l ++ [c]) a j = maskAt l a j := by
  rw [maskAt, assign_append, List.getD_append _ _ _ _ (by rw [assign_length]; exact h), maskAt]
theorem maskAt_last (l : List (Relation Affine)) (c : Relation Affine) (a : Bool → ℕ) :
    maskAt (l ++ [c]) a l.length = c.mask.elim 0 fun b => cell b (a b + masksIn b l) := by
  rw [maskAt_eq _ _ (by simp)]; simp
theorem pendOf_snoc (l : List (Relation Affine)) (c : Relation Affine) (a : Bool → ℕ) (μ : ℕ → Affine) : pendOf (l ++ [c]) a μ =
    pendOf l a μ ++ [⟨c.pairs, c.v + μ l.length, (c.mask.elim 0 fun b => cell b (a b + masksIn b l)) + μ l.length⟩] := by
  rw [pendOf, List.length_append, List.length_singleton, List.range_succ, List.map_append, pendOf, List.map_singleton, maskAt_last]
  congr 1
  · exact List.map_congr_left fun j hj => by
      rw [maskAt_snoc l c a (List.mem_range.1 hj), List.getD_append _ _ _ _ (List.mem_range.1 hj)]
  · simp
theorem pendOf_length (l : List (Relation Affine)) (a : Bool → ℕ) (μ : ℕ → Affine) : (pendOf l a μ).length = l.length := by simp [pendOf]
theorem sum_small {l : List ℕ} (h : ∀ x ∈ l, x < 256) : l.sum ≤ 255 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => have := h x (by simp); have := ih fun y hy => h y (by simp [hy]); simp; omega
theorem room_of {r pts seen wait cur sent} (h : Writing r pts seen wait cur sent) (hs : seen.length + wait.length ≤ 2 ^ 23) :
    (Eng.pairsOf seen wait ++ cur).length + seen.length + wait.length + 1 < 2 ^ 32 := by
  have p : ∀ x ∈ seen.map (·.1.1.length) ++ wait.map (·.pairs.length), x < 256 := by
    rw [← h.products]; intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds
  have := sum_small p; have := h.short
  simp only [Eng.pairsOf, List.length_append, List.length_flatMap, List.sum_append, List.length_map] at *
  omega
theorem masksIn_snoc (b : Bool) (l : List (Relation Affine)) (c : Relation Affine) : masksIn b (l ++ [c]) = masksIn b l + if c.mask = some b then 1 else 0 := by
  rw [masksIn_append]; simp [masksIn, List.countP_cons]

namespace EngineAt
variable (hd : Deals role t i) (h : EngineAt role e t i o seen a l μ cur false) (hl : l.length < 2 ^ 22)
include hd h hl
theorem product {x y : U64} {X Y : Affine} (hc : cur.length < 255) (hx : Fp1 x (X (ptsOf t i o))) (hy : Fp1 y (Y (ptsOf t i o))) :
    relations.Relations.product e.work.relations x y ⦃ r =>
      EngineAt role { e with work := { e.work with relations := r } } t i o seen a l μ (cur ++ [(X, Y)]) false ⦄ := by
  obtain ⟨w, n1, n2⟩ := h.writing hd
  have := h.few
  exact spec_mono (product_spec w hx hy hc (room_of w (by rw [pendOf_length]; omega))) fun r hr =>
    ⟨⟨h.sizes, h.some, h.plain, h.kept, h.claim⟩, h.few, fun _ => ⟨hr, n1, n2⟩, fun d => absurd hd d⟩
/-- A relation that opens with no mask of the model. The code's mask is μ. -/
theorem close {v m : U64} {V : Affine} (hv : Fp1 v ((V + μ l.length) (ptsOf t i o))) (hm : Fp1 m (μ l.length (ptsOf t i o))) :
    relations.Relations.close e.work.relations v m ⦃ r =>
      EngineAt role { e with work := { e.work with relations := r } } t i o seen a (l ++ [⟨cur, V, none⟩]) μ [] false ⦄ := by
  obtain ⟨w, n1, n2⟩ := h.writing hd
  have := h.few
  refine spec_mono (close_spec w (mh := 0 + μ l.length) hv (by rw [zero_add]; exact hm) (room_of w (by rw [pendOf_length]; omega))) fun r hr =>
    ⟨⟨h.sizes, h.some, h.plain, h.kept, h.claim⟩, h.few, fun _ => ⟨by rw [pendOf_snoc]; exact hr, ?_, ?_⟩, fun d => absurd hd d⟩ <;>
    simpa [masksIn_snoc]
theorem masked {v : U64} {V : Affine} (hμ : μ l.length = 0) (hn : a false + masksIn false l < (t.plan.count t false).1)
    (hv : Fp1 v (V (ptsOf t i o))) : coins.Work.masked e.work v ⦃ w =>
      EngineAt role { e with work := w } t i o seen a (l ++ [⟨cur, V, some false⟩]) μ [] false ⦄ := by
  obtain ⟨w, n1, n2⟩ := h.writing hd
  have := h.few; have := h.some
  unfold coins.Work.masked
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (fps_vec (h.plainP hd) e.work.next (by omega)) fun f hf => ?_
  refine spec_bind (close_spec w (vh := V + μ l.length) (mh := cell false (a false + masksIn false l) + μ l.length)
    (by rw [hμ, add_zero]; exact hv) (by rw [hμ, add_zero, ← n1]; exact hf) (room_of w (by rw [pendOf_length]; omega))) fun r hr => ?_
  step as ⟨n, hn'⟩
  exact ⟨⟨h.sizes, h.some, h.plain, h.kept, h.claim⟩, h.few, fun _ => ⟨by rw [pendOf_snoc]; exact hr,
    by simp [masksIn_snoc, hn', n1, Nat.add_assoc], by simpa [masksIn_snoc]⟩, fun d => absurd hd d⟩
theorem tie {v : U64} {V : Affine} (hμ : μ l.length = 0) (hn : a true + masksIn true l < (t.plan.count t true).1)
    (hv : Fp1 v (V (ptsOf t i o))) : engine.Engine.tie e v ⦃ e' =>
      EngineAt role e' t i o seen a (l ++ [⟨cur, V, some true⟩]) μ [] false ⦄ := by
  obtain ⟨w, n1, n2⟩ := h.writing hd
  have := h.few; have := h.some
  have kp := h.keptP hd.1
  unfold engine.Engine.tie
  rcases ek : e.kept with ⟨k1, k2⟩
  rw [ek] at kp
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (fps_vec kp e.next_kept (by omega)) fun f hf => ?_
  refine spec_bind (close_spec w (vh := V + μ l.length) (mh := cell true (a true + masksIn true l) + μ l.length)
    (by rw [hμ, add_zero]; exact hv) (by rw [hμ, add_zero, ← n2]; exact hf) (room_of w (by rw [pendOf_length]; omega))) fun r hr => ?_
  step as ⟨n, hn'⟩
  exact ⟨⟨h.sizes, h.some, h.plain, ek ▸ h.kept, h.claim⟩, h.few, fun _ => ⟨by rw [pendOf_snoc]; exact hr,
    by simpa [masksIn_snoc], by simp [masksIn_snoc, hn', n2, Nat.add_assoc]⟩, fun d => absurd hd d⟩
end EngineAt
/-- Products under plain masks, after the claims base. -/
theorem engine_timing (hd : Deals role t i) (e : engine.Engine) (base : List (Relation Affine)) {cap : ℕ} (h1 : base.length + cap ≤ 2 ^ 22)
    (h2 : a false + masksIn false base + cap ≤ (t.plan.count t false).1) (hμ : ∀ n, base.length ≤ n → μ n = 0) :
    Timing (fun x : Affine => x (ptsOf t i o)) (fun w l => EngineAt role { e with work := w } t i o seen a (base ++ l) μ [] false) cap where
  times w l x y X Y h hl hx hy := by
    have := masksIn_le false l
    unfold coins.Work.times
    refine spec_bind (h.product hd (by rw [List.length_append]; omega) (by simp) hx hy) fun r hr => ?_
    refine spec_mono (hr.masked hd (V := 0) (by rw [List.length_append]; omega) (hμ _ (by simp)) (by rw [masksIn_append]; omega) zero_fp)
      fun w' q => ?_
    rw [← List.append_assoc]; exact q
/-- The kept masks from place first on, each plus its opened value. -/
theorem Dealt.unmasked (h : Dealt role e t i o) (first : Usize) (opened : Slice U64) {n : ℕ} {y : ℕ → Fp} (hy : Fps opened.val n y)
    (hn : first.val + n ≤ (t.plan.count t true).1) : engine.Engine.unmasked e first opened ⦃ r =>
      if role = .follower then (show alloc.vec.Vec U64 from r).val = []
      else Fps (show alloc.vec.Vec U64 from r).val n fun k => ptsOf t i o true (first.val + k) + y k ⦄ := by
  have := h.some
  unfold engine.Engine.unmasked engine.Engine.unmasked_loop
  rcases ek : e.kept with ⟨k1, k2⟩
  simp only [secret_deref, secret_new, bind_tc_ok]
  step as ⟨b, hb⟩
  by_cases hr : role = .follower
  · subst hr
    have := h.kept_nil.1; rw [ek] at this
    have : b = true := by rw [hb]; exact List.isEmpty_iff.2 this
    simp only [this, if_true, bind_tc_ok]
    refine span_loop _ (fun _ (r : alloc.vec.Vec U64) => r.val = []) _ _ _ _ le_rfl rfl (fun i _ _ _ _ hi => absurd hi (by simp)) fun it it' s e I => ?_
    unfold engine.Engine.unmasked_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  · have kp := h.keptP hr; rw [ek] at kp
    have : b = false := by rw [hb]; exact List.isEmpty_eq_false_iff.2 (List.ne_nil_of_length_pos (by rw [kp.1]; omega))
    have hl : (Slice.len opened).val = n := by simp [hy.1]
    simp only [this, Bool.false_eq_true, if_false, bind_tc_ok, if_neg hr]
    refine span_loop _ (fun k (r : alloc.vec.Vec U64) => Fps r.val k fun k => ptsOf t i o true (first.val + k) + y k) _ _ _ _ (by simp) (Fps.nil _)
      (fun k it it' s _ hk e I => ?_) fun it it' s e I => ?_
    · unfold engine.Engine.unmasked_loop.body
      simp only [e, bind_tc_ok, secret_deref]
      step as ⟨j, hj⟩
      exact spec_bind (fps_vec kp j (by omega)) fun f hf => spec_bind (fps_slice hy k (by omega)) fun g hg =>
        spec_bind (add_spec _ _ _ _ hf hg) fun u hu => spec_bind (push_p s u I (hj ▸ hu) (by omega)) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
    · unfold engine.Engine.unmasked_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl ▸ I⟩
theorem psAre_iff {w : List U64} {n : ℕ} {f : ℕ → Fp} : PsAre w ((List.range n).map f) ↔ Fps w n f := by
  refine ⟨fun h => Fps.of (by simpa using h.length) fun j hj => ?_, fun h => PsAre.of_get (by simp [h.1]) fun j hj => ?_⟩
  · have := h.get j hj; simpa [Fp1, FpOk, fpOf] using this
  · have := h.at hj; simpa [Fp1, FpOk, fpOf] using this
/-- The opened values y of the round's claims. A dealer gets each mask plus its value, and the claims join those seen. -/
theorem EngineAt.land (h : EngineAt role e t i o seen a l μ [] true) (opened : Slice U64) (r : Broadcast G)
    (hy : Fps opened.val l.length fun j => (r.sum j).1) (hs : seen.length + l.length ≤ 2 ^ 22) :
    engine.Engine.land e opened ⦃ z => (if Deals role t i then Fps (show alloc.vec.Vec U64 from z.1).val l.length
        fun j => (heldOf (resultsOf l a r) j + μ j) (ptsOf t i o) else (show alloc.vec.Vec U64 from z.1).val = []) ∧
      EngineAt role z.2 t i o (seen ++ (lessMasks l a).zip (shownBySum l.length r)) (assign l a).2 [] 0 [] false ⦄ := by
  have few : (seen ++ (lessMasks l a).zip (shownBySum l.length r)).length ≤ 2 ^ 22 := by
    simp only [List.length_append, List.length_zip, lessMasks_length]; omega
  unfold engine.Engine.land
  refine spec_bind h.deals_in fun b hb => ?_
  by_cases d : Deals role t i
  · obtain ⟨w, n1, n2⟩ := h.writing d
    rw [hb, if_pos (by simpa using d)]
    refine spec_bind (land_spec w opened (shownBySum l.length r) (psAre_iff.2 hy) (by simp [shownBySum, pendOf_length])) fun ⟨s, rl⟩ ⟨p1, p2⟩ =>
      (spec_ok _).2 ⟨?_, ⟨h.sizes, h.some, h.plain, h.kept, h.claim⟩, few, fun _ => ⟨?_, ?_, ?_⟩, fun c => absurd d c⟩
    · rw [if_pos d]
      refine psAre_iff.1 ?_
      convert p1 using 1
      refine List.ext_getElem (by simp [pendOf, shownBySum]) fun j h1 h2 => ?_
      have hj : j < l.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, pendOf, shownBySum, heldOf_results l a r hj]
      show maskAt l a j _ + (r.sum j).1 * 1 + μ j _ = maskAt l a j _ + μ j _ + _
      ring
    · show Writing _ _ _ [] _ _
      convert p2 using 2
      refine List.ext_getElem (by simp [pendOf, shownBySum, lessMasks_length]) fun j h1 h2 => ?_
      have hj : j < l.length := by simpa [lessMasks_length, shownBySum] using h1
      simp only [List.getElem_zip, List.getElem_zipWith, pendOf, lessMasks, List.getElem_map, List.getElem_range, Pending.shown,
        List.getD_eq_getElem _ _ hj, add_sub_add_right_eq_sub, maskAt]
      rw [List.getD_eq_getElem]
    · simpa [assign_snd, masksIn] using n1
    · simpa [assign_snd, masksIn] using n2
  · rw [hb, if_neg (by simpa using d)]
    simp only [secret_new, bind_tc_ok]
    exact (spec_ok _).2 ⟨by rw [if_neg d]; rfl, h.toDealt, few, fun c => absurd c d, h.idle⟩
end Refine.Helped
