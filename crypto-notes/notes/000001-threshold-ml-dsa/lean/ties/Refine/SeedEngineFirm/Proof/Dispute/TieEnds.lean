import Refine.SeedEngineFirm.Proof.Dispute.TieReads
/-! # The tests in step 5 of the search -/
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
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
variable {P : Plan}

/-- One row for each holder. -/
def PadRows (C : Dead R T) (n : ℕ) (l : List (alloc.vec.Vec (Option T))) (f : ℕ → ℕ → Option R) : Prop :=
  l.length = n ∧ ∀ a (h : a < l.length), PadRow C n l[a].val (f a)
/-- The holders with which h compares pads, and what rank j has said. -/
def others (C : Dead R T) (P : Plan) (h : ℕ) : List ℕ := sharing P h (if C.whole = .F then listed (preparers P) else [])
def tiesOf (C : Dead R T) (P : Plan) (k : ℕ) (y : List Bytes) (j : ℕ) : Option (List R) :=
  C.takeAll (.replicate (k + (others C P (listed (preparers P))[j]!).length) True) y[j]!
theorem option_clone (L : Laws C P I) (z : Option T) :
    (core.option.Option.Insts.CoreCloneClone I.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst).clone z = ok z := by
  cases z <;> simp [core.option.Option.Insts.CoreCloneClone.clone, L.whole.clone]
theorem read_ties_spec (h : OnTest C I u v) (ha : Idle C a v W) (p : Slice (Usize × Usize)) (hp : p.val.map (fun a => (a.1.val, a.2.val)) = gaps v.P C.whole)
    {k : Slice T} {c q} (hk : C.Are k.val c) (lc : c.length = (gaps v.P C.whole).length + q) {gap g} (hg : AllAre C gap g)
    (lg : g.length = v.P.terms.slots.val) (rg : ∀ z ∈ g, ByRank v.P z) (hx : Answered x y) (ly : ByRank v.P y) :
    walk.ties.Walk.read_ties I a v.P (p, k) gap.deref x ⦃ claims pads bad =>
      bad.val = names (preparers v.P) (fun j => ¬ ∃ z ∈ tiesOf C v.P c.length y j, ∀ s < g.length, cell g s j = gapAt (gaps v.P C.whole) q z c s) ∧
      ((∀ j < y.length, (tiesOf C v.P c.length y j).isSome) → let z := (List.range y.length).map fun j => (tiesOf C v.P c.length y j).getD []
        AreClaims C (.replicate c.length True) claims.val (z.map (·.take c.length)) ∧ PadRows C v.P.terms.n.val pads.val fun a b =>
          if a ∈ listed (preparers v.P) ∧ b ∈ others C v.P a then some (cell z (rank v.P a) (c.length + (others C v.P a).idxOf b)) else none) ⦄ := by
  have L := h.laws
  have few := h.few
  have l32 := listed_le (preparers v.P)
  have lk : k.val.length = c.length := Are.length hk
  have la : a.all.val.length = (listed (preparers v.P)).length := by rw [← ha.all]; simp
  unfold ByRank at ly
  unfold walk.ties.Walk.read_ties walk.ties.holders walk.ties.Walk.read_ties_loop
  simp only [uncurry_apply_pair, bind_tc_ok, L.rings.1]
  refine spec_bind (fromElem_spec _ none rfl _) fun row er => spec_bind (fromElem_spec _ row (vecClone_eq _ (option_clone L) _) _) fun pads ep => ?_
  rw [Batch.Proof.ringEq_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun t => t.1 = a ∧ nats (a.all.val.take t.2.val) = (if C.whole = .F then listed (preparers v.P) else []) ∧ t.2.val ≤ a.all.val.length) (by
    split
    · next e => exact (spec_ok _).2 ⟨rfl, by simp [of_decide_eq_true e, ha.all], by simp⟩
    · next e => exact (spec_ok _).2 ⟨rfl, by simp [show C.whole ≠ .F by simpa using e, nats], by simp⟩) ?_
  rintro ⟨_, m⟩ ⟨rfl, em, lm⟩
  dsimp only at em lm ⊢
  refine index_loop _ (fun i (t : alloc.vec.Vec (alloc.vec.Vec (sums.Value T)) × alloc.vec.Vec (alloc.vec.Vec (Option T)) × U32) => t.1.val.length = i ∧
    t.2.1.val.length = v.P.terms.n.val ∧ t.2.2.val = namesTo (preparers v.P)
      (fun j => ¬ ∃ z ∈ tiesOf C v.P c.length y j, ∀ s < g.length, cell g s j = gapAt (gaps v.P C.whole) q z c s) i ∧
    (∀ j (hj : j < t.1.val.length), t.1.val[j].val.length = c.length ∧ (∀ e ∈ t.1.val[j].val, IsValue C True e (C.el e.whole)) ∧
      ∀ z ∈ tiesOf C v.P c.length y j, z.take c.length = t.1.val[j].val.map (C.el ·.whole)) ∧
    ∀ b (hb : b < t.2.1.val.length), (b ∉ (listed (preparers v.P)).take i → PadRow C v.P.terms.n.val t.2.1.val[b].val fun _ => none) ∧
      ∀ j < i, (listed (preparers v.P))[j]! = b → ∀ z ∈ tiesOf C v.P c.length y j, PadRow C v.P.terms.n.val t.2.1.val[b].val fun l =>
        if l ∈ others C v.P b then some (z.getD (c.length + (others C v.P b).idxOf l) 0) else none) _ _ _ _ (by simp)
    ⟨rfl, by simp [ep], rfl, fun j hj => by simp at hj, fun b hb => ⟨fun _ => by simp [ep, er, PadRow], fun j hj => by simp at hj⟩⟩ ?_ ?_
  · rintro i it it' ⟨cl, pads, bad⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hi : i.val < (listed (preparers v.P)).length := by simpa [la] using hi
    simp only [walk.ties.Walk.read_ties_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (listed_at ha.all i hi) fun me eme => ?_
    have mn : me.val < v.P.terms.n.val := eme ▸ h.member (List.getElem_mem hi)
    have em' : (listed (preparers v.P))[i.val]! = me.val := by rw [getElem!_pos (listed (preparers v.P)) _ hi, eme]
    refine spec_bind (show field.Reader.new ⦃ r => ∀ x, Reads r x (some 0) ⦄ from (spec_ok _).2 fun _ => ⟨by simp, rfl, rfl⟩) fun r hr => spec_bind (hx.at i (by omega)) fun _ ho => spec_bind ho fun s ⟨es, _⟩ => ?_
    refine spec_bind (read_wholes_spec h.words L _ (hr s)) ?_
    rintro ⟨own, r1⟩ ⟨o1, o2, o3, o4⟩
    simp only [Slice.len_val, Slice.length, lk] at o1 o3 o4
    step as ⟨t, et⟩
    have et : nats t.val = if C.whole = .F then listed (preparers v.P) else [] := by rw [← em, et]; simp [List.slice]
    refine spec_bind (read_pads_spec h.toOn t (fun l m => h.member (by rw [et] at m; split at m; exacts [m, by cases m]))
      (by rw [et]; split; exacts [listed_nodup _, .nil]) me mn o3 o4) ?_
    rintro ⟨out, r2⟩ ⟨p1, p2, p3⟩
    simp only [et, show sharing v.P me.val (if C.whole = .F then listed (preparers v.P) else []) = others C v.P me.val from rfl] at p2 p3
    have eq := takeAll_eq L (bytes s.val) (.replicate (c.length + (others C v.P me.val).length) True) 0 (by simp)
    rw [List.drop_zero, es, show C.takeAll _ _ = tiesOf C v.P c.length y i.val by rw [tiesOf, em'], ← es] at eq
    have sub : ∀ z ∈ tiesOf C v.P c.length y i.val, ∃ w ∈ readTo C (bytes s.val) (.replicate (c.length + (others C v.P me.val).length) True) (some 0),
        w.1 = z ∧ w.2 = s.val.length := fun z ez => by
      rw [eq] at ez
      obtain ⟨w, ew, ez⟩ := Option.bind_eq_some_iff.1 ez
      split at ez
      · next k => exact ⟨w, ew, Option.some.inj ez, by simpa [bytes] using k⟩
      · cases ez
    step as ⟨_, back, _, eb⟩
    refine spec_bind (reader_ends p2) fun b1 hb1 => spec_bind (gap_of_spec L p hp hk own.deref (by simpa using o2) (by simp [o1, lc]) lc _
      (by simpa [hg.length_eq, lg] using show 0 < v.P.terms.slots.val from h.valid.2.2.2.2.1) fun a m => by simpa [hg.length_eq, lg] using (gaps_within m).2) fun left hl => ?_
    refine spec_bind (same_gap_spec L (left := left.deref) (by simpa using hl) hg hg.length_eq.symm i fun z m => by rw [show z.length = _ from rg z m]; omega)
      fun b2 hb2 => spec_bind (mark hi _ ?_ me eme bad h3) fun w hw => ?_
    · have same : ∀ z, z.take c.length = own.val.map (C.el ·.whole) → ∀ s, gapAt (gaps v.P C.whole) q z c s =
          gapAt (gaps v.P C.whole) q (own.val.map (C.el ·.whole)) c s := fun z e s => by
        have : ∀ i < c.length, z.getD i 0 = (own.val.map (C.el ·.whole)).getD i 0 := fun i hi => by rw [← e, getD_take, if_pos hi]
        unfold gapAt
        congr 2
        · exact List.map_congr_left fun a m => by rw [this _ (by have := (List.mem_zipIdx' (List.mem_filter.1 m).1).1; omega)]
        · exact congrArg _ (List.map_congr_left fun i m => by rw [this _ (by have := List.mem_range.1 m; omega)])
      simp only [decide_eq_true_eq, Bool.and_eq_true, hb1, hb2]
      refine not_congr ⟨fun ⟨e1, e2⟩ => ?_, fun ⟨z, ez, e2⟩ => ?_⟩
      · obtain ⟨w, ew, e1⟩ := Option.map_eq_some_iff.1 e1
        exact ⟨w.1, by rw [eq, ew]; simp [e1, bytes], fun s hs => (e2 s hs).trans (same _ (p3 w ew).1 s).symm⟩
      · obtain ⟨w, ew, rfl, e1⟩ := sub z ez
        exact ⟨by rw [ew]; simp [e1], fun s hs => (e2 s hs).trans (same _ (p3 w ew).1 s)⟩
    step as ⟨cl', ec⟩
    refine ⟨_, rfl, by simp [ec, h1], by simp [eb, h2], hw, fun j hj => ?_, fun b hb => ?_⟩
    · by_cases k : j < cl.val.length
      · simpa only [ec, List.getElem_append_left k] using h4 j k
      · obtain rfl : j = i.val := by simp [ec] at hj; omega
        simp only [ec, List.getElem_append_right (show cl.val.length ≤ i.val by omega), h1, Nat.sub_self, List.getElem_cons_zero]
        exact ⟨o1, o2, fun z ez => by obtain ⟨w, ew, rfl, -⟩ := sub z ez; exact (p3 w ew).1⟩
    · simp only [eb, alloc.vec.Vec.set_val_eq, List.length_set] at hb ⊢
      rw [List.take_succ_eq_append_getElem hi, ← eme]
      by_cases k : me.val = b
      · subst k
        rw [List.getElem_set_self]
        refine ⟨fun n => absurd (by simp) n, fun j hj ej z ez => ?_⟩
        obtain rfl : j = i.val := by
          rw [getElem!_pos (listed (preparers v.P)) _ (by omega), eme] at ej
          exact (List.Nodup.getElem_inj_iff (listed_nodup _)).1 ej
        obtain ⟨w, ew, rfl, -⟩ := sub z ez
        exact (p3 w ew).2
      · rw [List.getElem_set_ne k]
        exact ⟨fun n => (h5 b hb).1 fun m => n (List.mem_append_left _ m), fun j hj ej => (h5 b hb).2 j
          (lt_of_le_of_ne (by omega) fun e => k (by rw [← ej, e, em'])) ej⟩
  · rintro it it' ⟨cl, pads, bad⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [walk.ties.Walk.read_ties_loop.body, e, bind_tc_ok]
    simp only [vec_len_val, la] at h1 h3 h5
    refine (spec_ok _).2 ⟨_, rfl, h3.trans (namesTo_all _ le_rfl), fun all => ⟨List.forall₂_iff_get.2 ⟨by simp; omega, fun j p1 p2 => ?_⟩, h2, fun b hb => ?_⟩⟩
    · obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (all j (by omega))
      obtain ⟨k1, k2, k3⟩ := h4 j p1
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, ez, Option.getD_some, k3 z ez, List.length_map, k1, List.length_replicate, true_and]
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa [k1] using hi), List.getElem_replicate, List.getD_eq_getElem _ _ (by simpa [k1] using hi), List.getElem_map]
      exact k2 _ (List.getElem_mem _)
    · by_cases m : b ∈ listed (preparers v.P)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (all j (by omega))
        simpa [m, rank_at _ hj, cell, ez, show j < y.length by omega] using (h5 _ hb).2 j hj (getElem!_pos (listed (preparers v.P)) _ hj) z ez
      · simpa [m] using (h5 b hb).1 (by simpa using m)

theorem unfit_sum_spec (h : OnTest C I u v) (ha : Idle C a v W) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {z} (hz : AreClaims C forms c.val z)
    (hr : ByRank v.P z) (k : Usize) (hk : k.val ≤ forms.length) :
    walk.ties.Walk.unfit_sum I a c k ⦃ r => r.map (·.val) = (List.range k.val).find? fun i => ¬ Fits C v (column z i) ⦄ := by
  unfold walk.ties.Walk.unfit_sum walk.ties.Walk.unfit_sum_loop
  refine span_scan stepsSize _ (fun i => ∀ j < i, Fits C v (column z j)) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    simp only [walk.ties.Walk.unfit_sum_loop.body, e, bind_tc_ok]
    refine spec_bind (column_spec hz i (by omega)) fun w hw => spec_bind (fits_spec h ha (x := w.deref) (by simpa using hw)
      (by simpa [ByRank, column_length] using hr)) fun f hf => ?_
    split
    · next t => exact (spec_ok _).2 (.inl ⟨rfl, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hI j) (· ▸ hf.1 t)⟩)
    · next t => exact (spec_ok _).2 (.inr ⟨_, rfl, (List.find?_range_eq_some.2 ⟨by simpa using mt hf.2 t, by simpa using hi, fun j hj => by simpa using hI j hj⟩).symm⟩)
  · intro it it' e hI
    simp only [walk.ties.Walk.unfit_sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (List.find?_eq_none.2 fun j m => by simpa using hI j (by simpa using m)).symm⟩
theorem with_constant_spec (L : Laws C P I) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {z} (hz : AreClaims C forms c.val z) (i : Usize)
    (hi : i.val < forms.length) {k : Slice T} {w} (hk : C.Are k.val w) :
    walk.ties.with_constant I c i k ⦃ r => C.Are r.val ((column z i.val).map (· + w.getD i.val 0)) ⦄ := by
  unfold walk.ties.with_constant
  refine spec_bind (column_spec hz i hi) fun p hp => ?_
  dsimp only
  split
  swap; · next t => exact (spec_ok _).2 (by rw [getD_past (by rw [← Are.length hk]; scalar_tac)]; simpa using hp)
  next t =>
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (slice_is hk i (by scalar_tac)) fun e he => ?_
  unfold walk.ties.add_to walk.ties.add_to_loop
  have lp := Are.length hp
  have : Inhabited T := ⟨e⟩
  refine spec_bind (SeedEngineFirm.Proof.set_loop (σ := Slice T) (T := T) (·.val) _ (fun j t => C.Is t ((column z i.val).getD j 0 + w.getD i.val 0))
    (fun _ => True) _ _ _ (by simp) (by simp) trivial ?_ ?_) ?_
  · intro j it it' s _ hj en ls _ es
    have hj : j.val < p.val.length := hj
    have ls : s.val.length = p.val.length := ls
    simp only [walk.ties.add_to_loop.body, en, bind_tc_ok]
    step as ⟨t, et⟩
    have ht : C.Is t ((column z i.val).getD j.val 0) := by
      rw [getElem!_pos s.val _ (by omega), getElem!_pos (c := p.slice.val) _ hj] at es
      rw [et, es]; exact Are.get hp hj
    refine spec_bind (L.whole.plus' ht he) fun t1 h1 => ?_
    step as ⟨s', es'⟩
    exact ⟨s', t1, rfl, by simp [es'], h1⟩
  · intro it it' s en
    simp [walk.ties.add_to_loop.body, en]
  rintro r ⟨lr, -, hr, -⟩
  have lr : r.val.length = p.val.length := lr
  have get : ∀ j (hj : j < r.val.length), C.Is r.val[j] ((column z i.val).getD j 0 + w.getD i.val 0) := fun j hj => by
    have := hr j (by simp) (show j < p.val.length from lr ▸ hj); rwa [getElem!_pos r.val j hj] at this
  refine (spec_ok _).2 ⟨fun a m => ?_, List.ext_getElem (by simp [← lp, ← lr]) fun j h1 h2 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show a ∈ r.val from m); exact (get j hj).1
  · have := (get j (by simpa using h1)).2
    rw [List.getD_eq_getElem _ _ (by simpa using h2)] at this
    simpa using this
theorem PadRows.at {n} {l : Slice (alloc.vec.Vec (Option T))} {f} (h : PadRows C n l.val f) (a b : Usize) (ha : a.val < n) (hb : b.val < n) :
    Slice.index_usize l a ⦃ r => Batch.Proof.cell r b ⦃ o => Option.Rel C.Is o (f a.val b.val) ⦄ ⦄ := by
  have := h.1
  step as ⟨r, er⟩
  obtain ⟨k1, k2⟩ := er ▸ h.2 a.val (by omega)
  step as ⟨o, eo⟩
  exact eo ▸ k2 _ _
theorem split_pair_spec (W : Words64) (L : Laws C P I) {n} (h0 : 0 < n) (hn : n ≤ 31) {l : Slice (alloc.vec.Vec (Option T))} {f} (h : PadRows C n l.val f)
    (sym : ∀ a b, (f a b).isSome ↔ (f b a).isSome) : walk.ties.split_pair I l ⦃ r =>
      Option.Rel (fun (r : U32 × alloc.vec.Vec T) (a : ℕ × ℕ) => r.1.val = 2 ^ a.1 + 2 ^ a.2 ∧ C.Are r.2.val ((f a.1 a.2).toList ++ (f a.2 a.1).toList)) r
        ((List.range n ×ˢ List.range n).find? fun a => a.1 < a.2 ∧ f a.1 a.2 ≠ f a.2 a.1) ⦄ := by
  have ll : (Slice.len l).val = n := by simpa using h.1
  have := Nat.mul_le_mul hn hn
  unfold walk.ties.split_pair walk.ties.split_pair_loop
  refine spec_bind (mul_ok W _ _ (by rw [ll]; omega)) fun m em => ?_
  rw [← grid n h0, List.find?_map, ← ll, ← em, ll]
  refine span_scan stepsSize _ (fun i => ∀ j < i, ¬ (j / n < j % n ∧ f (j / n) (j % n) ≠ f (j % n) (j / n))) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    simp only [walk.ties.split_pair_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    rw [ll] at ea eb em
    have la : a.val < n := by rw [ea]; exact Nat.div_lt_of_lt_mul (em ▸ hi)
    have lb : b.val < n := by rw [eb]; exact Nat.mod_lt _ h0
    have go : ¬ (a.val < b.val ∧ f a.val b.val ≠ f b.val a.val) → ∀ j < i.val + 1, ¬ (j / n < j % n ∧ f (j / n) (j % n) ≠ f (j % n) (j / n)) :=
      fun k j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hI j) fun e => by rw [e, ← ea, ← eb]; exact k
    refine spec_bind (h.at a b la lb) fun _ k => spec_bind k fun o1 h1 => spec_bind (h.at b a lb la) fun _ k => spec_bind k fun o2 h2 => ?_
    have sy := sym a.val b.val
    unfold walk.ties.differ
    generalize e1 : f a.val b.val = p at *
    generalize e2 : f b.val a.val = q at *
    cases h1 with
    | none => cases h2 with
      | none => simp only [bind_tc_ok]; exact (spec_ok _).2 (.inl ⟨rfl, go (by simp)⟩)
      | some => simp at sy
    | @some t1 y1 h1 => cases h2 with
      | none => simp at sy
      | @some t2 y2 h2 =>
        simp only [bind_assoc]
        refine spec_bind (L.same _ _ h1.1 h2.1) fun s hs => ?_
        rw [h1.2, h2.2] at hs
        split
        · next t => simp only [bind_tc_ok]; exact (spec_ok _).2 (.inl ⟨rfl, go (by simp [hs.1 t])⟩)
        next t =>
        simp only [lift, bind_tc_ok]
        split
        swap; · next c => exact (spec_ok _).2 (.inl ⟨rfl, go fun k => c (by scalar_tac)⟩)
        next c =>
        have c : a.val < b.val := by scalar_tac
        refine spec_bind (two_spec a b (by omega) (by omega) c.ne) fun _ k => spec_bind k fun w hw => (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        rw [(List.find?_range_eq_some (i := i.val)).2 ⟨by simpa [← ea, ← eb, e1, e2, c] using mt hs.2 t, by simpa using hi, fun j hj => by simpa only [Function.comp, Bool.not_eq_true', decide_eq_false_iff_not] using hI j hj⟩]
        refine .some ⟨by simp only [← ea, ← eb]; exact hw, ?_⟩
        simp only [← ea, ← eb, e1, e2]
        exact (are_nil.push h1).push h2
  · intro it it' e hI
    simp only [walk.ties.split_pair_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.find?_eq_none.2 fun j m => by simpa using hI j (by simpa using m)]
    exact .none

end Refine.SeedEngineFirm.Dispute
