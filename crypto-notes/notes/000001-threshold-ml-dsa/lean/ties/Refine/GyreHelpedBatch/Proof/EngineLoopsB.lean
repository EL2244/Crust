import Refine.GyreHelpedBatch.Proof.EngineLoopsA
/-! # The loops over the shows of a round -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem masks_length (τ : ℕ → Fq) : ∀ (i : ℕ) (v : List shows.Show), (masks τ i v).length = v.length
  | _, [] => rfl
  | i, s :: l => by unfold masks; split <;> simp [masks_length]
theorem keptIn_cons (s : shows.Show) (l : List shows.Show) : keptIn (s :: l) = keptIn l + if s.kind = .Keep then 1 else 0 := by
  simp [keptIn, List.countP_cons]
theorem masks_get (τ : ℕ → Fq) : ∀ (i : ℕ) (v : List shows.Show) (t : ℕ) (ht : t < v.length),
    (masks τ i v).getD t 0 = if v[t].kind = .Keep then τ (i + keptIn (v.take t)) else 0
  | _, [], _, ht => by simp at ht
  | i, s :: l, 0, _ => by unfold masks; split <;> simp [keptIn, *]
  | i, s :: l, t + 1, ht => by
    have ht : t < l.length := by simpa using ht
    unfold masks
    rw [List.take_succ_cons, keptIn_cons]
    split
    · rw [List.getD_cons_succ, masks_get τ (i + 1) l t ht, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1]
    · rw [List.getD_cons_succ, masks_get τ i l t ht, List.getElem_cons_succ, Nat.add_zero]
theorem keptIn_succ (v : List shows.Show) {t : ℕ} (ht : t < v.length) :
    keptIn (v.take (t + 1)) = keptIn (v.take t) + if v[t].kind = .Keep then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, keptIn, List.countP_append]
  simp [keptIn, List.countP_cons]
theorem keptIn_take_le (v : List shows.Show) (t : ℕ) : keptIn (v.take t) ≤ keptIn v := (List.take_sublist t v).countP_le
theorem Asks.length {τ i v xs} (h : Asks τ i v xs) : xs.length = v.length := by
  have := List.Forall₂.length_eq h
  simpa [masks_length] using this.symm
theorem Asks.get {τ i v xs} (h : Asks τ i v xs) {t : ℕ} (ht : t < v.length) (ht' : t < xs.length) :
    IsShow v[t] ⟨xs[t].pairs, xs[t].lin + (masks τ i v).getD t 0⟩ ∧ Small xs[t].pairs := by
  have := (List.forall₂_iff_get.1 h).2 t (by simpa [masks_length] using ht) ht'
  rw [List.getD_eq_getElem _ _ (by rw [masks_length]; exact ht)]
  simpa using this

variable [Wide] {M κ : ℕ} {P : Type} (I : shows.Program P)
theorem take_cover_spec {cv : ℕ → Fq} {nc : ℕ} (x : engine.Helper P) (hc : Holds x.covers.val ((List.range nc).map cv))
    (h : x.at_cover.val < nc) : x.take_cover I ⦃ c x' => Is c (cv x.at_cover.val) ∧
      ∃ b, x' = { x with at_cover := b } ∧ b.val = x.at_cover.val + 1 ⦄ := by
  have hl : x.covers.val.length = nc := by simpa using hc.length
  have := x.covers.property
  unfold engine.Helper.take_cover
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step with vec_get x.covers j (by omega) as ⟨c, e⟩
  refine ⟨?_, i, rfl, hi⟩
  rw [e, show j.val = x.at_cover.val by omega]
  exact holds_range_get hc h
theorem take_random_spec {τ : ℕ → Fq} {nr : ℕ} (x : engine.Helper P) (hc : Holds x.randoms.val ((List.range nr).map τ))
    (h : x.at_random.val < nr) : x.take_random I ⦃ c x' => Is c (τ x.at_random.val) ∧
      ∃ b, x' = { x with at_random := b } ∧ b.val = x.at_random.val + 1 ⦄ := by
  have hl : x.randoms.val.length = nr := by simpa using hc.length
  have := x.randoms.property
  unfold engine.Helper.take_random
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step with vec_get x.randoms j (by omega) as ⟨c, e⟩
  refine ⟨?_, i, rfl, hi⟩
  rw [e, show j.val = x.at_random.val by omega]
  exact holds_range_get hc h
theorem ask_loop1_spec {τ cv : ℕ → Fq} {nr nc : ℕ} {xs} (x : engine.Helper P) (v : alloc.vec.Vec shows.Show) (vals ms : alloc.vec.Vec U32)
    (hr : Holds x.randoms.val ((List.range nr).map τ)) (hc : Holds x.covers.val ((List.range nc).map cv))
    (h1 : x.at_random.val + keptIn v.val ≤ nr) (h2 : x.at_cover.val + v.val.length ≤ nc) (h3 : nr < 2 ^ 32) (h4 : nc < 2 ^ 32)
    (ha : Asks τ x.at_random.val v.val xs) (e1 : vals.val = []) (e2 : ms.val = []) :
    engine.Helper.ask_loop1 I ⟨0#usize, v.len⟩ x v vals ms ⦃ x' vals' ms' => ∃ a b, x' = { x with at_random := a, at_cover := b } ∧
      a.val = x.at_random.val + keptIn v.val ∧ b.val = x.at_cover.val + v.val.length ∧
      Holds vals'.val (xs.mapIdx fun t s => s.value - cv (x.at_cover.val + t)) ∧ Holds ms'.val (masks τ x.at_random.val v.val) ⦄ := by
  have := Wide.max
  have hxl := ha.length
  unfold engine.Helper.ask_loop1
  refine index_loop _ (fun k (s : engine.Helper P × alloc.vec.Vec U32 × alloc.vec.Vec U32) => ∃ a b,
    s.1 = { x with at_random := a, at_cover := b } ∧ a.val = x.at_random.val + keptIn (v.val.take k) ∧ b.val = x.at_cover.val + k ∧
    Holds s.2.1.val ((List.range k).map fun t => (xs.getD t ⟨[], 0⟩).value - cv (x.at_cover.val + t)) ∧
    Holds s.2.2.val ((List.range k).map fun t => (masks τ x.at_random.val v.val).getD t 0)) _ _ _ _ (by simp)
    ⟨x.at_random, x.at_cover, rfl, by simp [keptIn], rfl, by simp [e1, Holds, nats], by simp [e2, Holds, nats]⟩ ?_ ?_
  · rintro j it it' ⟨_, vs, mk⟩ hj e ⟨a, b, rfl, ha', hb', hvs, hmk⟩
    have hj : j.val < v.val.length := by simpa using hj
    have l1 : vs.val.length = j.val := by simpa using hvs.length
    have l2 : mk.val.length = j.val := by simpa using hmk.length
    have nx := keptIn_succ v.val hj
    have le := keptIn_take_le v.val (j.val + 1)
    obtain ⟨sh, -⟩ := ha.get hj (by omega)
    have mg := masks_get τ x.at_random.val v.val j.val hj
    simp only [engine.Helper.ask_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with take_cover_spec I { x with at_random := a, at_cover := b } hc (by dsimp only; omega) as ⟨c, x1, hc1, b1, hx1, hb1⟩
    subst hx1
    step as ⟨s, hs⟩
    simp only [keep_eq, bind_tc_ok]
    have mid : (if decide (s.kind = .Keep) = true then (do
        let (mask1, self3) ← engine.Helper.take_random I { x with at_random := a, at_cover := b1 }
        ok (self3, mask1)) else ok ({ x with at_random := a, at_cover := b1 }, 0#u32)) ⦃ x2 m =>
        Is m ((masks τ x.at_random.val v.val).getD j.val 0) ∧ ∃ a1, x2 = { x with at_random := a1, at_cover := b1 } ∧
          a1.val = x.at_random.val + keptIn (v.val.take (j.val + 1)) ⦄ := by
      rw [← hs] at nx mg
      by_cases k : s.kind = .Keep
      · simp only [k, decide_true, if_true] at nx mg ⊢
        step with take_random_spec I { x with at_random := a, at_cover := b1 } hr (by dsimp only; omega) as ⟨m, x2, hm, a1, hx2, ha1⟩
        exact ⟨by rw [mg, ← ha']; exact hm, a1, hx2, by omega⟩
      · simp only [k, decide_false, if_false, Bool.false_eq_true] at nx mg ⊢
        exact (WP.spec_ok _).2 ⟨by rw [mg]; rfl, a, rfl, by omega⟩
    step with mid as ⟨x2, m, hm, a1, hx2, ha1⟩
    subst hx2
    step as ⟨s1, hs1⟩
    step with show_value (hs1 ▸ sh) as ⟨u, hu⟩
    step with sub_is hu hm as ⟨u1, hu1⟩
    step with sub_is hu1 hc1 as ⟨u2, hu2⟩
    step as ⟨vs', hv'⟩
    step as ⟨mk', hm'⟩
    refine ⟨_, rfl, a1, b1, rfl, ha1, by omega, hv' ▸ holds_range_push hvs ?_, hm' ▸ holds_range_push hmk hm⟩
    rw [List.getD_eq_getElem _ _ (by omega), ← hb']
    convert hu2 using 2
    simp only [Show.value]; ring
  · rintro it it' ⟨_, vs, mk⟩ e ⟨a, b, rfl, ha', hb', hvs, hmk⟩
    simp only [engine.Helper.ask_loop1.body, e, bind_tc_ok]
    have hl : v.len.val = v.val.length := by simp
    rw [hl] at ha' hb' hvs hmk
    refine (WP.spec_ok _).2 ⟨_, rfl, a, b, rfl, by simpa using ha', hb', ?_, ?_⟩
    · convert hvs using 1
      exact List.ext_getElem (by simp [hxl]) fun i p q => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using p : i < xs.length)]
    · convert hmk using 1
      exact List.ext_getElem (by simp [masks_length]) fun i p q => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p]
theorem pairsOf_le {l : List (Show Fq × Fq)} (h : ∀ s ∈ l, Small s.1.pairs) : pairsOf l ≤ l.length * 2 ^ 32 := by
  induction l with
  | nil => simp [pairsOf]
  | cons a l ih =>
    have h1 : a.1.pairs.length < 2 ^ 32 := h a List.mem_cons_self
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [pairsOf, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega
theorem run_loop_spec (hL : Logs) {τ : ℕ → Fq} {i : ℕ} {t : Fq} {xs l} {o : List (Fin κ → Fq)} (geo : pack.Geometry) (view : shows.View)
    (v : alloc.vec.Vec shows.Show) (pm lanes : alloc.vec.Vec U32) (log : check.Log) (outs : alloc.vec.Vec shows.Out) (hk : geo.k.val = κ) (hκ : κ ≤ 128)
    (hv : IsView κ view t) (ha : Asks τ i v.val xs) (hm : Holds pm.val (masks τ i v.val)) (hl : IsLog log l)
    (ho : o.length = v.val.length) (hn : Holds lanes.val (o.flatMap ofFn)) (hs : l.length + v.val.length ≤ 2 ^ 24)
    (hp : ∀ s ∈ l, Small s.1.pairs) (e : outs.val = []) :
    engine.Helper.run_loop geo ⟨0#usize, v.len⟩ view v pm log lanes outs ⦃ log' outs' => Answers (At κ t) τ i v.val o outs'.val ∧
      ∃ l', IsLog log' (l ++ l') ∧ Logged (At κ t) l' (xs.zip o) ⦄ := by
  have := Wide.max
  have hxl := ha.length
  have hml := hm.length
  rw [masks_length] at hml
  unfold engine.Helper.run_loop
  refine index_loop _ (fun k (s : check.Log × alloc.vec.Vec shows.Out) =>
    List.Forall₂ (fun (s : (shows.Show × Fq) × (Fin κ → Fq)) out => if s.1.1.kind = .Keep then ∃ p, out = shows.Out.Kept p ∧ p.val = (kept (At κ t) s.1.2 s.2).val
      else ∃ w p, out = .Opened w p ∧ Holds w.val (ofFn s.2) ∧ p.val = (At κ t s.2).val)
      (((v.val.zip (masks τ i v.val)).zip o).take k) s.2.val ∧
    ∃ l', IsLog s.1 (l ++ l') ∧ Logged (At κ t) l' ((xs.zip o).take k) ∧ ∀ s ∈ l', Small s.1.pairs) _ _ _ _ (by simp)
    ⟨by simp [e], [], by simpa using hl, by simp [Logged], by simp⟩ ?_ ?_
  · rintro j it it' ⟨lg, os⟩ hj e ⟨hos, l', hlg, hl', hsm⟩
    have hj : j.val < v.val.length := by simpa using hj
    have l1 : os.val.length = j.val := by
      have := List.Forall₂.length_eq hos
      simp only [List.length_take, List.length_zip, masks_length] at this; omega
    have l2 : l'.length = j.val := by
      have := List.Forall₂.length_eq hl'
      simp only [List.length_take, List.length_zip] at this; omega
    have hb : κ * j.val ≤ 128 * 2 ^ 24 := Nat.mul_le_mul hκ (by omega)
    obtain ⟨sh, sm⟩ := ha.get hj (by omega)
    have mg := masks_get τ i v.val j.val hj
    have small : ∀ s ∈ l ++ l', Small s.1.pairs := fun s hs => (List.mem_append.1 hs).elim (hp s) (hsm s)
    have hpo := pairsOf_le small
    rw [List.length_append] at hpo
    have t1 : ((v.val.zip (masks τ i v.val)).zip o).take (j.val + 1) = ((v.val.zip (masks τ i v.val)).zip o).take j.val ++
        [((v.val[j.val], (masks τ i v.val).getD j.val 0), o.getD j.val 0)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [masks_length]; omega), List.getD_eq_getElem _ _ (by rw [masks_length]; exact hj),
        List.getD_eq_getElem _ _ (by omega)]
      simp
    have t2 : (xs.zip o).take (j.val + 1) = (xs.zip o).take j.val ++ [(xs[j.val], o.getD j.val 0)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
      simp
    simp only [engine.Helper.run_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with lanes_at lanes i1 i3 j.val (by omega) (by rw [h1, hk]) (by rw [h3, h2, h1, hk]) hn as ⟨s, hs⟩
    step with view_at hv s _ hs as ⟨p, hp'⟩
    step as ⟨sw, hsw⟩
    simp only [keep_eq, bind_tc_ok]
    have mid : (if decide (sw.kind = .Keep) = true then (do
        let i3 ← pm.index_usize j
        let i4 ← mldsa.ring.add i3 p
        ok (shows.Out.Kept i4)) else (do
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
        ok (shows.Out.Opened v3 p))) ⦃ out => (if v.val[j.val].kind = .Keep then ∃ q', out = shows.Out.Kept q' ∧
          q'.val = (kept (At κ t) ((masks τ i v.val).getD j.val 0) (o.getD j.val 0)).val
        else ∃ w q', out = .Opened w q' ∧ Holds w.val (ofFn (o.getD j.val 0)) ∧ q'.val = (At κ t (o.getD j.val 0)).val) ∧
        out.point ⦃ r => Is r ((masks τ i v.val).getD j.val 0 + At κ t (o.getD j.val 0)) ⦄ ⦄ := by
      rw [← hsw] at mg ⊢
      by_cases k : sw.kind = .Keep
      · simp only [k, decide_true, if_true]
        step with vec_get pm j (by omega) as ⟨u, hu⟩
        step with add_is (hu ▸ hm.getD (by omega)) hp' as ⟨u', hu'⟩
        exact ⟨⟨u', rfl, hu'⟩, (WP.spec_ok _).2 hu'⟩
      · simp only [k, decide_false, if_false, Bool.false_eq_true] at mg ⊢
        obtain ⟨⟨s'⟩, e', rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
        simp only [e', bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨⟨_, p, rfl, hs, hp'⟩, (WP.spec_ok _).2 (by rw [mg, zero_add]; exact hp')⟩
    step with mid as ⟨out, ho1, ho2⟩
    step as ⟨s1, hs1⟩
    step with ho2 as ⟨r, hr⟩
    step with (hL.2 lg _ hlg (by rw [List.length_append]; omega) (by omega)).2.2 s1 ⟨xs[j.val].pairs, xs[j.val].lin + (masks τ i v.val).getD j.val 0⟩ r _ (by rw [hs1]; exact sh) sm hr as ⟨lg', hlg'⟩
    step as ⟨os', hos'⟩
    refine ⟨_, rfl, ?_, l' ++ [_], by rw [← List.append_assoc]; exact hlg', ?_, ?_⟩
    · rw [t1, hos']; exact List.rel_append hos (.cons ho1 .nil)
    · rw [t2]; exact List.rel_append hl' (.cons ⟨rfl, by dsimp only; ring⟩ .nil)
    · intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact hsm s h
      · rw [List.mem_singleton.1 h]; exact sm
  · rintro it it' ⟨lg, os⟩ e ⟨hos, l', hlg, hl', -⟩
    simp only [engine.Helper.run_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [masks_length])] at hos
    rw [List.take_of_length_le (by simp [hxl])] at hl'
    exact (WP.spec_ok _).2 ⟨_, rfl, hos, l', hlg, hl'⟩
end Refine.GyreHelpedBatch
