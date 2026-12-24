import Refine.Gyre.Proof.DecodeSuspects
/-! # poly.rs: decoding vectors with errors, by the method of Berlekamp and Welch -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust Finset Polynomial Classical
open _root_.Gyre.Party (weight Decodes OnCurves)

/-- The value at `x` of the polynomial through the first `f + 1` points, in coordinate `c`. -/
def guess (P : List ℕ) (v : ℕ → ℕ → Fq) (f c x : ℕ) : Fq := ∑ j ∈ range (f + 1), weight (P.take (f + 1)) x (P.getD j 0) * v j c
variable {P : Slice U32} {V : Slice field.Shares} {m : ℕ} {v : ℕ → ℕ → Fq} {f len : Usize}
theorem first_weights {β : Type} {R : β → Prop} (hd : (nats P.val).Nodup) (hq : ∀ x ∈ nats P.val, x < q) (hf : f.val < P.val.length)
    (hm : P.val.length ≤ 256) {i : Usize} (hi : i.val < P.val.length) {g : alloc.vec.Vec U32 → Result β}
    (h : ∀ w : alloc.vec.Vec U32, Has w.val (f.val + 1) (fun j => weight ((nats P.val).take (f.val + 1)) ((nats P.val).getD i.val 0)
      ((nats P.val).getD j 0)) → g w ⦃ R ⦄) :
    (do let a ← f + 1#usize
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) P { «end» := a }
        let x ← Slice.index_usize P i
        let w ← poly.weights s x
        g w) ⦃ R ⦄ := by
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  have es : nats s.val = (nats P.val).take (f.val + 1) := by simp_all [nats, List.slice, List.map_take]
  step as ⟨z, ez⟩
  have ez : z.val = (nats P.val).getD i.val 0 := by simp [ez, nats, List.getD_eq_getElem?_getD, hi]
  have hz : z.val < q := hq _ (by rw [ez, List.getD_eq_getElem _ _ (by simpa using hi)]; exact List.getElem_mem _)
  have ls : s.val.length = f.val + 1 := by rw [← nats_length, es]; simp; omega
  refine spec_bind (weights_spec s z (es ▸ hd.sublist (List.take_sublist _ _)) (fun x hx => hq x (List.mem_of_mem_take (es ▸ hx))) hz
    (by omega)) fun w hw => h w ?_
  have := holds_iff.1 hw
  rw [List.length_map, nats_length, ls, es, ez] at this
  exact this.congr fun j hj => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (show j < (nats P.val).length by simp; omega)]
theorem mismatch_spec (hd : (nats P.val).Nodup) (hq : ∀ x ∈ nats P.val, x < q) (lP : P.val.length = m) (lV : V.val.length = m)
    (hv : ∀ i < m, Reads (V.val[i]!).val len.val (v i)) (hf : f.val < m) (hm : m ≤ 256) (hn : len.val < 2 ^ 31) :
    poly.mismatch P V f len ⦃ r => (r = len ∧ ∀ i < m, f.val + 1 ≤ i → ∀ c < len.val, guess (nats P.val) v f.val c ((nats P.val).getD i 0) = v i c) ∨
      (r.val < len.val ∧ ∃ i < m, guess (nats P.val) v f.val r.val ((nats P.val).getD i 0) ≠ v i r.val) ⦄ := by
  unfold poly.mismatch poly.mismatch_loop0
  have ln : (Slice.len P).val = m := lP
  step as ⟨a, ea⟩
  refine index_loop _ (fun k (r : Usize) => (r = len ∧ ∀ i < k, f.val + 1 ≤ i → ∀ c < len.val,
      guess (nats P.val) v f.val c ((nats P.val).getD i 0) = v i c) ∨
      (r.val < len.val ∧ ∃ i < m, guess (nats P.val) v f.val r.val ((nats P.val).getD i 0) ≠ v i r.val)) _ _ _ _ (by omega)
    (Or.inl ⟨rfl, fun i h1 h2 => by omega⟩) ?_ ?_
  · rintro i it it' r hi e hr
    simp only [poly.mismatch_loop0.body, e, bind_tc_ok]
    have hi : i.val < m := ln ▸ hi
    show (if r = len then _ else _) ⦃ _ ⦄
    split
    swap
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, Or.inr (hr.resolve_left fun x => c x.1)⟩
    rename_i c
    have hr := (hr.resolve_right fun x => by rw [c] at x; omega).2
    refine first_weights hd hq (by omega) (by omega) (by omega) fun w hw => ?_
    have lw : w.deref.val.length = f.val + 1 := by rw [deref_val, hw.1]
    refine spec_bind (combine_has w.deref V len _ v (lw ▸ hw.deref.reads) (by omega) (fun j hj => hv j (by omega)) hn) fun x hx => ?_
    rw [lw] at hx
    unfold poly.mismatch_loop0_loop0
    refine spec_bind (index_loop _ (fun k (s : Usize × field.Shares) => s.2 = x ∧
        ((s.1 = len ∧ ∀ c < k, guess (nats P.val) v f.val c ((nats P.val).getD i.val 0) = v i.val c) ∨
        (s.1.val < len.val ∧ guess (nats P.val) v f.val s.1.val ((nats P.val).getD i.val 0) ≠ v i.val s.1.val)))
      (fun s => (s = len ∧ ∀ c < len.val, guess (nats P.val) v f.val c ((nats P.val).getD i.val 0) = v i.val c) ∨
        (s.val < len.val ∧ guess (nats P.val) v f.val s.val ((nats P.val).getD i.val 0) ≠ v i.val s.val))
      _ _ _ (by simp) ⟨rfl, Or.inl ⟨c, by simp⟩⟩ ?_ ?_) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rintro k jt jt' ⟨s, _⟩ hk e ⟨rfl, hs⟩
      simp only [poly.mismatch_loop0_loop0.body, e, bind_tc_ok]
      show (if s = len then _ else _) ⦃ _ ⦄
      split
      swap
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, rfl, Or.inr (hs.resolve_left fun x => c x.1)⟩
      rename_i c
      have hs := (hs.resolve_right fun x => by have := x.1; rw [show s = len from c] at this; exact lt_irrefl _ this).2
      refine spec_bind (read_vec hx.reads rfl hk) fun a ha => ?_
      step as ⟨z, ez⟩
      rw [← getElem!_pos V.val i.val (by omega)] at ez
      refine spec_bind (read_vec (ez ▸ hv _ hi) rfl hk) fun b hb => ?_
      step as ⟨d, ed⟩
      split
      · rename_i c'
        exact (spec_ok _).2 ⟨_, rfl, rfl, Or.inr ⟨hk, fun z => by simp [ed, (ha.eq_iff hb).2 z] at c'⟩⟩
      · rename_i c'
        refine (spec_ok _).2 ⟨_, rfl, rfl, Or.inl ⟨c, fun j hj => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
        exacts [hs j l, (ha.eq_iff hb).1 (UScalar.eq_of_val_eq (by simpa [ed] using c'))]
    · rintro jt jt' ⟨s, _⟩ e ⟨-, hs⟩
      simp only [poly.mismatch_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
    · refine hs.imp (fun h => ⟨h.1, fun j hj lo => ?_⟩) fun h => ⟨h.1, _, hi, h.2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
      exacts [hr j l lo, h.2]
  · rintro it it' r e hr
    simp only [poly.mismatch_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ hr⟩
theorem syndrome_spec {c : Usize} (hd : (nats P.val).Nodup) (hq : ∀ x ∈ nats P.val, x < q) (lP : P.val.length = m) (lV : V.val.length = m)
    (hv : ∀ i < m, Reads (V.val[i]!).val len.val (v i)) (hf : f.val < m) (hm : m ≤ 256) (hc : c.val < len.val) :
    poly.syndrome P V f c ⦃ r => Has r.val m fun i => v i c.val - guess (nats P.val) v f.val c.val ((nats P.val).getD i 0) ⦄ := by
  unfold poly.syndrome poly.syndrome_loop0
  have ln : (Slice.len P).val = m := lP
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Has r.val k fun i =>
    v i c.val - guess (nats P.val) v f.val c.val ((nats P.val).getD i 0)) _ _ _ _ (by simp) has_nil ?_ ?_
  · rintro i it it' r hi e hr
    simp only [poly.syndrome_loop0.body, e, bind_tc_ok]
    have hi : i.val < m := ln ▸ hi
    refine first_weights hd hq (by omega) (by omega) (by omega) fun w hw => ?_
    step as ⟨z, ez⟩
    rw [← getElem!_pos V.val i.val (by omega)] at ez
    refine spec_bind (read_vec (ez ▸ hv _ hi) rfl hc) fun g hg => ?_
    step as ⟨a, ea⟩
    unfold poly.syndrome_loop0_loop0
    refine spec_bind (index_loop _ (fun k (s : U32) => Is s (v i.val c.val - ∑ j ∈ range k,
        weight ((nats P.val).take (f.val + 1)) ((nats P.val).getD i.val 0) ((nats P.val).getD j 0) * v j c.val))
      (fun s => Is s (v i.val c.val - guess (nats P.val) v f.val c.val ((nats P.val).getD i.val 0))) _ _ _ (by simp)
      (hg.of_eq (by simp)) ?_ ?_) fun s hs => ?_
    · rintro j jt jt' s hj e hs
      simp only [poly.syndrome_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (read_vec hw.reads rfl (by omega)) fun a ha => ?_
      step as ⟨z, ez⟩
      rw [← getElem!_pos V.val j.val (by omega)] at ez
      exact spec_bind (read_vec (ez ▸ hv _ (by omega)) rfl hc) fun b hb => spec_bind (mul_is ha hb) fun d hd =>
        spec_bind (sub_is hs hd) fun t ht => (spec_ok _).2 ⟨_, rfl, ht.of_eq (by rw [sum_range_succ, sub_sub])⟩
    · rintro jt jt' s e hs
      simp only [poly.syndrome_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show a.val = f.val + 1 by omega] at hs⟩
    step as ⟨t, et⟩
    exact spec_bind (push_has hr (et ▸ hs) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
  · rintro it it' r e hr
    simp only [poly.syndrome_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ hr⟩

/-- The points and vectors hold the list `l`, whose vectors have `n` values. -/
def Lined (n : ℕ) (p : List U32) (s : List field.Shares) (l : List (ℕ × List Fq)) : Prop :=
  nats p = l.map (·.1) ∧ List.Forall₂ (fun s a => Holds s.val a.2 ∧ a.2.length = n) s l
theorem keep_spec {p : alloc.vec.Vec U32} {s : alloc.vec.Vec field.Shares} {bad : alloc.vec.Vec Bool} {n : ℕ} {l : List (ℕ × List Fq)}
    {k : Usize} (h : Lined n p.val s.val l) (hk : k.val = l.length) (hb : bad.val.length = l.length) (hm : l.length ≤ 256) :
    poly.decode_loop0_loop0 ⟨0#usize, k⟩ p s bad (alloc.vec.Vec.new U32) (alloc.vec.Vec.new field.Shares) ⦃ r =>
      Lined n r.1.val r.2.val (((List.range l.length).filter (!bad.val[·]!)).map (l.getD · (0, []))) ⦄ := by
  unfold poly.decode_loop0_loop0
  have l1 : p.val.length = l.length := by simpa using congrArg List.length h.1
  have l2 := h.2.length_eq
  have := @usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares) =>
    Lined n r.1.val r.2.val (((List.range k).filter (!bad.val[·]!)).map (l.getD · (0, [])))) _ _ _ _ (by simp) ⟨rfl, .nil⟩ ?_ ?_
  · rintro i it it' ⟨xs, vs⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [poly.decode_loop0_loop0.body, e, bind_tc_ok]
    have lf := List.length_filter_le (!bad.val[·]!) (List.range i.val)
    have lx := congrArg List.length h1; have lv := h2.length_eq
    simp only [nats_length, List.length_map, List.length_range] at lx lv lf
    step as ⟨b, eb⟩
    rw [← getElem!_pos bad.val i.val (by omega)] at eb
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by simp [← eb, c]), List.filter_nil, List.append_nil]; exact ⟨h1, h2⟩⟩
    · rename_i c
      step as ⟨x, ex⟩
      step as ⟨xs', exs⟩
      step as ⟨z, ez⟩
      simp only [clone32, bind_tc_ok]
      step as ⟨vs', evs⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, List.filter_cons_of_pos (by simp [← eb, c]), List.filter_nil, List.map_append]
      refine ⟨?_, ?_⟩
      · show nats xs'.val = _
        have := congrArg (·[i.val]?) h.1
        simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i.val < p.val.length by omega),
          List.getElem?_eq_getElem (show i.val < l.length by omega), Option.map_some, Option.some.injEq] at this
        rw [exs, nats_append, h1, List.map_append, List.map_singleton, List.map_singleton, List.getD_eq_getElem _ _ (by omega), ← this, ex]; rfl
      · show List.Forall₂ _ vs'.val _
        rw [evs]
        refine List.rel_append h2 (.cons ?_ .nil)
        rw [ez, ← getElem!_pos s.val i.val (by omega)]
        exact forall₂_place h.2 _ (by omega)
  · rintro it it' ⟨xs, vs⟩ e h
    simp only [poly.decode_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
theorem map_places {α : Type} (l : List α) (d : α) : (List.range l.length).map (l.getD · d) = l :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2]
theorem card_places (n : ℕ) (R : ℕ → Prop) [DecidablePred R] : #{i ∈ range n | R i} = ((List.range n).filter (decide <| R ·)).length := by
  induction n with
  | zero => simp
  | succ n ih => by_cases c : R n <;> simp [range_add_one, filter_insert, List.range_succ, List.filter_append, c, ih]
/-- The premises under which the decoder must give `g`. -/
structure Findable (f n : ℕ) (l g : List (ℕ × List Fq)) : Prop where
  (sub : g.Sublist l) (many : 2 * f + 1 ≤ g.length) (near : l.length ≤ g.length + f) (fits : OnCurves f n g)
  (all : ∀ a ∈ l, OnCurves f n (a :: g) → a ∈ g)
/-- The polynomial through the first `f + 1` points. -/
theorem guess_poly {L : List ℕ} {f : ℕ} (hd : L.Nodup) (hq : ∀ x ∈ L, x < q) (hf : f < L.length) (v : ℕ → ℕ → Fq) (c : ℕ) :
    ∃ T : Fq[X], T.natDegree ≤ f ∧ (∀ x : ℕ, guess L v f c x = T.eval (x : Fq)) ∧ (∀ k ≤ f, T.eval (L.getD k 0 : Fq) = v k c) ∧
      ∀ Q : Fq[X], Q.natDegree ≤ f → (∀ k ≤ f, Q.eval (L.getD k 0 : Fq) = v k c) → Q = T := by
  obtain ⟨T, h1, h2, h3, h4⟩ := interp (hd.sublist (List.take_sublist (f + 1) L)) (fun x hx => hq x (List.mem_of_mem_take hx)) (v · c)
  have e (k : ℕ) (hk : k < f + 1) : (L.take (f + 1)).getD k 0 = L.getD k 0 := by simp [List.getD_eq_getElem?_getD, hk]
  rw [List.length_take, min_eq_left hf] at h1 h2 h3 h4
  refine ⟨T, natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ (by exact_mod_cast h1)), fun x => ?_,
    fun k hk => e k (by omega) ▸ h3 k (by omega),
    fun Q dQ hQ => h4 Q (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dQ)) fun k hk => e k hk ▸ hQ k (by omega)⟩
  rw [← h2]
  exact sum_congr rfl fun j hj => by rw [e j (mem_range.1 hj)]

/-- The decoder gives what `Decodes` allows, on vectors of one length at distinct points below `q`. -/
@[step] theorem decode_spec (points : alloc.vec.Vec U32) (vectors : alloc.vec.Vec field.Shares) (f len : Usize)
    (l : List (ℕ × List Fq)) (hp : l.map (·.1) = nats points.val)
    (hv : List.Forall₂ (fun s a => Holds s.val a.2 ∧ a.2.length = len.val) vectors.val l)
    (hd : (nats points.val).Nodup) (hq : ∀ p ∈ nats points.val, p < q) (hf : f.val ≤ 64) (hm : points.val.length ≤ 256)
    (hn : len.val < 2 ^ 31) :
    poly.decode points vectors f len ⦃ r => ∃ d, Decodes f.val len.val l d ∧
      Option.Rel (fun (x : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares) g =>
        nats x.1.val = g.map (·.1) ∧ List.Forall₂ (fun s a => Holds s.val a.2) x.2.val g) r d ⦄ := by
  unfold poly.decode poly.decode_loop0
  rw [← hp] at hd hq
  have hm : l.length ≤ 256 := by simpa [← nats_length points.val, ← hp] using hm
  refine spec_bind (loop.spec_decr_nat
    (fun s : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares × Bool × Bool => if s.2.2.1 ∨ s.2.2.2 then 0 else s.1.val.length + 1)
    (fun s => ∃ k, Lined len.val s.1.val s.2.1.val k ∧ k.Sublist l ∧ (s.2.2.1 = true → 2 * f.val + 1 ≤ k.length ∧ OnCurves f.val len.val k) ∧
      ∀ g, Findable f.val len.val l g → g.Sublist k ∧ s.2.2.2 = false)
    (fun s : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares × Bool => ∃ k, Lined len.val s.1.val s.2.1.val k ∧ k.Sublist l ∧
      (s.2.2 = true → 2 * f.val + 1 ≤ k.length ∧ OnCurves f.val len.val k) ∧ ∀ g, Findable f.val len.val l g → g.Sublist k ∧ s.2.2 = true)
    _ _ ?_ ⟨l, ⟨hp.symm, hv⟩, .refl l, by simp, fun g hg => ⟨hg.sub, rfl⟩⟩) ?_
  · rintro ⟨p, s, settled, stuck⟩ ⟨k, h1, h2, h3, h4⟩
    dsimp only at h1 h3 h4
    show poly.decode_loop0.body f len p s settled stuck ⦃ _ ⦄
    unfold poly.decode_loop0.body
    split
    · rename_i c
      exact (spec_ok _).2 ⟨k, h1, h2, fun _ => h3 c, fun g hg => ⟨(h4 g hg).1, rfl⟩⟩
    split
    · rename_i c
      exact (spec_ok _).2 ⟨k, h1, h2, by simp, fun g hg => by simp [(h4 g hg).2] at c⟩
    rename_i c1 c2
    have lp : p.val.length = k.length := by simpa using congrArg List.length h1.1
    have ls := h1.2.length_eq; have lk := h2.length_le
    step as ⟨t, et⟩
    split
    swap
    · exact (spec_ok _).2 ⟨k, h1, h2, by simp, fun g hg => by have := (h4 g hg).1.length_le; have := hg.many; scalar_tac⟩
    have big : 2 * f.val + 1 ≤ k.length := by scalar_tac
    have np : nats p.deref.val = k.map (·.1) := by rw [deref_val, h1.1]
    have kd : (k.map (·.1)).Nodup := hd.sublist (h2.map _)
    have kq : ∀ x ∈ k.map (·.1), x < q := fun x hx => hq x ((h2.map _).subset hx)
    let v (i c : ℕ) : Fq := (k.getD i (0, [])).2.getD c 0
    have pt (i : ℕ) : (k.map (·.1)).getD i 0 = (k.getD i (0, [])).1 := by simp [List.getD_eq_getElem?_getD]; cases k[i]? <;> rfl
    have hv : ∀ i < k.length, Reads (s.deref.val[i]!).val len.val (v i) := fun i hi => by
      obtain ⟨a, b⟩ := forall₂_place h1.2 (0, []) (show i < s.val.length by omega)
      rw [deref_val]; exact b ▸ a.reads
    have lp' : p.deref.val.length = k.length := by rwa [deref_val]
    have ls' : s.deref.val.length = k.length := by rwa [deref_val]
    refine spec_bind (mismatch_spec (np ▸ kd) (np ▸ kq) lp' ls' hv (by omega) (by omega) hn) fun c hc => ?_
    rw [np] at hc
    have G := guess_poly kd kq (f := f.val) (by simp; omega) v
    split
    · rename_i e
      have hc := (hc.resolve_right fun x => by rw [e] at x; omega).2
      refine (spec_ok _).2 ⟨⟨k, h1, h2, fun _ => ⟨big, ?_⟩, fun g hg => ⟨(h4 g hg).1, rfl⟩⟩, by simp [c1, c2]⟩
      choose T t1 t2 t3 _ using G
      refine ⟨T, fun j hj => ⟨t1 j, fun a ha => ?_⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [← List.getD_eq_getElem _ (0, []) hi, ← pt]
      rcases le_or_gt i f.val with lo | lo
      exacts [(t3 j i lo).symm, (hc i hi lo j hj).symm.trans (t2 j _)]
    rename_i e
    obtain ⟨lc, i0, hi0, off⟩ := hc.resolve_left fun x => e x.1
    refine spec_bind (syndrome_spec (np ▸ kd) (np ▸ kq) lp' ls' hv (by omega) (by omega) lc) fun y hy =>
      spec_bind (suspects_spec (np ▸ kd) (np ▸ kq) lp' hy.deref.reads (by omega) (by omega)) fun bad ⟨lb, hb⟩ =>
      spec_bind (keep_spec h1 lp lb (by omega)) ?_
    rintro ⟨xs, vs⟩ g1
    rw [np] at hb
    have sub : (((List.range k.length).filter (!bad.val[·]!)).map (k.getD · (0, []))).Sublist k := by
      conv_rhs => rw [← map_places k (0, [])]
      exact List.filter_sublist.map _
    have lx : xs.val.length = _ := (nats_length _).symm.trans ((congrArg List.length g1.1).trans (List.length_map _))
    have le := sub.length_le
    refine (spec_ok _).2 ⟨⟨_, g1, sub.trans h2, by simp, fun g hg => ?_⟩, by
      have l0 : xs.val.length ≤ p.val.length := by omega
      have l1 : xs.len ≠ p.len → xs.val.length ≠ p.val.length := fun h e => h (UScalar.eq_of_val_eq e)
      clear * - c1 c2 l0 l1
      simp only [c1, c2, Bool.false_eq_true, false_or, if_false, decide_eq_true_eq]
      split
      · omega
      · have := l1 ‹_›; omega⟩
    obtain ⟨C, hC⟩ := hg.fits
    obtain ⟨dC, onC⟩ := hC _ lc
    obtain ⟨T, t1, t2, t3, t4⟩ := G c.val
    let ok (a : ℕ × List Fq) : Bool := decide (a.2.getD c.val 0 = (C c.val).eval (a.1 : Fq))
    have gk : g.Sublist (k.filter ok) := by
      have := (h4 g hg).1.filter ok
      rwa [List.filter_eq_self.2 fun a ha => decide_eq_true (onC a ha)] at this
    have same (i : ℕ) : (C c.val - T).eval (((k.map (·.1)).getD i 0 : ℕ) : Fq) ≠ v i c.val - guess (k.map (·.1)) v f.val c.val ((k.map (·.1)).getD i 0) ↔
        ¬ ok (k.getD i (0, [])) = true := by
      rw [eval_sub, t2, ne_eq, sub_left_inj, pt, eq_comm, decide_eq_true_iff]
    have split := List.length_eq_length_filter_add (l := k) ok
    have cnt : #{i ∈ range k.length | (C c.val - T).eval (((k.map (·.1)).getD i 0 : ℕ) : Fq) ≠
        v i c.val - guess (k.map (·.1)) v f.val c.val ((k.map (·.1)).getD i 0)} = (k.filter (!ok ·)).length := by
      conv_rhs => rw [← map_places k (0, []), List.filter_map, List.length_map]
      rw [card_places]
      exact congrArg _ (List.filter_congr fun i _ => by simp only [same]; simp)
    have := gk.length_le; have := hg.many; have := hg.near
    have mark := hb (C c.val - T) ((natDegree_sub_le _ _).trans (max_le dC t1)) (by omega)
    have kept : ((List.range k.length).filter (!bad.val[·]!)).map (k.getD · (0, [])) = k.filter ok := by
      conv_rhs => rw [← map_places k (0, []), List.filter_map]
      refine congrArg _ (List.filter_congr fun i hi => ?_)
      have := (mark i (List.mem_range.1 hi)).trans (same i)
      show (!bad.val[i]!) = ok (k.getD i (0, []))
      revert this
      cases bad.val[i]! <;> cases ok (k.getD i (0, [])) <;> simp
    rw [kept] at lx ⊢
    refine ⟨gk, decide_eq_false fun x => off ?_⟩
    have all : ∀ a ∈ k, ok a = true := List.length_filter_eq_length_iff.1 (lx.symm.trans ((congrArg UScalar.val x).trans lp))
    have on (i : ℕ) (hi : i < k.length) : (C c.val).eval (((k.map (·.1)).getD i 0 : ℕ) : Fq) = v i c.val := by
      rw [pt]; exact (of_decide_eq_true (all _ (List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi))).symm
    rw [t2, ← t4 _ dC fun j hj => on j (by omega), on i0 hi0]
  · rintro ⟨p, s, settled⟩ ⟨k, h1, h2, h3, h4⟩
    dsimp only at h1 h3 h4
    show (if settled = true then ok (some (p, s)) else ok none) ⦃ _ ⦄
    split
    · rename_i c
      refine (spec_ok _).2 ⟨some k, ⟨by simpa using ⟨h2, h3 c⟩, fun g a1 a2 a3 a4 a5 => congrArg some ?_⟩,
        .some ⟨h1.1, h1.2.imp fun _ _ h => h.1⟩⟩
      obtain ⟨C, hC⟩ := (h3 c).2
      have gk := (h4 g ⟨a1, a2, a3, a4, a5⟩).1
      refine (gk.eq_of_length_le (List.subperm_of_subset (hd.sublist (h2.map _)).of_map fun a ha => a5 a (h2.subset ha)
        ⟨C, fun j hj => ⟨(hC j hj).1, fun b hb => (hC j hj).2 b ?_⟩⟩).length_le).symm
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [ha, gk.subset hb]
    · rename_i c
      exact (spec_ok _).2 ⟨none, ⟨by simp, fun g a1 a2 a3 a4 a5 => absurd (h4 g ⟨a1, a2, a3, a4, a5⟩).2 c⟩, .none⟩
end Refine.Gyre
