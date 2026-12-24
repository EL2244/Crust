import Refine.GlazeLasting.Statement.Vectors
import Refine.GlazeLasting.Proof.Ring.Base
import Refine.GlazeProof.Proof.Runs
/-! # Vectors::new -/
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset
open Glaze (Runs Flow)

theorem pair_inj {a b u v k : ℕ} (hu : u < k) (hv : v < k) (e : a * k + u = b * k + v) : a = b ∧ u = v := by
  have h1 := congrArg (· / k) e
  simp only [mul_comm _ k, Nat.mul_add_div (show 0 < k by omega), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, add_zero] at h1
  subst h1; exact ⟨rfl, by omega⟩
theorem flatten_get {y : List (List ZQ)} {n l i : ℕ} (h : ∀ v ∈ y, v.length = n) (hl : l < y.length) (hi : i < n) (z : List ZQ) :
    (y.flatten ++ z).getD (l * n + i) 0 = (y[l]!)[i]! := by
  induction y generalizing l with
  | nil => simp at hl
  | cons a y ih =>
    have la := h a (by simp)
    rw [List.flatten_cons, List.append_assoc]
    cases l with
    | zero => rw [zero_mul, zero_add, List.getD_append _ _ _ _ (by omega), getD_bang]; rfl
    | succ l =>
      rw [List.getD_append_right _ _ _ _ (by rw [la, add_mul]; omega), la, show (l + 1) * n + i - n = l * n + i by rw [add_mul]; omega,
        ih (fun v hv => h v (by simp [hv])) (by simpa using hl)]; rfl
theorem chunks {α : Type} (D : ℕ → Option α) (S c : ℕ) : (List.range' 0 c).foldlM
    (fun t run => ((List.range' (4 * run) (min 4 (S - 4 * run))).mapM D).map (t ++ ·)) [] = (List.range (min (4 * c) S)).mapM D := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range'_concat, List.foldlM_append, ih, show min (4 * (c + 1)) S = min (4 * c) S + min 4 (S - 4 * c) by omega, List.range_add,
      List.mapM_append]
    have : (List.range (min 4 (S - 4 * c))).map (min (4 * c) S + ·) = List.range' (4 * c) (min 4 (S - 4 * c)) := by
      rw [List.range'_eq_map_range]; exact List.map_congr_left fun x hx => by have := List.mem_range.1 hx; omega
    rw [this]
    cases (List.range (min (4 * c) S)).mapM D <;> simp [Option.map_eq_bind, Function.comp_def]

/-- The places that meet D hold their values. -/
def Put (hat : List zq.four.Four) (S k : ℕ) (T : List (List ZQ)) (D : ℕ → ℕ → ℕ → Prop) : Prop := hat.length = 64 * S * k ∧
  ∀ g < 64, ∀ j < S, ∀ u < k, D g j u → IsFour (2 ^ 27) hat[(g * S + j) * k + u]! fun l => entry k T j u (4 * g + l)
theorem Put.congr {hat S k T D D'} (h : Put hat S k T D) (e : ∀ g < 64, ∀ j < S, ∀ u < k, D' g j u → D g j u) : Put hat S k T D' :=
  ⟨h.1, fun g hg j hj u hu d => h.2 g hg j hj u hu (e g hg j hj u hu d)⟩

variable [L : Quad.Laws] {hat : alloc.vec.Vec zq.four.Four} {drawn : alloc.vec.Vec zq.Zq} {T : List (List ZQ)} {v : List ZQ} (S k size first : Usize)
theorem put_group (l g : Usize) (hS : S.val ≤ 64) (hk : k.val ≤ 64) (hs : size.val = 256 * k.val) (hl : l.val < 4) (hj : first.val + l.val < S.val) (hg : g.val < 64)
    (hd : AreZ drawn.val v) (hv : ∀ i < size.val, v.getD (l.val * size.val + i) 0 = (T[first.val + l.val]!)[i]!)
    (h : Put hat.val S.val k.val T fun g' j _ => j < first.val + l.val ∨ (j = first.val + l.val ∧ g' < g.val)) :
    ring.Vectors.new_loop0_loop1_loop0_loop0 ⟨0#usize, k⟩ S k hat size drawn first l g ⦃ r =>
      Put r.val S.val k.val T fun g' j _ => j < first.val + l.val ∨ (j = first.val + l.val ∧ g' < g.val + 1) ⦄ := by
  have lv := lanes_val; have := usize_big
  unfold ring.Vectors.new_loop0_loop1_loop0_loop0
  refine range_loop _ k.val (fun u (s : alloc.vec.Vec zq.four.Four) => Put s.val S.val k.val T fun g' j u' =>
    j < first.val + l.val ∨ (j = first.val + l.val ∧ (g' < g.val ∨ (g' = g.val ∧ u' < u)))) _ _ _ rfl (by simp) (h.congr fun _ _ _ _ _ _ d => by simpa using d) ?_ ?_
  · rintro u it it' s hu e hs'
    have len := hs'.1
    have b0 : l.val * size.val ≤ 3 * (256 * 64) := Nat.mul_le_mul (by omega) (by omega)
    have b1 : g.val * S.val ≤ 63 * S.val := Nat.mul_le_mul_right _ (by omega)
    have b2 : (g.val * S.val + (first.val + l.val) + 1) * k.val ≤ 64 * S.val * k.val := Nat.mul_le_mul_right _ (by omega)
    have b3 : 64 * S.val * k.val ≤ 64 * 64 * 64 := Nat.mul_le_mul (by omega) hk
    have b4 : k.val * g.val ≤ k.val * 63 := Nat.mul_le_mul_left _ (by omega)
    rw [add_mul _ 1, one_mul] at b2
    unfold ring.Vectors.new_loop0_loop1_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have m1 : zq.four.LANES.val * k.val = 4 * k.val := by rw [lv]
    step as ⟨i1, h1⟩
    have m2 : i1.val * g.val = 4 * (k.val * g.val) := by rw [h1, m1]; ring
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨p, hp⟩
    step with L.gather (alloc.vec.Vec.deref drawn) p k (by rwa [deref_val]) (by omega) as ⟨y, hy⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have m3 : i6.val * k.val = (g.val * S.val + (first.val + l.val)) * k.val := by rw [h6, h5, h4, add_assoc]
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, len], fun g' hg' j hj' u' hu' d => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    rw [get_set]
    split_ifs with c
    · obtain ⟨e1, rfl⟩ := pair_inj (b := g.val * S.val + (first.val + l.val)) hu' hu (c.1.trans (by rw [h8, h7, m3]))
      obtain ⟨rfl, rfl⟩ := pair_inj hj' hj e1
      refine hy.congr fun a ha => ?_
      have : k.val * a ≤ k.val * 3 := Nat.mul_le_mul_left _ (by omega)
      rw [entry, ← hv _ (by rw [mul_add, ← mul_assoc, mul_comm k.val 4, mul_assoc]; omega)]
      congr 1; rw [mul_add, ← mul_assoc, mul_comm k.val 4, mul_assoc]; omega
    · refine hs'.2 g' hg' j hj' u' hu' ?_
      by_contra n
      obtain ⟨rfl, rfl, rfl⟩ : j = first.val + l.val ∧ g' = g.val ∧ u' = u.val := by omega
      exact c ⟨by omega, by omega⟩
  · rintro it s e hs'
    unfold ring.Vectors.new_loop0_loop1_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs'.congr fun _ _ _ _ _ _ d => by omega⟩

theorem put_run (c : Usize) (hS : S.val ≤ 64) (hk : k.val ≤ 64) (hs : size.val = 256 * k.val) (hc : c.val ≤ 4) (hj : first.val + c.val ≤ S.val)
    (hd : AreZ drawn.val v) (hv : ∀ l < c.val, ∀ i < size.val, v.getD (l * size.val + i) 0 = (T[first.val + l]!)[i]!)
    (h : Put hat.val S.val k.val T fun _ j _ => j < first.val) :
    ring.Vectors.new_loop0_loop1 ⟨0#usize, c⟩ S k hat size drawn first ⦃ r => Put r.val S.val k.val T fun _ j _ => j < first.val + c.val ⦄ := by
  have lv := lanes_val; have dv := degree_val
  unfold ring.Vectors.new_loop0_loop1
  refine range_loop _ c.val (fun l (s : alloc.vec.Vec zq.four.Four) => Put s.val S.val k.val T fun _ j _ => j < first.val + l) _ _ _ rfl (by simp) h ?_ ?_
  · rintro l it it' s hl e hs'
    unfold ring.Vectors.new_loop0_loop1.body ring.Vectors.new_loop0_loop1_loop0
    simp only [e, bind_tc_ok]
    step as ⟨n, hn⟩
    rw [dv, lv] at hn
    refine spec_bind (range_loop _ 64 (fun g (s : alloc.vec.Vec zq.four.Four) => Put s.val S.val k.val T fun g' j _ =>
      j < first.val + l.val ∨ (j = first.val + l.val ∧ g' < g)) (fun s => Put s.val S.val k.val T fun _ j _ => j < first.val + (l.val + 1)) _ _ hn (by simp)
      (hs'.congr fun _ _ _ _ _ _ d => by simpa using d) ?_ ?_) fun r hr => spec_ok _ |>.2 ⟨_, rfl, hr⟩
    · rintro g it it' s hg e hs'
      unfold ring.Vectors.new_loop0_loop1_loop0.body
      simp only [e, bind_tc_ok]
      step with put_group S k size first l g hS hk hs (by omega) (by omega) hg hd (hv _ hl) hs' as ⟨r, hr⟩
      exact ⟨_, rfl, hr⟩
    · rintro it s e hs'
      unfold ring.Vectors.new_loop0_loop1_loop0.body
      simp only [e, bind_tc_ok]
      exact spec_ok _ |>.2 ⟨_, rfl, hs'.congr fun _ _ _ _ _ _ d => by omega⟩
  · rintro it s e hs'
    unfold ring.Vectors.new_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs'⟩

/-- The stream of a_j. -/
def flow (store sid : Std.Array U8 64#usize) (j : ℕ) : Flow := Glaze.stream Glaze.cshake "glaze-lasting/vector" [bytes store.val, bytes sid.val, Glaze.two j]
omit L in
theorem starts_spec [M : Many.Laws] (store sid : Std.Array U8 64#usize) (b : Usize) (hS : S.val ≤ 64) (hb : b.val = first.val + 4) (hf : first.val ≤ S.val)
    (st : alloc.vec.Vec zq.many.Start) (h0 : st.val = []) : ring.Vectors.new_loop0_loop0 ⟨first, b⟩ store sid S st ⦃ r =>
      List.Forall₂ IsStart r.val ((List.range' first.val (min 4 (S.val - first.val))).map (flow store sid)) ⦄ := by
  have := usize_big
  unfold ring.Vectors.new_loop0_loop0
  refine range_loop _ (first.val + 4) (fun j (s : alloc.vec.Vec zq.many.Start) => first.val ≤ j ∧
    List.Forall₂ IsStart s.val ((List.range' first.val (min (j - first.val) (S.val - first.val))).map (flow store sid))) _ _ _ hb (by simp) ⟨le_rfl, by simp [h0]⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have len : s.val.length = min (j.val - first.val) (S.val - first.val) := by simpa using h2.length_eq
    unfold ring.Vectors.new_loop0_loop0.body
    simp only [e, bind_tc_ok, lift, Std.uncurry_apply_pair]
    split
    · next lt =>
      have lt : j.val < S.val := lt
      have sp : Spells (Rust.toStr "glaze-lasting/vector") "glaze-lasting/vector" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
      refine spec_bind (M.plain _ _ sp (by simp) ⟨by simp, by simp⟩) fun y hy => ?_
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [hs', show min (j.val + 1 - first.val) (S.val - first.val) = min (j.val - first.val) (S.val - first.val) + 1 by omega, List.range'_concat, List.map_append]
      refine List.rel_append h2 (.cons ?_ .nil)
      have : (UScalar.cast .U16 j).val = first.val + 1 * min (j.val - first.val) (S.val - first.val) := by scalar_tac
      simpa [flow, parts, u16_to_le, this, Glaze.two] using hy
    · next ge =>
      have ge : ¬ j.val < S.val := ge
      exact spec_ok _ |>.2 ⟨_, rfl, by omega, by rwa [show min (j.val + 1 - first.val) (S.val - first.val) = min (j.val - first.val) (S.val - first.val) by omega]⟩
  · rintro it s e ⟨h1, h2⟩
    unfold ring.Vectors.new_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by rwa [Nat.add_sub_cancel_left] at h2⟩

omit L in
theorem mapM_length {α β : Type} {D : α → Option β} {l : List α} {y : List β} (h : l.mapM D = some y) : y.length = l.length := by
  induction l generalizing y with
  | nil => simp at h; simp [h]
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases ha : D a <;> cases hl : l.mapM D <;> simp [ha, hl] at h
    rw [← h]; simp [ih hl]

theorem new_spec [A : Arith.Laws] [M : Many.Laws] (store sid : Std.Array U8 64#usize) (hS : S.val ≤ 64) (hk : k.val ≤ 64) :
    Runs (ring.Vectors.new store sid S k) (vectors (bytes store.val) (bytes sid.val) S.val k.val) fun r a => IsVectors r k.val a ∧ a.length = S.val := by
  have dv := degree_val; have lv := lanes_val; have := usize_big
  have nv : lanes.LANES.val = 4 := by unfold lanes.LANES; rfl
  unfold ring.Vectors.new
  have b3 : 64 * S.val * k.val ≤ 64 * 64 * 64 := Nat.mul_le_mul (by omega) hk
  refine Runs.step ?_; step as ⟨i, hi⟩
  rw [dv, lv] at hi
  have m1 : i.val * S.val = 64 * S.val := by rw [hi]
  refine Runs.step ?_; step as ⟨i1, h1⟩
  have m2 : i1.val * k.val = 64 * S.val * k.val := by rw [h1, m1]
  refine Runs.step ?_; step as ⟨i2, h2⟩
  refine Runs.step ?_; step with fours_spec as ⟨hat, hh⟩
  have m3 : params.DEGREE.val * k.val = 256 * k.val := by rw [dv]
  refine Runs.step ?_; step as ⟨size, hs⟩
  have m4 : lanes.LANES.val * size.val = 4 * size.val := by rw [nv]
  refine Runs.step ?_; step as ⟨i3, h3⟩
  refine Runs.step ?_; step with zeros_spec as ⟨drawn, hd⟩
  refine Runs.step ?_; step as ⟨c, hc⟩
  rw [nv] at hc
  have e : vectors (bytes store.val) (bytes sid.val) S.val k.val = ((List.range' (0#usize).val (c.val - (0#usize).val)).foldlM
      (fun t run => ((List.range' (4 * run) (min 4 (S.val - 4 * run))).mapM fun j => drawsQ (flow store sid j) size.val).map (t ++ ·)) []).map id := by
    rw [Option.map_id, show (0#usize).val = 0 from rfl, Nat.sub_zero, chunks, show min (4 * c.val) S.val = S.val by omega, hs, m3]
    simp only [vectors, flow, id]
  rw [e]
  refine Runs.map (Q := fun (r : alloc.vec.Vec zq.four.Four) t => t.length = S.val ∧ Put r.val S.val k.val t fun _ _ _ => True) ?_ fun r t _ ⟨h1, h2⟩ =>
    spec_ok _ |>.2 ⟨⟨h1.symm, rfl, h1 ▸ hS, hk, h1 ▸ h2.1, fun g hg j hj u hu => by rw [id, h1] at hj ⊢; exact h2.2 g hg j hj u hu trivial⟩, h1⟩
  unfold ring.Vectors.new_loop0
  refine Runs.index_loop _ _ (fun run (s : alloc.vec.Vec zq.four.Four × alloc.vec.Vec zq.Zq) t => t.length = min (4 * run) S.val ∧
    Put s.1.val S.val k.val t (fun _ j _ => j < t.length) ∧ s.2.val.length = 4 * size.val ∧ ∃ d, AreZ s.2.val d) _ _ _ _ _ (by simp)
    ⟨by simp, ⟨by simp [hh, h2, m2], fun _ _ _ _ _ _ d => by simp at d⟩, by simp [hd, h3, m4], _, hd ▸ (Pt.replicate A.zero _).areZ⟩ ?_ ?_
  · rintro run it it' ⟨s, w⟩ t - hr e ⟨h1, h2, h3, d, h4⟩
    dsimp only at h1 h2 h3 h4
    unfold ring.Vectors.new_loop0.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    have m5 : lanes.LANES.val * run.val = 4 * run.val := by rw [nv]
    refine Runs.step ?_; step as ⟨first, hf⟩
    refine Runs.step ?_; step as ⟨b, hb⟩
    refine Runs.step ?_
    step with starts_spec S first store sid b hS (by omega) (by omega) (alloc.vec.Vec.with_capacity zq.many.Start lanes.LANES) rfl as ⟨st, hst⟩
    have len : st.val.length = min 4 (S.val - first.val) := by simpa using hst.length_eq
    have ls : (alloc.vec.Vec.deref st).length = st.val.length := by simp [Slice.length]
    have fit : st.val.length * size.val ≤ 4 * size.val := Nat.mul_le_mul_right _ (by omega)
    have := M.fill (alloc.vec.Vec.deref st) size w.slice (by rw [deref_val]; exact hst) (by omega) (by rw [ls]; exact fit.trans_eq h3.symm)
    rw [List.mapM_map, show first.val = 4 * run.val by omega] at this
    refine Runs.map this fun r y hy ⟨a1, a2, a3, a4⟩ => ?_
    have ly : y.length = st.val.length := by rw [mapM_length hy, List.length_range', len, hf, m5]
    have all : AreZ r.val (y.flatten ++ d.drop (st.val.length * size.val)) := by
      rw [← List.take_append_drop (st.val.length * size.val) r.val, ← ls, a4]
      exact List.rel_append a2 (List.forall₂_drop _ h4)
    have tl : t.length = first.val := by omega
    step with put_run (drawn := ⟨r⟩) (T := t ++ y) S k size first (alloc.vec.Vec.len st) hS hk (hs.trans m3) (by simp; omega) (by simp; omega) all
      (fun l hl i hi => by
        rw [flatten_get a3 (by simpa [ly] using hl) hi, List.getElem!_append_right _ _ _ (by omega), ← tl, Nat.add_sub_cancel_left])
      ⟨h2.1, fun g hg j hj u hu lt => (h2.2 g hg j hj u hu (tl ▸ lt)).congr fun l _ => by
        rw [entry, entry, List.getElem!_append_left _ _ _ (tl ▸ lt)]⟩ as ⟨q, hq⟩
    refine ⟨_, rfl, by rw [List.length_append]; omega, hq.congr fun _ _ _ _ _ _ lt => ?_, a1.trans h3, _, all⟩
    simpa [tl, ly] using lt
  · rintro it it' ⟨s, w⟩ t e ⟨h1, h2, _⟩
    unfold ring.Vectors.new_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by omega, h2.congr fun _ _ _ _ _ _ _ => by omega⟩

omit L in
theorem drawnClaim : DrawnClaim := ⟨fun store sid S k hS _ hk => new_spec S k store sid hS hk⟩
end Refine.GlazeLasting.Ring
