import Refine.Frazil.Proof.Tables.Deeper
/-! # Shared coins follow their script -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.tables (Gates Value Terms Table)
open frazil.tables.levers (Deeper Lanes)
variable {C B S : Type} (L : Lanes C S B) (c : C)

/-- Runs of lanes as numbers. -/
def runs (l : List (B × Usize × Usize)) : List (B × ℕ × ℕ) := l.map fun x => (x.1, x.2.1.val, x.2.2.val)
theorem word_val (x : Usize) : (⟨.ofNat _ x.val⟩ : Usize) = x := by cases x; simp only [UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem join_sim (s : Slice (B × Usize × Usize)) {l} (h : runs s.val = l) : Sim (L.join c s) ((wide L).join l c) Eq := by
  subst h
  have : (runs s.val).map (fun x => (x.1, (⟨.ofNat _ x.2.1⟩ : Usize), (⟨.ofNat _ x.2.2⟩ : Usize))) = s.val := by
    rw [runs, List.map_map]
    exact List.map_id'' (fun x => by simp only [Function.comp, word_val]) _
  simp only [wide, this, slice_val]; exact .refl _
theorem wide_ops : (wide L).toOps = calls L.GatesInst := rfl
theorem wide_sum : (wide L).sum = (calls L.GatesInst).sum := rfl
theorem wide_keep : (wide L).keep = (calls L.GatesInst).keep := rfl
theorem mul_spec' (g i : Usize) (hg : g.val * 64 ≤ Usize.max) (hi : i.val ≤ 64) : (g * i : Result Usize) ⦃ r => r.val = g.val * i.val ⦄ := by
  have : g.val * i.val ≤ g.val * 64 := Nat.mul_le_mul_left _ hi
  step as ⟨r, hr⟩
  exact hr
theorem array_val {α : Type} {n : Usize} (l : List α) (h) : (Array.make n l h).to_slice.val = l := by simp
variable (g : Usize) (hg : g.val * 64 ≤ Usize.max)
include hg

theorem counted_sim (n d zero : B) (i : Usize) (hi : i.val < 64) :
    Sim (tables.levers.counted L c (n, d, zero) i g) (counted (wide L) g.val zero n d i.val c) Eq := by
  have := coins_val
  have := small_max
  unfold tables.levers.counted counted
  simp only [lift, bind_tc_ok, run_bind, wide_sum]
  refine .bind' (sum_sim _ c _ (array_val _ _) false) ?_
  rintro ⟨stay, c1⟩ _ rfl
  simp only [uncurry_apply_pair]
  refine .step (P := fun x => x.val = i.val + 1) (by step*) fun a ha => ?_
  by_cases e : i.val < 4
  · rw [if_pos (by scalar_tac), if_pos e]
    refine .step (P := fun x => x.val = i.val + 1) (by step*) fun b hb => ?_
    refine .step (mul_spec' g b hg (by omega)) fun x hx => ?_
    simp only [run_bind]
    refine .bind' (join_sim L c1 _ (by simp [runs, hx, hb])) ?_
    rintro ⟨low, c2⟩ _ rfl
    simp only [uncurry_apply_pair]
    refine .step (P := fun x => x.val = i.val + 1) (by step*) fun b hb => ?_
    refine .step (mul_spec' g b hg (by omega)) fun x hx => ?_
    refine .bind' (join_sim L c2 _ (by simp [runs, hx, hb]; omega)) ?_
    rintro ⟨high, c3⟩ _ rfl
    exact sum_sim _ c3 _ (array_val _ _) false
  · rw [if_neg (by scalar_tac), if_neg e]
    refine .step (P := fun x => x.val = 4) (by step*) fun b hb => ?_
    refine .step (mul_spec' g b hg (by omega)) fun x hx => ?_
    simp only [run_bind, run_pure, bind_tc_ok]
    refine .bind' (join_sim L c1 _ (by simp [runs, hx, hb]; omega)) ?_
    rintro ⟨high, c3⟩ _ rfl
    exact sum_sim _ c3 _ (array_val _ _) false

theorem counter_sim (deep : B) : Sim (tables.levers.counter L c deep g) (counter (wide L) g.val deep c)
    fun a b => a.1.1.val = b.1.1 ∧ a.1.1.val.length = 64 ∧ a.1.2 = b.1.2 ∧ a.2 = b.2 := by
  have := coins_val
  have := small_max
  unfold tables.levers.counter counter
  simp only [lift, bind_tc_ok, run_bind, wide_sum]
  refine .bind' (join_sim L c _ (by simp [runs])) ?_
  rintro ⟨first, c1⟩ _ rfl
  refine .bind' (sum_sim _ c1 _ (array_val _ _) false) ?_
  rintro ⟨zero, c2⟩ _ rfl
  refine .bind' (sum_sim _ c2 _ (array_val _ _) true) ?_
  rintro ⟨one, c3⟩ _ rfl
  refine .bind' (counted_sim L c3 g hg one first zero 0#usize (by simp)) ?_
  rintro ⟨n, c4⟩ _ rfl
  simp only [uncurry_apply_pair]
  unfold tables.levers.counter_loop
  rw [foldlM_run]
  refine .bind' (R := fun a b => a.2.val = b.1.1 ∧ a.2.val.length = 64 ∧ a.1 = b.2) (Sim.loop _ _
    (fun k (s : C × alloc.vec.Vec B × B) t => s.2.1.val = t.1.1 ∧ s.2.1.val.length = k ∧ s.2.2 = t.1.2 ∧ s.1 = t.2) _ tables.levers.GROUP ?_ ?_ 63 1#usize _ _
    (by simp [group_val]) ⟨into_val _ _, by rw [into_val]; rfl, rfl, rfl⟩) ?_
  · rintro i it it' ⟨c, out, n⟩ ⟨⟨_, _⟩, _⟩ hi e ⟨rfl, e2, rfl, rfl⟩
    rw [group_val] at hi
    dsimp only at e2
    simp only [tables.levers.counter_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map, run_bind, lift, wide_keep]
    refine .step (mul_spec' g i hg hi.le) fun x hx => ?_
    have rest : ∀ v : alloc.vec.Vec (B × Usize × Usize), v.val = List.replicate (min (i.val + 1) 5) (deep, x, g) → Sim (do
        let (here, c1) ← L.join c v.deref
        let (t, c2) ← L.GatesInst.keep c1 (alloc.slice.Slice.into_vec (Array.make 1#usize [(here, n)]).to_slice) none
        let out1 ← alloc.vec.Vec.push out t
        let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice B) out1 i
        let (n1, c3) ← tables.levers.counted L c2 (n, t1, zero) i g
        ok (ControlFlow.cont (it', c3, out1, n1) : ControlFlow _ (C × alloc.vec.Vec B)))
        ((wide L).join (List.replicate (min (i.val + 1) 5) (deep, g.val * i.val, g.val)) c >>= fun a =>
          (calls L.GatesInst).keep [(a.1, n)] none a.2 >>= fun r => counted (wide L) g.val zero n r.1 i.val r.2 >>= fun r1 =>
            ok ((out.val ++ [r.1], r1.1), r1.2))
        fun r t' => ∃ s', r = .cont (it', s') ∧ s'.2.1.val = t'.1.1 ∧ s'.2.1.val.length = i.val + 1 ∧ s'.2.2 = t'.1.2 ∧ s'.1 = t'.2 := fun v hv => by
      refine .bind' (join_sim L c _ (by rw [deref_val, hv]; simp [runs, hx])) ?_
      rintro ⟨here, c1⟩ _ rfl
      refine .bind' (keep_sim _ c1 _ (into_val _ _) none) ?_
      rintro ⟨d, c2⟩ _ rfl
      simp only [uncurry_apply_pair]
      refine .step (P := fun o => o.val = out.val ++ [d]) (by step*) fun o ho => ?_
      refine .step (P := fun y => y = d) (by
        have : i.val < o.val.length := by simp [ho, e2]
        step as ⟨y, hy⟩; simp [hy, ho, ← e2]) fun y hy => ?_
      subst hy
      refine .bind' (counted_sim L c2 g hg n y zero i hi) ?_
      rintro ⟨n1, c3⟩ _ rfl
      exact .ret ⟨_, rfl, ho, by simp [ho, e2], rfl, rfl⟩
    split
    · refine .step (P := fun x => x.val = i.val + 1) (by step*) fun b hb => ?_
      refine .step (P := fun v => v.val = List.replicate (min (i.val + 1) 5) (deep, x, g))
        (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => by rw [hv.1, hb, min_eq_left (by scalar_tac)]) rest
    · refine .step (P := fun v => v.val = List.replicate (min (i.val + 1) 5) (deep, x, g))
        (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => by rw [hv.1, coins_val, min_eq_right (by scalar_tac)]) rest
  · rintro it it' ⟨c, out, n⟩ u e h
    exact ⟨(c, out), by simp only [tables.levers.counter_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.1, group_val ▸ h.2.1, h.2.2.2⟩
  rintro ⟨c5, out⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, e, rfl⟩
  exact .ret ⟨rfl, e, rfl, rfl⟩

theorem lent_sim (x : Value B) (j : Usize) (hj : j.val < 5) : Sim (tables.levers.lent L c x j g) (lent (wide L) g.val j.val x c) Eq := by
  unfold tables.levers.lent
  cases x
  · exact .ret rfl
  · simp only [lent, run_map, lift, bind_tc_ok]
    refine .step (mul_spec' g j hg (by omega)) fun x hx => ?_
    refine .bind' (join_sim L c _ (by simp [runs, hx])) ?_
    rintro ⟨t, c1⟩ _ rfl
    exact .ret rfl

variable [Inhabited B]
theorem takes_sim (d : Slice B) {l} (hl : d.val = l) (hd : l.length = 64) (zero : B) (j : Usize) (hj : j.val < 5) :
    Sim (tables.levers.takes L c (d, zero) j g) (takes (wide L) g.val l zero j.val c) Eq := by
  subst hl
  have := small_max
  unfold tables.levers.takes tables.levers.takes_loop takes
  generalize hf : (fun i => if i < j.val then (zero, 0, g.val) else (d.val[i]!, g.val * j.val, g.val)) = f
  refine .step (P := fun v => runs v.val = (List.range 64).map f) ?_ fun v hv => join_sim L c _ (by rw [deref_val, hv])
  refine index_loop _ (fun k (o : alloc.vec.Vec (B × Usize × Usize)) => runs o.val = (List.range k).map f) _ _ _ _ (by simp)
    (by simp [runs, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' o hi en ho
    rw [group_val] at hi
    have : o.val.length = i.val := by simpa [runs] using congrArg List.length ho
    unfold tables.levers.takes_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, uncurry_apply_pair]
    split
    · step as ⟨o', h'⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.map_append, ← ho, h', ← hf]
      simp [runs, show i.val < j.val by scalar_tac]
    · step as ⟨y, hy⟩
      step with mul_spec' g j hg (by omega) as ⟨x, hx⟩
      step as ⟨o', h'⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.map_append, ← ho, h', ← hf]
      simp [runs, show ¬ i.val < j.val by scalar_tac, hx, hy, hd, hi]
  · intro it it' o en ho
    unfold tables.levers.takes_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, group_val ▸ ho⟩

omit hg in
theorem picked_sim (all pick : Slice B) {l p : List B} (hl : all.val = l) (hp : pick.val = p) (w : ℕ) (hw : w ≤ 7) (ha : l.length = 2 ^ w)
    (h : p.length < 2 ^ 16) : Sim (tables.levers.picked L.GatesInst c all pick) (picked (wide L) l p c) Eq := by
  subst hl hp
  unfold tables.levers.picked picked tables.levers.picked_loop
  refine .step (new_spec _) fun t ht => ?_
  rw [run_bind, foldlM_index, foldlM_run]
  refine .bind' (R := fun a b => Built (2 ^ 16) (a.2, a.1) b)
    (Sim.loop _ _ (fun k s t => Built k (s.2, s.1) t) _ pick.len ?_ ?_ _ 0#usize _ _ (by simp) ⟨ht.1, ht.2, rfl⟩) ?_
  · rintro i it it' ⟨c, t⟩ ⟨u, c'⟩ hi e ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    subst e1 e3
    have hi : i.val < pick.val.length := by simpa using hi
    simp only [tables.levers.picked_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map, wide_ops]
    refine .bind' (function_sim _ c all _ _ w hw ha fun j _ => by
      rw [show (1#u128).val = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]) ?_
    rintro ⟨s, c1⟩ _ ⟨rfl, -⟩
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨x, hx⟩
    step with add_spec _ t (.Bits x) s i.val e2 (by omega) as ⟨t', a1, a2⟩
    exact ⟨_, rfl, by rw [a1, hx, index_eq], a2, rfl⟩
  · rintro it it' ⟨c, t⟩ u e h'
    exact ⟨_, by simp only [tables.levers.picked_loop.body, e, bind_tc_ok, uncurry_apply_pair], h'.1, h'.2.1.mono (by simp; omega), h'.2.2⟩
  rintro ⟨c, t⟩ ⟨_, _⟩ ⟨rfl, s, rfl⟩
  exact end_sim _ c t (s.2.trans_lt (by norm_num))

variable {T : Deeper} {w t : ℕ}
omit hg in
theorem own_bit_sim (h : FitDeeper T w t) (i : Usize) (hi : i.val < w) (all zeros : Slice B) {l z : List B} (hl : all.val = l) (hz : zeros.val = z)
    (ha : l.length = 2 ^ (w - 2)) (hn : z.length = 17) (other : Value B) :
    Sim (tables.levers.own_bit L c (T, i) all zeros other) (ownBit (wide L) T w l z other i.val c) fun a b => Built 129 a b ∧ a.1.one = false := by
  obtain ⟨w3, w7, -⟩ := h.le
  obtain ⟨r1, r2, -⟩ := h.rows
  have := small_max
  have h5 : 2 ^ (w - 2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have last : ∀ a, coeff (fun j => (ownAt T w 17 j).testBit i.val) a = false := fun a => by
    have : (fun j => (ownAt T w 17 j).testBit i.val) = fun _ => false := funext fun j => by
      rw [ownAt, getElem!_neg _ _ (by simp [r1])]; simp
    rw [this]; simp [coeff]
  unfold tables.levers.own_bit ownBit
  simp only [uncurry_apply_pair, run_bind, run_map, wide_ops]
  refine .step (width_spec h) fun a ha' => ?_
  refine .step (P := fun x => x.val = w - 2) (by step*) fun b hb => ?_
  refine .step (forms_of_spec _ _ b i (by omega) (by omega) (by simp [own_val]) (by rw [deref_val, r1, hb, own_val])) fun forms hf => ?_
  refine .step (gaps_spec h i (by omega)) fun gaps hg => ?_
  rw [own_val, hb, deref_val] at hf
  refine .step (P := fun v => v.val = forms.val ++ [0#u128]) (by have := hf.1; step*) fun v hv => ?_
  refine .bind' (bit_of_sim L.GatesInst c all zeros v.deref hl hz (fun G => coeff fun j => (ownAt T w G j).testBit i.val) (by omega)
    (by rw [deref_val, hv]; simp [hf.1, hn]) fun G hG a ha => ?_) ?_
  · rw [deref_val, hv]
    rcases Nat.lt_or_eq_of_le (hn ▸ hG) with k | rfl
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), index_eq, hf.2 G k a (by omega)]; rfl
    · rw [last, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]; simp
  rintro ⟨x, c1⟩ ⟨_, _⟩ ⟨⟨rfl, s, rfl⟩, one⟩
  simp only [uncurry_apply_pair]
  refine .step (changes_spec _ _ zeros 0#usize (by simp) (by rw [deref_val, hz, hg.1, hn])) fun u hu => ?_
  refine .step (P := fun y => y = gaps.val[0]!) (by have := hg.1; step as ⟨y, e⟩; rw [e, index_eq]) fun y hy => ?_
  have bit : ∀ G ≤ 17, (gaps.val[G]!).val.testBit 0 = gapAt T w i.val G := fun G hG => by rw [hg.2 G hG]; cases gapAt T w i.val G <;> rfl
  have e0 : decide (y = 1#u128) = gapAt T w i.val 0 := by
    rw [hy, Bool.eq_iff_iff, decide_eq_true_eq, UScalar.eq_equiv, hg.2 0 (by omega)]; cases gapAt T w i.val 0 <;> simp
  rw [e0]
  refine .bind' (total_sim _ c1 _ ?_ _) ?_
  · rw [deref_val, hu, deref_val, hz, hn]
    congr 1
    exact List.filter_congr fun G hG => by have := List.mem_range.1 hG; rw [show (0#usize).val = 0 from rfl, bit G (by omega), bit _ (by omega)]
  rintro ⟨s', c2⟩ b r
  have k := summed_zero ⟨17, le_rfl, gapAt_last h i.val⟩ r
  obtain rfl := r.1
  refine .last ?_
  simp only [uncurry_apply_pair]
  step with add_spec _ x other s' 128 s (by norm_num) as ⟨x', a1, a2⟩
  exact ⟨⟨a1, a2, rfl⟩, (congrArg Form.one a1).trans ((one_add _ _ _ (.inr k)).trans (one ⟨17, hn.ge, last 0⟩))⟩

theorem shared_sim (h : FitDeeper T w t) (own coins : Slice B) (h1 : w + 15 ≤ own.val.length) (h2 : own.val.length < 2 ^ 16)
    (h3 : coins.val.length = w + t - 18) :
    Sim (tables.levers.shared L c T (own, coins) g) (shared (wide L) g.val T w own.val coins.val c) (Made w fun x => x.one = false) := by
  obtain ⟨w3, w7, -⟩ := h.le
  have t18 := h.sizes.2.1
  have := small_max
  have := own_val
  unfold tables.levers.shared shared
  simp only [uncurry_apply_pair, run_bind, wide_ops]
  refine .step (width_spec h) fun n hn => ?_
  refine .step (P := fun x => x.val = w - 1) (by step*) fun a ha => ?_
  refine .step (P := fun s => s.val = coins.val.take (w - 1)) (by
    have : a.val ≤ coins.length := by simp only [Slice.length]; omega
    step as ⟨s, e, _⟩; simp [e, ha, List.slice]) fun s1 e1 => ?_
  refine .step (P := fun x => x.val = w - 1) (by step*) fun a ha => ?_
  refine .step (P := fun s => s.val = coins.val.drop (w - 1)) (by
    have : a.val ≤ coins.length := by simp only [Slice.length]; omega
    step as ⟨s, e, _⟩; rw [e, ha]) fun s2 e2 => ?_
  have l1 : s1.val.length = w - 1 := by rw [e1, List.length_take]; omega
  have l2 : s2.val.length = t - 17 := by rw [e2, List.length_drop]; omega
  rw [← e1, ← e2, ← deref_val T.deep]
  refine .bind' (rows_sim _ c _ s1 s2 (by rw [l1, l2, deref_val]; exact h.rows.2.2)) ?_
  rintro ⟨terms, c1⟩ ⟨_, _⟩ ⟨⟨rfl, k1, rfl⟩, k2⟩
  simp only [uncurry_apply_pair]
  refine .bind' (ends_sim _ c1 terms fun t ht => (k2 t ht).1) ?_
  rintro ⟨deep, c2⟩ ⟨_, _⟩ ⟨rfl, k3, rfl⟩
  simp only [uncurry_apply_pair, List.map_id] at k1 k3 ⊢
  refine .step (P := fun x => x.val = w - 2) (by step*) fun a ha => ?_
  refine .step (P := fun s => s.val = own.val.take (w - 2)) (by step as ⟨s, e, _⟩; simp [e, ha, List.slice]) fun s3 e3 => ?_
  have l3 : s3.val.length = w - 2 := by rw [e3, List.length_take]; omega
  rw [← e3]
  refine .bind' (products_sim _ c2 s3 (by omega) (by omega)) ?_
  rintro ⟨all, c3⟩ ⟨_, _⟩ ⟨rfl, k4, rfl⟩
  simp only [uncurry_apply_pair, List.map_id, l3] at k4 ⊢
  refine .step (P := fun x => x.val = w - 2) (by step*) fun a ha => ?_
  refine .step (P := fun x => x.val = w - 2) (by step*) fun b hb => ?_
  refine .step (P := fun x => x.val = w + 15) (by step*) fun d hd => ?_
  refine .step (P := fun s => s.val = (own.val.drop (w - 2)).take 17)
    (by step as ⟨s, e, _⟩; rw [e, ha, hd, List.slice, show w + 15 - (w - 2) = 17 by omega]) fun s4 e4 => ?_
  have l4 : s4.val.length = 17 := by rw [e4, List.length_take, List.length_drop]; omega
  rw [← e4]
  refine .bind' (prefixes_sim _ c3 s4 (by omega)) ?_
  rintro ⟨zeros, c4⟩ ⟨_, _⟩ ⟨rfl, k5, rfl⟩
  simp only [uncurry_apply_pair, List.map_id, l4] at k5 ⊢
  refine .step (P := fun x => x.val = w - 2) (by step*) fun b hb => ?_
  refine .step (P := fun x => x.val = w + 15) (by step*) fun d hd => ?_
  refine .step (P := fun s => s.val = own.val.drop (w + 15)) (by step as ⟨s, e, _⟩; rw [e, hd]) fun s6 e6 => ?_
  refine .bind' (picked_sim L c4 _ s6 (deref_val all) e6 (w - 2) (by omega) k4 (by rw [List.length_drop]; omega)) ?_
  rintro ⟨other, c5⟩ _ rfl
  simp only [uncurry_apply_pair]
  refine .step (P := fun x => x.val = 16) (by step*) fun b hb => ?_
  refine .step (P := fun y => y = zeros.val[16]!) (by step as ⟨y, e⟩; rw [e, index_eq, hb]) fun y hy => ?_
  subst hy
  refine .bind' (counter_sim L c5 g hg _) ?_
  rintro ⟨⟨d, zero⟩, c6⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, k6, rfl, rfl⟩
  simp only [uncurry_apply_pair] at k6 ⊢
  unfold tables.levers.shared_loop0
  rw [mapM_eq, foldlM_run, List.range_eq_range']
  refine .bind' (R := fun a b => Same id 5 (a.2, a.1) b) (Sim.loop _ _ (fun k (s : C × _) t => Same id k (s.2, s.1) t) _ tables.levers.COINS ?_ ?_ _
    0#usize _ _ (by simp [coins_val]) (by simp [Same])) ?_
  · rintro j it it' ⟨c, out⟩ ⟨u, c'⟩ hj e ⟨a1, a2, a3⟩
    simp only [List.map_id, coins_val] at a1 a2 a3 hj
    subst a1 a3
    simp only [tables.levers.shared_loop0.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (takes_sim L c g hg _ (deref_val d) k6 zero j hj) ?_
    rintro ⟨x, c1⟩ _ rfl
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    exact ⟨_, rfl, by simp [Same, e', a2]⟩
  · rintro it it' ⟨c, out⟩ u e h
    exact ⟨(c, out), by simp only [tables.levers.shared_loop0.body, e, bind_tc_ok, uncurry_apply_pair], coins_val ▸ h⟩
  rintro ⟨c7, taken⟩ ⟨_, _⟩ ⟨rfl, k7, rfl⟩
  simp only [uncurry_apply_pair, List.map_id] at k7 ⊢
  unfold tables.levers.shared_loop1
  rw [mapM_eq, foldlM_run, List.range_eq_range' (n := w)]
  refine Sim.loop _ _ (fun k (s : C × _) t => Made k (fun x => x.one = false) (s.2, s.1) t) _ n ?_ ?_ _ 0#usize _ _ (by simp [hn]) (by simp [Made, Same])
  · rintro i it it' ⟨c, out⟩ ⟨u, c'⟩ hi e hm
    obtain rfl : c = c' := hm.1.2.2
    have ho : out.val.length = i.val := hm.1.2.1
    simp only [tables.levers.shared_loop1.body, e, bind_tc_ok, uncurry_apply_pair, run_map, run_bind, bind_assoc]
    refine .bind' (own_bit_sim L c h i (by omega) _ _ (deref_val all) (deref_val zeros) k4 k5 other) ?_
    rintro ⟨x, c1⟩ ⟨_, _⟩ ⟨⟨rfl, s, rfl⟩, one⟩
    simp only [uncurry_apply_pair]
    unfold tables.levers.shared_loop1_loop0
    rw [foldlM_run]
    refine .bind' (R := fun a b => Built 134 (a.2, a.1) b ∧ a.2.one = false) (Sim.loop _ _
      (fun k (s : C × _) t => Built (129 + k) (s.2, s.1) t ∧ s.2.one = false) _ tables.levers.COINS ?_ ?_ _ 0#usize _ _ (by simp [coins_val])
      ⟨⟨rfl, s, rfl⟩, one⟩) ?_
    · rintro j it it' ⟨c, x⟩ ⟨u, c'⟩ hj e ⟨⟨a1, a2, a3⟩, one⟩
      dsimp only at a1 a2 a3 one
      rw [coins_val] at hj
      subst a1 a3
      simp only [tables.levers.shared_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
      refine .step (P := fun v => v = deep.val.getD i.val (.Fixed false))
        (by step as ⟨v, e⟩; rw [e, List.getD_eq_getElem]) fun v hv => ?_
      rw [← hv]
      refine .bind' (lent_sim L c g hg v j hj) ?_
      rintro ⟨b, c1⟩ _ rfl
      refine .last ?_
      simp only [uncurry_apply_pair]
      step as ⟨y, hy⟩
      step with add_spec _ x (.Bits y) b _ a2 (by omega) as ⟨x', b1, b2⟩
      exact ⟨_, rfl, ⟨by rw [b1, hy, index_eq], b2, rfl⟩, (congrArg Form.one b1).trans ((one_add _ _ _ (.inl ⟨_, rfl⟩)).trans one)⟩
    · rintro it it' ⟨c, x⟩ u e h
      exact ⟨(c, x), by simp only [tables.levers.shared_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair], by rwa [coins_val] at h⟩
    rintro ⟨c2, x⟩ ⟨_, _⟩ ⟨⟨rfl, s, rfl⟩, one⟩
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    exact ⟨_, rfl, hm.push (s.mono (by norm_num)) one e'⟩
  · rintro it it' ⟨c, out⟩ u e h
    exact ⟨_, by simp only [tables.levers.shared_loop1.body, e, bind_tc_ok, uncurry_apply_pair], hn ▸ h⟩

end Refine.Frazil.Tables.Proof
