import Refine.GyreHelped.Proof.SignRounds
/-! # The coordinator's sums -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow
attribute [-simp] List.ofFn_succ

/-- A loop that appends one word in each turn. -/
theorem push_upto (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    {g : ℕ → Fq} (n : Usize) (v : alloc.vec.Vec U32) (hv : v.val = [])
    (step : ∀ (i : Usize) it it' (x : alloc.vec.Vec U32), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ a y, Is a (g i.val) ∧ y.val = x.val ++ [a] ∧ r = cont (it', y) ⦄)
    (stop : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Upto r.val n.val g ⦄ := by
  refine index_loop _ (fun k x => Holds x.val ((List.range k).map g)) _ _ _ _ (by simp) (by simp [hv, Holds, nats]) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (step i it it' x hi e (by simpa using h.length)) ?_
    rintro r ⟨a, y, ha, hy, rfl⟩
    exact ⟨_, rfl, by rw [hy, List.range_succ, List.map_append]; exact h.push ha⟩
  · intro it it' x e h
    refine spec_mono (stop it it' x e) ?_
    rintro r rfl
    exact ⟨_, rfl, upto_iff.2 h⟩
theorem Upto.at {l : List U32} {n f} (h : Upto l n f) {i : ℕ} (hi : i < l.length) {a} (e : a = l[i]) : Is a (f i) := by
  rw [e, ← getElem!_pos l i hi]; exact h.2 i (h.1 ▸ hi)
theorem Upto.holds {l : List U32} {n f} (h : Upto l n f) : Holds l (ofFn fun i : Fin n => f i) := range_map_ofFn n f ▸ upto_iff.1 h
theorem is_num {a : U32} (n : ℕ) (e : a.val = n) (h : n < q := by norm_num [q]) : Is a (n : Fq) := e ▸ is_of_lt (e ▸ h)

variable {N : ℕ}
theorem flat_xi (S : List (Fin N)) (s : Share N) (i : Fin (5 * 256)) : (s.flat S).getD i 0 = s.1 i := by
  simp [Share.flat, List.getElem?_append_left]
theorem flat_x (S : List (Fin N)) (s : Share N) (i : Fin (6 * 256)) : (s.flat S).getD (1280 + i) 0 = s.2.1 i := by
  have := i.2
  simp [Share.flat, List.getElem?_append]
theorem flat_e' (S : List (Fin N)) (s : Share N) (i : Fin 308) : (s.flat S).getD (2816 + i) 0 = s.2.2.1 i := by
  have := i.2
  simp [Share.flat, List.getElem?_append, show ¬ 2816 + i.val < 1280 by omega, show ¬ 2816 + i.val - 1280 < 1536 by omega,
    show 2816 + i.val - 1280 - 1536 = i by omega]
theorem flat_m' (S : List (Fin N)) (s : Share N) (i : Fin 640) : (s.flat S).getD (3124 + i) 0 = s.2.2.2.1 i := by
  have := i.2
  simp [Share.flat, List.getElem?_append, show ¬ 3124 + i.val < 1280 by omega, show ¬ 3124 + i.val - 1280 < 1536 by omega,
    show ¬ 3124 + i.val - 1280 - 1536 < 308 by omega, show 3124 + i.val - 1280 - 1536 - 308 = i by omega]

variable [Wide]
theorem unpack_mask_spec {y : Fin 640 → Fq} (v : Slice U32) (hv : Holds v.val (ofFn y)) :
    finish.unpack_mask v ⦃ r => Holds r.val (ofFn (unpackMask y)) ⦄ := by
  unfold finish.unpack_mask finish.unpack_mask_loop
  have wide := Wide.max
  have hl : v.val.length = 640 := by simpa using hv.length
  let f (i : ℕ) : Fq := (ofFn (unpackMask y)).getD i 0
  have ef (i : ℕ) (hi : i < 5 * 256) : f i = unpackMask y ⟨i, hi⟩ := by
    simp only [f]; rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  refine index_loop _ (fun k x => Holds x.val ((List.range (2 * k)).map f)) _ _ _ _ (by simp) (by simp [Holds, nats]) ?_ ?_
  · intro k it it' x hk e h
    have hk : k.val < 640 := by simpa [hl] using hk
    have lx : x.val.length = 2 * k.val := by simpa using h.length
    simp only [finish.unpack_mask_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have off : finish.MASK_OFFSET ⦃ r => r.val = 299300 ⦄ := by unfold finish.MASK_OFFSET; step*
    step with off as ⟨o, ho⟩
    have h1 := hv.ofFn_get ⟨k.val, hk⟩
    rw [getElem!_pos _ _ (by omega), ← ha] at h1
    step with add_is h1 (is_num 299300 ho) as ⟨u, hu⟩
    have := hu.lt
    step as ⟨lo, hlo⟩
    step with sub_is (is_num (a := lo) _ hlo (by unfold q; omega)) (is_num (a := 292#u32) 292 rfl) as ⟨b, hb⟩
    step as ⟨x1, hx1⟩
    have : x1.val.length = 2 * k.val + 1 := by rw [hx1, List.length_append, lx]; rfl
    step as ⟨hi, hhi⟩
    step with sub_is (is_num (a := hi) _ hhi (by omega)) (is_num (a := 292#u32) 292 rfl) as ⟨c, hc⟩
    step as ⟨x2, hx2⟩
    refine ⟨_, rfl, ?_⟩
    have eu : u.val = (y ⟨k.val, hk⟩ + (292 + 1024 * 292)).val := by rw [hu]; norm_num
    rw [hx2, hx1, show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append, List.map_append]
    refine (h.push ?_).push ?_
    · convert hb using 1
      rw [ef _ (by omega), eu]
      simp only [unpackMask, show 2 * k.val / 2 = k.val by omega, show 2 * k.val % 2 = 0 by omega, if_true]; rfl
    · convert hc using 1
      rw [ef _ (by omega), eu]
      simp only [unpackMask, show (2 * k.val + 1) / 2 = k.val by omega, show ¬ (2 * k.val + 1) % 2 = 0 by omega, if_false]; rfl
  · intro it it' x e h
    simp only [finish.unpack_mask_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show 2 * v.len.val = 5 * 256 by simp [hl], range_map_ofFn] at h
    simpa [f] using h

theorem read_wire {n : ℕ} (hn : n < 2 ^ 32) (v : Fin n → Fq) : read (fun v : Fin n → Fq => wire (ofFn v)) (wire (ofFn v)) = some v :=
  read_enc (enc := fun v : Fin n → Fq => wire (ofFn v)) fun y t => List.ofFn_injective
    (wire_append_inj (a := []) (b := []) (small_vals y hn) (small_vals v hn) (by simpa using t)).1

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {u : List α} {l : List β}, u.mapM f = some l → l.length = u.length
  | [], l, e => by simp at e; simp [e]
  | a :: u, l, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, -, l', e, rfl⟩ := e
    simp [mapM_length e]

theorem read_all_spec (rs : Slice (alloc.vec.Vec U8)) (n : Usize) (hn : n.val < 2 ^ 32) (sm : ∀ v ∈ rs.val, Small v.val) :
    finish.read_all rs n ⦃ r => Gives (fun u l => List.Forall₂ (fun a v => Holds a.val (ofFn v)) u.val l) r
      (((owned rs.val).mapM (read fun v : Fin n.val → Fq => wire (ofFn v))).elim (.error .Malformed) .ok) ⦄ := by
  unfold finish.read_all
  set dec := read fun v : Fin n.val → Fq => wire (ofFn v) with hdec
  have top : rs.val.length ≤ Usize.max := rs.property
  have : finish.read_all_loop ⟨0#usize, rs.len⟩ rs n (alloc.vec.Vec.with_capacity _ rs.len) true ⦃ u b =>
      match (owned rs.val).mapM dec with
      | some l => b = true ∧ List.Forall₂ (fun a v => Holds a.val (ofFn v)) u.val l
      | none => b = false ⦄ := by
    unfold finish.read_all_loop
    refine index_loop _ (fun k x => x.1.val.length ≤ k ∧ match ((owned rs.val).take k).mapM dec with
      | some l => x.2 = true ∧ List.Forall₂ (fun a v => Holds a.val (ofFn v)) x.1.val l
      | none => x.2 = false) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' ⟨u, b⟩ hk e ⟨lu, h⟩
      have hk : k.val < rs.val.length := by simpa using hk
      simp only [finish.read_all_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      have sv : Small v.deref.val := by rw [deref_val, hv]; exact sm _ (List.getElem_mem _)
      step with new_spec v.deref sv as ⟨r, hr⟩
      rw [deref_val] at hr
      have grow : ((owned rs.val).take (k.val + 1)).mapM dec =
          (((owned rs.val).take k.val).mapM dec).bind fun l => (dec (bytes v.val)).map fun a => l ++ [a] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [owned] using hk), Option.toList_some, List.mapM_append]
        simp only [owned, List.getElem_map, ← hv, List.mapM_cons, List.mapM_nil]
        cases ((rs.val.map fun s => bytes s.val).take k.val).mapM dec <;> cases dec (bytes v.val) <;> rfl
      simp only at lu h
      step with values_spec r n hr hn as ⟨r1, r2, h1⟩
      rcases r1 with w | err
      · obtain ⟨y, rest, hw, hy, e1, a1⟩ := h1
        obtain ⟨y, hy'⟩ := exists_ofFn hy
        subst hy'
        simp only
        step with end_spec r2 a1 as ⟨r3, h3⟩
        step as ⟨c, hc⟩
        by_cases fin : rest = []
        · have d : dec (bytes v.val) = some y := by rw [e1, fin, List.append_nil]; exact read_wire hn y
          have : c = false := by simp [hc, h3, fin]
          simp only [this, Bool.false_eq_true, if_false, bind_tc_ok]
          step as ⟨u', hu'⟩
          refine ⟨_, rfl, by simp [hu']; omega, ?_⟩
          rw [grow, d]
          revert h
          cases ((owned rs.val).take k.val).mapM dec
          · exact id
          · exact fun h => ⟨h.1, hu' ▸ List.rel_append h.2 (.cons hw .nil)⟩
        · have d : dec (bytes v.val) = none := read_none fun z t => fin
            (wire_append_inj (a := []) (small_vals z hn) (small_vals y hn) (by rw [List.append_nil, ← e1]; exact t)).2.symm
          have : c = true := by simp [hc, h3, fin]
          simp only [this, if_true, bind_tc_ok]
          step as ⟨u', hu'⟩
          refine ⟨_, rfl, by simp [hu']; omega, ?_⟩
          rw [grow, d]
          cases ((owned rs.val).take k.val).mapM dec <;> rfl
      · have d : dec (bytes v.val) = none := read_none fun z t => h1.2 (ofFn z) [] (by simp) (by rw [List.append_nil]; exact t.symm)
        refine (spec_ok _).2 ⟨_, rfl, by simp; omega, ?_⟩
        rw [grow, d]
        cases ((owned rs.val).take k.val).mapM dec <;> rfl
    · rintro it it' ⟨u, b⟩ e ⟨_, h⟩
      simp only [finish.read_all_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [owned])] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with this as ⟨u, b, h⟩
  revert h
  cases (owned rs.val).mapM dec
  · rintro rfl; exact (spec_ok _).2 rfl
  · rintro ⟨rfl, h⟩; exact (spec_ok _).2 h

theorem sum_spec {P : Setting} (x : finish.Session) (rs : Slice (alloc.vec.Vec U8)) (n : Usize) (hn : n.val < 2 ^ 32)
    (hT : x.signers.val.length = P.T) (sm : ∀ v ∈ rs.val, Small v.val) :
    x.sum rs n ⦃ r => Gives (fun u f => Upto u.val n.val f) r (P.sum n.val (owned rs.val)) ⦄ := by
  unfold finish.Session.sum Setting.sum
  have len : ∀ l, (owned rs.val).mapM (read fun v : Fin n.val → Fq => wire (ofFn v)) = some l → l.length = rs.val.length := fun l e => by
    simpa [owned] using mapM_length e
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, vec_len_val, hT, Slice.len_val, ite_not]
  split_ifs with c
  swap
  · refine (spec_ok _).2 ?_
    split
    · rename_i l e; rw [if_neg (by rw [len l e]; exact c)]; rfl
    · rfl
  step with read_all_spec rs n hn sm as ⟨r, hr⟩
  revert hr len
  cases (owned rs.val).mapM (read fun v : Fin n.val → Fq => wire (ofFn v)) <;> rcases r with u | err <;> intro len hr <;>
    simp only [Gives, Option.elim] at hr
  · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact hr
  rename_i l
  simp only [branch_ok, bind_tc_ok, if_pos ((len l rfl).trans c)]
  step as ⟨z, hz⟩
  have lu := hr.length_eq
  have : finish.Session.sum_loop0 ⟨0#usize, u.len⟩ n u z ⦃ w => Upto w.val n.val fun c => (l.map fun v => (ofFn v).getD c 0).sum ⦄ := by
    unfold finish.Session.sum_loop0
    refine index_loop _ (fun k w => Upto w.val n.val fun c => ((l.take k).map fun v => (ofFn v).getD c 0).sum) _ _ _ _ (by simp)
      ⟨by simp [hz], fun j hj => by simp [hz, hj, Is]⟩ ?_ ?_
    · intro k it it' w hk e h
      rw [vec_len_val] at hk
      have row := ((List.forall₂_iff_get.1 hr).2 k.val hk (by omega)).upto_ofFn
      simp only [finish.Session.sum_loop0.body, e, bind_tc_ok]
      have : finish.Session.sum_loop0_loop0 ⟨0#usize, n⟩ u w k ⦃ y => Upto y.val n.val fun c =>
          ((l.take k.val).map fun v => (ofFn v).getD c 0).sum + (ofFn l[k.val]).getD c 0 ⦄ := by
        unfold finish.Session.sum_loop0_loop0
        refine upto_loop _ n w h ?_ ?_
        · intro i it it' y hi e hl hy
          simp only [finish.Session.sum_loop0_loop0.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          subst hb
          have := row.1
          simp only [List.get_eq_getElem] at this row
          step as ⟨c, hc⟩
          step with add_is (a := a) (by rw [ha, ← getElem!_pos]; exact hy) (row.at _ hc) as ⟨d, hd⟩
          step as ⟨_, back, _, hback⟩
          exact ⟨d, _, hd, by simp [hback], rfl⟩
        · intro it it' y e
          simp [finish.Session.sum_loop0_loop0.body, e]
      step with this as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      simpa only [List.take_add_one, List.getElem?_eq_getElem (show k.val < l.length by omega), Option.toList_some, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton] using hy
    · intro it it' w e h
      simp only [finish.Session.sum_loop0.body, e, bind_tc_ok]
      rw [vec_len_val, lu, List.take_length] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with this as ⟨w, hw⟩
  exact hw
end Refine.GyreHelped
