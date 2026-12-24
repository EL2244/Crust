import Refine.MoulinHelped.Proof.Packed.Layout
import Refine.MoulinHelped.Proof.Packed.Math.Lagrange
import Refine.MoulinHelped.Proof.Packed.Math.Sylvester
open Refine.Moulin Moulin MoulinHelped.Packed
/-! # layout.rs: slots, Lagrange weights and Sylvester's matrix -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Aeneas.Std.ControlFlow
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Pk (weightG belowG)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)

theorem slots_spec (first k : Usize) (hf : first.val ≤ k.val) (hk : k.val ≤ 128) : packed.layout.slots I first k ⦃ r => Goods L r.val ∧
    r.val.map L.val = (List.range' first.val (k.val - first.val)).map fun s => ((slotAt s : ℕ) : ZMod m) ⦄ := by
  unfold packed.layout.slots packed.layout.slots_loop
  refine index_loop _ (fun p (v : alloc.vec.Vec F) => first.val ≤ p ∧ Goods L v.val ∧ v.val.map L.val =
    (List.range' first.val (p - first.val)).map fun s => ((slotAt s : ℕ) : ZMod m)) _ _ _ _ hf ⟨le_rfl, by simp [Goods, alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro p it it' v hp e ⟨p0, g, J⟩
    have lv : v.val.length ≤ 128 := by have := congrArg List.length J; simp at this; omega
    simp only [packed.layout.slots_loop.body, e, bind_tc_ok]
    have step' (x : I64) (n : ℕ) (hx : x.val = n) (hn : n = slotAt p.val) : (do let t ← I.small x; let out1 ← alloc.vec.Vec.push v t; ok (cont (it', out1)) :
        Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec F) (alloc.vec.Vec F))) ⦃ r =>
        ∃ s', r = cont (it', s') ∧ first.val ≤ p.val + 1 ∧ Goods L s'.val ∧ s'.val.map L.val = (List.range' first.val (p.val + 1 - first.val)).map fun s => ((slotAt s : ℕ) : ZMod m) ⦄ := by
      refine spec_bind (L.small x) fun a ha => ?_
      step as ⟨w, ew⟩
      refine ⟨_, rfl, by omega, fun y hy => ?_, ?_⟩
      · rw [ew] at hy; rcases List.mem_append.1 hy with h | h
        · exact g y h
        · rw [List.mem_singleton.1 h]; exact ha.1
      · have : p.val + 1 - first.val = (p.val - first.val) + 1 := by omega
        rw [ew, List.map_append, J, this, List.range'_concat, List.map_append, show first.val + 1 * (p.val - first.val) = p.val by omega]
        simp [ha.2, hx, hn]
    show (if p = 0#usize then (do let t ← I.small 0#i64; let out1 ← alloc.vec.Vec.push v t; ok (cont (it', out1))) else
      (do let i ← Std.lift (UScalar.hcast .I64 p); let i1 ← 128#i64 + i; let t ← I.small i1; let out1 ← alloc.vec.Vec.push v t; ok (cont (it', out1)))) ⦃ _ ⦄
    by_cases hz : p = 0#usize
    · rw [if_pos hz]; exact step' 0#i64 0 rfl (by rw [hz]; rfl)
    · rw [if_neg hz]; simp only [Std.lift, bind_tc_ok]
      have c : (UScalar.hcast .I64 p).val = p.val := by
        rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
      step as ⟨y, ey⟩
      exact step' y (128 + p.val) (by rw [ey, c]; push_cast; ring) (by unfold slotAt; rw [if_neg (by scalar_tac)])
  · rintro it it' v e ⟨-, J⟩
    simp only [packed.layout.slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩
/-- The products of the differences of x to the nodes from lo to hi, as ZMod m. -/
def prodTo (ns : List (ZMod m)) (x : ZMod m) (lo hi : ℕ) : ZMod m := ∏ b ∈ Ico lo hi, (x - ns.getD b 0)
theorem prodTo_succ (ns : List (ZMod m)) (x : ZMod m) {lo hi : ℕ} (h : lo ≤ hi) :
    prodTo ns x lo (hi + 1) = prodTo ns x lo hi * (x - ns.getD hi 0) := by
  unfold prodTo; rw [Nat.Ico_succ_right_eq_insert_Ico h, prod_insert (by simp), mul_comm]
theorem prodTo_down (ns : List (ZMod m)) (x : ZMod m) {lo hi : ℕ} (h : lo < hi) :
    prodTo ns x lo hi = (x - ns.getD lo 0) * prodTo ns x (lo + 1) hi := by
  unfold prodTo; rw [Finset.Ico_eq_cons_Ioo h, prod_cons]; rfl
/-- The model's weight, split at the node. -/
theorem weightG_split (ns : List (ZMod m)) (a : ℕ) (x : ZMod m) (ha : a < ns.length) :
    weightG ns a x = (belowG ns a)⁻¹ * (prodTo ns x 0 a * prodTo ns x (a + 1) ns.length) := by
  unfold weightG prodTo
  congr 1
  rw [← List.prod_toFinset _ ((List.nodup_range).filter _)]
  have e : ((List.range ns.length).filter (· ≠ a)).toFinset = Ico 0 a ∪ Ico (a + 1) ns.length := by
    ext b; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_union, mem_Ico]; omega
  rw [e, prod_union (disjoint_left.2 fun b h1 h2 => by simp [mem_Ico] at h1 h2; omega)]
/-- The model's product of differences at a node, as the code forms it. -/
theorem belowG_eq (ns : List (ZMod m)) (a : ℕ) :
    belowG ns a = ∏ b ∈ range ns.length, (if a = b then 1 else ns.getD a 0 - ns.getD b 0) := by
  unfold belowG
  rw [← List.prod_toFinset _ ((List.nodup_range).filter _), prod_ite, prod_const_one, one_mul]
  congr 1; ext b
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_filter, mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun c => h2 c.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, fun c => h2 c.symm⟩⟩
theorem belowG_succ (ns : List (ZMod m)) (a q : ℕ) :
    ∏ b ∈ range (q + 1), (if a = b then 1 else ns.getD a 0 - ns.getD b 0) =
      (∏ b ∈ range q, (if a = b then 1 else ns.getD a 0 - ns.getD b 0)) * (if a = q then 1 else ns.getD a 0 - ns.getD q 0) := prod_range_succ ..
variable {L}
theorem getD_val {l : List F} (n : ℕ) (h : n < l.length) : (l.map L.val).getD n 0 = L.val l[n] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
/-- The inverses of the products of differences at the first count nodes. -/
theorem below_spec (nodes : Slice F) (count : Usize) (hn : Goods L nodes.val) (hc : count.val ≤ nodes.val.length) (b : alloc.vec.Vec F)
    (lb : b.val.length = count.val) (hb : ∀ i (h : i < b.val.length), L.good b.val[i] ∧ L.val b.val[i] = 1) :
    packed.layout.weights_loop0 I ⟨0#usize, count⟩ nodes b ⦃ r => Goods L r.val ∧ r.val.map L.val =
      (List.range count.val).map fun a => (belowG (nodes.val.map L.val) a)⁻¹ ⦄ := by
  set ns := nodes.val.map L.val
  unfold packed.layout.weights_loop0
  refine index_loop _ (fun p (v : alloc.vec.Vec F) => v.val.length = count.val ∧ ∀ i (h : i < v.val.length), L.good v.val[i] ∧
    L.val v.val[i] = if i < p then (belowG ns i)⁻¹ else 1) _ _ _ _ (by simp) ⟨lb, fun i h => ?_⟩ ?_ ?_
  · exact ⟨(hb i h).1, by simp [(hb i h).2]⟩
  · rintro a it it' v ha e ⟨lv, J⟩
    have ha : a.val < count.val := ha
    simp only [packed.layout.weights_loop0.body, e, bind_tc_ok]
    have inner : packed.layout.weights_loop0_loop0 I ⟨0#usize, nodes.len⟩ nodes v a ⦃ w => w.val.length = count.val ∧
        ∀ i (h : i < w.val.length), L.good w.val[i] ∧ L.val w.val[i] = if i < a.val then (belowG ns i)⁻¹ else if i = a.val then belowG ns a.val else 1 ⦄ := by
      unfold packed.layout.weights_loop0_loop0
      refine index_loop _ (fun q (w : alloc.vec.Vec F) => w.val.length = count.val ∧ ∀ i (h : i < w.val.length), L.good w.val[i] ∧
        L.val w.val[i] = if i < a.val then (belowG ns i)⁻¹ else if i = a.val then ∏ b ∈ range q, (if a.val = b then 1 else ns.getD a.val 0 - ns.getD b 0) else 1)
        _ _ _ _ (by simp) ⟨lv, fun i h => by have := J i h; split_ifs at this ⊢ <;> simp_all⟩ ?_ ?_
      · rintro q it it' w hq e ⟨lw, K⟩
        have hq : q.val < nodes.val.length := by simpa using hq
        simp only [packed.layout.weights_loop0_loop0.body, e, bind_tc_ok]
        have ka := K a.val (by omega)
        step as ⟨t, et⟩
        rw [← et] at ka
        have d : (if a = q then I.ONE else do let t2 ← Slice.index_usize nodes a; let t3 ← Slice.index_usize nodes q; I.coreopsarithSubInst.sub t2 t3) ⦃ r =>
            L.good r ∧ L.val r = if a.val = q.val then 1 else ns.getD a.val 0 - ns.getD q.val 0 ⦄ := by
          split
          · exact spec_mono L.one fun r h => ⟨h.1, by simp_all⟩
          · rw [if_neg (fun c => ‹¬ a = q› (UScalar.eq_of_val_eq c))]
            step as ⟨x, ex⟩
            step as ⟨y, ey⟩
            refine spec_mono (L.sub x y (hn _ (ex ▸ List.getElem_mem _)) (hn _ (ey ▸ List.getElem_mem _))) fun r h => ⟨h.1, ?_⟩
            rw [h.2, getD_val _ (by omega), getD_val _ hq, ex, ey]
        refine spec_bind d fun u hu => spec_bind (L.mul t u ka.1 hu.1) fun r hr => ?_
        step as ⟨_, back, _, eb⟩
        refine ⟨_, rfl, by simp [eb, lw], fun i h => ?_⟩
        have h' : i < w.val.length := by simpa [eb] using h
        simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
        split
        · subst_vars
          refine ⟨hr.1, ?_⟩
          rw [hr.2, ka.2, hu.2, if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl, belowG_succ]
        · have := K i h'; rw [this.2]; exact ⟨this.1, by split_ifs <;> simp_all⟩
      · rintro it it' w e ⟨lw, K⟩
        simp only [packed.layout.weights_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, lw, fun i h => ?_⟩
        have := K i h; rw [this.2, show nodes.len.val = ns.length by simp [ns], ← belowG_eq]; exact ⟨this.1, rfl⟩
    refine spec_bind inner fun w ⟨lw, K⟩ => ?_
    step as ⟨t, et⟩
    have ka := K a.val (by omega); rw [← et] at ka
    refine spec_bind (L.inv t ka.1) fun r hr => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by simp [eb, lw], fun i h => ?_⟩
    have h' : i < w.val.length := by simpa [eb] using h
    simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · subst_vars; exact ⟨hr.1, by rw [hr.2, ka.2]; simp⟩
    · have := K i h'; rw [this.2]; exact ⟨this.1, by split_ifs <;> first | rfl | omega⟩
  · rintro it it' v e ⟨lv, J⟩
    simp only [packed.layout.weights_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun y hy => ?_, List.ext_getElem (by simp [lv]) fun i h1 h2 => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact (J i hi).1
    · simp only [List.getElem_map, List.getElem_range]; rw [(J i (by simpa using h1)).2, if_pos (by simpa [lv] using h1)]
/-- One row of weights at the target x. -/
theorem weights_at_spec (nodes below : Slice F) (x : F) (hn : Goods L nodes.val) (hx : L.good x) (hb : Goods L below.val)
    (hc : below.val.length ≤ nodes.val.length) : packed.layout.weights_at I nodes below x ⦃ r => Goods L r.val ∧
      r.val.map L.val = (List.range below.val.length).map fun a =>
        (below.val.map L.val).getD a 0 * (prodTo (nodes.val.map L.val) (L.val x) 0 a * prodTo (nodes.val.map L.val) (L.val x) (a + 1) nodes.val.length) ⦄ := by
  set ns := nodes.val.map L.val
  set c := below.val.length
  unfold packed.layout.weights_at
  obtain ⟨r0, e0, h0⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec I.coremarkerCopyInst.cloneInst below fun _ _ => L.clone _)
  have h0' : r0.val = below.val := by rw [h0]; rfl
  rw [e0, bind_tc_ok]
  refine spec_bind L.one fun one hone => ?_
  have first : packed.layout.weights_at_loop0 I ⟨0#usize, r0.len⟩ nodes x r0 one ⦃ row =>
      row.val.length = c ∧ ∀ i (h : i < row.val.length), L.good row.val[i] ∧ L.val row.val[i] = (below.val.map L.val).getD i 0 * prodTo ns (L.val x) 0 i ⦄ := by
    unfold packed.layout.weights_at_loop0
    refine index_loop _ (fun p (z : alloc.vec.Vec F × F) => z.1.val.length = c ∧ L.good z.2 ∧ L.val z.2 = prodTo ns (L.val x) 0 p ∧
      ∀ i (h : i < z.1.val.length), L.good z.1.val[i] ∧ L.val z.1.val[i] = if i < p then (below.val.map L.val).getD i 0 * prodTo ns (L.val x) 0 i else (below.val.map L.val).getD i 0)
      _ _ _ _ (by simp) ⟨by rw [h0'], hone.1, by simp [hone.2, prodTo], fun i h => ⟨hb _ (by rw [← h0']; exact List.getElem_mem _), by rw [if_neg (by simp), getD_val i (by rw [← h0']; exact h), List.getElem_of_eq h0']⟩⟩ ?_ ?_
    · rintro p it it' ⟨z, pr⟩ hp e ⟨lz, gp, vp, J⟩
      have hp : p.val < c := by simpa [h0'] using hp
      simp only [packed.layout.weights_at_loop0.body, e, bind_tc_ok]
      step as ⟨t, et⟩
      have jp := J p.val (by omega); rw [← et] at jp
      refine spec_bind (L.mul t pr jp.1 gp) fun t1 h1 => ?_
      step as ⟨_, back, _, eb⟩
      step as ⟨n, en⟩
      refine spec_bind (L.sub x n hx (hn _ (en ▸ List.getElem_mem _))) fun d hd => spec_bind (L.mul pr d gp hd.1) fun pr' hpr => ?_
      refine ⟨_, rfl, by simp [eb, lz], hpr.1, by rw [hpr.2, vp, hd.2, en, prodTo_succ _ _ (Nat.zero_le _), getD_val _ (by omega)], fun i h => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · subst_vars; exact ⟨h1.1, by rw [h1.2, jp.2, vp, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]⟩
      · have := J i (by simpa [eb] using h); rw [this.2]; exact ⟨this.1, by split_ifs <;> first | rfl | omega⟩
    · rintro it it' ⟨z, pr⟩ e ⟨lz, -, -, J⟩
      simp only [packed.layout.weights_at_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lz, fun i h => by rw [(J i h).2, if_pos (by simp [h0'] at *; omega)]; exact ⟨(J i h).1, rfl⟩⟩
  refine spec_bind first fun row ⟨lr, J⟩ => spec_bind L.one fun one' hone' => ?_
  have nl : nodes.len.val = nodes.val.length := by simp
  unfold packed.layout.weights_at_loop1
  refine index_loop _ (fun q (z : alloc.vec.Vec F × F) => z.1.val.length = c ∧ L.good z.2 ∧
      L.val z.2 = prodTo ns (L.val x) (nodes.val.length - q) nodes.val.length ∧
      ∀ i (h : i < z.1.val.length), L.good z.1.val[i] ∧ L.val z.1.val[i] = (below.val.map L.val).getD i 0 * prodTo ns (L.val x) 0 i *
        if nodes.val.length - q ≤ i then prodTo ns (L.val x) (i + 1) nodes.val.length else 1) _ _ _ _ (by simp)
    ⟨lr, hone'.1, by simp [hone'.2, prodTo], fun i h => by rw [(J i h).2]; exact ⟨(J i h).1, by rw [if_neg (by simp at h ⊢; omega), mul_one]⟩⟩ ?_ ?_
  · rintro q it it' ⟨z, pr⟩ hq e ⟨lz, gp, vp, K⟩
    have hq : q.val < nodes.val.length := by simpa using hq
    simp only [packed.layout.weights_at_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨a, ea⟩
    have ea : a.val = nodes.val.length - 1 - q.val := by scalar_tac
    have tail (z' : alloc.vec.Vec F) (lz' : z'.val.length = c) (K' : ∀ i (h : i < z'.val.length), L.good z'.val[i] ∧
        L.val z'.val[i] = (below.val.map L.val).getD i 0 * prodTo ns (L.val x) 0 i * if nodes.val.length - (q.val + 1) ≤ i then prodTo ns (L.val x) (i + 1) nodes.val.length else 1) :
        (do let t ← Slice.index_usize nodes a; let t1 ← I.coreopsarithSubInst.sub x t; let product1 ← I.coreopsarithMulInst.mul pr t1; ok (cont (it', z', product1)) :
          Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec F × F) (alloc.vec.Vec F))) ⦃ r => ∃ s', r = cont (it', s') ∧ s'.1.val.length = c ∧ L.good s'.2 ∧
          L.val s'.2 = prodTo ns (L.val x) (nodes.val.length - (q.val + 1)) nodes.val.length ∧ ∀ i (h : i < s'.1.val.length), L.good s'.1.val[i] ∧
            L.val s'.1.val[i] = (below.val.map L.val).getD i 0 * prodTo ns (L.val x) 0 i * if nodes.val.length - (q.val + 1) ≤ i then prodTo ns (L.val x) (i + 1) nodes.val.length else 1 ⦄ := by
      step as ⟨n, en⟩
      refine spec_bind (L.sub x n hx (hn _ (en ▸ List.getElem_mem _))) fun d hd => spec_bind (L.mul pr d gp hd.1) fun pr' hpr => ?_
      refine ⟨_, rfl, lz', hpr.1, ?_, K'⟩
      rw [hpr.2, vp, hd.2, en, ← getD_val _ (by omega), ea, prodTo_down _ _ (show nodes.val.length - (q.val + 1) < nodes.val.length by omega),
        show nodes.val.length - (q.val + 1) + 1 = nodes.val.length - q.val by omega, show nodes.val.length - 1 - q.val = nodes.val.length - (q.val + 1) by omega]
      ring
    split
    · have ha : a.val < z.val.length := by simpa using ‹a < z.len›
      step as ⟨t, et⟩
      have ka := K a.val ha; rw [← et] at ka
      refine spec_bind (L.mul t pr ka.1 gp) fun t1 h1 => ?_
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec z a (by simpa using ha)) ?_
      rintro ⟨_, back⟩ ⟨-, eb⟩
      have lz1 : (back t1).val.length = c := by simp [eb, lz]
      suffices hK : ∀ i (h : i < (back t1).val.length), L.good (back t1).val[i] ∧ L.val (back t1).val[i] = (below.val.map L.val).getD i 0 *
          prodTo ns (L.val x) 0 i * if nodes.val.length - (q.val + 1) ≤ i then prodTo ns (L.val x) (i + 1) nodes.val.length else 1 from by
        show (ok (back t1) >>= fun row1 => (do let t ← Slice.index_usize nodes a; let t1 ← I.coreopsarithSubInst.sub x t; let product1 ← I.coreopsarithMulInst.mul pr t1; ok (cont (it', row1, product1)))) ⦃ _ ⦄
        rw [bind_tc_ok]
        exact tail (back t1) lz1 hK
      intro i h
      have h' : i < z.val.length := by simpa [eb] using h
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · subst_vars
        refine ⟨h1.1, ?_⟩
        rw [h1.2, ka.2, vp, if_neg (by omega), if_pos (by omega), mul_one, show nodes.val.length - q.val = a.val + 1 by omega]
      · have := K i h'; rw [this.2]; exact ⟨this.1, by rw [if_congr (show nodes.val.length - q.val ≤ i ↔ nodes.val.length - (q.val + 1) ≤ i by omega) rfl rfl]⟩
    · simp only [bind_tc_ok]
      refine tail z lz fun i h => ?_
      have := K i h; rw [this.2]
      exact ⟨this.1, by rw [if_congr (show nodes.val.length - q.val ≤ i ↔ nodes.val.length - (q.val + 1) ≤ i by simp at *; omega) rfl rfl]⟩
  · rintro it it' ⟨z, pr⟩ e ⟨lz, -, -, K⟩
    simp only [packed.layout.weights_at_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun y hy => ?_, List.ext_getElem (by simp [lz]) fun i h1 h2 => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact (K i hi).1
    · simp only [List.getElem_map, List.getElem_range]; rw [(K i (by simpa using h1)).2, if_pos (by simp at * <;> omega), mul_assoc]
variable (L)
/-- Row t holds the weights of the first count nodes, among all nodes, at target t. -/
theorem weights_spec (nodes : Slice F) (count : Usize) (targets : Slice F) (hn : Goods L nodes.val) (ht : Goods L targets.val)
    (hc : count.val ≤ nodes.val.length) : packed.layout.weights I nodes count targets ⦃ r => (∀ row ∈ r.val, Goods L row.val) ∧
      r.val.map (·.val.map L.val) = (targets.val.map L.val).map fun x => (List.range count.val).map fun a => weightG (nodes.val.map L.val) a x ⦄ := by
  unfold packed.layout.weights
  refine spec_bind L.one fun one hone => ?_
  step with alloc.vec.from_elem_spec _ one count (L.clone one) as ⟨b, eb, lb⟩
  refine spec_bind (below_spec nodes count hn hc b (by rw [eb]; simp) fun i h => by simp only [eb, List.getElem_replicate]; exact hone) fun bl ⟨gb, vb⟩ => ?_
  have lbl : bl.val.length = count.val := by simpa using congrArg List.length vb
  unfold packed.layout.weights_loop1
  refine index_loop _ (fun p (out : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ row ∈ out.val, Goods L row.val) ∧
    out.val.map (·.val.map L.val) = ((targets.val.take p).map L.val).map fun x => (List.range count.val).map fun a => weightG (nodes.val.map L.val) a x)
    _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro p it it' out hp e ⟨g, J⟩
    have hp : p.val < targets.val.length := by simpa using hp
    simp only [packed.layout.weights_loop1.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    refine spec_bind (weights_at_spec nodes bl.deref x hn (ht _ (ex ▸ List.getElem_mem _)) (by rwa [deref_val]) (by rw [deref_val]; omega))
      fun row ⟨gr, vr⟩ => ?_
    have lo : out.val.length < Usize.max := by have := congrArg List.length J; simp at this; scalar_tac
    step as ⟨w, ew⟩
    refine ⟨_, rfl, fun r hr => ?_, ?_⟩
    · rw [ew] at hr; rcases List.mem_append.1 hr with h | h
      · exact g r h
      · rw [List.mem_singleton.1 h]; exact gr
    · rw [ew, List.map_append, J, List.take_succ_eq_append_getElem hp, List.map_append, List.map_append, List.map_singleton, List.map_singleton, vr,
        deref_val, lbl, ex]
      congr 2
      refine List.map_congr_left fun a ha => ?_
      have ha : a < count.val := List.mem_range.1 ha
      have e1 := congrArg (·[a]?) vb
      simp only [List.getElem?_map, List.getElem?_range ha, List.getElem?_eq_getElem (show a < bl.val.length by omega), Option.map_some,
        Option.some.injEq] at e1
      rw [getD_val a (by omega), e1, weightG_split _ _ _ (by simp; omega), List.length_map]
  · rintro it it' out e J
    simp only [packed.layout.weights_loop1.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp at * <;> omega)] at J
    exact (spec_ok _).2 ⟨_, rfl, J⟩
theorem bit_facts : ∀ s < 8, ∀ p < 256, (p &&& 2 ^ s = 0 ↔ p % (2 * 2 ^ s) < 2 ^ s) ∧ (p &&& 2 ^ s = 0 → p ||| 2 ^ s = p + 2 ^ s) := by
  decide +kernel
theorem shift_one' (i : Usize) (hi : i.val ≤ 7) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨b, hb, _⟩
  have : 2 ^ i.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hi
  rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
/-- The lower place of the pair of q in stage s. -/
def lowOf (s q : ℕ) : ℕ := if q % (2 * 2 ^ s) < 2 ^ s then q else q - 2 ^ s
theorem lowOf_low (s q : ℕ) : lowOf s q % (2 * 2 ^ s) < 2 ^ s := by
  have m := Nat.pow_pos (n := s) (show 0 < 2 by norm_num)
  unfold lowOf
  split
  · assumption
  · have := Nat.mod_lt q (show 0 < 2 * 2 ^ s by omega)
    have e : q - 2 ^ s = 2 * 2 ^ s * (q / (2 * 2 ^ s)) + (q % (2 * 2 ^ s) - 2 ^ s) := by have := Nat.div_add_mod q (2 * 2 ^ s); omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
theorem lowOf_eq {s p q : ℕ} (hp : p % (2 * 2 ^ s) < 2 ^ s) : lowOf s q = p ↔ q = p ∨ q = p + 2 ^ s := by
  have m := Nat.pow_pos (n := s) (show 0 < 2 by norm_num)
  unfold lowOf
  generalize 2 ^ s = M at *
  have d1 := Nat.div_add_mod q (2 * M); have d2 := Nat.div_add_mod p (2 * M)
  have hq := Nat.mod_lt q (show 0 < 2 * M by omega)
  have ml := Nat.mod_le q (2 * M)
  constructor
  · intro h
    split at h
    · omega
    · have : M ≤ q % (2 * M) := by omega
      have : M ≤ q := this.trans ml
      omega
  · rintro (rfl | rfl)
    · rw [if_pos hp]
    · have : (p + M) % (2 * M) = p % (2 * M) + M := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg (by omega)]; omega
theorem lowOf_le (s q : ℕ) : lowOf s q ≤ q := by unfold lowOf; generalize 2 ^ s = M; split <;> omega
theorem pair_lt {s p : ℕ} (hs : s < 8) (hp : p < 256) (h : p % (2 * 2 ^ s) < 2 ^ s) : p + 2 ^ s < 256 := by
  have m := Nat.pow_pos (n := s) (show 0 < 2 by norm_num)
  obtain ⟨b, hb⟩ : 2 * 2 ^ s ∣ 256 := by interval_cases s <;> decide
  have d := Nat.div_add_mod p (2 * 2 ^ s)
  have : p / (2 * 2 ^ s) < b := Nat.lt_of_mul_lt_mul_left (a := 2 * 2 ^ s) (by omega)
  have : 2 * 2 ^ s * (p / (2 * 2 ^ s) + 1) ≤ 2 * 2 ^ s * b := Nat.mul_le_mul_left _ this
  rw [Nat.mul_succ] at this; omega
section
variable {A : Type} [AddCommGroup A]
/-- The values after n steps of the loop: stage s = n / 256 runs, and the pairs below place r = n % 256 of it are done. -/
def sylAt (f : ℕ → A) (n q : ℕ) : A :=
  if q < 256 then (if lowOf (n / 256) q < n % 256 then Pk.stageG f (2 * 2 ^ (n / 256)) q else Pk.stageG f (2 ^ (n / 256)) q) else f q
theorem sylAt_zero (f : ℕ → A) (q : ℕ) : sylAt f 0 q = f q := by
  unfold sylAt; simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, if_false, pow_zero, Pk.stageG_one]; split <;> rfl
theorem sylAt_end [Module Fp A] (f : ℕ → A) (q : ℕ) : sylAt f 2048 q = mix f q := by
  unfold sylAt
  split_ifs with h h'
  · simp at h'
  · rw [show 2 ^ (2048 / 256) = 256 by norm_num, Pk.stageG_mix f h]
  · rw [mix, if_neg h]
/-- Step n of the loop: pair p = n % 256 of stage s = n / 256 is done, if p is its lower place. -/
theorem sylAt_succ (f : ℕ → A) {n : ℕ} (hn : n < 2048) (q : ℕ) : sylAt f (n + 1) q =
    if n % 256 % (2 * 2 ^ (n / 256)) < 2 ^ (n / 256) ∧ (q = n % 256 ∨ q = n % 256 + 2 ^ (n / 256)) then Pk.stageG f (2 * 2 ^ (n / 256)) q
    else sylAt f n q := by
  have m := Nat.pow_pos (n := n / 256) (show 0 < 2 by norm_num)
  set s := n / 256 with es
  set p := n % 256 with ep
  have hp : p < 256 := Nat.mod_lt _ (by norm_num)
  have lq := lowOf_low s q
  by_cases h255 : p = 255
  · have e1 : (n + 1) / 256 = s + 1 := by omega
    have e2 : (n + 1) % 256 = 0 := by omega
    have no : ¬ (p % (2 * 2 ^ s) < 2 ^ s) := by
      have hs : s < 8 := by omega
      rw [h255]; interval_cases s <;> decide
    unfold sylAt
    simp only [← es, ← ep]
    rw [e1, e2, if_neg (show ¬ (p % (2 * 2 ^ s) < 2 ^ s ∧ (q = p ∨ q = p + 2 ^ s)) from fun c => no c.1)]
    simp only [Nat.not_lt_zero, if_false, pow_succ, mul_comm (2 ^ s) 2]
    split_ifs with a b
    · rfl
    · exfalso
      have hs : s < 8 := by omega
      have : lowOf s q ≠ 255 := fun c => by rw [c] at lq; interval_cases s <;> simp_all
      have := (lowOf_le s q).trans (show q ≤ 255 by omega); omega
    · rfl
  · have e1 : (n + 1) / 256 = s := by omega
    have e2 : (n + 1) % 256 = p + 1 := by omega
    unfold sylAt
    rw [e1, e2, ← es, ← ep]
    by_cases c : p % (2 * 2 ^ s) < 2 ^ s ∧ (q = p ∨ q = p + 2 ^ s)
    · rw [if_pos c]
      have lp := (lowOf_eq c.1).2 c.2
      have : q < 256 := by
        rcases c.2 with rfl | rfl
        · exact hp
        · exact pair_lt (by omega) hp c.1
      rw [if_pos this, if_pos (by omega)]
    · rw [if_neg c]
      have ne : lowOf s q ≠ p := fun e => by
        by_cases cp : p % (2 * 2 ^ s) < 2 ^ s
        · exact c ⟨cp, (lowOf_eq cp).1 e⟩
        · exact cp (e ▸ lq)
      split_ifs <;> first | rfl | omega
end
/-- Sylvester's matrix on values that R reads in a module over the field mod P. -/
theorem sylvester_spec {T A : Type} [AddCommGroup A] [Module Fp A] (C : core.marker.Copy T) (Ad : moulin_core.core.ops.arith.Add T T T)
    (Sb : moulin_core.core.ops.arith.Sub T T T) (R : T → A → Prop) (add : ∀ x y a b, R x a → R y b → Ad.add x y ⦃ z => R z (a + b) ⦄)
    (sub : ∀ x y a b, R x a → R y b → Sb.sub x y ⦃ z => R z (a - b) ⦄) (x : Slice T) (f : ℕ → A) (hl : 256 ≤ x.val.length)
    (hx : ∀ p (hp : p < x.val.length), R x.val[p] (f p)) : packed.layout.sylvester C Ad Sb x ⦃ r => r.val.length = x.val.length ∧
      ∀ p (hp : p < r.val.length), R r.val[p] (mix f p) ⦄ := by
  unfold packed.layout.sylvester packed.layout.sylvester_loop
  have nv : ntt.N.val = 256 := by unfold ntt.N; rfl
  step as ⟨top, et⟩
  have et : top.val = 2048 := by rw [et, nv]
  refine index_loop _ (fun n (y : Slice T) => y.val.length = x.val.length ∧ ∀ q (h : q < y.val.length), R y.val[q] (sylAt f n q)) _ _ _ _ (by simp)
    ⟨rfl, fun q h => by rw [show ((0#usize : Usize).val) = 0 from rfl, sylAt_zero]; exact hx q h⟩ ?_ ?_
  · rintro n it it' y hn e ⟨ly, J⟩
    rw [et] at hn
    simp only [packed.layout.sylvester_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    rw [nv] at ei
    have hi : i.val < 8 := by omega
    refine spec_bind (shift_one' i (by omega)) fun bit eb => ?_
    step as ⟨p, ep⟩
    rw [nv] at ep
    have hp : p.val < 256 := by omega
    obtain ⟨bf1, bf2⟩ := bit_facts i.val hi p.val hp
    simp only [Std.lift, bind_tc_ok]
    have a_val : (p &&& bit).val = p.val &&& 2 ^ i.val := by rw [UScalar.val_and, eb]
    have o_val (h : p.val &&& 2 ^ i.val = 0) : (p ||| bit).val = p.val + 2 ^ i.val := by rw [UScalar.val_or, eb, bf2 h]
    have keep (h : ¬ (p.val % (2 * 2 ^ i.val) < 2 ^ i.val)) (q : ℕ) (hq : q < y.val.length) : R y.val[q] (sylAt f (n.val + 1) q) := by
      rw [sylAt_succ f hn, if_neg (fun c => h (by rw [ei, ep]; exact c.1))]; exact J q hq
    split
    · have z : p.val &&& 2 ^ i.val = 0 := by rw [← a_val]; simp [*]
      have ov := o_val z
      have lo := bf1.1 z
      step as ⟨a1, e1⟩
      have hb0 : p.val + 2 ^ i.val < 256 := pair_lt hi hp lo
      have q1 : (p ||| bit).val < y.val.length := by omega
      step as ⟨a2, e2⟩
      refine spec_bind (add a1 a2 _ _ (e1 ▸ J p.val (by omega)) (e2 ▸ J _ q1)) fun t2 h2 => ?_
      step as ⟨a3, e3⟩
      step as ⟨a4, e4⟩
      refine spec_bind (sub a3 a4 _ _ (e3 ▸ J p.val (by omega)) (e4 ▸ J _ q1)) fun t5 h5 => ?_
      step as ⟨y1, ey1⟩
      step as ⟨y2, ey2⟩
      refine ⟨_, rfl, by simp [ey2, ey1, ly], fun q hq => ?_⟩
      have hq' : q < y.val.length := by simpa [ey2, ey1] using hq
      have s0 : sylAt f n.val p.val = Pk.stageG f (2 ^ i.val) p.val := by
        unfold sylAt; rw [if_pos hp, show lowOf (n.val / 256) p.val = p.val by rw [← ei]; unfold lowOf; rw [if_pos lo], if_neg (by omega), ← ei]
      have s1 : sylAt f n.val (p.val + 2 ^ i.val) = Pk.stageG f (2 ^ i.val) (p.val + 2 ^ i.val) := by
        unfold sylAt
        have lw : lowOf (n.val / 256) (p.val + 2 ^ i.val) = p.val := by rw [← ei]; exact (lowOf_eq lo).2 (.inr rfl)
        rw [if_pos (by omega), lw, if_neg (by omega), ← ei]
      have lay := Pk.stageG_step f hi
      have hb : p.val + 2 ^ i.val < 256 := pair_lt hi hp lo
      rw [sylAt_succ f hn, ← ei, ← ep]
      simp only [ey2, ey1, Slice.set_val_eq, List.getElem_set, ov]
      by_cases c1 : p.val + 2 ^ i.val = q
      · subst c1
        rw [if_pos rfl, if_pos ⟨lo, .inr rfl⟩, lay, Slots.layer, if_neg (by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show p.val % (2 * 2 ^ i.val) + 2 ^ i.val < 2 * 2 ^ i.val by omega)]; omega)]
        rw [show p.val + 2 ^ i.val - 2 ^ i.val = p.val by omega, ← s0, ← s1]
        rw [ov] at h5; exact h5
      · rw [if_neg c1]
        by_cases c2 : p.val = q
        · subst c2
          rw [if_pos rfl, if_pos ⟨lo, .inl rfl⟩, lay, Slots.layer, if_pos lo, ← s0]
          rw [← s1]; rw [ov] at h2; exact h2
        · rw [if_neg c2, if_neg (fun c => c.2.elim (fun d => c2 d.symm) fun d => c1 d.symm)]; exact J q hq'
    · have nz : p.val &&& 2 ^ i.val ≠ 0 := by rw [← a_val]; intro c; exact ‹¬ _› (by simp [UScalar.eq_of_val_eq (show (p &&& bit).val = (0#usize).val by simpa using c)])
      exact (spec_ok _).2 ⟨_, rfl, ly, keep (fun c => nz (bf1.2 c))⟩
  · rintro it it' y e ⟨ly, J⟩
    simp only [packed.layout.sylvester_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, fun q h => by rw [← sylAt_end, ← et]; exact J q h⟩
theorem over_256_spec : packed.layout.over_256 ⦃ r => Fp1 r (256 : Fp)⁻¹ ⦄ := by
  unfold packed.layout.over_256
  have nv : ntt.N.val = 256 := by unfold ntt.N; rfl
  simp only [Std.lift, bind_tc_ok]
  have c : (UScalar.hcast .I64 ntt.N).val = 256 := by
    rw [UScalar.hcast_val_eq, nv, show IScalarTy.I64.numBits = 64 from rfl]; rfl
  refine spec_bind (fp_from_i64_spec _) fun a ha => spec_mono (fp_inv_spec a ha.1) fun r hr => ⟨hr.1, ?_⟩
  rw [show ((r.val : ℕ) : Fp) = fpOf r from rfl, hr.2, ha.2, c]; rfl
end Refine.Helped.Packed
