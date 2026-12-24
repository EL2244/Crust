import Refine.Ogive.Proof.Blocks.Tools
import Refine.Ogive.Proof.Halves
import Refine.Ogive.Proof.Sets.Math
/-! # The values of a block that parties and the coordinator both compute -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
open Desk (vec_at vec_at_mut remove_at rel_get rel_set rel_erase rel_concat vec_part vec_index slice_index vec_index_mut nats_part part_get get_set)
open Blocks
variable {x : group.Group} {g : Group}

theorem put_head_spec (pool : Array U8 16#usize) (a : U16) (k : Usize) (hk : k.val < 256) :
    block.put_head pool a k ⦃ r => Same r (blockHead (bytes pool.val) a.val k.val) ⦄ := by
  have := usize_big
  unfold block.put_head
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v hv => spec_bind (extend_spec _ _ (by simp [hv]; omega)) fun w hw =>
    spec_mono (alloc.vec.Vec.push_spec _ _ (by simp [hw, hv]; omega)) fun r hr => ?_
  have e : (UScalar.cast .U8 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hk
  rw [Same, hr, hw, hv, bytes_append, bytes_append, blockHead, ← e, le_one, ← u16_to_le]; simp
theorem commitment_spec (hX : Computes φ) (h : IsGroup x g) (pid : Array U8 64#usize) (a : U16) (k : Usize) (l : U16) (sd : Slice U8)
    (hk : k.val ≤ 64) : block.commitment x pid a k l sd ⦃ cm o =>
      bytes cm.val = (commitment φ g (bytes pid.val) a.val k.val l.val (bytes sd.val)).1 ∧
      o.map (nats ·.val) = (commitment φ g (bytes pid.val) a.val k.val l.val (bytes sd.val)).2.map List.flatten ⦄ := by
  unfold block.commitment
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (h_lit hX _ "commit") fun f0 h0 => spec_bind (part_spec hX h0 _) fun f1 h1 => spec_bind (part_spec hX h1 _) fun f2 h2 =>
    spec_bind (word_spec hX h2 _) fun f3 h3 => spec_bind (word_spec hX h3 _) fun f4 h4 => spec_bind (word_spec hX h4 _) fun f5 h5 =>
    spec_bind (part_spec hX h5 _) fun f6 h6 => spec_bind (open_spec hX h6) fun s hs => ?_
  rw [cast16 k (by omega), to_slice_val, to_slice_val, h.names.2.1, h.terms.form] at hs
  refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨y1, y2, y3⟩
  simp only [uncurry_apply_pair]
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at y1 y2 y3
  refine spec_bind (pads_spec h.terms.row t y3 k (by omega)) ?_
  rintro ⟨o, _⟩ ho
  exact (spec_ok _).2 ⟨by rw [Array.from_slice_val _ _ y1, y2]; rfl, ho⟩
theorem content_spec (hX : Computes φ) (h : IsGroup x g) (pid : Array U8 64#usize) (S a : U16) (k : Usize) (cms sum : Slice U8)
    (hk : k.val ≤ 64) : block.content x pid S a k cms sum ⦃ r =>
      bytes r.val = content φ g (bytes pid.val) S.val a.val k.val (bytes cms.val) (bytes sum.val) ⦄ := by
  unfold block.content
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "content") fun f0 h0 => spec_bind (part_spec hX h0 _) fun f1 h1 => spec_bind (part_spec hX h1 _) fun f2 h2 =>
    spec_bind (word_spec hX h2 _) fun f3 h3 => spec_bind (word_spec hX h3 _) fun f4 h4 => spec_bind (word_spec hX h4 _) fun f5 h5 =>
    spec_bind (part_spec hX h5 _) fun f6 h6 => spec_bind (part_spec hX h6 _) fun f7 h7 => spec_mono (public_spec hX h7 _) fun r hr => ?_
  rw [cast16 k (by omega), to_slice_val, to_slice_val, h.names.2.1, h.terms.form] at hr
  exact hr
theorem read_sums_spec (h : IsGroup x g) (b : Slice U8) (k : Usize) (hk : k.val ≤ 64) :
    block.read_sums x b k ⦃ r => Gave (fun v l => nats v.val = l) r (readSums g (bytes b.val) k.val) ⦄ := by
  have big := usize_big
  have hb := Row.h_bounds h.terms.row.1
  have hm : 2 * k.val * g.τ.row.h ≤ 128 * 960 := Nat.mul_le_mul (by omega) hb.2.1
  unfold block.read_sums readSums
  refine spec_bind (half_len_spec h.terms.row) fun len hl => ?_
  rw [half_w, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  · rw [e4, hl]; scalar_tac
  rw [e4, hl] at e5
  split
  · rename_i c
    rw [need_neg (by simp [UScalar.eq_equiv] at c; simp; omega)]; exact (spec_ok _).2 rfl
  rename_i c
  have lb : b.val.length = 2 * k.val * g.τ.row.h := by simp [UScalar.eq_equiv] at c; omega
  rw [need_pos (by simpa using lb), step_ok]
  step as ⟨i6, e6⟩
  unfold block.read_sums_loop
  refine span_loop stepsSize _ (fun i (z : alloc.vec.Vec U16) => z.val.length = 768 * i ∧ ∃ l, (List.range i).mapM
    (fun m => g.τ.row.dec (part (bytes b.val) (g.τ.row.h * m) g.τ.row.h)) = some l ∧ nats z.val = l.flatten) _ _ _ _
    ⟨by simp, [], rfl, rfl⟩ ?_ ?_
  · rintro i it it' z - hi e ⟨lz, l, el, ez⟩
    have up : g.τ.row.h * (i.val + 1) ≤ 2 * k.val * g.τ.row.h := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have up' : g.τ.row.h * (i.val + 1) = g.τ.row.h * i.val + g.τ.row.h := Nat.mul_succ ..
    simp only [block.read_sums_loop.body, e, bind_tc_ok]
    step as ⟨j0, f0⟩
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    rw [hl] at f0 f2; rw [f1] at f2
    refine spec_bind (Desk.slice_part b j0 j2 g.τ.row.h (by omega) (by omega)) fun s hs => spec_bind (take_half_spec h.terms.row s) fun r hr => ?_
    rw [hs, bytes_part, f0] at hr
    cases d : g.τ.row.dec (part (bytes b.val) (g.τ.row.h * i.val) g.τ.row.h) with
    | none =>
      rw [d] at hr
      rcases hr.cases with ⟨_, _, -, c, -⟩ | ⟨w, rfl, ew⟩
      · cases c
      simp only [branch_err, bind_tc_ok, residual_err]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [somes_none el d (by omega)]
      exact (Except.error.inj ew).symm
    | some y =>
      rw [d] at hr
      rcases hr.cases with ⟨v, _, rfl, c, ev⟩ | ⟨w, -, c⟩
      swap
      · cases c
      cases c
      have lv : v.val.length = 768 := by rw [← nats_length, ev]; exact (dec_shape h.terms.row.1 d).2.1
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val]; omega)) fun w hw => (spec_ok _).2 (.inl ⟨w, rfl, ?_, _, somes_succ el d, ?_⟩)
      · rw [hw, deref_val, List.length_append]; omega
      · rw [hw, deref_val, nats_append, ez, ev]; simp
  · rintro it it' z e ⟨-, l, el, ez⟩
    simp only [block.read_sums_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show max (0#usize).val i6.val = 2 * k.val by simp [e6]] at el
    rw [el]; exact ez
omit X in
theorem readSums_ok (h : g.τ.row ∈ rows) {b : Bytes} {k : ℕ} {l : List ℕ} (e : readSums g b k = .ok l) :
    l.length = 1536 * k ∧ ∀ v ∈ l, v < g.τ.row.m := by
  unfold readSums at e
  by_cases c : b.length = 2 * k * g.τ.row.h
  swap
  · rw [need_neg c] at e; cases e
  rw [need_pos c, step_ok] at e
  cases d : (List.range (2 * k)).mapM fun m => g.τ.row.dec (part b (g.τ.row.h * m) g.τ.row.h) with
  | none => rw [d] at e; cases e
  | some y =>
    rw [d] at e; cases e
    have r := mapM_some d
    have s : ∀ v ∈ y, v.length = 768 ∧ ∀ u ∈ v, u < g.τ.row.m := fun v hv => by
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hv
      obtain ⟨m, -, em⟩ := rel_at r.flip hj
      exact (dec_shape h em).2
    refine ⟨by rw [flatten_length fun v hv => (s v hv).1, ← r.length_eq, List.length_range]; ring, fun u hu => ?_⟩
    obtain ⟨v, hv, hu⟩ := List.mem_flatten.1 hu
    exact (s v hv).2 u hu
/-- v holds the k pads y of one place. -/
def ArePads (m k : ℕ) (v : alloc.vec.Vec U16) (y : List (List ℕ)) : Prop :=
  nats v.val = y.flatten ∧ y.length = k ∧ ∀ u ∈ y, u.length = 768 ∧ ∀ z ∈ u, z < m
theorem all_pads_spec (hX : Computes φ) (h : IsGroup x g) (pid : Array U8 64#usize) (places : Slice U16) (a : U16) (k : Usize)
    (cms sds : Slice U8) (hk : k.val ≤ 64) (hp : places.length ≤ 4) (hc : cms.length = 64 * places.length)
    (hd : sds.length = 48 * places.length) : block.all_pads x pid places a k cms sds ⦃ r =>
      Gave (fun v l => List.Forall₂ (ArePads g.τ.row.m k.val) v.val l) r ((List.range places.length).mapM fun p => do
        let y := commitment φ g (bytes pid.val) a.val k.val (nats places.val)[p]! (part (bytes sds.val) (48 * p) 48)
        need (y.1 = part (bytes cms.val) (64 * p) 64) .coordinator
        must .nobody y.2) ⦄ := by
  have big := usize_big
  have seed := consts.2.2.1
  simp only [Slice.length] at hp hc hd
  unfold block.all_pads block.all_pads_loop
  generalize hF : (fun p => (do
        let y := commitment φ g (bytes pid.val) a.val k.val (nats places.val)[p]! (part (bytes sds.val) (48 * p) 48)
        need (y.1 = part (bytes cms.val) (64 * p) 64) .coordinator
        must .nobody y.2 : Step (List (List ℕ)))) = F
  refine span_loop stepsSize _ (fun i (z : alloc.vec.Vec (alloc.vec.Vec U16)) => ∃ l, (List.range i).mapM F = .ok l ∧
    List.Forall₂ (ArePads g.τ.row.m k.val) z.val l) _ _ _ _ ⟨[], rfl, .nil⟩ ?_ ?_
  · rintro i it it' z - hi e ⟨l, el, ez⟩
    have hi : i.val < places.val.length := by simpa using hi
    simp only [block.all_pads_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_index places i hi) fun u hu => ?_
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    refine spec_bind (Desk.slice_part sds j1 j3 48 (by scalar_tac) (by scalar_tac)) fun s hs =>
      spec_bind (commitment_spec hX h pid a k u s hk) ?_
    rintro ⟨cm, o⟩ ⟨c1, c2⟩
    simp only [uncurry_apply_pair]
    step as ⟨j4, f4⟩
    step as ⟨j5, f5⟩
    step as ⟨j6, f6⟩
    refine spec_bind (Desk.slice_part cms j4 j6 64 (by scalar_tac) (by scalar_tac)) fun t ht => spec_bind (same_spec _ _) fun b hb => ?_
    have eu : u.val = (nats places.val)[i.val]! := by rw [nats_get, hu]
    rw [hs, bytes_part, eu, show j1.val = 48 * i.val by scalar_tac] at c1 c2
    rw [to_slice_val, c1, ht, bytes_part, f4] at hb
    have eF := congrFun hF i.val
    dsimp only at eF
    split
    · rename_i c
      rw [need_pos (of_decide_eq_true (hb ▸ c)), step_ok] at eF
      revert c2 eF
      cases d : (commitment φ g (bytes pid.val) a.val k.val (nats places.val)[i.val]! (part (bytes sds.val) (48 * i.val) 48)).2 with
      | none =>
        intro c2 eF
        obtain rfl : o = none := by simpa using c2
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        rw [steps_error el eF.symm hi]; rfl
      | some y =>
        intro c2 eF
        obtain ⟨v, rfl, ev⟩ := Option.map_eq_some_iff.1 c2
        have lz := ez.length_eq; have := steps_length el
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at this; omega)) fun w hw => (spec_ok _).2 (.inl ⟨w, rfl, _, steps_succ el eF.symm, ?_⟩)
        rw [hw]; exact rel_concat ez ⟨ev, pads_shape h.terms.row.1 d⟩
    · rename_i c
      rw [need_neg (fun k => c (hb ▸ decide_eq_true k)), step_err] at eF
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [steps_error el eF.symm hi]; rfl
  · rintro it it' z e ⟨l, el, ez⟩
    simp only [block.all_pads_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show max (0#usize).val places.len.val = places.length by simp] at el
    rw [el]; exact ez
/-- One value of a pad. -/
theorem pad_at {m k : ℕ} {v : alloc.vec.Vec (alloc.vec.Vec U16)} {l} (h : List.Forall₂ (ArePads m k) v.val l) (n : Usize)
    (hn : n.val < l.length) (i : Usize) {j p : ℕ} (hj : j < k) (hp : p < 768) (hi : i.val = 768 * j + p) {β : Type}
    {next : U16 → Result β} {post : β → Prop} (hk : ∀ z : U16, z.val = ((l[n.val]!)[j]!)[p]! → z.val < m → next z ⦃ post ⦄) :
    (do let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped (alloc.vec.Vec U16))) v n
        let z ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) w i
        next z) ⦃ post ⦄ := by
  refine spec_bind (vec_at _ n (h.length_eq ▸ hn)) fun w hw => ?_
  obtain ⟨e, lk, sh⟩ := rel_get h hw
  have lw : w.val.length = 768 * k := by rw [← nats_length, e, flatten_length fun u hu => (sh u hu).1, lk]
  have mj : (l[n.val]!)[j]! ∈ l[n.val]! := by rw [getElem!_pos _ j (by omega)]; exact List.getElem_mem _
  refine spec_bind (vec_index w i (by rw [lw, hi]; nlinarith)) fun z hz => ?_
  have ez : z.val = ((l[n.val]!)[j]!)[p]! := by
    rw [hz, ← nats_get, e, hi, ← part_get _ _ 768 p hp, flatten_part (fun u hu => (sh u hu).1) (by omega)]
  refine hk z ez (ez ▸ (sh _ mj).2 _ ?_)
  rw [getElem!_pos _ p (by rw [(sh _ mj).1]; exact hp)]; exact List.getElem_mem _
theorem opened_sums_spec (hX : Computes φ) (h : IsGroup x g) (pid : Array U8 64#usize) (places : Slice U16) (a : U16) (k : Usize)
    (cms : Slice U8) (sums : Slice U16) (sds : Slice U8) (hk : k.val ≤ 64) (hp : places.length = g.τ.width)
    (hc : cms.length = 64 * g.τ.width) (hd : sds.length = 48 * g.τ.width) (hs : sums.length = 1536 * k.val)
    (hm : ∀ v ∈ nats sums.val, v < g.τ.row.m) : block.opened_sums x pid places a k cms sums sds ⦃ r =>
      Gave (fun v l => List.Forall₂ (fun y w => IsImage y.val w) v.val l) r
        (openedSums φ g (bytes pid.val) (nats places.val) a.val k.val (bytes cms.val) (nats sums.val) (bytes sds.val)) ⦄ := by
  have big := usize_big
  have wc := g.τ.width_cases
  have hb := Row.h_bounds h.terms.row.1
  simp only [Slice.length] at hs
  unfold block.opened_sums openedSums
  rw [nats_length]
  refine spec_bind (all_pads_spec hX h pid places a k cms sds hk (by omega) (by omega) (by omega)) fun r hr => ?_
  rcases hr.cases with ⟨v, l, rfl, el, ev⟩ | ⟨w, rfl, el⟩
  swap
  · rw [el]; simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
  have ll : l.length = g.τ.width := by rw [steps_length el, List.length_range]; exact hp
  rw [el, step_ok]
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (half_modulus h.terms.row) fun m em => spec_bind (sources_spec _) fun fr hf => ?_
  rw [h.terms.form] at hf
  generalize hG : (fun j => minus g.τ.row.m (part (nats sums.val) (1536 * j) 1536)
    ((addHalves g.τ.form g.τ.row.m fun p => (l[p]!)[j]!).1 ++ (addHalves g.τ.form g.τ.row.m fun p => (l[p]!)[j]!).2)) = G
  refine spec_bind (Pₘ := fun o => List.Forall₂ (fun y w => IsImage y.val w) o.val (upTo k.val fun j => g.τ.row.opened (G j))) ?_
    fun o ho => (spec_ok _).2 (by subst hG; exact ho)
  unfold block.opened_sums_loop0
  refine index_loop _ (fun i (o : alloc.vec.Vec (alloc.vec.Vec (Array U32 256#usize))) =>
    List.Forall₂ (fun y w => IsImage y.val w) o.val (upTo i fun j => g.τ.row.opened (G j))) _ _ _ _ (by simp) .nil ?_ ?_
  swap
  · intro it it' o e ho
    simp only [block.opened_sums_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, ho⟩
  intro j it it' o hj e ho
  have sh (n : ℕ) (hn : n < g.τ.width) : ((l[n]!)[j.val]!).length = 768 := by
    obtain ⟨w, -, -, lk, s⟩ := rel_at ev.flip (List.getElem?_eq_getElem (ll ▸ hn))
    rw [getElem!_pos l n (ll ▸ hn), getElem!_pos _ j.val (by omega)]; exact (s _ (List.getElem_mem _)).1
  have up : 1536 * j.val + 1536 ≤ 1536 * k.val := by omega
  have lp : (part (nats sums.val) (1536 * j.val) 1536).length = 1536 := part_length _ (by rw [nats_length]; omega)
  obtain ⟨q, hq, q4⟩ : ∃ q, q = (if g.τ.form = .three then 2 else 3) ∧ q < g.τ.width := ⟨_, rfl, by split <;> simp_all⟩
  have l1 : (plus g.τ.row.m (l[0]!)[j.val]! (l[2]!)[j.val]!).length = 768 := by rw [plus, List.length_zipWith, sh 0 (by omega), sh 2 (by omega)]; rfl
  have l2 : (plus g.τ.row.m (l[1]!)[j.val]! (l[q]!)[j.val]!).length = 768 := by rw [plus, List.length_zipWith, sh 1 (by omega), sh q q4]; rfl
  have eG : G j.val = minus g.τ.row.m (part (nats sums.val) (1536 * j.val) 1536)
      (plus g.τ.row.m (l[0]!)[j.val]! (l[2]!)[j.val]! ++ plus g.τ.row.m (l[1]!)[j.val]! (l[q]!)[j.val]!) := by rw [← hG, hq]; rfl
  have lG : (G j.val).length = 1536 := by rw [eG, minus, List.length_zipWith, lp, List.length_append, l1, l2]; rfl
  rw [← hq] at hf
  simp only [block.opened_sums_loop0.body, e, bind_tc_ok, half_w]
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  step as ⟨n', en'⟩
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U16 => Filled z.val 1536 1536 fun p => (G j.val)[p]!) ?_ fun z hz => ?_
  · unfold block.opened_sums_loop0_loop0
    refine index_loop _ (fun i (z : alloc.vec.Vec U16) => Filled z.val 1536 i fun p => (G j.val)[p]!) _ _ _ _ (by simp)
      ⟨by scalar_tac, by simp⟩ ?_ ?_
    swap
    · intro it it' z e hz
      simp only [block.opened_sums_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨z, rfl, by rwa [show n'.val = 1536 by scalar_tac] at hz⟩
    intro p it it' z hp' e hz
    have hp' : p.val < 1536 := by scalar_tac
    simp only [block.opened_sums_loop0_loop0.body, e, bind_tc_ok, half_w, lift]
    step as ⟨i1, e1⟩
    have e1 : i1.val = p.val / 768 := e1
    refine spec_bind (Rime.Tie.array_index fr i1 (by simp; omega)) fun pr hpr => ?_
    have epr : nats pr.val = if p.val < 768 then [0, 2] else [1, q] := by
      have := congrArg (·[i1.val]!) hf
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, ← getElem!_pos fr.val i1.val (by simp; omega), ← hpr] at this
      rw [this, e1]
      split
      · rw [show p.val / 768 = 0 by omega]; rfl
      · rw [show p.val / 768 = 1 by omega]; rfl
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨i0, e0⟩
    have e0 : i0.val = 768 * j.val + p.val % 768 := by scalar_tac
    refine spec_bind (Rime.Tie.array_index pr 0#usize (by simp)) fun u hu => ?_
    have eu : u.val = if p.val < 768 then 0 else 1 := by
      rw [hu, ← nats_get, epr]; split <;> rfl
    refine pad_at ev u (by rw [eu]; split <;> omega) i0 hj (Nat.mod_lt _ (by decide)) e0 fun y1 ey1 b1 => ?_
    refine spec_bind (Rime.Tie.array_index pr 1#usize (by simp)) fun w hw => ?_
    have ew : w.val = if p.val < 768 then 2 else q := by
      rw [hw, ← nats_get, epr]; split <;> rfl
    refine pad_at ev w (by rw [ew]; split <;> omega) i0 hj (Nat.mod_lt _ (by decide)) e0 fun y2 ey2 b2 => ?_
    refine spec_bind (add_spec _ _ m (by simp; omega) (by omega)) fun pad epad => ?_
    step as ⟨i13, e13⟩
    step as ⟨i14, e14⟩
    rw [e13] at e14
    step as ⟨i15, e15⟩
    have e15 : i15.val = 1536 * j.val + p.val := by scalar_tac
    refine spec_bind (slice_index sums i15 (by omega)) fun s es => ?_
    have bs : s.val < g.τ.row.m := hm _ (es ▸ nats_mem (by omega))
    have bp : pad.val < m.val := epad ▸ Nat.mod_lt _ (by omega)
    refine spec_bind (sub_spec _ pad m (by simp; omega) bp (by omega)) fun d ed => ?_
    refine spec_bind (Desk.vec_mut z p (by rw [hz.1]; exact hp')) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    refine hz.set hp' ?_
    have bd : d.val < m.val := ed ▸ Nat.mod_lt _ (by omega)
    rw [cast16' d (by omega), ed, eG, minus, zip_get _ _ _ (by omega) (by rw [List.length_append]; omega), part_get _ _ _ _ hp',
      nats_get, ← e15, ← es, em, epad, em]
    congr 1
    simp only [core.convert.num.FromU32U16.from_val_eq, ey1, ey2, eu, ew]
    split
    · rw [append_left _ _ (by omega), plus,
        zip_get _ _ _ (by rw [sh 0 (by omega)]; omega) (by rw [sh 2 (by omega)]; omega), show p.val % 768 = p.val by omega]
    · rw [append_right _ _ (by omega), l1, plus,
        zip_get _ _ _ (by rw [sh 1 (by omega)]; omega) (by rw [sh q q4]; omega), show p.val % 768 = p.val - 768 by omega]
  have ez : nats z.val = G j.val := by rw [hz.nats, ← lG, self_upTo]
  refine spec_bind (halves_open_spec h.terms.row _ (by rw [Slice.length, deref_val]; exact hz.1) ?_) fun y hy => ?_
  · rw [deref_val, ez, eG, minus]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [List.getElem_zipWith]; exact Nat.mod_lt _ (by omega)
  have lo := ho.length_eq
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at lo; omega)) fun o' ho' => (spec_ok _).2 ⟨o', rfl, ?_⟩
  rw [ho', upTo_succ]
  rw [deref_val, ez] at hy
  exact rel_concat ho hy
omit X in
theorem openedSums_ok {pid places a k cms sums sds l} (e : openedSums φ g pid places a k cms sums sds = .ok l) : l.length = k := by
  unfold openedSums at e
  generalize List.mapM (m := Step) _ (List.range places.length) = y at e
  cases y with
  | error w => cases e
  | ok y => cases e; simp
end Refine.Ogive
