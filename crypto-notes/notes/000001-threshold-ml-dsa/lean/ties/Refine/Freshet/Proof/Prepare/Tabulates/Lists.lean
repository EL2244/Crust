import Refine.Freshet.Proof.Prepare.Tabulates.Base
/-! # Lists of openings, masters and the parties to name -/
noncomputable section
namespace Refine.Freshet.Prepare.Tabulate
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ modB WordsK)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Replies A64 Strings vget sget vempty vpush vfill vmut dext aext vext less more times
  yes no party_loop upto_succ one_yes one_no mem_upto upto_get upto_ext owned_get nats_get new_val flat_loop take_succ! set_get! idx_get
  get_mem mem_nats flatMap_const bytes_eq_nil range_cut)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes padFrom robust)
variable {O : Oracles} {g : Group} {grp : shape.Group}


theorem flat_drop {α β : Type} [Inhabited α] (l : List α) (f : α → List β) {a n : ℕ} (h : a + n = l.length) :
    (List.range' a n).flatMap (fun k => f l[k]!) = (l.drop a).flatMap f := by
  rw [← List.flatMap_map (fun k => l[k]!) f]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp [show a + k < l.length by omega]
/-- The list of dealer i, under this master, gives the openings of its spare nonce lots. -/
def Lists (O : Oracles) (g : Group) (c : Counted) (openings : List Bytes) (i : ℕ) (master : Bytes) : Prop :=
  (c.sorted[i - 1]!.spare.drop (c.sorted[i - 1]!.spare.length - c.dealt.shape.spareNonces)).flatMap (c.opening O g i · master) =
    openings[i - 1]!
theorem lists_spec [X : Ext] (U : At X O grp g) (x : coordinator.Planned) (hc : (countedOf x.counted).Ok g)
    (ho : x.openings.val.length = g.s.n) (i : U8) (hi : i.val ∈ nats x.counted.dealers.val) (master : Slice U8) (hm : Short master.val) :
    x.lists grp i master ⦃ b => b = true ↔ Lists O g (countedOf x.counted) (owned x.openings.val) i.val (bytes master.val) ⦄ := by
  have w := max_eq U.wide
  obtain ⟨u, eu, hu, un⟩ := party_at i ((rising_le hc.2.1).2.1 hi)
  obtain ⟨ls, hs⟩ := hc.2.2.2.2
  have ls' : x.counted.sorted.val.length = g.s.n := by rw [← ls]; exact (List.length_map _).symm
  obtain ⟨t, ht, et⟩ : ∃ t : lot.Sorted, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lot.Sorted) x.counted.sorted u = ok t ∧
      (countedOf x.counted).sorted[i.val - 1]! = sortedOf t := by
    refine spec_imp_exists ?_
    refine spec_mono (alloc.vec.Vec.index_usize_spec _ u (by scalar_tac)) fun t ht => ?_
    simp only [countedOf, ht, hu]
    rw [getElem!_pos _ _ (by simpa [ls'] using un), List.getElem_map]
  obtain ⟨-, s2, -, -, -, s6⟩ := hs _ hi
  rw [et] at s2 s6
  have f : ((countedOf x.counted).dealt.shape).spares < 2 ^ 15 := (hc.1.1.sizes U.group.setting.ok).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨m, hm', en⟩ : ∃ m, m = (countedOf x.counted).dealt.shape.keys * (countedOf x.counted).dealt.shape.spareKeys ∧
    (countedOf x.counted).dealt.shape.spares = m + x.counted.dealt.shape.spare_nonces.val := ⟨_, rfl, rfl⟩
  rw [← hm'] at s6
  have lt : t.spare.val.length = m + x.counted.dealt.shape.spare_nonces.val := by rw [← en, ← s2]; exact (nats_length _).symm
  unfold coordinator.Planned.lists coordinator.Planned.lists_loop
  simp only [lift, bind_tc_ok, eu, ht, vget x.openings hu (by omega)]
  step as ⟨a, ha⟩
  have ha' : a.val = m := by scalar_tac
  apply spec_bind (flat_loop _ (fun k => (countedOf x.counted).opening O g i.val (nats t.spare.val)[k]! (bytes master.val)) 48 a _
    x.counted.dealt.shape.spare_nonces.val _ (by rw [vec_len_val]; omega) ?_ ?_)
  rotate_left
  · intro k it it' v h1 h2 e hv
    rw [new_val, List.length_nil] at hv
    have k1 : k.val < t.spare.val.length := by omega
    obtain ⟨a1, a2⟩ := s6 (t.spare.val[k.val]!).val (List.mem_append_left _ (by
      rw [← nats_get, show k.val = m + (k.val - m) by omega, ← List.getElem!_drop]
      exact get_mem (by simp only [sortedOf, List.length_drop, nats_length]; omega)))
    unfold coordinator.Planned.lists_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, vget t.spare rfl k1]
    apply spec_bind (opening_spec U hc i _ master hi a1 a2 hm); intro op hop
    apply spec_bind (aext 48 v op (by omega)); rintro v1 ⟨b1, b2⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [b1, hop, nats_get], by omega⟩
  · intro it it' v e
    unfold coordinator.Planned.lists_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rintro found ⟨h1, -⟩
  rw [new_val, bytes_nil, List.nil_append, flat_drop _ ((countedOf x.counted).opening O g i.val · (bytes master.val))
    (by rw [nats_length]; omega)] at h1
  rw [Refine.Nilas.vec_eq]
  refine (spec_ok _).2 ?_
  rw [decide_eq_true_iff, Lists, et, owned_get, ← bytes_inj, h1, show (sortedOf t).spare.length -
    (countedOf x.counted).dealt.shape.spareNonces = a.val from (congrArg (· - _) (nats_length _)).trans (by
      show _ - x.counted.dealt.shape.spare_nonces.val = _; omega)]
  rfl

theorem opened_bytes_spec (v : alloc.vec.Vec U32) (n m : Usize) (hv : Red v.val) (hn : n.val ≤ 2 ^ 10) (hl : 17 * n.val ≤ v.val.length) :
    coordinator.Planned.open_loop0 ⟨0#usize, n⟩ v (alloc.vec.Vec.with_capacity U8 m) ⦃ r =>
      bytes r.val = seedBytes ((fq v.val).take (17 * n.val)) ∧ r.val.length = 51 * n.val ⦄ := by
  have big := usize_big
  unfold coordinator.Planned.open_loop0
  refine spec_mono (flat_loop _ (fun j => seedBytes (cut (fq v.val) (17 * j) 17)) 51 0#usize n n.val _ (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' o _ hj e ho
    rw [with_capacity_val, List.length_nil] at ho
    have hj' : j.val < n.val := by simpa using hj
    obtain ⟨a, ea, ha⟩ := times _ 17 j (by omega) seed_val
    unfold coordinator.Planned.open_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ea, lift]
    apply spec_bind (Refine.RangeKeys.seed_bytes_spec _ a (by rwa [deref_val]) (by rw [deref_val]; omega)); intro s hs
    apply spec_bind (aext 51 o s (by omega)); rintro o1 ⟨b1, l1⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [b1, hs, ha, deref_val], by omega⟩
  · intro it it' o e
    unfold coordinator.Planned.open_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · have e : bytes r.val = seedBytes ((fq v.val).take (17 * n.val)) := by
      rw [hr.1, show (0#usize).val = 0 from rfl, ← List.range_eq_range', with_capacity_val, bytes_nil, List.nil_append]
      simp only [seedBytes]
      rw [← List.flatMap_assoc, range_cut]
    exact ⟨e, by rw [← bytes_length, e, Refine.RangeKeys.seedBytes_length, List.length_take, Refine.RangeKeys.fq_length]; omega⟩

/-- The state d is that of c with the parties S named. -/
def Noted (c : coordinator.Counted) (d : coordinator.Checking) (S : List ℕ) : Prop :=
  ∃ v, d = { c.dealt with named := v } ∧ nats v.val = S.foldl note (nats c.dealt.named.val) ∧ (nats v.val).Nodup
theorem Noted.ok {c d} {S : List ℕ} (h : Noted c d S) (hc : (countedOf c).Ok g) : (countedOf { c with dealt := d }).Ok g := by
  obtain ⟨v, rfl, -, h⟩ := h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, -, a8⟩, b⟩ := hc
  exact ⟨⟨a1, a2, a3, a4, a5, a6, h, a8⟩, b⟩
theorem Noted.more {c d} {S : List ℕ} (h : Noted c d S) (i : U8) :
    coordinator.«name» d.named i ⦃ v => Noted c { d with named := v } (S ++ [i.val]) ⦄ := by
  obtain ⟨u, rfl, h1, h2⟩ := h
  exact spec_mono (note_spec u i h2) fun v hv => ⟨v, rfl, by rw [List.foldl_concat, ← h1, hv.1], hv.2⟩
theorem liars_spec {c d} {S : List ℕ} (h : Noted c d S) (L : alloc.vec.Vec U8) :
    coordinator.Planned.open_loop2 ⟨0#usize, L.len⟩ d L ⦃ r => Noted c r (S ++ nats L.val) ⦄ := by
  unfold coordinator.Planned.open_loop2
  refine index_loop _ (fun k r => Noted c r (S ++ (nats L.val).take k)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro j it it' y hj e hy
    rw [vec_len_val] at hj
    unfold coordinator.Planned.open_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget L rfl hj]
    apply spec_bind (hy.more _); intro v hv
    exact (spec_ok _).2 ⟨_, rfl, by rwa [take_succ! _ (by rwa [nats_length]), nats_get, ← List.append_assoc]⟩
  · intro it it' y e hy
    unfold coordinator.Planned.open_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hy⟩

end Refine.Freshet.Prepare.Tabulate
