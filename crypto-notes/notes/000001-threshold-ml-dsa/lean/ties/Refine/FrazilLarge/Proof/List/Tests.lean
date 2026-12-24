import Refine.FrazilLarge.Proof.List.Extend
import Refine.FrazilLarge.Proof.List.Small
/-! # The tests of Release -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)
open Refine.LargeEngine.Proof

variable [G : Given]
theorem add_macs_spec (s : Signer) (hs : FitSigner s) (l : list.List) (known : Slice Usize) (b rest : Slice U8) (sum : Array U8 32#usize)
    (hS : Signs s.share.group.profile s.share.me.val (nats l.signers.val)) (hn : l.positions.val.length ≤ 16)
    (lk : known.val.length = s.share.group.profile.terms.f.val + 1) (hk : ∀ x ∈ known.val, x.val < s.share.group.profile.terms.n.val)
    (hb : 64 * l.positions.val.length * s.share.group.profile.terms.f.val ≤ b.val.length)
    (hr : rest.val.length = 64 * l.positions.val.length * (s.share.group.profile.t.val - s.share.group.profile.terms.f.val)) :
    let f := s.share.group.profile.terms.f.val; let each := 64 * l.positions.val.length
    list.List.add_macs l s (known, b, rest) sum ⦃ r => bytes r.val =
      ((List.range f).map (fun k => (opened l).mac s known.val[k + 1]!.val s.share.me.val (((bytes b.val).drop (each * k)).take each)) ++
        (List.range' (f + 1) (s.share.group.profile.t.val - (f + 1))).map fun i => (opened l).mac s l.signers.val[i]!.val s.share.me.val
          (((bytes rest.val).drop (each * (i - f))).take each)).foldl xorBytes (bytes sum.val) ⦄ := by
  intro f each
  change each * f ≤ _ at hb
  change _ = each * (_ - f) at hr
  have := umax
  have sz := hs.sizes
  have len : l.signers.val.length = _ := (nats_length _).symm.trans hS.2.1
  have top (k : ℕ) (h : k ≤ 100) : each * k ≤ 64 * 16 * 100 := Nat.mul_le_mul (by omega) h
  unfold list.List.add_macs
  simp only [uncurry_apply_pair, rules, holds_eq, bind_tc_ok, lift, times_one, point_eq]
  step as ⟨e, he⟩
  have he : e.val = each := by simpa using he
  unfold list.List.add_macs_loop0 list.List.add_macs_loop1
  refine spec_bind (fold_loop _ (fun a => bytes a.val) (fun a k => xorBytes a ((opened l).mac s known.val[k + 1]!.val s.share.me.val
    (((bytes b.val).drop (each * k)).take each))) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) fun s1 ⟨h1, _⟩ => ?_
  · intro i it it' x _ hi n _
    have r : each * (i.val + 1) ≤ each * f := Nat.mul_le_mul_left _ hi
    have := top f (by omega)
    rw [Nat.mul_succ] at r
    simp only [list.List.add_macs_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    have lt : j.val < known.val.length := by omega
    rw [slice_index_eq _ j lt, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [he]; omega)) fun a ea => spec_bind (from_spec b a (by rw [ea, he]; omega)) fun u eu =>
      spec_bind (to_spec u e (by rw [eu, List.length_drop, ea, he]; omega)) fun v ev => ?_
    refine spec_bind (mac_spec s hs l _ s.share.me v (.inr ⟨rfl, hk _ (List.getElem_mem lt)⟩)) fun m hm =>
      spec_bind (add_mac_spec x m) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, hm, ev, eu, bytes_take, bytes_drop, ea, he, ← ej, getElem!_pos known.val _ lt]
  · intro it it' x n
    simp [list.List.add_macs_loop0.body, n]
  step as ⟨f1, ef⟩
  refine spec_mono (fold_loop _ (fun a => bytes a.val) (fun a i => xorBytes a ((opened l).mac s l.signers.val[i]!.val s.share.me.val
    (((bytes rest.val).drop (each * (i - f))).take each))) (fun _ _ => True) _ _ _ (by omega) trivial ?_ ?_) fun s2 ⟨h2, _⟩ => ?_
  · intro i it it' x lo hi n _
    have r : each * (i.val - f + 1) ≤ each * (s.share.group.profile.t.val - f) := Nat.mul_le_mul_left _ (by omega)
    have := top (s.share.group.profile.t.val - f) (by omega)
    rw [Nat.mul_succ] at r
    have lt : i.val < l.signers.val.length := by omega
    simp only [list.List.add_macs_loop1.body, n, bind_tc_ok, uncurry_apply_pair, index_eq _ i lt]
    step as ⟨j, ej, _⟩
    have ej : j.val = i.val - f := ej
    refine spec_bind (Usize.mul_spec (by rw [he, ej]; omega)) fun a ea => spec_bind (from_spec rest a (by rw [ea, he, ej]; omega)) fun u eu =>
      spec_bind (to_spec u e (by rw [eu, List.length_drop, ea, he, ej]; omega)) fun v ev => ?_
    refine spec_bind (mac_spec s hs l _ s.share.me v (.inr ⟨rfl, hS.1.2 _ (List.mem_map_of_mem (List.getElem_mem lt))⟩)) fun m hm =>
      spec_bind (add_mac_spec x m) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, hm, ev, eu, bytes_take, bytes_drop, ea, he, ej, getElem!_pos l.signers.val _ lt]
  · intro it it' x n
    simp [list.List.add_macs_loop1.body, n]
  rw [h2, h1, List.foldl_append, List.foldl_map, List.foldl_map, ef, List.range_eq_range']
  rfl

theorem nodes_spec {p : Profile} (h : Listed p) (P : Slice Usize) (hP : ∀ l ∈ nats P.val, l < p.terms.n.val) :
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p P ⦃ r => AreElems .Wide r.val ((nats P.val).map (pointAt p.terms .Wide)) ⦄ :=
  (G.weights _ .Wide (by simp) p (seated h) P fun _ hl => hP _ (List.mem_map_of_mem hl)).1
theorem slot_spec (t : large_engine.points.Terms) : large_engine.points.Terms.slot large_engine.base.Wide.Insts.Large_engineBaseBaseU64 t 0#usize
    ⦃ r => IsElem .Wide r (slotAt .Wide 0) ⦄ := ((G.onPoints _ .Wide).2.2.1 t 0#usize).1 (by simp)
theorem lagrange_spec (nodes targets : Slice Element) {x y : List (Pt .Wide)} (hx : AreElems .Wide nodes.val x) (hy : AreElems .Wide targets.val y)
    (h : x.length ≤ 512) (h' : y.length ≤ 512) : large_engine.points.lagrange large_engine.base.Wide.Insts.Large_engineBaseBaseU64 nodes targets
      ⦃ r => AreElems .Wide r.val (weightTable x y) ⦄ := ((G.onPoints _ .Wide).2.2.2.2.2 (by simp)).2.2.2.2.1 nodes targets x y hx hy h h'
omit G in
theorem clone_element (a : Element) : (core.clone.CloneArray 8#usize core.clone.CloneU64).clone a = ok a := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
  exact h ▸ e
theorem after_slot (a : Element) (v : alloc.vec.Vec Element) {y : List (Pt .Wide)} (ha : IsElem .Wide a (slotAt .Wide 0)) (hv : AreElems .Wide v.val y)
    (h : y.length ≤ 200) : alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 8#usize core.clone.CloneU64)
      (alloc.slice.Slice.into_vec (Array.make 1#usize [a]).to_slice) v.deref ⦃ r => AreElems .Wide r.val (slotAt .Wide 0 :: y) ⦄ := by
  have := umax
  have := hv.length_eq
  have e : (alloc.slice.Slice.into_vec (Array.make 1#usize [a]).to_slice).val = [a] := rfl
  refine spec_mono (extend_spec' _ clone_element _ _ (by rw [e]; simp; omega)) fun r hr => ?_
  rw [hr, e, deref_val]
  exact .cons ha hv

theorem agrees_spec (s : Signer) (hs : FitSigner s) (l : list.List) (told b : Slice U8) (hl : FitList s.share.group.profile s.share.me.val (opened l))
    (keeper : l.rank.val ≤ s.share.group.profile.terms.f.val) (hp : l.points.val.length = 64 * l.positions.val.length)
    (ht : told.val.length = 8 * l.positions.val.length) (hb : b.val.length = 64 * l.positions.val.length * s.share.group.profile.terms.f.val + 32) :
    list.List.agrees l s told b ⦃ r => (r = true ↔ (opened l).Agrees s (bytes told.val) (bytes b.val)) ⦄ := by
  have := umax
  have sz := hs.sizes
  obtain ⟨rk, -, len, -⟩ := rank_lt hl
  obtain ⟨n1, n16, -⟩ : 1 ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 ∧ _ := hl.positions
  have small : ∀ x ∈ nats l.signers.val, x < s.share.group.profile.terms.n.val := hl.signers.1.1.2
  have top (k : ℕ) (h : k ≤ 100) : 64 * l.positions.val.length * k ≤ 64 * 16 * 100 := Nat.mul_le_mul (by omega) h
  unfold list.List.agrees
  refine spec_bind (((G.digests G.words).2.1 _ (seated hs.row)).2 l.rank) fun ranks hr => ?_
  have lr : ranks.val.length = s.share.group.profile.terms.f.val := by
    rw [← nats_length, hr, givenTo, show ∀ n, (List.range n).filter (· ≠ l.rank.val) = (List.range n).erase l.rank.val from fun n => by
      rw [List.nodup_range.erase_eq_filter]; exact List.filter_congr fun x _ => by by_cases c : x = l.rank.val <;> simp [c], List.length_erase_of_mem (by simp; omega)]
    simp
  have rlt : ∀ x ∈ ranks.val, x.val < l.signers.val.length := fun x hx => by
    have : x.val ∈ givenTo s.share.group.profile l.rank.val := hr ▸ List.mem_map_of_mem hx
    have := List.mem_range.1 (List.mem_of_mem_filter this)
    omega
  simp only [rules, holds_eq, bind_tc_ok, lift, point_eq, if_true, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut, full_slice]
  step as ⟨each, he⟩
  have he : each.val = 64 * l.positions.val.length := by simpa using he
  refine spec_bind (Pₘ := fun own => own.val = l.points.val) ((spec_ok _).2 rfl) fun own ho => spec_bind (slot_spec _) fun a ha => ?_
  generalize eo : (givenTo s.share.group.profile l.rank.val).map ((nats l.signers.val)[·]!) = others
  refine spec_bind (Pₘ := fun known => nats known.val = s.share.me.val :: others) ?_ fun known hk => ?_
  · unfold list.List.agrees_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = s.share.me.val :: others.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e h
      have hi : i.val < ranks.val.length := by omega
      have lt := rlt _ (List.getElem_mem hi)
      have lv := congrArg List.length h
      simp only [list.List.agrees_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi, index_eq _ _ lt]
      refine spec_bind (push_at _ _ (by simp at lv; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hw, nats_append, h, ← eo, ← hr, List.take_succ_eq_append_getElem (by simpa using hi)]
      simp [nats, lt]
    · intro it it' v e h
      simp only [list.List.agrees_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← eo, ← hr, lr])] at h⟩
  have lo : others.length = s.share.group.profile.terms.f.val := by simp [← eo, ← hr, lr]
  have lk : known.val.length = s.share.group.profile.terms.f.val + 1 := by simpa [lo] using congrArg List.length hk
  have ks : ∀ x ∈ nats known.val, x < s.share.group.profile.terms.n.val := by
    rw [hk, ← eo, ← hr]
    simp only [List.mem_cons, List.mem_map, nats]
    rintro x (rfl | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · omega
    · rw [getElem!_pos _ _ (by simpa using rlt y hy)]; exact small _ (List.getElem_mem _)
  step as ⟨f1, ef⟩
  refine spec_bind (vec_from_spec l.signers f1 (by omega)) fun late el => ?_
  have el : nats late.val = (nats l.signers.val).drop (s.share.group.profile.terms.f.val + 1) := by rw [el, ef, nats, nats, List.map_drop]
  refine spec_bind (nodes_spec hs.row late fun x hx => small x (List.mem_of_mem_drop (el ▸ hx))) fun v hv => ?_
  refine spec_bind (after_slot a v ha hv (by simp [el]; omega)) fun targets hT => ?_
  refine spec_bind (nodes_spec hs.row known.deref (by simpa using ks)) fun nodes hN => ?_
  rw [deref_val, hk] at hN
  rw [el] at hT
  refine spec_bind (lagrange_spec nodes.deref targets.deref (by simpa using hN) (by simpa using hT) (by simp; omega) (by simp; omega)) fun w hw => ?_
  have lT : targets.val.length = s.share.group.profile.t.val - s.share.group.profile.terms.f.val := by
    have := hT.length_eq; simp at this; omega
  step as ⟨f2, ef2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ f2 (clone_element _)) fun x ⟨_, hx⟩ => ?_
  have := top targets.val.length (by omega)
  refine spec_bind (Usize.mul_spec (by simp [he]; omega)) fun i3 e3 => spec_bind (alloc.vec.from_elem_spec _ _ i3 rfl) fun rest ⟨_, hrest⟩ => ?_
  have hrest : rest.slice.val.length = 64 * l.positions.val.length * targets.val.length := hrest.trans (by simp [e3, he])
  step as ⟨i4, _⟩
  refine spec_bind (extend_points w.deref own b l.positions.len x.slice _ rest.slice (by simpa using hw) (hx.trans (by simp; omega)) (by simp)
    (by simp; omega) (by simp) (by simp; omega) (by simpa using n16) (by simpa [ho] using hp) (by simp [lo]; omega) rfl
    (by simpa using hrest.trans (by rw [hT.length_eq]; simp))) ?_
  rintro ⟨_, values, rest'⟩ ⟨g1, g2, g3⟩
  simp only [alloc.vec.Vec.len_val, List.length_map, List.length_cons, lo, Nat.add_sub_cancel, ho, alloc.vec.Vec.length] at g1 g3
  refine spec_bind (add_macs_spec s hs l known.deref b _ _ hl.signers.1 n16 (by simpa using lk)
    (fun x hx => ks _ (List.mem_map_of_mem (by simpa using hx))) (by omega) (by simpa [lT] using g2.trans hrest)) fun sum hsum => ?_
  have := top s.share.group.profile.terms.f.val (by omega)
  refine spec_bind (Usize.mul_spec (by rw [he]; omega)) fun i6 e6 => spec_bind (Usize.mul_spec (by rw [he]; omega)) fun i7 e7 => ?_
  rw [he] at e6 e7
  step as ⟨i8, e8⟩
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i6, i8⟩ b (by scalar_tac) (by scalar_tac)) fun tail ⟨et, _⟩ => ?_
  rw [List.slice, List.take_of_length_le (by simp; omega)] at et
  refine spec_bind (same_spec _ tail) fun c hc => spec_bind (Pₘ := fun m => m = c) (by cases c <;> simp) ?_
  rintro _ rfl
  have lv := congrArg List.length g1
  rw [flat_length (n := 8) fun _ _ => le_length .., bytes_length, List.length_range] at lv
  refine spec_bind (vec_to_spec values told.len (by simp; omega)) fun u eu => spec_bind (to_spec told told.len (by simp)) fun u' eu' =>
    spec_bind (same_spec u u') fun c' hc' => (spec_ok _).2 ?_
  rw [List.take_of_length_le (by simp; omega)] at eu
  rw [List.take_of_length_le (by simp)] at eu'
  rw [Bool.and_eq_true, hc, hc', eu, eu', et, to_slice_val, ← bytes_inj, ← bytes_inj (a := values.val), hsum, g1, bytes_drop, e6, zero_bytes]
  unfold Opened.Agrees xorAll
  simp only [show (opened l).signers = nats l.signers.val from rfl, show (opened l).rank = l.rank.val from rfl, eo,
    show (opened l).positions = l.positions.val from rfl, show (opened l).points = bytes l.points.val from rfl]
  refine and_congr_left' (Eq.congr_left ?_)
  congr 2
  · refine List.ext_getElem (by simp [lo]) fun k k1 k2 => ?_
    have k1 : k < others.length := by simpa using k2
    have := congrArg (·[k + 1]!) hk
    rw [nats_at _ (by omega)] at this
    simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx, deref_val]
    rw [getElem!_pos known.val _ (by omega), this]
    simp [k1]
  · refine List.ext_getElem (by simp [len]) fun k k1 k2 => ?_
    have k1 : k < s.share.group.profile.t.val - (s.share.group.profile.terms.f.val + 1) := by simpa using k1
    simp only [List.getElem_map, List.getElem_range', List.getElem_drop, deref_val, vec_mk_val, one_mul]
    rw [show s.share.group.profile.terms.f.val + 1 + k - s.share.group.profile.terms.f.val = k + 1 by omega,
      g3 (k + 1) (by omega) (by simp; omega), getElem!_pos l.signers.val _ (by omega), List.getD_cons_succ,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp [nats]

theorem meets_spec (s : Signer) (hs : FitSigner s) (l : list.List) (key values : Slice U8)
    (hl : FitList s.share.group.profile s.share.me.val (opened l)) (hp : l.points.val.length = 64 * l.positions.val.length) (hk : key.val.length = 32)
    (hv : values.val.length = 64 * (s.share.group.profile.terms.f.val + 1) * l.positions.val.length) :
    list.List.meets l s key values ⦃ r => (r = true ↔ (opened l).Meets s (bytes key.val) (bytes values.val)) ⦄ := by
  have := umax
  have sz := hs.sizes
  obtain ⟨-, -, len, -⟩ := rank_lt hl
  obtain ⟨n1, n16, -⟩ : 1 ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 ∧ _ := hl.positions
  have small : ∀ x ∈ nats l.signers.val, x < s.share.group.profile.terms.n.val := hl.signers.1.1.2
  unfold list.List.meets
  simp only [rules, holds_eq, bind_tc_ok, lift, point_eq, if_true]
  refine spec_bind (slot_spec _) fun a ha => ?_
  step as ⟨each, he⟩
  refine spec_bind (vec_to_spec l.signers _ (by omega)) fun first ef => ?_
  have ef : nats first.val = (nats l.signers.val).take s.share.group.profile.terms.f.val := by rw [ef, nats, nats, List.map_take]
  refine spec_bind (nodes_spec hs.row first fun x hx => small x (List.mem_of_mem_take (ef ▸ hx))) fun v hv' => ?_
  refine spec_bind (after_slot a v ha hv' (by simp [ef]; omega)) fun nodes hN => ?_
  refine spec_bind (nodes_spec hs.row _ (by simp [nats]; omega)) fun own ho => ?_
  rw [ef] at hN
  unfold Opened.Meets
  simp only [show (opened l).signers = nats l.signers.val from rfl, show (opened l).positions = l.positions.val from rfl]
  generalize eN : slotAt .Wide 0 :: _ = N at hN ⊢
  have lN : N.length = s.share.group.profile.terms.f.val + 1 := by simp [← eN]; omega
  have ln : nodes.val.length = N.length := hN.length_eq
  refine spec_bind (lagrange_spec nodes.deref own.deref (by simpa using hN) (by simpa using ho) (by omega) (by simp)) fun w hw => ?_
  have top : l.positions.val.length * N.length ≤ 16 * 34 := Nat.mul_le_mul n16 (by omega)
  refine spec_bind (Usize.mul_spec (by simp [ln]; omega)) fun all ea => ?_
  have ea : all.val = l.positions.val.length * N.length := by simpa [ln] using ea
  have hv : values.val.length = 64 * all.val := by rw [hv, ea, lN]; ring
  refine spec_bind (Pₘ := fun x => x.val.map pointIn = (List.range all.val).map (pointNo (bytes values.val))) ?_ fun x hx => ?_
  · unfold list.List.meets_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec Element) => x.val.map pointIn = (List.range k).map (pointNo (bytes values.val))) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e h
      have lx := congrArg List.length h
      simp only [list.List.meets_loop0.body, e, bind_tc_ok, uncurry_apply_pair, point_eq]
      step as ⟨j, ej⟩
      refine spec_bind (from_spec values j (by omega)) fun u eu => spec_bind (take_point_spec u (by rw [eu, List.length_drop]; omega)) fun y hy =>
        spec_bind (push_at _ _ (by simp at lx; omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ex, List.map_append, h, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hy, eu, bytes_drop, ej]; rfl
    · intro it it' x e h
      simp only [list.List.meets_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have lx : x.val.length = all.val := by simpa using congrArg List.length hx
  let value (i : ℕ) := pointBytes (through N ((List.range N.length).map fun k => pointNo (bytes values.val) (N.length * i + k))
    (pointAt s.share.group.profile.terms .Wide s.share.me.val))
  have lv (k : ℕ) : ((List.range k).flatMap value).length = 64 * k := by
    rw [flat_length (n := 64) (f := value) fun _ _ => pointBytes_length _, List.length_range]
  refine spec_bind (Pₘ := fun y => bytes y.val = (List.range l.positions.val.length).flatMap value) ?_ fun y hy => ?_
  · unfold list.List.meets_loop1
    refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = (List.range k).flatMap value) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e h
      have hi : i.val < l.positions.val.length := by simpa using hi
      have ly := congrArg List.length h
      rw [lv, bytes_length] at ly
      have r : (i.val + 1) * N.length ≤ l.positions.val.length * N.length := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul, mul_comm i.val] at r
      simp only [list.List.meets_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      refine spec_bind (Usize.mul_spec (by simp [ln]; omega)) fun j ej => ?_
      have ej : j.val = N.length * i.val := by simpa [ln] using ej
      refine spec_bind (vec_from_spec x j (by omega)) fun u eu => spec_bind (to_spec u nodes.len (by simp [eu]; omega)) fun u' eu' => ?_
      refine spec_bind (combine_spec hw (r := 0) (by simp) w.deref u' ?_ (by simp [eu', eu]; omega)) fun z hz =>
        spec_bind ((G.points G.words).2.2.1 z).2.2 fun c hc => spec_bind (extend_spec _ _ (by simp; omega)) fun y' ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · have := hw.length_eq
        rw [weightTable_length] at this
        rw [deref_val, Nat.mul_zero, List.drop_zero, List.take_of_length_le (by simp at this; omega)]
      · rw [ey, bytes_append, h, to_slice_val, hc, hz, List.range_succ, List.flatMap_append, List.flatMap_singleton, eu', eu, List.map_take,
          List.map_drop, hx]
        congr 3
        refine List.ext_getElem (by simp; omega) fun k k1 k2 => by simp [ej]
    · intro it it' y e h
      simp only [list.List.meets_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  have ly := congrArg List.length hy
  rw [lv, bytes_length] at ly
  step as ⟨tested, et⟩
  have et : tested.val = 64 * l.positions.val.length := by simpa using et
  refine spec_bind (vec_to_spec l.points tested (by omega)) fun u eu => spec_bind (vec_to_spec y tested (by omega)) fun u' eu' => ?_
  rw [List.take_of_length_le (by omega)] at eu eu'
  refine spec_mono (both_spec _ key u u' (by simp [hk]) (by rw [eu, eu']; omega)) fun r hr => ?_
  rw [hr, eu, eu', to_slice_val, ← bytes_inj, ← bytes_inj (a := l.points.val), hy, eq_comm]
  rfl

end Refine.FrazilLarge.Lists
