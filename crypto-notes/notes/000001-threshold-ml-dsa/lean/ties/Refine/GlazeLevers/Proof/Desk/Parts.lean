import Refine.GlazeLevers.Proof.Desk.Loops
import Refine.GlazeLevers.Statement.Hub
import Refine.GlazeLevers.Proof.Pool.Advance
/-! # The loops of the coordinator of a pool -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open glaze_lasting (error.Abort)
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Wire hiding Abort Holds due le
open GlazeLasting (Alike ChanIs chan_absorb outcome need due)
open GlazeLasting.Desk (check_eq' owned_get text_length)
open GlazeLasting.Pool (alike_either alike_err alike_ok check_need engine_err ex_bind rel_some word_at)
open GlazeSamples (Beside.Laws frame spanned)
open GlazeSamples.Desk (rows Square)
open GlazeJoined.Coord (owned_length)
open GlazeLevers.Pool (Ask RequestIs Stage stageOf stage_eq twos_at two_at set_at' rel_set)
set_option linter.unusedSectionVars false

theorem owned_set (v : List (Vec U8)) (i : ℕ) (x : Vec U8) : owned (v.set i x) = (owned v).set i (text x) := by simp [owned, List.map_set, text]
/-- A loop that changes entry i of a list at step i. -/
theorem each_at {α : Type} [Inhabited α] (f : ℕ → α → α) (l : List α) (k : ℕ) (hk : k < l.length) :
    (l.mapIdx fun i x => if i < k then f i x else x).set k (f k l[k]!) = l.mapIdx fun i x => if i < k + 1 then f i x else x := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  simp only [List.getElem_set, List.getElem_mapIdx]
  split <;> rename_i c
  · subst c; simp [hk]
  · exact if_congr (by omega) rfl rfl
theorem each_all {α : Type} (f : ℕ → α → α) (l : List α) {k} (hk : l.length ≤ k) : (l.mapIdx fun i x => if i < k then f i x else x) = l.mapIdx f :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [show i < k by omega]
theorem each_none {α : Type} (f : ℕ → α → α) (l : List α) : l = l.mapIdx fun i x => if i < 0 then f i x else x := List.ext_getElem (by simp) fun i h _ => by simp
theorem each_get {α : Type} [Inhabited α] (f : ℕ → α → α) (l : List α) (k : ℕ) : (l.mapIdx fun i x => if i < k then f i x else x)[k]! = l[k]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx]; cases l[k]? <;> simp

variable [Ext] (w64 : Words64)
include w64
theorem fronts_spec (c : Slice U8) (x : Slice (Vec U8)) (d : Slice U8) (n : Usize) (hn : n.val ≤ x.val.length) (hc : c.val.length ≤ 2 ^ 60)
    (hx : ∀ y ∈ x.val, y.val.length ≤ 2 ^ 60) (hd : d.val.length ≤ 2 ^ 60) :
    coordinator.fronts c x d n ⦃ r => owned r.val = (List.range n.val).map fun j => bytes c.val ++ (owned x.val)[j]! ++ bytes d.val ⦄ := by
  have big := w64.max; have := x.property
  unfold coordinator.fronts coordinator.fronts_loop
  refine index_loop _ (fun k (v : Vec (Vec U8)) => owned v.val = (List.range k).map fun j => bytes c.val ++ (owned x.val)[j]! ++ bytes d.val) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · intro j it it' v hj e k1
    have lv : v.val.length = j.val := by simpa [owned] using congrArg List.length k1
    simp only [coordinator.fronts_loop.body, e, bind_tc_ok]
    step as ⟨u, eu⟩; step as ⟨y, ey⟩
    have := hx y (ey ▸ List.getElem_mem _)
    refine spec_bind (extend_spec u y.deref (by rw [eu, deref_val]; omega)) fun p ep => spec_bind (extend_spec p d (by rw [ep, eu]; simp; omega)) fun q eq => ?_
    step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← k1, ez, List.map_singleton, owned_get _ (by omega), ← ey]; simp [owned, text, eq, ep, eu]
  · intro it it' v e k1
    simp only [coordinator.fronts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1⟩
theorem add_word_spec (x : Slice (Vec U8)) (word : Bool) (hx : ∀ y ∈ owned x.val, y.length ≤ 2 ^ 62) :
    coordinator.add_word x word ⦃ r => owned r.val = (owned x.val).map (· ++ le 1 word.toNat) ⦄ := by
  have big := w64.max
  unfold coordinator.add_word coordinator.add_word_loop
  refine index_loop _ (fun k (v : Slice (Vec U8)) => owned v.val = (owned x.val).mapIdx fun i y => if i < k then y ++ le 1 word.toNat else y) _ _ _ _ (by simp) (each_none ..) ?_ ?_
  · intro j it it' v hj e k1
    have hj : j.val < (owned x.val).length := by simpa [owned] using hj
    have lv : v.val.length = (owned x.val).length := by simpa [owned] using congrArg List.length k1
    simp only [coordinator.add_word_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, back, ey, eb⟩
    have ty : text y = (owned x.val)[j.val]! := by rw [← each_get (fun _ y => y ++ le 1 word.toNat), ← k1, owned_get _ (by omega), ey]
    have : y.val.length ≤ 2 ^ 62 := by rw [← text_length, ty, getElem!_pos (owned x.val) _ hj]; exact hx _ (List.getElem_mem _)
    step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, Slice.set_val_eq, owned_set, k1, ← each_at _ _ _ hj, ← ty, text, ez, bytes_append]
    cases word <;> rfl
  · intro it it' v e k1
    simp only [coordinator.add_word_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, each_all _ _ (by simp [owned])]; exact List.ext_getElem (by simp) fun _ _ _ => by simp⟩
theorem add_after_spec (x z : Slice (Vec U8)) (hl : x.val.length = z.val.length) (hx : ∀ y ∈ owned x.val, y.length ≤ 2 ^ 63) (hz : ∀ y ∈ owned z.val, y.length ≤ 2 ^ 40) :
    coordinator.add_after x z ⦃ r => owned r.val = List.zipWith (· ++ ·) (owned x.val) (owned z.val) ⦄ := by
  have big := w64.max
  unfold coordinator.add_after coordinator.add_after_loop
  refine index_loop _ (fun k (v : Slice (Vec U8)) => owned v.val = (owned x.val).mapIdx fun i y => if i < k then y ++ (owned z.val)[i]! else y) _ _ _ _ (by simp) (each_none ..) ?_ ?_
  · intro j it it' v hj e k1
    have hj : j.val < (owned x.val).length := by simpa [owned] using hj
    have lx : (owned x.val).length = x.val.length := by simp [owned]
    have lv : v.val.length = (owned x.val).length := by simpa [owned] using congrArg List.length k1
    simp only [coordinator.add_after_loop.body, e, bind_tc_ok]
    step as ⟨y, back, ey, eb⟩; step as ⟨u, eu⟩
    have ty : text y = (owned x.val)[j.val]! := by rw [← each_get (fun i y => y ++ (owned z.val)[i]!), ← k1, owned_get _ (by omega), ey]
    have : y.val.length ≤ 2 ^ 63 := by rw [← text_length, ty, getElem!_pos (owned x.val) _ hj]; exact hx _ (List.getElem_mem _)
    have : u.val.length ≤ 2 ^ 40 := by simpa using hz _ (List.mem_map_of_mem (eu ▸ List.getElem_mem _))
    refine spec_bind (extend_spec y u.deref (by rw [deref_val]; omega)) fun q eq => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eb, Slice.set_val_eq, owned_set, k1, ← each_at _ _ _ hj, ← ty, text, eq, bytes_append, owned_get _ (by omega), ← eu, deref_val]; rfl
  · intro it it' v e k1
    simp only [coordinator.add_after_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, each_all _ _ (by simp [owned])]; exact List.ext_getElem (by simp [owned, hl]) fun i a b => by simp at b; simp [b.2]⟩
theorem add_frames_spec [Beside.Laws] (s : Slice (Vec (Vec U8))) (z : Slice (Vec U8)) {n} (hs : Square n (rows s.val) ∧ n ≤ 32) (hl : z.val.length = n)
    (hz : ∀ y ∈ owned z.val, y.length ≤ 2 ^ 39) : coordinator.add_frames s z ⦃ s' z' =>
      rows s'.val = ((rows s.val).mapIdx fun j row => row.mapIdx fun i m => if i = j then m else []) ∧
      owned z'.val = (owned z.val).mapIdx fun j y => y ++ ((List.range n).erase j).flatMap (fun l => frame ((rows s.val)[j]!)[l]!) ⦄ := by
  have ls : s.val.length = n := by simpa [rows] using hs.1.1
  unfold coordinator.add_frames coordinator.add_frames_loop
  refine index_loop _ (fun k (v : Slice (Vec (Vec U8)) × Slice (Vec U8)) =>
    rows v.1.val = ((rows s.val).mapIdx fun j row => if j < k then row.mapIdx fun i m => if i = j then m else [] else row) ∧
    owned v.2.val = (owned z.val).mapIdx fun j y => if j < k then y ++ ((List.range n).erase j).flatMap (fun l => frame ((rows s.val)[j]!)[l]!) else y) _ _ _ _ (by simp)
    ⟨each_none .., each_none ..⟩ ?_ ?_
  · rintro j it it' ⟨t, v⟩ hj e ⟨k1, k2⟩
    have hj : j.val < n := by simpa [ls] using hj
    have lt : t.val.length = n := by simpa [rows, ls] using congrArg List.length k1
    have lv : v.val.length = n := by simpa [owned, hl] using congrArg List.length k2
    dsimp only at k1 k2
    simp only [coordinator.add_frames_loop.body, e, bind_tc_ok]
    step as ⟨y, back, ey, eb⟩; step as ⟨r, back1, er, eb1⟩
    have ty : text y = (owned z.val)[j.val]! := by
      rw [← each_get (fun j y => y ++ ((List.range n).erase j).flatMap (fun l => frame ((rows s.val)[j]!)[l]!)), ← k2, owned_get _ (by omega), ey]
    have ly : y.val.length ≤ 2 ^ 39 := by rw [← text_length, ty, getElem!_pos _ _ (by simp [owned]; omega)]; exact hz _ (List.getElem_mem _)
    have row : owned r.val = (rows s.val)[j.val]! := by
      rw [← each_get (fun j row => row.mapIdx fun i m => if i = j then m else []), ← k1, getElem!_pos _ _ (by simp [rows]; omega), er]; simp [rows]
    have sq := hs.1.2 (owned r.val) (by rw [row, getElem!_pos _ _ (by simp [rows]; omega)]; exact List.getElem_mem _)
    rw [owned_length] at sq
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (add_beside_spec w64 y r.slice j ⟨sq.1.le.trans hs.2, sq.2⟩ (by omega)) fun ⟨q, r'⟩ ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [← each_at _ _ _ (by simp [rows]; omega), ← k1, ← row, eb1]; simp only [rows, Slice.set_val_eq, List.map_set]; exact congrArg _ g2
    · rw [← each_at _ _ _ (by simp [owned]; omega), ← k2, ← ty, ← row, eb, Slice.set_val_eq, owned_set, g1, ← sq.1]; rfl
  · rintro it it' ⟨t, v⟩ e ⟨k1, k2⟩
    simp only [coordinator.add_frames_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, each_all _ _ (by simp [rows])], by rw [k2, each_all _ _ (by simp [owned, hl, ls])]⟩
omit w64 in
theorem hold_set {l : List U64} {v : List F} (h : Holding l v) (i : ℕ) {a x} (e : Word a x) : Holding (l.set i a) (v.set i x) := by
  unfold Holding nats at *; rw [List.map_set, List.map_set, h]; exact congrArg _ e
theorem add_values_spec (u x : Vec U64) {a b : List F} (hu : Holding u.val a) (hx : Holding x.val b) (hl : a.length = b.length) :
    coordinator.Pool.take_values_loop ⟨0#usize, x.len⟩ u x ⦃ r => Holding r.val (List.zipWith (· + ·) a b) ⦄ := by
  have lx := hx.size_eq
  unfold coordinator.Pool.take_values_loop
  refine index_loop _ (fun k (v : Vec U64) => Holding v.val (a.mapIdx fun i y => if i < k then y + b[i]! else y)) _ _ _ _ (by simp) (each_none _ a ▸ hu) ?_ ?_
  · intro j it it' v hj e k1
    have hj : j.val < a.length := by simp at hj; omega
    have lv : v.val.length = a.length := by simpa using k1.size_eq
    have w1 := word_at k1 (i := j.val) (by simpa using hj)
    rw [each_get] at w1
    simp only [coordinator.Pool.take_values_loop.body, e, plumb]
    rw [vec_at v (lv ▸ hj), bind_tc_ok, vec_at x (show j.val < _ by omega), bind_tc_ok]
    refine spec_bind (MoulinUnaided.fp_add w1 (word_at hx (by omega))) fun s hs => ?_
    rw [GlazeLasting.Pool.lend v (lv ▸ hj)]
    simp only [plumb]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← each_at _ _ _ hj]; simpa using hold_set k1 j.val hs⟩
  · intro it it' v e k1
    simp only [coordinator.Pool.take_values_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [each_all _ _ (by simp; omega), show a.mapIdx _ = List.zipWith (· + ·) a b from List.ext_getElem (by simp [hl]) fun i p q => by simp at q; simp [q.2]] at k1
theorem take_off_spec (u : Slice U64) (first : Usize) (off : Slice U64) (pl : Slice Usize) {a o : List F} (hu : Holding u.val a) (ho : Holding off.val o)
    (hl : first.val + pl.val.length ≤ a.length) (hp : ∀ i ∈ nats pl.val, i < o.length) : coordinator.take_off u first off pl ⦃ r =>
      Holding r.val (a.mapIdx fun i y => if first.val ≤ i ∧ i < first.val + pl.val.length then y - o[(nats pl.val)[i - first.val]!]! else y) ⦄ := by
  have := u.property; have lu := hu.size_eq; have lo := ho.size_eq
  unfold coordinator.take_off coordinator.take_off_loop
  refine index_loop _ (fun k (v : Slice U64) => Holding v.val (a.mapIdx fun i y => if i < first.val + k then
    (if first.val ≤ i then y - o[(nats pl.val)[i - first.val]!]! else y) else y)) _ _ _ _ (by simp) ?_ ?_ ?_
  · convert hu using 1
    exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx]; split_ifs <;> first | rfl | scalar_tac
  · intro j it it' v hj e k1
    have hj : j.val < pl.val.length := by simpa using hj
    have lv : v.val.length = a.length := by simpa using k1.size_eq
    have ep : (nats pl.val)[j.val]! = pl.val[j.val]!.val := by simp [nats, hj]
    have lt := hp (nats pl.val)[j.val]! (by rw [getElem!_pos _ _ (by simpa using hj)]; exact List.getElem_mem _)
    have w1 := word_at k1 (i := first.val + j.val) (by simp; omega)
    rw [each_get] at w1
    simp only [coordinator.take_off_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by omega)) fun i hi => ?_
    simp only [slice_at v (show i.val < _ by omega), slice_at pl hj, slice_at off (show pl.val[j.val]!.val < _ by omega), bind_tc_ok, hi]
    refine spec_bind (MoulinUnaided.fp_sub w1 (word_at ho (ep ▸ lt))) fun s hs => spec_bind (Usize.add_spec (by omega)) fun i2 h2 => ?_
    refine spec_bind (Slice.update_spec v i2 s (by simp; omega)) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← Nat.add_assoc, ← each_at _ _ _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ep, ht, Slice.set_val_eq, h2]
    exact hold_set k1 _ hs
  · intro it it' v e k1
    simp only [coordinator.take_off_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert k1 using 1
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_mapIdx, Slice.len_val, Slice.length]; split_ifs <;> first | rfl | omega
/-- The last openings as the code holds them. -/
abbrev Lasts (x : List (Option Fp)) (v : List (Option F)) : Prop := List.Forall₂ (Option.Rel fun x y => Canon x ∧ fp x = y) x v
theorem keep_spec [Pool.Requests] (last : Slice (Option Fp)) (u : Slice U64) (per b i : Usize) {v a} (hv : Lasts last.val v) (hu : Holding u.val a)
    (pos : 0 < per.val) (hb : (b.val + 1) * per.val ≤ v.length) (hi : i.val + per.val ≤ a.length) : coordinator.keep last u per b i ⦃ r =>
      Lasts r.val (v.mapIdx fun k x => if k / per.val = b.val then some a[i.val + k % per.val]! else x) ⦄ := by
  have := last.property; have := u.property; have lu := hu.size_eq; have lv := hv.length_eq
  rw [Nat.succ_mul] at hb
  unfold coordinator.keep coordinator.keep_loop
  refine index_loop _ (fun k (t : Slice (Option Fp)) => Lasts t.val (v.mapIdx fun j x => if j < b.val * per.val + k then
    (if b.val * per.val ≤ j then some a[i.val + (j - b.val * per.val)]! else x) else x)) _ _ _ _ (by simp) ?_ ?_ ?_
  · convert hv using 1
    exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx]; split_ifs <;> first | rfl | scalar_tac
  · intro j it it' t hj e k1
    have lt : t.val.length = v.length := by simpa using k1.length_eq
    simp only [coordinator.keep_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by omega)) fun n hn => ?_
    rw [slice_at u (show n.val < _ by omega), bind_tc_ok]
    refine spec_bind (Pool.Requests.moved (word_at hu (i := n.val) (by omega))) fun y hy => spec_bind (Usize.mul_spec (by omega)) fun m hm =>
      spec_bind (Usize.add_spec (by omega)) fun q hq => spec_bind (Slice.update_spec t q _ (by simp; omega)) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← Nat.add_assoc, ← each_at _ _ _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hs, Slice.set_val_eq, hq, hm, ← hn]
    exact rel_set k1 _ (.some hy)
  · intro it it' t e k1
    simp only [coordinator.keep_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert k1 using 1
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    have d : j / per.val = b.val ↔ b.val * per.val ≤ j ∧ j < b.val * per.val + per.val := by rw [Nat.div_eq_iff pos]; omega
    simp only [List.getElem_mapIdx, d]
    by_cases c : b.val * per.val ≤ j ∧ j < b.val * per.val + per.val
    · rw [if_pos c, if_pos c.2, if_pos c.1, show j % per.val = j - b.val * per.val by rw [Nat.mod_def, d.2 c, mul_comm]]
    · rw [if_neg c]; split_ifs <;> first | rfl | omega
theorem keep_last_spec [Pool.Requests] [Layout.Laws] {l L} (hl : LayoutIs l L) (last : Slice (Option Fp)) (u : Slice U64) (rs : Slice (Std.Array Usize 2#usize)) (first : Usize) {v a}
    (hv : Lasts last.val v) (lv : v.length = L.coins) (hu : Holding u.val a) (hb : ∀ x ∈ twos rs.val, x.1 < L.blocks)
    (hi : first.val + ((twos rs.val).map (L.openings ·.2)).sum ≤ a.length) : coordinator.keep_last last u l rs first ⦃ r => Lasts r.val ((twos rs.val).foldl (init := (v, first.val))
      fun (v, i) (b, r) => (if r = L.rounds then v.mapIdx fun k x => if k / L.per = b then some a[i + k % L.per]! else x else v, i + L.openings r)).1 ⦄ := by
  have := u.property; have lu := hu.size_eq
  have lr : (twos rs.val).length = rs.val.length := by simp [twos]
  generalize ef : (fun (x : List (Option F) × ℕ) (y : ℕ × ℕ) => _) = f
  unfold coordinator.keep_last coordinator.keep_last_loop
  refine index_loop _ (fun k (z : Slice (Option Fp) × layout.Layout × Usize) => z.2.1 = l ∧ z.2.2.val = first.val + (((twos rs.val).take k).map (L.openings ·.2)).sum ∧
    ∃ t, ((twos rs.val).take k).foldl f (v, first.val) = (t, z.2.2.val) ∧ Lasts z.1.val t ∧ t.length = L.coins) _ _ _ _ (by simp) ⟨rfl, by simp, v, rfl, hv, lv⟩ ?_ ?_
  · rintro k it it' ⟨s, l', i⟩ hk e ⟨el, hi', t, et, ht, lt⟩
    obtain rfl : l = l' := el.symm
    have lk : k.val < rs.val.length := by simpa using hk
    have ea : (twos rs.val)[k.val]'(lr ▸ lk) = (rs.val[k.val]!.val[0]!.val, rs.val[k.val]!.val[1]!.val) := by rw [← twos_at lk, getElem!_pos]
    simp only [coordinator.keep_last_loop.body, e, plumb]
    simp only [slice_at rs lk, bind_tc_ok, (two_at _).1, (two_at _).2]
    generalize rs.val[k.val]!.val[0]! = b, rs.val[k.val]!.val[1]! = q at ea ⊢
    have lb : b.val < L.blocks := hb (b.val, q.val) (ea ▸ List.getElem_mem _)
    have part := List.sum_take_succ ((twos rs.val).map (L.openings ·.2)) k.val (by simpa [lr] using lk)
    have upto := List.Sublist.sum_le_sum (List.take_sublist (k.val + 1) ((twos rs.val).map (L.openings ·.2))) (by simp)
    simp only [List.getElem_map, ea, ← List.map_take] at part upto
    dsimp only at hi' et ht
    refine spec_bind (Layout.Laws.counts hl).2.2.2.2.2.1 fun R hR => spec_bind (Pₘ := fun z : Slice (Option Fp) × layout.Layout => z.2 = l ∧
      Lasts z.1.val (if q.val = L.rounds then t.mapIdx fun k x => if k / L.per = b.val then some a[i.val + k % L.per]! else x else t)) ?_ ?_
    · split <;> rename_i c
      · have c : q.val = L.rounds := by rw [c, hR]
        have one : L.openings q.val = L.per := by rw [c]; simp [Layout.openings, Layout.each]
        have p := hl.fields.1
        refine spec_bind (keep_spec w64 s u l.per_block b i ht hu (p ▸ hl.fits.1.1) (by rw [p, lt, Layout.coins, mul_comm L.per]; exact Nat.mul_le_mul_right _ lb)
          (by omega)) fun s' hs => (spec_ok _).2 ⟨rfl, by rw [if_pos c, ← p]; exact hs⟩
      · exact (spec_ok _).2 ⟨rfl, by rw [if_neg fun z => c (UScalar.eq_of_val_eq (z.trans hR.symm))]; exact ht⟩
    rintro ⟨s', l'⟩ ⟨el, hs⟩
    obtain rfl : l = l' := el.symm
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Layout.Laws.openings hl q) fun m hm => spec_bind (Usize.add_spec (by omega)) fun j hj => (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, _, ?_, hs, ?_⟩
    · rw [List.take_succ_eq_append_getElem (lr ▸ lk), List.foldl_append, et, ea, ← ef, hj, hm]; rfl
    · split <;> simpa using lt
  · rintro it it' ⟨s, _, i⟩ e ⟨-, -, t, et, ht, -⟩
    simp only [coordinator.keep_last_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lr])] at et
    exact (spec_ok _).2 ⟨_, rfl, by rw [et]; exact ht⟩

end Refine.GlazeLevers.Desk
