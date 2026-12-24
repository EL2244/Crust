import Refine.OutsideTables.Proof.List.Base
/-! # Pads, tokens and the shares of a kit -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)

theorem sum_filter {α R : Type} [AddCommMonoid R] (l : List α) (p : α → Bool) (g : α → R) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]
theorem signed_pad (b : Bool) (u : Vals) (c : ℕ → Fq) :
    (signed b (u, c)).1.1 = signed b u.1 ∧ (signed b (u, c)).1.2 = u.2 ∧ (signed b (u, c)).2 = signed b c := by
  cases b
  · exact ⟨rfl, funext fun i => neg_k _, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem mixed {n : ℕ} {a b : List seed_engine.k.K} {v w : ℕ → K} (h : elsK a = (List.range n).map v)
    (e : elsK b = (elsK a).mapIdx fun c y => y + w c) : elsK b = (List.range n).map (v + w) := by
  rw [e, h]; exact List.ext_getElem (by simp) fun i _ _ => by simp

variable (W : Words64) {s : Lasting} (hs : FitLasting s)
include W hs
omit hs in
theorem pad_turn {st T} (g : Gives st T 0) (low : Bool) (x : Both) (long : Slice U32) {n : Lens} {v z u} (hx : Has n x v)
    (hz : Holds long.val.length long.val z) (e : padOf T n long.val.length = some u) {β : Type} (f : Both × Slice U32 → β) : (do
      let (s5, back) ← lift (alloc.vec.Vec.deref_mut x.p)
      let (pad1, s6) ← streams.mix_p st s5 low
      let (s7, back1) ← lift (alloc.vec.Vec.deref_mut x.k)
      let (pad2, s8) ← streams.mix_k pad1 s7
      let (_, long1) ← streams.mix_q pad2 long low
      ok (f ({ p := back s6, k := back1 s8 }, long1))) ⦃ r => ∃ y, r = f y ∧ Has n y.1 (v + (signed low u).1) ∧
        Holds long.val.length y.2.val (z + (signed low u).2) ⦄ := by
  simp only [padOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨a, ea, c, ec, rfl⟩ := e
  refine spec_bind (lend _) fun ⟨s5, back⟩ ⟨e5, b5⟩ => ?_
  have l5 : s5.val.length = n.1 := e5 ▸ has_p hx
  refine spec_bind (mix_p_spec W g s5 low (v := v.1) (by rw [l5, e5]; exact hx.1) (l5 ▸ ea)) fun ⟨t1, s6⟩ ⟨h6, g1⟩ => ?_
  refine spec_bind (lend _) fun ⟨s7, back1⟩ ⟨e7, b7⟩ => ?_
  have l7 : s7.val.length = n.2 := e7 ▸ has_k hx
  refine spec_bind (mix_k_spec W g1 s7) fun ⟨t2, s8⟩ ⟨h8, g2⟩ => ?_
  refine spec_bind (mix_q_spec W g2 long low hz (l7 ▸ ec)) fun ⟨t3, z1⟩ ⟨h9, _⟩ => ?_
  obtain ⟨p1, p2, p3⟩ := signed_pad low (a.1, drawK T a.2) c.1
  refine (spec_ok _).2 ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
  · show nats (back s6).val = residues n.1 (v.1 + (signed low ((a.1, drawK T a.2), c.1)).1.1)
    rw [b5, p1, ← l5]; exact h6
  · show elsK (back1 s8).val = (List.range n.2).map (v.2 + (signed low ((a.1, drawK T a.2), c.1)).1.2)
    have h7 : elsK s7.val = (List.range n.2).map v.2 := by rw [e7]; exact hx.2
    have h8 : elsK s8.val = (elsK s7.val).mapIdx fun c y => y + drawK T a.2 c := h8
    rw [b7, p2, mixed h7 h8]
  · show Holds long.val.length z1.val (z + (signed low ((a.1, drawK T a.2), c.1)).2)
    rw [p3]; exact h9

theorem pad_spec (l : list.List) {o : Opened} (eo : nats l.signers.val = numbers s.record.profile o.S) (d : Digest) (kind : U8) (i : Usize)
    (x : Both) (long : Slice U32) {n : Lens} {v z r} (hx : Has n x v) (hz : Holds long.val.length long.val z)
    (e : o.pads s (bytes d.val) kind.val i.val n long.val.length = some r) :
    list.List.pad l s (d, kind, i) x long ⦃ x' long' => Has n x' (v + r.1) ∧ Holds long.val.length long'.val (z + r.2) ⦄ := by
  obtain ⟨all, rfl⟩ := total_some e
  rw [sum_filter]
  generalize hg : (fun a => if decide (a ≠ s.me.val) = true then _ else _) = g
  replace hg := fun a => (congrFun hg a).symm
  have len : l.signers.val.length = (numbers s.record.profile o.S).length := by rw [← eo, nats_length]
  simp only [list.List.pad, digest_eq, lasting_holds, bind_tc_ok, if_true, list.List.pad_loop]
  refine index_loop _ (fun k (y : Both × Slice U32) => Has n y.1 (v + (((numbers s.record.profile o.S).take k).map g).sum.1) ∧
    Holds long.val.length y.2.val (z + (((numbers s.record.profile o.S).take k).map g).sum.2)) _ _ _ _ (by simp) (by simpa using ⟨hx, hz⟩) ?_ ?_
  · rintro k it it' ⟨y, w⟩ hk e ⟨h1, h2⟩
    have hk : k.val < l.signers.val.length := by simpa using hk
    have lw : w.val.length = long.val.length := holds_length h2
    simp only [list.List.pad_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = (numbers s.record.profile o.S)[k.val]'(len ▸ hk) := by
      rw [ha, nats_at eo hk, getElem!_pos]
    have mem : a.val ∈ numbers s.record.profile o.S := ea ▸ List.getElem_mem _
    rw [sum_take_succ _ _ (len ▸ hk), ← ea, hg, show b = a by rw [ha, hb], Prod.fst_add, Prod.snd_add, ← add_assoc, ← add_assoc]
    generalize (((numbers s.record.profile o.S).take k.val).map g).sum = G at h1 h2
    split
    · rename_i c
      have c : a.val ≠ s.me.val := by scalar_tac
      obtain ⟨u, eu, e'⟩ := Option.map_eq_some_iff.1 (all _ (List.mem_filter.2 ⟨mem, by simpa using c⟩))
      refine spec_bind (Pₘ := fun t => t.1 = decide (s.me.val < a.val) ∧ bytes t.2.val = ends s.me.val a.val) ?_ fun ⟨low, t⟩ ⟨h3, h4⟩ => ?_
      · split <;> rename_i c <;> simp only [lift, bind_tc_ok, spec_ok, ends]
        · rw [min_eq_left (by scalar_tac), max_eq_right (by scalar_tac), ← low_byte, ← low_byte]; exact ⟨by scalar_tac, rfl⟩
        · rw [min_eq_right (by scalar_tac), max_eq_left (by scalar_tac), ← low_byte, ← low_byte]; exact ⟨by scalar_tac, rfl⟩
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (key_at _ a (by rw [hs.layer]; exact (numbers_lt mem).2)) fun key hkey => ?_
      iterate 5 refine spec_bind (lift_spec _) fun _ q => ?_; subst q
      refine spec_bind (prf_spec key _ _ (by constructor <;> decide +kernel)) fun t ht => ?_
      rw [hkey, show joined _ = bytes d.val ++ le 1 kind.val ++ le 1 i.val ++ ends s.me.val a.val by
        simp [joined, Rust.parts, ← h4, le_one, ← low_byte]] at ht
      refine spec_mono (pad_turn W ht low y w h1 (lw ▸ h2) (lw ▸ eu) fun y => ControlFlow.cont (it', y)) ?_
      rintro _ ⟨y', rfl, q1, q2⟩
      dsimp only at h3
      rw [h3, e'] at q1 q2
      rw [if_pos (by simpa using c)]
      exact ⟨y', rfl, q1, lw ▸ q2⟩
    · rename_i c
      have c : a.val = s.me.val := by scalar_tac
      rw [if_neg (by simpa using c)]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · rintro it it' ⟨y, w⟩ e h
    simp only [list.List.pad_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [len])] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The pads on a vector alone. -/
theorem pad_alone (l : list.List) {o : Opened} (eo : nats l.signers.val = numbers s.record.profile o.S) (d : Digest) (kind : U8) (i : Usize)
    (x : Both) {n : Lens} {v y} (hx : Has n x v) (e : o.sent s (bytes d.val) kind.val i.val n v = some y) :
    list.List.pad l s (d, kind, i) x (Array.to_slice_mut (Std.Array.empty U32)).1 ⦃ x' _ => ∃ w, Has n x' w ∧ valBytes n w = y ⦄ := by
  obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
  have z : (Array.to_slice_mut (Std.Array.empty U32)).1.val = [] := rfl
  exact spec_mono (pad_spec W hs l eo d kind i x _ (z := 0) hx (by rw [z]; rfl) (by rw [z]; exact er)) fun ⟨_, _⟩ h => ⟨_, h.1, rfl⟩

theorem kept_spec (x : view.Name) (k a : Usize) (y : Both) {v κ} (hk : k.val < keepers s.record.profile) (ha : a.val < s.record.profile.m.val)
    (hy : Has (6 * keepers s.record.profile, 2 * keepers s.record.profile) y v) (e : tokenOf (layerAt s)[a.val]! (item x) a.val s.me.val = some κ) :
    Lasting.kept s x k a y ⦃ r => Has (6 * keepers s.record.profile, 2 * keepers s.record.profile) r (v +
      (fun c => if c / 6 = k.val then κ.1 (c % 6) else 0,
        fun c => (if c / 2 = k.val then κ.2 (c % 2) else 0) + drawK (stream (layerAt s)[a.val]! (.hand (item x)) 9 a.val s.me.val) 0 c)) ⦄ := by
  have z := sizes hs.record.row
  have lp := has_p hy; have lk := has_k hy; have big := usize_big
  have la : a.val < s.layer.val.val.length := by rw [hs.layer]; omega
  dsimp only at lp lk
  simp only [Lasting.kept, wraps_eq, lasting_holds, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, if_true]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (lend_range _ i i2 (by omega) (by omega)) fun ⟨u, back⟩ ⟨eu, bu⟩ => ?_
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  refine spec_bind (lend_range _ i3 i5 (by omega) (by omega)) fun ⟨w, back1⟩ ⟨ew, bw⟩ => ?_
  refine spec_bind (key_at _ a la) fun key hkey => ?_
  have hp := hy.1; have hk' := hy.2
  refine spec_bind (tokens_spec W key x a s.me s.without u w (v := (fun c => v.1 (6 * k.val + c), fun c => v.2 (2 * k.val + c))) ?_ ?_
    (hkey ▸ e)) fun ⟨u', w'⟩ ⟨hu, hw⟩ => ?_
  · show nats u.val = _
    rw [eu, nats, List.map_take, List.map_drop, ← nats, hp, residues, hi2, hi1, hi, Nat.add_sub_cancel_left, window _ (by dsimp only; omega)]; rfl
  · rw [ew, elsK, List.map_take, List.map_drop, ← elsK, hk', hi5, hi4, hi3, Nat.add_sub_cancel_left, window _ (by dsimp only; omega)]; rfl
  refine spec_bind (key_at _ a la) fun key' hkey' => spec_bind (stream_spec W ..) fun t ht => spec_bind (lend _) fun ⟨w1, back2⟩ ⟨e1, b1⟩ => ?_
  refine spec_bind (mix_k_spec W ht w1) fun ⟨_, w2⟩ ⟨h2, _⟩ => (spec_ok _).2 ⟨?_, ?_⟩
  · have lu : u'.val.length = 6 := holds_length hu
    have hu : nats u'.val = _ := hu
    show nats (back u').val = _
    rw [bu _ (by omega), nats_append, nats_append, hu, nats, nats, List.map_take, List.map_drop, ← nats, hp, residues, residues, hi2, hi1, hi,
      splice _ _ (by dsimp only; omega)]
    refine List.map_congr_left fun j _ => ?_
    simp only [Prod.fst_add, Pi.add_apply]
    split
    · rw [if_pos (by omega), show 6 * k.val + (j - 6 * k.val) = j by omega, show j % 6 = j - 6 * k.val by omega]
    · rw [if_neg (by omega), add_zero]
  · have lw : w'.val.length = 2 := by simpa [elsK] using congrArg List.length hw
    have hw : elsK w'.val = (List.range 2).map fun c => v.2 (2 * k.val + c) + κ.2 c := hw
    show elsK (back2 w2).val = _
    rw [b1, h2, e1, bw _ (by omega), hkey', show streams.WRAP.val = 9 by simp [streams.WRAP], elsK, List.map_append, List.map_append,
      List.map_take, List.map_drop, ← elsK, ← elsK, hw, hk', hi5, hi4, hi3, splice _ _ (by dsimp only; omega)]
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, Prod.snd_add, Pi.add_apply, ← add_assoc, home, layerAt]
    congr 1
    split
    · rw [if_pos (by omega), show 2 * k.val + (j - 2 * k.val) = j by omega, show j % 2 = j - 2 * k.val by omega]
    · rw [if_neg (by omega), add_zero]

omit W hs in
theorem keysOf_eq (t : Slice (Array U8 32#usize)) (e : t.val = s.layer.val.val) : keysOf t = layerAt s := by rw [keysOf, e]; rfl
theorem kit_spec (x : view.Name) (turn side : Usize) {y : Place} {v} (e : item x = y.kit) (et : turn.val = y.turns.2)
    (fit : FitPlace s.record.profile y) (h : if side.val = 0 then wiresOf s y = some v else productsOf s y = some v) :
    Lasting.kit s x turn side ⦃ r => Has (if side.val = 0 then wireLens s.record.profile else productLens s.record.profile) r v ⦄ := by
  have row := hs.record.row
  have z := sizes row
  have small := fit.small
  have ei : x.index.val = y.kit.index := congrArg Item.index e
  simp only [Lasting.kit, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (full_range _) fun t ht => spec_bind (slots_spec W row) fun κ hκ => ?_
  step as ⟨b, hb⟩
  refine spec_bind (slots_spec W row) fun κ' hκ' => ?_
  step as ⟨slot, hslot⟩
  have lt : t.val.length = parties s.record.profile := by rw [ht, ← hs.layer]
  have ez : home (.Hand { x with index := b }) = .hand { y.kit with index := y.kit.index / slots s.record.profile } := by
    rw [← e]; simp only [home, item, hb, hκ]
  have bs : slot.val < slots s.record.profile := by rw [hslot, hκ']; exact Nat.mod_lt _ (by omega)
  have small2 : y.kit.index / slots s.record.profile < 2 ^ 32 := (Nat.div_le_self ..).trans_lt (by omega)
  split
  · rename_i c
    have c : side.val = 0 := by scalar_tac
    rw [if_pos c] at h ⊢
    refine spec_bind (slots_spec W row) fun κ'' hκ'' => ?_
    step as ⟨b', hb'⟩
    rw [hκ'', ei] at hb'
    refine spec_bind (senders_spec W row turn b' (by omega) (by omega)) fun O hO => spec_bind (wires_spec W row) fun a ha => ?_
    rw [← deref_val] at hO
    refine shares_spec W row t s.me lt _ _ _ slot a (w := (0, 1)) (hO ▸ arc_nodup W row _ _ (by omega)) (hO ▸ fun _ h => arc_lt (by omega) h)
      (by simp [streams.WIRES, nats]) bs ha (by simp only [wireLens]; omega) (by simp only [wireLens]; omega) ?_
    rw [hO, ez, keysOf_eq t ht, hslot, hκ', hb', et, ei]; exact h
  · rename_i c
    have c : side.val ≠ 0 := by scalar_tac
    rw [if_neg c] at h ⊢
    refine spec_bind (arc_spec W row _ _ (by simp) (by omega)) fun O hO => spec_bind (products_spec W row) fun a ha => ?_
    rw [← deref_val] at hO
    refine shares_spec W row t s.me lt _ _ _ slot a (w := (2, 3)) (hO ▸ arc_nodup W row _ _ le_rfl) (hO ▸ fun _ h => arc_lt (by omega) h)
      (by simp [streams.PRODUCTS, nats]) bs ha (by simp only [productLens]; omega) (by simp only [productLens]; omega) ?_
    rw [hO, ez, keysOf_eq t ht, hslot, hκ', ei, show (0#usize).val = 0 from rfl, arc_all W row]; exact h

end Refine.OutsideTables.Proof.Sign
