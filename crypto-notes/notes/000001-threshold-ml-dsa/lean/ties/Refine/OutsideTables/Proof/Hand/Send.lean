import Refine.OutsideTables.Proof.Hand.Second
import Refine.OutsideTables.Proof.Hand.Kits
import Refine.OutsideTables.Proof.Sums
/-! # The hand-off and the enrolment -/
noncomputable section
namespace Refine.OutsideTables.Proof.Hand
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Share)
open outside_tables.forms (Both)
open outside_tables.batch (Made)
open Refine.SeedEngine.Large (P Fp IsP mulP addP)
open Refine.Frazil (signed residues deg ringBits places Sized)
set_option linter.unusedSimpArgs false
variable {sh : Share} {layer : Layer} {O : Slice Usize} {m : Made}

theorem mapM_range {β : Type} [Inhabited β] {f : ℕ → Option β} {n : ℕ} {r : List β} (e : (List.range n).mapM f = some r) :
    ∃ g : ℕ → β, (∀ i < n, f i = some (g i)) ∧ r = (List.range n).map g := by
  rw [SeedEngine.Batch.Proof.Codes.mapM_some] at e
  have l : r.length = n := by simpa using congrArg List.length e.symm
  refine ⟨fun i => r[i]!, fun i hi => ?_, List.ext_getElem (by simp [l]) fun i a _ => by simp [a]⟩
  have := congrArg (·[i]?) e
  simpa [hi, l ▸ hi] using this
theorem count_at (o : order.Order) (i : Usize) (hi : i.val < 3) : o.counts.index_usize i ⦃ r => r.val = count o i.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, count, Gr.nats_at, getElem!_pos]
theorem numbers_length (p : Profile) (S : ℕ) : (numbers p S).length ≤ p.n.val := by
  rw [numbers, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
theorem hand_small {p : Profile} (h : Row p) {o} (f : Fits p o) (a : ℕ) : (handLens p o a).sum < 2 ^ 30 := by
  have z := sizes h; have few := (few_rows h).1
  have most {l : List ℕ} {c n : ℕ} (h : ∀ x ∈ l, x ≤ c) (hl : l.length ≤ n) : l.sum ≤ n * c := (List.sum_le_card_nsmul l c h).trans (Nat.mul_le_mul_right c hl)
  refine (most (c := 2 ^ 13) (n := 2 ^ 12) (fun x hx => ?_) ?_).trans_lt (by norm_num)
  · simp only [handLens, attemptLens, bundleLens, ifIn, valLen, wireLens, productLens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (((⟨_, -, c | c | c | c | c⟩ | ⟨_, -, c | c⟩) | ⟨_, -, c⟩) | ⟨_, -, c⟩) | c <;> subst c <;> (try split) <;> omega
  · have := f.1; have := f.2.1; have := f.2.2.1; have := Nat.div_le_self (count o 1) (slots p)
    simp only [handLens, List.length_append, List.length_map, List.length_range, List.length_singleton]
    rw [Frazil.Proof.Keys.flat_length (n := 5) fun _ _ => rfl, Frazil.Proof.Keys.flat_length (n := 2) fun _ _ => rfl]
    simp only [List.length_range]; omega
theorem send_spec [X : Ext] {aes : Cipher} (A : Standard X aes) (hs : FitShare sh) (hl : layer.val.length = parties sh.record.profile) (fresh : Array U8 48#usize)
    (without) {b} (M : FitMade sh.record.profile m) (e : handOff sh (keysOf layer) m (bytes fresh.val) = some b) :
    hand.send sh layer m fresh without ⦃ r => bytes r.val = b ⦄ := by
  have W := A.words; have row := hs.record.row
  have z := sizes row; have big := umax W; have f := M.order
  have c0 := f.1; have c1 := f.2.1; have c2 := f.2.2.1
  simp only [handOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, pro] at e
  obtain ⟨_, e1, _, e2, rfl⟩ := e
  obtain ⟨g, hg, rfl⟩ := mapM_range e1
  obtain ⟨k, hk, rfl⟩ := mapM_range e2
  clear e1 e2
  unfold hand.send
  step with numbers_spec W row as ⟨S, hS⟩
  have eS : nats S.deref.val = numbers sh.record.profile m.order.signers.val := by rw [deref_val, hS]
  have H : Toward sh layer S.deref := ⟨W, hs, hl, fun j hj => (numbers_lt (eS ▸ hj)).2⟩
  have lS : S.val.length ≤ 64 := by have := numbers_length sh.record.profile m.order.signers.val; rw [← hS, nats_length] at this; omega
  rw [← eS] at hg hk ⊢
  step with ((adds_holds X aes A _ (alloc.vec.Vec.new _).deref row).2 _ f).2 sh.me hs.me as ⟨n, hn⟩
  have := hand_small row f sh.me.val
  step as ⟨n1, _⟩
  step with count_at as ⟨a0, h0⟩
  step with count_at as ⟨a2, h2⟩
  have h0 : a0.val = count m.order 0 := h0
  have h2 : a2.val = count m.order 2 := h2
  step as ⟨n2, _⟩
  step as ⟨n3, _⟩
  step with count_at as ⟨t0, e0⟩
  have e0 : t0.val = count m.order 0 := e0
  refine spec_bind (Pₘ := fun (q : alloc.vec.Vec U8 × alloc.vec.Vec U8) => bytes q.1.val = (List.range (count m.order 0)).flatMap (g · |>.1) ∧
    bytes q.2.val = (List.range (count m.order 0)).flatMap (g · |>.2) ∧ q.1.val.length ≤ 2 ^ 21 ∧ q.2.val.length ≤ 2 ^ 13) ?_ ?_
  · unfold hand.send_loop0
    refine index_loop _ (fun t (q : alloc.vec.Vec U8 × alloc.vec.Vec U8) => bytes q.1.val = (List.range t).flatMap (g · |>.1) ∧
      bytes q.2.val = (List.range t).flatMap (g · |>.2) ∧ q.1.val.length ≤ 2 ^ 14 * t ∧ q.2.val.length ≤ 64 * t) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro y it it' ⟨o, s⟩ hy e ⟨a, b, c, d⟩
      dsimp only at a b c d
      simp only [hand.send_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (attempt_spec A H M (e0 ▸ hy) fresh without o s (by omega) (by omega) (hg _ (e0 ▸ hy))) ?_
      rintro ⟨o', s'⟩ ⟨a', b', c', d'⟩
      have := Frazil.Proof.Keys.grown a'; have := Frazil.Proof.Keys.grown b'
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩ <;>
        simp only [a', b', a, b, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · rintro it it' ⟨o, s⟩ e ⟨a, b, c, d⟩
      simp only [hand.send_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, e0 ▸ a, e0 ▸ b, by dsimp only at c ⊢; omega, by dsimp only at d ⊢; omega⟩
  rintro ⟨o1, s1⟩ ⟨a1, b1, l1, l1'⟩
  dsimp only at a1 b1 l1 l1'
  simp only [uncurry_apply_pair]
  step with count_at as ⟨t1, e1⟩
  step with slots_spec W row as ⟨κ, hκ⟩
  step as ⟨B, eB⟩
  have eB : B.val = count m.order 1 / slots sh.record.profile := by rw [eB, hκ, e1]
  have B512 : B.val ≤ 512 := eB ▸ (Nat.div_le_self ..).trans c1
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = bytes o1.val ++ (List.range B.val).flatMap k ∧ o.val.length ≤ 2 ^ 23) ?_ fun o2 ⟨a2', l2⟩ => ?_
  · unfold hand.send_loop1
    refine index_loop _ (fun t (o : alloc.vec.Vec U8) => bytes o.val = bytes o1.val ++ (List.range t).flatMap k ∧ o.val.length ≤ 2 ^ 21 + 2 ^ 13 * t) _ _ _ _
      (by simp) ⟨by simp, by omega⟩ ?_ ?_
    · rintro y it it' o hy e ⟨a, c⟩
      simp only [hand.send_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (bundle_spec H M y (eB ▸ hy) o (by omega) (hk _ (eB ▸ hy))) fun o' ⟨a', c'⟩ => ?_
      have := Frazil.Proof.Keys.grown a'
      exact (spec_ok _).2 ⟨_, rfl, by rw [a', a, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc], by omega⟩
    · rintro it it' o e ⟨a, c⟩
      simp only [hand.send_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, a, by omega⟩
  step with count_at as ⟨t2, e2⟩
  have e2 : t2.val = count m.order 2 := e2
  refine spec_bind (Pₘ := fun (s : alloc.vec.Vec U8) => bytes s.val = bytes s1.val ++ (List.range (count m.order 2)).flatMap
    (coinBytes sh (keysOf layer) (nats S.deref.val) m) ∧ s.val.length ≤ 2 ^ 14) ?_ fun s2 ⟨b2, l2'⟩ => ?_
  · unfold hand.send_loop2
    refine index_loop _ (fun t (s : alloc.vec.Vec U8) => bytes s.val = bytes s1.val ++ (List.range t).flatMap (coinBytes sh (keysOf layer) (nats S.deref.val) m) ∧
      s.val.length ≤ 2 ^ 13 + 64 * t) _ _ _ _ (by simp) ⟨by simp, by omega⟩ ?_ ?_
    · rintro i it it' s hi e ⟨a, c⟩
      simp only [hand.send_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step with keepers_of_spec W row m.order.turn i (by have := f.2.2.2.2.2.1; omega) (by omega) as ⟨G, hG⟩
      rw [contains_eq, bind_tc_ok, deref_val, hG, List.range_succ, List.flatMap_append, List.flatMap_singleton, coinBytes]
      by_cases d : sh.me.val ∈ keepersOf sh.record.profile m.order.turn.val i.val
      · rw [if_pos (decide_eq_true d), if_pos d]
        refine spec_bind (sealed_spec H _) fun u hu => ?_
        step with extend_spec s u.to_slice (by simp; omega) as ⟨s', hs'⟩
        refine ⟨_, rfl, ?_, by simp [hs']; omega⟩
        rw [hs', bytes_append, a, to_slice_val, hu, List.append_assoc, show item ⟨m.rid, view.COIN, i⟩ = itemOf m 2 i.val by simp [item, itemOf, view.COIN]]
      · rw [if_neg (by simpa using d), if_neg d, List.append_nil]
        exact (spec_ok _).2 ⟨_, rfl, a, by omega⟩
    · rintro it it' s e ⟨a, c⟩
      simp only [hand.send_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, e2 ▸ a, by omega⟩
  simp only [ct.open_slice, bind_tc_ok]
  step with extend_spec o2 s2.deref (by rw [deref_val]; omega) as ⟨o3, a3⟩
  have l3 : o3.val.length ≤ 2 ^ 24 := by rw [a3, List.length_append, deref_val]; omega
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = bytes o3.val ++ (nats S.deref.val).flatMap fun j =>
    verdictMac (keysOf layer)[j]! (bytes m.rid.val) (bytes s2.val) sh.me.val j) ?_ fun o4 a4 => (spec_ok _).2 ?_
  · unfold hand.send_loop3
    rw [show S.len = S.deref.len from UScalar.eq_of_val_eq (by simp)]
    refine list_loop S.deref (fun t (o : alloc.vec.Vec U8) => o.val.length ≤ 2 ^ 24 + 32 * t.length ∧ bytes o.val = bytes o3.val ++ t.flatMap fun j =>
      verdictMac (keysOf layer)[j]! (bytes m.rid.val) (bytes s2.val) sh.me.val j) _ _ _ (by simpa using l3) ?_ ?_
    · rintro i it it' o t hi e lt ⟨c, a⟩
      have := H.signers _ (mem_nats _ hi)
      simp only [deref_val] at hi this ⊢
      simp only [hand.send_loop3.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨j, ej⟩
      step as ⟨u, eu⟩
      step as ⟨j', ej'⟩
      subst ej ej'
      step with verdict_spec W as ⟨v, hv⟩
      step with extend_spec o v.to_slice (by simp; omega) as ⟨o', ho'⟩
      refine ⟨_, rfl, by simp [ho']; omega, ?_⟩
      rw [ho', bytes_append, a, to_slice_val, hv, deref_val, eu, ← key_at, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · rintro it it' o e ⟨-, a⟩
      simp only [hand.send_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  rw [a4, a3, bytes_append, deref_val s2, a2', a1, b2, b1, eB, List.flatMap_map, List.flatMap_map, ← List.flatMap_def]

theorem enrol_wires_spec (H : Toward sh layer O) (z) (out : alloc.vec.Vec U8) {y b} (ho : out.val.length < 2 ^ 40)
    (e1 : hidden sh (keysOf layer) (nats O.val) (home z) = some y) (e2 : row sh (keysOf layer) (nats O.val) (home z) (0, 1) (132, 1) (keyWires sh) = some b) :
    hand.enrol_wires (sh, layer) O z out ⦃ r => bytes r.val = bytes out.val ++ (pack 23 (residues 1280 (cast (nats sh.s1.val) - y : ℕ → Fq)) ++ b) ⦄ := by
  have W := H.words; have big := umax W
  have z' := sizes H.fit.record.row
  have lk : 0 < sh.locks.val.length := by rw [H.fit.locks.1]; omega
  obtain ⟨lp, lk'⟩ := has_iff.1 (lock_has (Keys.vecs H.fit) lk)
  have lγ := H.fit.key.2.1
  have cl : alloc.vec.CloneVec.clone core.clone.CloneU32 sh.s1 = ok sh.s1 := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := sh.s1.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  unfold hand.enrol_wires
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, cl, deref_mut_eq, ct.open_slice]
  refine spec_bind key_wires fun a ha => spec_bind (zeros_has a ha) fun w hw => ?_
  refine spec_bind (hide_spec H z sh.s1.slice (sized_holds H.fit.key.1) e1) fun s hs => ?_
  step with put_values_spec W out (alloc.vec.Vec.deref ⟨s⟩) 23#usize (by omega) (by simp [Holds.length hs]) (by simp)
    (fun x hx => (Holds.lt hs x (by simpa using hx)).trans (by decide)) as ⟨o1, h1⟩
  replace h1 : bytes o1.val = bytes out.val ++ pack 23 (residues 1280 (cast (nats sh.s1.val) - y : ℕ → Fq)) := by rw [h1, deref_val]; exact congrArg _ (congrArg _ hs)
  have g1 := Frazil.Proof.Keys.grown h1
  rw [Frazil.Proof.Keys.pack_length] at g1
  simp only [residues, List.length_map, List.length_range] at g1
  obtain ⟨wp, wk⟩ := has_iff.1 hw
  have l1 := wp.1; have l2 := wk.1; have l3 := lp.1; have l4 := lk'.1
  dsimp only at l1 l2 l3 l4
  step with alloc.vec.Vec.index_mut_RangeTo_spec w.p ⟨sh.gamma.len⟩ (by simp only [alloc.vec.Vec.length, vec_len_val]; omega) as ⟨t, back, _, lt, hb⟩
  step as ⟨t', et⟩
  · simp only [Slice.length, deref_val, vec_len_val] at lt ⊢; exact lt
  have p1 := wp.splice (a := 0) (y := (keyWires sh).1) (m := t'.val) (k := 128)
    (by rw [et, deref_val]; exact (holdsP.1 (sized_holds H.fit.key.2)).congr fun i hi => by simp [keyWires, hi]) (by simp)
  rw [← hb] at p1
  have l5 := p1.1
  step with alloc.vec.Vec.index_mut_RangeFrom_spec (back t') ⟨sh.gamma.len⟩ (by simp only [alloc.vec.Vec.length, vec_len_val]; omega) as ⟨u, back', _, lu, hb'⟩
  step as ⟨l, el⟩
  subst el
  step as ⟨u', eu⟩
  · simp only [Slice.length, alloc.vec.Vec.length, deref_val, vec_len_val] at lu ⊢; omega
  have p2 := p1.splice (a := 128) (y := (keyWires sh).1) (m := u'.val) (k := 4)
    (by rw [eu, deref_val]; exact lp.congr fun i hi => by simp [keyWires, lock]) (by simp)
  step as ⟨l', el'⟩
  subst el'
  step as ⟨k, ek⟩
  step as ⟨_, back'', _, hb''⟩
  refine spec_mono (row_spec H z _ o1 wires_val (has_iff.2 ⟨?_, ?_⟩) (by simp) (by simp) (by omega) e2) fun r hr => by rw [hr, h1, List.append_assoc]
  · dsimp only
    rw [hb', vec_len_val, lγ]
    refine p2.congr fun i hi => ?_
    unfold patch; split_ifs <;> first | rfl | omega
  · dsimp only
    rw [hb'', alloc.vec.Vec.set_val_eq]
    exact wk.set _ (ek ▸ lk'.2 0 _) fun j hj ne => absurd (by simpa using hj) ne
theorem enrol_products_spec (H : Toward sh layer O) (z) (out : alloc.vec.Vec U8) {b} (ho : out.val.length < 2 ^ 40)
    (e : row sh (keysOf layer) (nats O.val) (home z) (2, 3) (512, 0) (keyProducts sh) = some b) :
    hand.enrol_products (sh, layer) O z out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  have z' := sizes H.fit.record.row
  have lk : 0 < sh.locks.val.length := by rw [H.fit.locks.1]; omega
  have lp := (has_iff.1 (lock_has (Keys.vecs H.fit) lk)).1
  have γ := holdsP.1 (sized_holds H.fit.key.2)
  have l1 := lp.1; have l2 := γ.1
  dsimp only at l1
  unfold hand.enrol_products
  simp only [uncurry_apply_pair]
  refine spec_bind key_products fun a ha => spec_bind (zeros_has a ha) fun w hw => ?_
  have lw := (Has.lens hw).1
  refine spec_bind (Pₘ := fun (q : Share × alloc.vec.Vec U64) => q.1 = sh ∧ Each IsP 512 q.2.val (keyProducts sh).1) ?_ ?_
  · unfold hand.enrol_products_loop
    refine write_loop (ρ := IsP) (n := 512) (fun z : alloc.vec.Vec U64 => z.val) (fun _ _ => True) 0 _ (keyProducts sh).1 _ _ _ _ (by simp [lw]) (has_iff.1 hw).1 trivial ?_ ?_
    · rintro i it it' y hi hb nx - ly -
      simp only [Nat.zero_add] at hi ⊢
      simp only [hand.enrol_products_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨j, ej⟩
      step as ⟨g, eg⟩
      step as ⟨l, el⟩
      subst el
      step as ⟨c, ec⟩
      step as ⟨v, ev⟩
      refine spec_bind (mulP g v (eg ▸ γ.2 _ _) (ev ▸ lp.2 _ _)) fun t ht => ?_
      step as ⟨_, back, _, eb⟩
      exact ⟨_, t, rfl, by simp [eb], by rw [ej, ec] at ht; exact ht⟩
    · rintro it it' y nx - h
      simp only [hand.enrol_products_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, patch_all (by simpa [lw] using h)⟩
  rintro ⟨s, v⟩ ⟨es, hv⟩
  dsimp only at es hv
  subst s
  simp only [uncurry_apply_pair]
  exact row_spec H z _ out (x := ⟨v, w.k⟩) (l := (512, 0)) (u := keyProducts sh) products_val ⟨holdsP.2 hv, hw.2⟩ (by simp) (by simp) (by omega) e
theorem enrol_spec (W : Words64) (hs : FitShare sh) (hl : layer.val.length = parties sh.record.profile) (S : U64) {b}
    (e : enrolment sh (keysOf layer) S.val = some b) : hand.enrol sh layer S ⦃ r => bytes r.val = b ⦄ := by
  have row := hs.record.row
  have z := sizes row
  simp only [enrolment, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, pro, ← Option.bind_assoc, ite_bind] at e
  obtain ⟨a, ea, c, ec, rfl⟩ := e
  unfold hand.enrol
  step with enrollers_spec W row as ⟨R, hR⟩
  step with numbers_spec W row as ⟨N, hN⟩
  have eN : nats N.deref.val = numbers sh.record.profile S.val := by rw [deref_val, hN]
  have H : Toward sh layer N.deref := ⟨W, hs, hl, fun j hj => (numbers_lt (eN ▸ hj)).2⟩
  rw [← eN] at ea ec
  have lR : R.val.length = 2 * sh.record.profile.h.val + 1 := by rw [← nats_length, hR]; exact arc_length ..
  step with keepers_spec W row as ⟨k, hk⟩
  step as ⟨G, hG, _⟩
  rw [contains_eq, bind_tc_ok, show nats G.val = (enrollers sh.record.profile S.val).take (keepers sh.record.profile) by
    rw [← hR, hG, hk]; simp [nats, List.slice, List.map_take]]
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = a ∧ a.length ≤ 2 ^ 13) ?_ fun o ⟨h1, la⟩ => ?_
  · split at ea <;> rename_i d
    · rw [if_pos (decide_eq_true d)]
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at ea
      obtain ⟨y, e1, u, e2, rfl⟩ := ea
      refine spec_mono (enrol_wires_spec H (.Enrol sh.record.kid S) _ (by simp) e1 e2) fun _ h =>
        ⟨h.trans ((congrArg (· ++ _) (rfl : bytes _ = [])).trans (List.nil_append _)), ?_⟩
      rw [List.length_append, row_length e2, Frazil.Proof.Keys.pack_length]; simp [residues, valLen]
    · rw [if_neg (by simpa using d), spec_ok, ← Option.some.inj ea]; simp
  rw [← h1, bytes_length] at la
  rw [contains_eq, bind_tc_ok, deref_val, hR]
  refine spec_bind (Pₘ := fun (o' : alloc.vec.Vec U8) => bytes o'.val = a ++ c) ?_ fun o' h2 => by simp only [ct.open_slice, bind_tc_ok, spec_ok]; exact h2
  split at ec <;> rename_i d
  · rw [if_pos (decide_eq_true d), ← h1]
    exact enrol_products_spec H (.Enrol sh.record.kid S) o (by omega) ec
  · rw [if_neg (by simpa using d), spec_ok, ← Option.some.inj ec, h1, List.append_nil]

end Refine.OutsideTables.Proof.Hand
