import Refine.GlazeLasting.Proof.Store.Take
import Refine.GlazeLasting.Proof.Use.Ring
/-! # Reading and loading a store -/
noncomputable section
namespace Refine.GlazeLasting.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical
open Trees (IsProver IsVerifier Prover Verifier)
open MoulinUnaided.Wire (same_spec)

theorem mapM_succ {α} (P : ℕ → Option α) (k) : (List.range (k + 1)).mapM P = ((List.range k).mapM P).bind fun a => (P k).map fun b => a ++ [b] := by
  rw [List.range_succ, List.mapM_append]; cases (List.range k).mapM P <;> cases h : P k <;> simp [h]
theorem parts_shape {sid party j b y} (h : y ∈ parts sid party j b) : (y.1.depth = 11 ∧ y.1.tags.length = 683) ∧ y.2.depth = 11 ∧ y.2.keys.length = 683 := by
  simp only [parts, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  simp [tabled]
theorem starts_spec (s p : Slice U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p ⦃ b => b = true ↔ p.val.length ≤ s.val.length ∧ s.val.take p.val.length = p.val ⦄ := by
  unfold core.slice.Slice.starts_with
  split
  · next c =>
    have := sameList_u8 p.val (s.val.take p.val.length)
    rw [core.cmp.sameList, if_pos (by simp [c])] at this
    rw [this]; simp [c, eq_comm]
  · next c => simp [c]
variable [Ext] [Arith.Laws] [Trees.Laws]
theorem partners_spec (b : Slice U8) (s : store.Store) (hf : s.form = params.Form.LATE) (hp : s.provers.val = []) (hv : s.verifiers.val = []) (n start each : Usize) (off : U64)
    (hn : n.val < 32) (party : s.party.val < 32) (h1 : start.val = 2365638) (h2 : each.val = 710676) (lb : 2365638 + 710676 * n.val ≤ b.val.length) (P : ℕ → Option (Prover × Verifier))
    (hP : P = fun k => parts (bytes s.sid.val) s.party.val (partner s.party.val k) (((bytes b.val).drop (2365638 + 710676 * k)).take 710676)) :
    store.Store.read_loop ⟨0#usize, n⟩ b s.party start off s each ⦃ o t => t = { s with provers := t.provers, verifiers := t.verifiers } ∧
      (o.val = 0 ↔ off.val = 0 ∧ ((List.range n.val).mapM P).isSome) ∧ ∀ ys ∈ (List.range n.val).mapM P, ys.length = n.val ∧ (∀ y ∈ ys, ∃ k, y ∈ P k) ∧
        List.Forall₂ IsProver t.provers.val (ys.map (·.1)) ∧ List.Forall₂ IsVerifier t.verifiers.val (ys.map (·.2)) ⦄ := by
  have := usize_big
  unfold store.Store.read_loop
  refine index_loop _ (fun k (x : U64 × store.Store) => x.2 = { s with provers := x.2.provers, verifiers := x.2.verifiers } ∧ x.2.provers.val.length = k ∧
    x.2.verifiers.val.length = k ∧ (x.1.val = 0 ↔ off.val = 0 ∧ ((List.range k).mapM P).isSome) ∧ ∀ ys ∈ (List.range k).mapM P, ys.length = k ∧ (∀ y ∈ ys, ∃ k, y ∈ P k) ∧
      List.Forall₂ IsProver x.2.provers.val (ys.map (·.1)) ∧ List.Forall₂ IsVerifier x.2.verifiers.val (ys.map (·.2))) _ _ _ _ (by simp)
    ⟨rfl, by simp [hp], by simp [hv], by simp, by simp [hp, hv]⟩ ?_ ?_
  · intro k it it' ⟨o, t⟩ hk e ⟨same, l1, l2, I, J⟩
    dsimp only at same l1 l2 I J
    simp only [store.Store.read_loop.body, e, bind_tc_ok, lift]
    have c : (UScalar.cast_fromBool .Usize (decide (k ≥ s.party))).val = if k.val < s.party.val then 0 else 1 := by
      by_cases c : k ≥ s.party
      · rw [decide_eq_true c, if_neg (not_lt.2 (show s.party.val ≤ k.val from c))]; simp
      · rw [decide_eq_false c, if_pos (not_le.1 (show ¬ s.party.val ≤ k.val from c))]; simp
    have c' : (UScalar.cast_fromBool .Usize (decide (k ≥ s.party))).val ≤ 1 := by rw [c]; split <;> omega
    step as ⟨j, hj⟩
    have hj : j.val = partner s.party.val k.val := by rw [hj, c, partner]; split <;> rfl
    have : each.val * k.val = 710676 * k.val := by rw [h2]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨k1, hk1⟩
    have : each.val * k1.val = 710676 * k.val + 710676 := by rw [h2, hk1]; ring
    step as ⟨c1, hc⟩
    step as ⟨c2, hc'⟩
    step as ⟨x, hx, lx⟩
    step with take_spec t (by rw [same]; exact hf) (by omega) (by omega) j x (by simp only [Slice.length] at lx; omega) as ⟨o', t', p, v, e1, e2, e3, e4, e5⟩
    have eP : parts (bytes t.sid.val) t.party.val j.val (bytes x.val) = P k.val := by
      rw [hP, same, hj, slice_bytes hx, show c2.val - a'.val = 710676 by omega, show a'.val = 2365638 + 710676 * k.val by omega]
    rw [eP] at e4 e5
    refine ⟨_, rfl, by dsimp only; rw [e1, same], by simp [e2, l1], by simp [e3, l2], ?_, fun ys hy => ?_⟩
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, I, e4, mapM_succ]
      cases (List.range k.val).mapM P <;> simp
    · simp only [mapM_succ, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
      obtain ⟨xs, h, y, h', rfl⟩ := hy
      obtain ⟨a1, a2, a3, a4⟩ := J xs h
      dsimp only
      rw [e2, e3, List.map_append, List.map_append]
      refine ⟨by simp [a1], fun z m => ?_, List.rel_append a3 (.cons (e5 y h').1 .nil), List.rel_append a4 (.cons (e5 y h').2 .nil)⟩
      rcases List.mem_append.1 m with m | m
      exacts [a2 z m, ⟨_, List.mem_singleton.1 m ▸ h'⟩]
  · intro it it' ⟨o, t⟩ e ⟨same, _, _, I, J⟩
    simp only [store.Store.read_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, same, I, J⟩
variable [Streams.Laws]
theorem read_spec {m μ} (b : Slice U8) (hm : IsMember m μ) : store.Store.read m b ⦃ r => Alike IsStore r (read μ (bytes b.val)) ⦄ := by
  have := usize_big
  have tg : store.TAG.val = 32 := by simp [store.TAG]
  obtain ⟨s1, s2, s3, s4, s5⟩ := hm.2
  have lo : (owner μ.key μ.party μ.T μ.pairs.length).length = 70 := by rw [hm.1]; simp [owner]
  unfold store.Store.read read
  simp only [need_then, bytes_length]
  step as ⟨h, hh⟩
  refine test_then _ _ (198 < b.val.length) (by simp [hh]) _ _ (fun y1 => ?_) fun n => by rw [if_neg n]; simp [residual, Alike]
  rw [if_pos y1]
  step as ⟨h2, hh2⟩
  step as ⟨head, _, _⟩
  step
  step as ⟨f, hf, _⟩
  step as ⟨o, ho⟩
  by_cases c : f.val = [1#u8, 32#u8, 11#u8]
  swap
  · rw [ho, if_neg c, if_neg fun e => c ?_]
    · simp [core.option.Option.ok_or, branch_err, residual, Alike]
    · have := congrArg (List.take 3) e
      rw [List.take_take, ← bytes_take] at this
      rw [hf, List.slice, ← bytes_inj]; exact this
  rw [ho, if_pos c]
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, lift, sec_new, zero_new]
  step with Streams.party_spec hm as ⟨party, hp⟩
  step with Streams.threshold_spec hm as ⟨T, hT⟩
  step with Streams.parties_spec hm as ⟨n, hn⟩
  step with Streams.key_spec hm as ⟨key, hk⟩
  step with owner_spec as ⟨v, hv⟩
  rw [hk, hp, hT, hn] at hv
  have lv : v.val.length = 70 := by rw [← bytes_length, hv, lo]
  step with starts_spec as ⟨st, hst⟩
  refine test_then _ _ ((bytes b.val).take 70 = owner μ.key μ.party μ.T μ.pairs.length) (by rw [hst, deref_val, lv, ← hv, ← bytes_take, bytes_inj]; simp; omega) _ _
    (fun y2 => ?_) fun n => by rw [if_neg n]; simp [residual, Alike]
  rw [if_pos y2]
  step with size_spec n (by omega) (by omega) as ⟨z, hz⟩
  rw [hn] at hz
  refine test_then _ _ (b.val.length = size μ.pairs.length) (by rw [← hz, decide_eq_true_eq]; exact ⟨fun e => by rw [← e]; simp, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩) _ _
    (fun y3 => ?_) fun n => by rw [if_neg n]; simp [residual, Alike]
  rw [if_pos y3]
  have sz : size μ.pairs.length = 2365670 + 710676 * (μ.pairs.length - 1) := by rw [size]; omega
  step as ⟨e, he⟩
  have he : e.val = size μ.pairs.length - 32 := by rw [he, tg, ← y3]; simp
  step with Streams.pair_spec party hm (by omega) as ⟨own, ho⟩
  step as ⟨body, hb, _⟩
  refine spec_bind (tag_spec _ _ _ "glaze-lasting/store" (by simp only [Array.val_to_slice, Array.make_val]; decide) (by simp)) fun t ht => ?_
  step as ⟨tail, htl, _⟩
  step with same_spec as ⟨q, hq⟩
  refine test_then _ _ (tag μ.pairs[μ.party]! "glaze-lasting/store" ((bytes b.val).take (size μ.pairs.length - 32)) = (bytes b.val).drop (size μ.pairs.length - 32))
    (by rw [hq, ← bytes_inj, Array.val_to_slice, ht, ho, hp, htl, bytes_drop, slice_bytes hb, Nat.sub_zero, he]; rfl) _ _ (fun y4 => ?_) fun n => by rw [if_neg n]; simp [residual, Alike]
  rw [if_pos y4]
  step as ⟨d, hd⟩
  step as ⟨w, hw⟩
  step as ⟨h3, hh3⟩
  step as ⟨start, hs⟩
  simp only [Array.to_slice_mut]
  step as ⟨h4, hh4⟩
  step as ⟨i1, e1⟩
  step as ⟨h5, hh5⟩
  step as ⟨i2, e2⟩
  step as ⟨nm, hnm, lnm⟩
  step as ⟨nm', hnm'⟩
  step as ⟨h6, hh6⟩
  step as ⟨i3, e3⟩
  step as ⟨h7, hh7⟩
  step as ⟨sd, hsd, lsd⟩
  step as ⟨sd', hsd'⟩
  step as ⟨h8, hh8⟩
  step as ⟨sh, hsh, lsh⟩
  step as ⟨d', hd'⟩
  step with Arith.unpack_masked_spec sh d' (by omega) as ⟨share, off, _, u1, u2⟩
  rw [slice_bytes hsh, hd', hh8, show start.val - 198 = 2365440 by omega] at u1 u2
  step as ⟨n1, _⟩
  step as ⟨n2, _⟩
  step with Streams.key_spec hm as ⟨key', hk'⟩
  step with Streams.pair_spec party hm (by omega) as ⟨own', ho'⟩
  step as ⟨all, hall⟩
  step as ⟨n3, hn3⟩
  step as ⟨each, heach⟩
  have heach : each.val = 710676 := by
    rw [heach, show all.val = 710676 * n3.val by omega]; exact Nat.mul_div_cancel _ (by omega)
  step as ⟨n4, hn4⟩
  have en : bytes ((Array.repeat 64#usize 0#u8).from_slice nm').val = ((bytes b.val).drop 70).take 64 := by
    rw [Array.from_slice_val _ _ (by rw [hnm']; show nm.length = 64; omega), hnm', slice_bytes hnm, show i2.val - i1.val = 64 by omega, show i1.val = 70 by omega]
  have es : bytes ((Array.repeat 64#usize 0#u8).from_slice sd').val = ((bytes b.val).drop 134).take 64 := by
    rw [Array.from_slice_val _ _ (by rw [hsd']; show sd.length = 64; omega), hsd', slice_bytes hsd, show h7.val - i3.val = 64 by omega, show i3.val = 134 by omega]
  refine spec_bind (partners_spec b ⟨_, key', party, T, _, _, share, _, _, ⟨own'⟩⟩ rfl rfl rfl n4 start each off (by omega) (by dsimp only; omega) (by omega) heach (by omega) _ rfl) ?_
  rintro ⟨o, t⟩ ⟨same, I, J⟩
  simp only [es, hp, show n4.val = μ.pairs.length - 1 by omega] at I J
  step as ⟨o', ho''⟩
  have z0 : decide (o' = 0#u64) = true ↔ o.val = 0 := by rw [ho'', decide_eq_true_eq]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  rw [u1] at I
  refine test_then _ _ _ (z0.trans I) _ _ (fun ⟨a1, a2⟩ => ?_) fun n => ?_
  · obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 a1
    obtain ⟨ys, ey⟩ := Option.isSome_iff_exists.1 a2
    obtain ⟨b1, b2, b3, b4⟩ := J ys ey
    simp only [ev, ey, spec_ok]
    rw [same]
    refine ⟨⟨⟨s1, s2, s3, s4, s5⟩, (unpackZ_length ev).1, ⟨by simp [b1], by simp [b1]⟩, fun p m => ?_, fun p m => ?_⟩, rfl, ⟨hk', en, es, by rw [ho', hp]⟩, ⟨hp, hT⟩, u2 _ ev, b3, b4⟩
    all_goals obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; obtain ⟨_, h⟩ := b2 y m'
    exacts [(parts_shape h).1, (parts_shape h).2]
  · simp only [residual, spec_ok]
    split
    · next a1 =>
      split
      · next a2 => exact (n ⟨by rw [a1]; rfl, by rw [a2]; rfl⟩).elim
      · rfl
    · rfl
theorem load_spec {O} [Code.Laws] [Ring.Laws O] {m μ fresh} (b marks : Slice U8) (hm : IsMember m μ) (hf : ext.Load.fresh = .ok fresh) :
    store.Loaded.impl.load m b marks ⦃ r => Alike IsLoaded r (Loaded.of O μ fresh.id (bytes b.val) (bytes marks.val)) ⦄ := by
  have tg : store.TAG.val = 32 := by simp [store.TAG]
  unfold store.Loaded.impl.load Loaded.of store.MARKS_BYTES
  step with read_spec b hm as ⟨r, hr⟩
  cases r <;> cases e : read μ (bytes b.val) <;> simp only [e, Alike] at hr
  swap
  · subst hr; simp only [branch_err, bind_tc_ok, residual, spec_ok]; rfl
  next s σ =>
  show _ ⦃ r => Alike IsLoaded r (need _ _ >>= _) ⦄
  simp only [branch_ok, bind_tc_ok, need_then, lift, zero_deref, sec_deref, sec_new, sec_deref_mut, hf]
  step as ⟨k, hk⟩
  refine test_then _ _ (marks.val.length = 36) (by rw [decide_eq_true_eq]; exact ⟨fun e => by have := congrArg UScalar.val e; simp at this; omega, fun e => UScalar.eq_of_val_eq (by simp; omega)⟩) _ _
    (fun y => ?_) fun n => by rw [if_neg fun e => n (by rw [← bytes_length, ← e, record_length])]; simp [residual, Alike]
  step as ⟨a0, h0⟩
  step as ⟨a1, h1⟩
  step as ⟨a2, h2⟩
  step as ⟨a3, h3⟩
  have list : (core.num.U32.from_le_bytes (Array.make 4#usize [a0, a1, a2, a3])).val = number ((bytes marks.val).take 4) := by
    rw [u32_from_le, ← bytes_take, Array.make_val, h0, h1, h2, h3]; congr 2
    exact List.ext_getElem (by simp; omega) fun i l _ => by
      have : i < 4 := by simpa using l
      interval_cases i <;> simp
  step with record_spec hr as ⟨v, hv⟩
  step with same_spec as ⟨q, hq⟩
  refine test_then _ _ (σ.record (number ((bytes marks.val).take 4)) = bytes marks.val) (by rw [hq, ← bytes_inj, deref_val, hv, list]) _ _
    (fun y' => ?_) fun n => by rw [if_neg n]; simp [residual, Alike]
  rw [if_pos y']
  have ls := hr.fine.share; have lx := hr.share.length
  step as ⟨c, hc⟩
  · intro x _; rfl
  simp only [alloc.vec.Vec.deref_mut]
  have ec : c.slice.val = s.share.val := by rw [← hc]; exact deref_val _
  refine spec_bind (Ring.forward_spec _ (v := σ.share) (by rw [ec]; exact hr.share) (by rw [ls]; decide) (by omega)) fun hat ⟨f1, f2⟩ => ?_
  rw [hr.form]
  step as ⟨w, hw⟩
  step as ⟨x, hx, _⟩
  step with Code.encode_spec x (σ.share.take 8192) (by rw [hx, hw]; simpa [List.slice] using hr.share.take 8192) (by simp) as ⟨rows, hrows⟩
  step with Streams.digest_spec hm as ⟨z, hz⟩
  exact ⟨hr, ⟨by simpa using f1, by rw [← f1.length, ← ls]; exact f2⟩, ⟨hrows, by simp [ls]⟩, ⟨list, rfl⟩, hz, rfl⟩
end Refine.GlazeLasting.Store
