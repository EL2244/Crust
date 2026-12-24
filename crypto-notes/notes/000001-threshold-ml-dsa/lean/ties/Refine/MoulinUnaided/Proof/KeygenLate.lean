import Refine.MoulinUnaided.Proof.KeygenEarly
import Refine.MoulinUnaided.Proof.Keys
/-! # src/keygen.rs: Reveal and the public key -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E : Type} {I : engine.Engine E} {s : keygen.Keygen E} {ch : Chan} (w : Wide)

/-- The shares of the openings os, one after the other. -/
theorem shares_loop {os : alloc.vec.Vec mac.Opening} {xs : List (List Fp)}
    (h : List.Forall₂ (fun o x => mac.Opening.shares o ⦃ v => Holding v.val x ⦄) os.val xs) (few : xs.flatten.length ≤ 2 ^ 20) :
    keygen.Keygen.reveal_loop ⟨0#usize, os.len⟩ os (alloc.vec.Vec.new U64) ⦃ v => Holding v.val xs.flatten ⦄ := by
  have big := usize_big
  have len := h.length_eq
  unfold keygen.Keygen.reveal_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec U64) => Holding v.val (xs.take i).flatten) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    replace hi : i.val < os.val.length := by simpa using hi
    simp only [keygen.Keygen.reveal_loop.body, e, bind_tc_ok, secret_deref]
    step as ⟨o, ho⟩
    have at' : mac.Opening.shares os.val[i.val] ⦃ v => Holding v.val (xs[i.val]'(len ▸ hi)) ⦄ := h.get hi (len ▸ hi)
    refine spec_bind (ho ▸ at') fun u hu => ?_
    have grow : (xs.take (i.val + 1)).flatten = (xs.take i.val).flatten ++ xs[i.val] := by
      rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append, List.flatten_singleton]
    have le : (xs.take (i.val + 1)).flatten.length ≤ xs.flatten.length := (List.take_sublist _ _).flatten.length_le
    have := hv.length; have := hu.length
    refine spec_bind (secret_extend _ (fun _ => rfl) v u.deref (by simp [grow] at le ⊢; simp at *; omega)) fun v' hv' =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [grow, hv', deref_val]; exact hv.append hu
  · intro it it' v e hv
    simp only [keygen.Keygen.reveal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [len])] at hv⟩
include w in
theorem reveal_spec (hn : ChannelIs s.channel ch) (old : ¬ ch.parties.IsNew ch.place) {os : alloc.vec.Vec mac.Opening} {xs : List (List Fp)}
    (h : List.Forall₂ (fun o x => mac.Opening.shares o ⦃ v => Holding v.val x ⦄) os.val xs) (few : xs.flatten.length ≤ 2 ^ 20) :
    keygen.Keygen.reveal I s os ⦃ r => RoundIs r.1 ch (Making.reveal calls ch [toAll xs.flatten.length] xs.flatten) ∧
      r.1.fields.val.length = 1 ∧ r.1.data.val.length = 1 ∧ r.2 = { s with claims := os } ⦄ := by
  unfold keygen.Keygen.reveal
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (shares_loop h few) fun v hv => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.lift,
    Std.uncurry_apply_pair, secret_deref]
  refine spec_bind (pad_reveal_spec w hn hv (by omega)) fun z hz => ?_
  have lz : (alloc.vec.Vec.len ⟨z⟩).val = xs.flatten.length := hz.length.trans (by simp [Chan.pad])
  refine spec_bind (to_all_spec w hn.fine (by omega)) fun f hf => ?_
  have big : 2 ^ 64 - 1 ≤ Usize.max := by unfold Wide at w; omega
  refine spec_bind (write_values_p (by rw [deref_val]; exact hz) (by simp only [Chan.pad, List.length_ofFn]; omega)) fun y hy => ?_
  simp only [channel.Round.new, bind_tc_ok]
  exact (spec_ok _).2 ⟨⟨lz ▸ hf, congrArg (· :: []) hy, .cons (sized_all old _ _ _ _) .nil⟩, rfl, rfl, rfl⟩
/-- The openings, taken from the end, each with its part of the returned values. -/
theorem sets_loop {v : alloc.vec.Vec U64} {os : List mac.Opening} {c : alloc.vec.Vec mac.Opening} (hc : c.val = os.reverse)
    (len : v.val.length = 3 * (os.map (·.public.val.length)).sum) (few : os.length ≤ 8) :
    keygen.Keygen.commit_loop c v (alloc.vec.Vec.new _) v.len ⦃ r => ∃ parts : List (alloc.vec.Vec U64), r.2.val = os.zip parts ∧
      (parts.reverse.map (·.val)).flatten = v.val ∧
      List.Forall₂ (fun o (p : alloc.vec.Vec U64) => p.val.length = 3 * o.public.val.length) os parts ⦄ := by
  have big := usize_big
  have three : mac.KEYS.val = 3 := by simp [mac.KEYS]
  have := v.property
  unfold keygen.Keygen.commit_loop
  refine yields_loop _ os (fun pre (z : alloc.vec.Vec _ × Usize) => ∃ parts : List (alloc.vec.Vec U64), z.1.val = pre.zip parts ∧
    z.2.val + 3 * (pre.map (·.public.val.length)).sum = v.val.length ∧ (parts.reverse.map (·.val)).flatten = v.val.drop z.2.val ∧
    List.Forall₂ (fun o (p : alloc.vec.Vec U64) => p.val.length = 3 * o.public.val.length) pre parts) _
    (fun u u' z e h => ?_) (fun pre o rest u u' z all e h => ?_) (yields_pop os c hc) [] _ rfl ⟨[], rfl, by simp, by simp, .nil⟩ <;>
    obtain ⟨sets, n⟩ := z <;> obtain ⟨parts, h1, h2, h3, h4⟩ := h <;> dsimp only at h1 h2 h3 <;>
    simp only [keygen.Keygen.commit_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, mac.Opening.impl.rows]
  · exact (spec_ok _).2 ⟨_, rfl, parts, h1, by rw [h3, show n.val = 0 by omega]; rfl, h4⟩
  subst all
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at len few
  have lp := h4.length_eq
  step as ⟨i, hi⟩
  replace hi : i.val = 3 * o.public.val.length := by simpa [three] using hi
  step as ⟨a, ha, _⟩
  step as ⟨t, ht, _⟩
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) t) fun p hp => ?_
  refine spec_bind (alloc.vec.Vec.push_spec sets (o, p) (by rw [h1, List.length_zip]; omega)) fun sets' hs =>
    (spec_ok _).2 (.inl ⟨_, rfl, parts ++ [p], by rw [hs, h1, List.zip_append lp]; rfl, by simp; omega, ?_,
      List.rel_append h4 (.cons (by rw [hp, ht]; simp [List.slice]; omega) .nil)⟩)
  rw [List.reverse_append, List.map_append, List.flatten_append, h3]
  simp only [List.reverse_singleton, List.map_singleton, List.flatten_singleton, hp, ht, List.slice]
  rw [show v.val.drop n.val = (v.val.drop a.val).drop (n.val - a.val) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop]
include w in
theorem gen_commit (hn : ChannelIs s.channel ch) {C} (hc : CoinsIs s.coins C) {e : Array labels.Echo 2#usize} {a b : String} {x y}
    (he : e.val = [x, y]) (ha : titleOf x = ascii a) (hb : titleOf y = ascii b) (plain : ∀ k, x ≠ .Toss k ∧ y ≠ .Toss k)
    {os : List mac.Opening} (claims : s.claims.val = os.reverse) (len : s.revealed.val.length = 3 * (os.map (·.public.val.length)).sum)
    (few : os.length ≤ 8) {first δ} (go : ∀ parts : List (alloc.vec.Vec U64), (parts.reverse.map (·.val)).flatten = s.revealed.val →
      List.Forall₂ (fun o (p : alloc.vec.Vec U64) => p.val.length = 3 * o.public.val.length) os parts →
      ∃ δs, List.Forall₂ (SetChecks first) (os.zip parts) δs ∧ δs.sum = δ) :
    keygen.Keygen.commit I s e ⦃ r => (∃ v m, r.2 = { s with claims := v, check := m }) ∧
      Ends (fun R z => CheckIs ch r.2.check z.1 none ∧ RoundIs R ch z.2 ∧ z.2.fields = [echo a [.bytes 81] .signers .signers]) r.1
        (Checking.start calls ch a b (if ch.party then some (C, δ) else none)) ⦄ := by
  unfold keygen.Keygen.commit
  refine spec_bind (sets_loop claims len few) ?_
  rintro ⟨v, sets⟩ ⟨parts, h1, h2, h3⟩
  obtain ⟨δs, all, rfl⟩ := go parts h2 h3
  refine spec_bind (check_commit w he ha hb plain hn hc (sets := sets) fun _ => h1 ▸ all) fun r hr => ?_
  rcases hr.split with ⟨z, rfl, e'⟩ | ⟨⟨m, R⟩, z, rfl, e', h⟩ <;> simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair]
  exacts [(spec_ok _).2 ⟨⟨_, _, rfl⟩, rfl⟩, (spec_ok _).2 ⟨⟨_, _, rfl⟩, h.1, h.2.1, h.2.2.2⟩]
include w in
theorem public_key_spec {rho A m} (hm : s.matrix = some m) (hA : MatrixIs m rho A) {x} (hx : Holding s.revealed.val x)
    (len : s.revealed.val.length = 1560) : keygen.Keygen.public_key I s ⦃ r =>
      let t := tildeOf (chunk 1536 (x.drop 24) 0)
      Ends (fun k _ => KeyIs k ⟨rho, A, high (reduceQ t)⟩ ∧ Below q k.t.val (reduceQ t) ∧ r.2 = { s with matrix := none }) r.1
        (check .KeyRefused (Accepted (coords.symm (chunk 3 x 0)) t)) ⦄ := by
  have big := usize_big
  have three : mac.KEYS.val = 3 := by simp [mac.KEYS]
  have checks : convert.CHECKS.val = 21 := by simp [convert.CHECKS]
  unfold keygen.Keygen.public_key
  step as ⟨i, hi⟩
  step as ⟨u, hu, _⟩
  rw [hi, three, checks] at hu
  refine spec_bind (keyEnd.2.2.2.1 u _ (hu ▸ below_chunk (holding_drop hx 24) (by simp [len]))) ?_
  rintro mk ⟨t, ht, slots⟩
  obtain rfl : t = tildeOf (chunk 1536 (x.drop 24) 0) := by
    have := epsilon_spec (p := fun t : Vec 6 Fp => ∀ g, slotsAt t g = group (chunk 1536 (x.drop 24) 0) (finProdFinEquiv g)) ⟨t, slots⟩
    exact Refine.MoulinUnaided.slotsAt_injective (funext fun g => (slots g).trans (this g).symm)
  step as ⟨b, hb, _⟩
  refine spec_bind (keyEnd.2.2.2.2 b mk.deref (coords.symm (chunk 3 x 0)) _ (by
    rw [LinearEquiv.apply_symm_apply, hb, three]; exact first_of hx (by omega)) (by rw [deref_val]; exact ht)) fun r hr => ?_
  rw [hr, check]
  split_ifs <;> simp only [asks, bind_tc_ok]
  swap; · exact (spec_ok _).2 rfl
  unfold keygen.Keygen.public_key_loop
  refine spec_bind (push_loop Word (fun v : alloc.vec.Vec U32 => v.val) (reduceQ (tildeOf (chunk 1536 (x.drop 24) 0))) _
    (by simpa using ht.length) rfl (fun j it it' v lt e lv => ?_) fun it it' v e => ?_) fun v hv => ?_
  · simp only [keygen.Keygen.public_key_loop.body, e, bind_tc_ok, fp_value]
    refine spec_bind (ht.upto.vec_index lt) fun a ha => spec_bind (fq_reduce a) fun c hc => ?_
    exact spec_bind (alloc.vec.Vec.push_spec v c (by omega)) fun v' hv' => (spec_ok _).2 ⟨v', c, rfl, hv', by rw [reduceQ, ← show _ = _ from ha]; exact hc⟩
  · simp only [keygen.Keygen.public_key_loop.body, e, bind_tc_ok]; rfl
  simp only [hm, asks, bind_tc_ok, Std.uncurry_apply_pair]
  exact spec_bind (keys.2.1 m ⟨rho, A, _⟩ v _ hA hv.below rfl) fun k hk => (spec_ok _).2 ⟨hk.1, hk.2, rfl⟩
end Refine.MoulinUnaided.Wire
