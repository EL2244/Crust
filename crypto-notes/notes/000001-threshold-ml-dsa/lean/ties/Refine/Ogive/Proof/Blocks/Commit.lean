import Refine.Ogive.Proof.Blocks.Calls
import Refine.Ogive.Proof.Blocks.Draw
import Refine.Ogive.Proof.Sets.Signer
/-! # Commit -/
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
variable {x : keeper.Keeper} {K : Keeper}

theorem read_head_spec {rd : pack.Reader} (hr : At rd 0 .Malformed) (b : Slice U8) : block.read_head rd b ⦃ r rd' =>
    b.length < 19 ∧ r = .Err .Malformed ∨ 19 ≤ b.length ∧ ∃ id a k, r = .Ok (id, a, k) ∧ At rd' 19 .Malformed ∧
      readHead (bytes b.val) = (bytes id.val, a.val, k.val) ∧ k.val < 256 ⦄ := by
  unfold block.read_head
  by_cases c : 16 ≤ b.length
  swap
  · rw [array_err hr b _ (by omega) (by simpa using c)]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 (.inl ⟨by omega, rfl⟩)
  refine spec_bind (array_ok hr b _ (by simpa using c)) ?_
  rintro ⟨_, r1⟩ ⟨⟨id, rfl, e1⟩, h1⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace h1 : At r1 16 .Malformed := h1
  by_cases c : 18 ≤ b.length
  swap
  · rw [word_err h1 b (by omega) (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 (.inl ⟨by omega, rfl⟩)
  refine spec_bind (word_ok h1 b (by omega)) ?_
  rintro ⟨_, r2⟩ ⟨⟨a, rfl, e2⟩, h2⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
  by_cases c : 19 ≤ b.length
  swap
  · rw [byte_err h2 b (by omega) (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 (.inl ⟨by omega, rfl⟩)
  refine spec_bind (byte_ok h2 b (by omega)) ?_
  rintro ⟨_, r3⟩ ⟨⟨k, rfl, e3⟩, h3⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, lift]
  refine (spec_ok _).2 (.inr ⟨c, id, a, _, rfl, h3, ?_, by scalar_tac⟩)
  rw [readHead, e1, e2, bytes_part, ← e3]; simp [part]
theorem IsPool.width {τ p a} (h : IsPool τ p a) : a.places.length = τ.width ∧ a.p < τ.width ∧ p.places.val.length = τ.width := by
  have l : a.places.length = τ.width := h.places.2.1 ▸ h.set.2.2.length
  exact ⟨l, l ▸ (List.getElem?_eq_some_iff.1 h.places.2.2.2).1, by rw [← nats_length, h.places.1, l]⟩
theorem IsPool.party {τ p a} (h : IsPool τ p a) {m : ℕ} (hm : m < τ.width) : a.places[m]! ∈ τ.parties :=
  h.places.2.1 ▸ (h.set.2.2.place hm).1
/-- The mate of the own place, among two pairs. -/
theorem mate_spec {τ p a} (h : IsPool τ p a) (hf : τ.form ≠ .three) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) p.places (p.at ^^^ 2#usize) ⦃ l => l.val = a.mate ∧ a.mate ∈ τ.parties ⦄ := by
  have w := h.width
  have w4 : τ.width = 4 := by rcases τ.width_cases with c | c; exacts [absurd c.1 hf, c.2]
  have e : (p.at ^^^ 2#usize).val = a.p ^^^ 2 := by rw [← h.places.2.2.1]; simp
  have lt : a.p ^^^ 2 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
  exact spec_mono (vec_index _ _ (by omega)) fun l hl => ⟨by rw [hl, ← nats_get, h.places.1, e]; rfl, h.party (by omega)⟩
/-- link_pad is called among two pairs alone. -/
theorem link_pad_spec (hX : Computes φ) {s : signer.Signer} {S : Signer} (hs : IsSigner s S) {p : pool.Pool} {a : Pool}
    (hp : IsPool S.g.τ p a) (hf : S.g.τ.form ≠ .three) (sender : U16) :
    block.link_pad s p sender ⦃ r => bytes r.val = linkPad φ S a sender.val ⦄ := by
  unfold block.link_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (mate_spec hp hf) fun l ⟨e, m⟩ => spec_bind (signer_key_spec hs l (e ▸ m)) fun k hk =>
    spec_mono (f_spec hX _ (by decide) _ _ _ _) fun r hr => ?_
  rw [hr, hk, e, hp.names.2.1, purposes.2.2.2.2.2.2, linkPad]; simp
/-- Steps 2 to 5. -/
theorem committed_spec (hX : Computes φ) (h : IsKeeper x K) (n : Usize) (hn : n.val < K.pools.length) (a : U16) (k : Usize)
    (hk : 1 ≤ k.val ∧ k.val ≤ 64 ∧ a.val + k.val ≤ 4096) {y : Pool} (hy : y = K.pools[n.val]!) {sd : Bytes}
    (hsd : sd = φ.F (K.s.key K.s.i) TAG 0 (φ.H K.s.g.τ.form "token" [K.s.g.gid, y.pid, le 2 a.val, le 2 k.val, le 2 K.s.i]) 48) :
    block.Keeper.committed x n a k ⦃ r => match (commitment φ K.s.g y.pid a.val k.val K.s.i sd).2 with
      | none => r = .Err .Nobody
      | some pads => match (List.range k.val).mapM fun m => attempt φ K.s.g y (a.val + m) pads[m]! with
        | none => r = .Ok none
        | some z => ∃ u out, r = .Ok (some (u, out)) ∧ out.val.length ≤ 2 ^ 20 ∧
            IsBlock K.s.g.τ u ⟨y.id, a.val, k.val, sd, (commitment φ K.s.g y.pid a.val k.val K.s.i sd).1, z.map (·.1), none⟩ ∧
            bytes out.val = (commitment φ K.s.g y.pid a.val k.val K.s.i sd).1 ++ z.flatMap (·.2) ⦄ := by
  have big := usize_big
  have hg := h.s.group
  unfold block.Keeper.committed
  refine spec_bind (pools_index h n hn) fun p ⟨hp, _⟩ => ?_
  rw [← hy] at hp
  simp only [lift, bind_tc_ok, full]
  refine spec_bind (h_lit hX _ "token") fun f0 h0 => spec_bind (part_spec hX h0 _) fun f1 h1 => spec_bind (part_spec hX h1 _) fun f2 h2 =>
    spec_bind (word_spec hX h2 _) fun f3 h3 => spec_bind (word_spec hX h3 _) fun f4 h4 =>
    spec_bind (signer_key_spec h.s _ (h.s.party.1 ▸ h.s.party.2)) fun key hkey => spec_bind (word_spec hX h4 _) fun f5 h5 =>
    spec_bind (public_spec hX h5 _) fun d hd => spec_bind (f_spec hX _ (by decide) _ _ _ _) fun s hs => ?_
  rw [cast16 k (by omega), to_slice_val, to_slice_val, hg.names.2.1, hg.terms.form, hp.names.2.1, h.s.party.1] at hd
  rw [hkey, hd, h.s.party.1, purposes.2.1] at hs
  replace hs : bytes s.val = sd := hs.trans hsd.symm
  refine spec_bind (commitment_spec hX hg p.pid a k x.s.i _ hk.2.1) ?_
  rintro ⟨cm, o⟩ ⟨c1, c2⟩
  rw [to_slice_val, hs, hp.names.2.1, h.s.party.1] at c1 c2
  simp only [uncurry_apply_pair]
  revert c2
  cases d : (commitment φ K.s.g y.pid a.val k.val K.s.i sd).2 with
  | none => intro c2; obtain rfl : o = none := by simpa using c2
            exact (spec_ok _).2 rfl
  | some pads =>
  intro c2
  obtain ⟨w, rfl, ew⟩ := Option.map_eq_some_iff.1 c2
  obtain ⟨s1, s2⟩ := pads_shape hg.terms.row.1 d
  have lw : w.val.length = 768 * k.val := by rw [← nats_length, ew, flatten_length fun u hu => (s2 u hu).1, s1]
  dsimp only
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => spec_bind (to_vec_spec _) fun out ho => ?_
  rw [← c1]
  refine spec_bind (Pₘ := fun r => match (List.range k.val).mapM fun m => attempt φ K.s.g y (a.val + m) pads[m]! with
    | none => r = none
    | some z => ∃ u out, r = some (u, out) ∧ out.val.length ≤ 2 ^ 20 ∧
        IsBlock K.s.g.τ u ⟨y.id, a.val, k.val, sd, bytes cm.val, z.map (·.1), none⟩ ∧ bytes out.val = bytes cm.val ++ z.flatMap (·.2)) ?_ ?_
  swap
  · intro r hr
    refine (spec_ok _).2 ?_
    revert hr
    cases (List.range k.val).mapM fun m => attempt φ K.s.g y (a.val + m) pads[m]! with
    | none => rintro rfl; rfl
    | some z => rintro ⟨u, out, rfl, r⟩; exact ⟨u, out, rfl, r⟩
  unfold block.Keeper.committed_loop
  refine span_loop stepsSize _ (fun i (z : alloc.vec.Vec U16 × alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)) =>
    z.1 = w ∧ z.2.1.val.length ≤ 64 + 960 * i ∧ ∃ l, (List.range i).mapM (fun m => attempt φ K.s.g y (a.val + m) pads[m]!) = some l ∧
      l.length = i ∧ List.Forall₂ (fun v d => AreDrawn K.s.g.τ v.val d.1) z.2.2.val l ∧ bytes z.2.1.val = bytes cm.val ++ l.flatMap (·.2))
    _ _ _ _ ⟨rfl, by simp [ho], [], rfl, rfl, .nil, by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨_, out, dr⟩ - hi e ⟨rfl, lo, l, el, li, r1, r2⟩
    dsimp only at lo r1 r2
    simp only [block.Keeper.committed_loop.body, e, bind_tc_ok, lift, half_w]
    have ci := cast16 i (by omega)
    step as ⟨j, ej⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (vec_part _ i1 i3 768 (by scalar_tac) (by scalar_tac)) fun pad hpad => ?_
    have mi : pads[i.val]! ∈ pads := by rw [getElem!_pos pads _ (by omega)]; exact List.getElem_mem _
    have ep : nats pad.val = pads[i.val]! := by
      rw [hpad, nats_part, ew, show i1.val = 768 * i.val by scalar_tac, flatten_part (fun u hu => (s2 u hu).1) (by omega)]
    refine spec_bind (put_attempt_spec hX hg hp j pad out (by rw [← nats_length, ep, (s2 _ mi).1]) (ep ▸ (s2 _ mi).2) (by omega)) ?_
    rintro ⟨o, out'⟩ ho
    rw [ep, ej, ci] at ho
    simp only [uncurry_apply_pair] at ho ⊢
    revert ho
    cases d : attempt φ K.s.g y (a.val + i.val) pads[i.val]! with
    | none =>
      rintro rfl
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [somes_none el d hi]
    | some u =>
      rintro ⟨v, rfl, d1, d2, d3⟩
      have := r1.length_eq
      have lo' := congrArg List.length d2
      simp only [bytes_length, List.length_append] at lo'
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun dr' e' =>
        (spec_ok _).2 (.inl ⟨_, rfl, rfl, by dsimp only; omega, _, somes_succ el d, by simp [li], e' ▸ rel_concat r1 d1, ?_⟩)
      dsimp only
      rw [d2, r2]; simp
  · rintro it it' ⟨_, out, dr⟩ e ⟨rfl, lo, l, el, li, r1, r2⟩
    rw [show max (0#usize).val k.val = k.val by simp] at el li lo
    simp only [block.Keeper.committed_loop.body, e, bind_tc_ok]
    refine spec_bind (pool_name_spec p) fun nm hnm => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [el]
    exact ⟨_, _, rfl, by dsimp only at lo; omega, ⟨⟨by rw [hnm, hp.names.2.1]; rfl, rfl, rfl, hs, rfl⟩, hk,
      ⟨List.forall₂_map_right_iff.2 r1, by simp [li]⟩, rfl, by simp⟩, r2⟩
omit X in
theorem admits_eq (K : Keeper) {b id : Bytes} {a k : ℕ} (e : readHead b = (id, a, k)) : K.admits b = (do
    need (b.length = 19) .malformed
    let n ← K.pool id
    need (1 ≤ k ∧ k ≤ 64 ∧ K.pools[n]!.next ≤ a ∧ a + k ≤ K.pools[n]!.J ∧ K.blocks.length < 16 ∧ K.load + k ≤ 1024) .refused
    pure n) := by
  unfold Keeper.admits; rw [e]
omit X in
theorem commit_ok {b id : Bytes} {a k n : ℕ} (ea : K.admits b = .ok n) (eh : readHead b = (id, a, k)) {y : Pool}
    (hy : ({ K.pools[n]! with next := a + k } : Pool) = y) {sd : Bytes}
    (hs : φ.F (K.s.key K.s.i) TAG 0 (φ.H K.s.g.τ.form "token" [K.s.g.gid, y.pid, le 2 a, le 2 k, le 2 K.s.i]) 48 = sd) :
    K.commit φ b = match (commitment φ K.s.g y.pid a k K.s.i sd).2 with
    | none => ({ K with pools := K.pools.set n y }, .error .nobody)
    | some pads => match (List.range k).mapM fun m => attempt φ K.s.g y (a + m) pads[m]! with
      | none => (Keeper.forget { K with pools := K.pools.set n y } id, .error .nobody)
      | some z =>
        ({ K with pools := K.pools.set n y
                  blocks := K.blocks ++ [⟨id, a, k, sd, (commitment φ K.s.g y.pid a k K.s.i sd).1, z.map (·.1), none⟩] },
          .ok ((commitment φ K.s.g y.pid a k K.s.i sd).1 ++ z.flatMap (·.2) ++ if K.s.g.τ.form = .three then [] else
            xor (linkPad φ K.s y K.s.i) (y.links.head!.H φ "link" [le 2 y.mate] 32))) := by
  subst hy hs; unfold Keeper.commit; rw [ea, eh]; rfl
theorem commit_spec (hX : Computes φ) (h : IsKeeper x K) (b : Slice U8) :
    block.Keeper.commit x b ⦃ r x' => Moves IsKeeper Same (K.commit φ (bytes b.val)) r x' ⦄ := by
  have big := usize_big
  have no (e : Abort) (c : K.admits (bytes b.val) = .error (why e)) : Moves IsKeeper Same (K.commit φ (bytes b.val)) (.Err e) x := by
    unfold Keeper.commit; rw [c]; exact ⟨rfl, h⟩
  unfold block.Keeper.commit
  refine spec_bind (reader_new _) fun r0 h0 => spec_bind (read_head_spec h0 b) ?_
  rintro ⟨_, rd⟩ (⟨c, rfl⟩ | ⟨c, id, a, k, rfl, hrd, eh, k8⟩)
  · simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 (no _ (by rw [admits_eq K rfl, need_neg (by simp; scalar_tac)]; rfl))
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, done_eq hrd]
  have ea := admits_eq K eh
  by_cases c19 : 19 = b.length
  swap
  · simp only [if_neg c19, bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 (no _ (by rw [ea, need_neg (by simp; scalar_tac)]; rfl))
  rw [need_pos (by simp; scalar_tac), step_ok] at ea
  simp only [if_pos c19, bind_tc_ok, branch_ok]
  refine spec_bind (pool_spec h id) fun r hr => ?_
  rcases hr.cases with ⟨n, _, rfl, en, rfl⟩ | ⟨w, rfl, en⟩
  swap
  · simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 (no _ (by rw [ea, en]; rfl))
  rw [en, step_ok] at ea
  obtain ⟨hn, eid⟩ := Keeper.pool_ok en
  simp only [bind_tc_ok, branch_ok, lift]
  have blk := consts.2.2.2.2.1
  step as ⟨stop, estop⟩
  have estop : stop.val = a.val + k.val := by simpa using estop
  refine spec_bind (Pₘ := fun y => y.1 = x ∧ (y.2 = true ↔ 1 ≤ k.val ∧ k.val ≤ 64 ∧ a.val + k.val ≤ K.pools[n.val]!.J)) ?_ ?_
  · split
    · split
      · refine spec_bind (pools_index h n hn) fun p ⟨hp, _⟩ => (spec_ok _).2 ⟨rfl, ?_⟩
        have := hp.attempts.1
        simp only [decide_eq_true_eq]
        constructor <;> intro <;> scalar_tac
      · exact (spec_ok _).2 ⟨rfl, by simp; scalar_tac⟩
    · exact (spec_ok _).2 ⟨rfl, by simp; scalar_tac⟩
  rintro ⟨x', fits⟩ ⟨hx', hfits⟩
  obtain rfl : x = x' := hx'.symm
  simp only [uncurry_apply_pair]
  dsimp only at hfits
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (no _ (by rw [ea, need_neg fun u => c (hfits.2 ⟨u.1, u.2.1, u.2.2.2.1⟩)]; rfl))
  obtain ⟨k1, k64, kJ⟩ := hfits.1 ‹_›
  refine spec_bind (pools_index h n hn) fun p ⟨hp, _⟩ => ?_
  have ⟨_, en', _, J⟩ := hp.attempts
  split
  · exact (spec_ok _).2 (no _ (by rw [ea, need_neg fun u => by scalar_tac]; rfl))
  refine spec_bind (room_for_block_spec h k k64) fun room hroom => ?_
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (no _ (by rw [ea, need_neg fun u => c (hroom.2 u.2.2.2.2)]; rfl))
  obtain ⟨r16, rl⟩ := hroom.1 ‹_›
  rw [need_pos ⟨k1, k64, by scalar_tac, kJ, r16, rl⟩] at ea
  replace ea : K.admits (bytes b.val) = .ok n.val := ea
  refine spec_bind (pools_mut h n hn) ?_
  rintro ⟨p1, back⟩ ⟨hp1, pi, hback⟩
  simp only [uncurry_apply_pair]
  generalize hy : ({ K.pools[n.val]! with next := a.val + k.val } : Pool) = y
  have hp2 : IsPool K.s.g.τ { p1 with next := UScalar.cast .U16 stop } y := hy ▸
    { hp1 with attempts := ⟨hp1.attempts.1, by rw [cast16 stop (by omega), estop], kJ, J⟩ }
  have yi : y.i = K.s.i := hy ▸ pi
  have moved := h.setPool n.val hp2 yi (hback _)
  have hn' : n.val < (K.pools.set n.val y).length := by simpa using hn
  have ey : y = (K.pools.set n.val y)[n.val]! := by rw [get_set _ _ _ _ hn, if_pos rfl]
  have yid : y.id = bytes id.val := hy ▸ eid
  rw [commit_ok ea eh hy rfl]
  refine spec_bind (committed_spec hX moved n hn' a k ⟨k1, k64, by omega⟩ ey rfl) fun r hr => ?_
  dsimp only at hr
  revert hr
  generalize φ.F (K.s.key K.s.i) TAG 0 (φ.H K.s.g.τ.form "token" [K.s.g.gid, y.pid, le 2 a.val, le 2 k.val, le 2 K.s.i]) 48 = sd
  generalize commitment φ K.s.g y.pid a.val k.val K.s.i sd = cp
  obtain ⟨cm, pads⟩ := cp
  cases pads with
  | none =>
    rintro rfl
    simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, moved⟩
  | some pads =>
  dsimp only
  cases (List.range k.val).mapM fun m => attempt φ K.s.g y (a.val + m) pads[m]! with
  | none =>
    rintro rfl
    simp only [bind_tc_ok, branch_ok]
    exact spec_bind (forget_spec moved id) fun x' hx' => (spec_ok _).2 ⟨rfl, hx'⟩
  | some z =>
  rintro ⟨u, out, rfl, lo, hu, eo⟩
  rw [yid] at hu
  simp only [bind_tc_ok, branch_ok, uncurry_apply_pair, form_ne, h.s.group.terms.form, form_three]
  refine spec_bind (pools_index moved n hn') fun p3 ⟨hp3, _⟩ => ?_
  dsimp only at hp3
  rw [← ey] at hp3
  refine spec_bind (Pₘ := fun w => bytes w.val = cm ++ z.flatMap (·.2) ++ if K.s.g.τ.form = .three then [] else
      xor (linkPad φ K.s y K.s.i) (y.links.head!.H φ "link" [le 2 y.mate] 32)) ?_ ?_
  swap
  · intro out1 k2
    have := h.blocks.1.length_eq
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 hv2 => (spec_ok _).2 ⟨k2, ?_⟩
    exact moved.pushBlock hu r16 rl hv2
  by_cases c3 : K.s.g.τ.form ≠ .three
  swap
  · rw [if_neg (by simpa using c3), if_pos (not_not.1 c3)]
    exact (spec_ok _).2 (by rw [eo, List.append_nil])
  rw [if_pos (by simpa using c3), if_neg c3]
  refine spec_bind (link_pad_spec hX h.s hp3 c3 _) fun key hkey => spec_bind (mate_spec hp3 c3) fun mate ⟨hmate, _⟩ => ?_
  simp only [full, full_mut, bind_tc_ok, uncurry_apply_pair]
  have ll : y.links.length = 1 := by rw [hp3.links.2.1, if_neg c3]
  refine spec_bind (vec_at _ _ (by rw [hp3.links.1.length_eq, ll]; decide)) fun l hl => ?_
  have hl' : IsLink l y.links.head! := by rw [show y.links.head! = y.links[0]! by cases y.links <;> rfl]; exact rel_get hp3.links.1 hl
  refine spec_bind (stream_lit hX hl' "link") fun f0 g0 => spec_bind (word_spec hX g0 _) fun f1 g1 =>
    spec_bind (secret_spec hX g1 _) fun w hw => spec_bind (xor_spec _ _ (by simp)) fun s ⟨ls, es⟩ => ?_
  have es' : (key.from_slice s).to_slice.val = s.val := by rw [to_slice_val, Array.from_slice_val _ _ (by simpa using ls)]
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun out2 ho2 => ?_
  rw [ho2, bytes_append, eo, es', es, to_slice_val, to_slice_val, hkey, hw, hmate, h.s.party.1]; rfl
end Refine.Ogive
