import Refine.MoulinMajorityFull.Proof.KeyShareWrite
open Common MoulinMajority
open _root_.Rust moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games
attribute [local irreducible] pack unpack packT Tables.hashed Tables.imageOf

noncomputable def Code.joined (x y : Vals) : Vals := cut (2944, 1280) fun i => ((x i).1, (y i).2)
theorem Code.joined_p (x y : Vals) : pack [(false, 2944)] (joined x y) = pack [(false, 2944)] x :=
  Byte.pack_congr _ _ _ (fun i hi => by have : i < 2944 := hi; simp [joined, cut, this]) fun i hi => absurd hi (Nat.not_lt_zero _)
theorem Code.joined_q (x y : Vals) : pack [(true, 1280)] (joined x y) = pack [(true, 1280)] y :=
  Byte.pack_congr _ _ _ (fun i hi => absurd hi (Nat.not_lt_zero _)) fun i hi => by have : i < 1280 := hi; simp [joined, cut, this]
theorem Code.joined_cut (x y : Vals) : cut (2944, 1280) (joined x y) = joined x y := by
  funext i; simp only [joined, cut]; split <;> split <;> rfl
theorem Code.back_p {b : Slice U8} {x} (h : bytes b.val = pack [(false, 2944)] x) :
    read_back field.Fp.Insts.Moulin_majority_fullFieldScalar b ⦃ r => HoldsP (alloc.vec.Vec.val r) 2944 x ⦄ := by
  simp only [read_back, secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  exact spec_bind (Out.into_p h (by decide)) fun r hr => (spec_ok _).2 hr
theorem Code.back_q {b : Slice U8} {x} (h : bytes b.val = pack [(true, 1280)] x) :
    read_back field.Fq.Insts.Moulin_majority_fullFieldScalar b ⦃ r => HoldsQ (alloc.vec.Vec.val r) 1280 x ⦄ := by
  simp only [read_back, secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  exact spec_bind (Out.into_q h (by decide)) fun r hr => (spec_ok _).2 hr
theorem Code.own_place {o : Bytes} {n s : ℕ} (h1 : 1 ≤ s) (hn : s ≤ n) (lo : o.length = 64 * (n - 1)) :
    let k := o.take (64 * (s - 1)) ++ List.replicate 64 0 ++ o.drop (64 * (s - 1))
    k.length = 64 * n ∧ (k.drop (64 * (s - 1))).take 64 = .replicate 64 0 ∧ k.take (64 * (s - 1)) ++ k.drop (64 * s) = o := by
  have lt : (o.take (64 * (s - 1))).length = 64 * (s - 1) := by rw [List.length_take]; omega
  refine ⟨by simp only [List.length_append, lt, List.length_replicate, List.length_drop]; omega, ?_, ?_⟩
  · rw [List.append_assoc, List.drop_left' lt, List.take_left' (by simp)]
  · rw [List.drop_left' (by rw [List.length_append, lt, List.length_replicate]; omega), List.append_assoc, List.take_left' lt,
      List.take_append_drop]

theorem Code.spec_ite {α : Type} {c : Prop} [Decidable c] {x y : Result α} {post : α → Prop} (h1 : c → x ⦃ post ⦄)
    (h2 : ¬ c → y ⦃ post ⦄) : (if c then x else y) ⦃ post ⦄ := by split <;> simp only [*, not_false_eq_true]

variable [X : MoulinMajority.Rust.Ext]
theorem keyShare_read_spec (a : Array U8 64#usize) (b : Slice U8) :
    KeyShare.read a b ⦃ o => Option.Rel (KeyShareIs X.toTables) o (savedIn X.toTables (bytes a.val) (bytes b.val)) ⦄ := by
  have fail : (∀ r : Saved, r.Fits → r.called = bytes a.val → r.bytes X.toTables ≠ bytes b.val) → (ok none : Result (Option KeyShare)) ⦃ o =>
      Option.Rel (KeyShareIs X.toTables) o (savedIn X.toTables (bytes a.val) (bytes b.val)) ⦄ := fun h => (spec_ok _).2 (by
    rw [show savedIn X.toTables (bytes a.val) (bytes b.val) = none from theOne_eq_none.2 fun r x => h r x.1 x.2.2.1 x.2.2.2]; exact .none)
  have split3 := fun (r : Saved) (e : r.bytes X.toTables = bytes b.val) =>
    (show encode _ = bytes b.val from e) ▸ closing_split (r.parts X.toTables) (hashed_length ..)
  have len : ∀ {s : Slice U8} {y : Bytes}, bytes s.val = y → s.val.length = y.length := fun e => by rw [← e, bytes_length]
  have := pair_key_val
  have := Code.usize_big
  unfold KeyShare.read
  dsimp only
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · exact fail fun r _ _ e => by have := (split3 r e).1; ((try simp only [Code.nums] at *) <;> omega)
  have h67 : 67 ≤ b.val.length := by ((try simp only [Code.nums] at *) <;> omega)
  step as ⟨j, hj⟩
  step as ⟨last, hlast, llast⟩
  step as ⟨i, hi⟩
  step as ⟨s, hs, _⟩
  refine spec_bind (closing_spec a s) fun c hc => ?_
  simp only [Std.lift, bind_tc_ok]
  rw [hs, List.slice_zero_j, bytes_take, show i.val = (bytes b.val).length - 67 by ((try simp only [Code.nums] at *) <;> omega)] at hc
  have elast : bytes last.val = (bytes b.val).drop ((bytes b.val).length - 64) := by
    rw [hlast, bytes_drop, show j.val = (bytes b.val).length - 64 by ((try simp only [Code.nums] at *) <;> omega)]
  have l64 : last.val.length = 64 := by rw [len elast, List.length_drop]; ((try simp only [Code.nums] at *) <;> omega)
  refine spec_bind (Out.same_spec _ _) fun ok hok => ?_
  rw [Code.to_slice_val, hc, elast] at hok
  refine spec_ite (fun _ => ?_) fun _ => ?_
  swap
  · next no => exact fail fun r _ hr e => no (hok.2 (by rw [(split3 r e).2.1, (split3 r e).2.2, hr]))
  next yes =>
  refine spec_bind (parts_of_spec b) fun o ho => ?_
  rcases o with _ | l <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · refine fail fun r h _ e => ho _ (Saved.short h (hashed_length ..)) ⟨_, _, ?_, h.committee.most, ?_, Saved.parts_lengths h (hashed_length ..)⟩ e
    · have := h.committee.three; have := h.committee.le; omega
    · exact h.origin.imp (fun e => by rw [e]; rfl) id
  obtain ⟨p, hp, hsh, ⟨n, w, n2, n128, hw, hl⟩, he⟩ := ho
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11,
      p = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] ++ [p11] := by
    match p, (show p.length = 12 by rw [← List.length_map List.length, hl]; rfl) with
    | [_, _, _, _, _, _, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  have fail' : (∀ r : Saved, r.Fits → r.called = bytes a.val → p0 = version ∧ p1 = r.called ∧ p2 = r.committee ∧ p3 = MoulinMajority.le 1 r.party ∧
      p4 = List.ofFn r.rho ∧ p5 = packT r.t ∧ p6 = X.imageOf r.rho r.t ∧ p7 = r.origin ∧ p8 = pack [(false, 2944)] r.share ∧
      p9 = pack [(true, 1280)] r.share ∧ p10 = r.others → False) → (Result.ok none : Result (Option KeyShare)) ⦃ o =>
      Option.Rel (KeyShareIs X.toTables) o (savedIn X.toTables (bytes a.val) (bytes b.val)) ⦄ := fun k => fail fun r h hr e => k r h hr (by
    have := (List.append_inj' (encode_inj hsh (Saved.short h (hashed_length ..)) (he.trans e.symm))
      (List.length_singleton.trans List.length_singleton.symm)).1
    simpa only [Saved.parts, List.cons.injEq, and_true] using this)
  simp only [lengths, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq] at hl
  obtain ⟨-, -, -, l3, -, -, -, l7, -, -, l10, l11, -⟩ := hl
  refine vec_part_bind hp _ (by simp) fun s0 (e0 : _ = p0) => ?_
  rw [shared_ne, bind_tc_ok, vb_version, e0]
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · next ne => exact fail' fun r _ _ k => of_decide_eq_true ne k.1
  next v0 =>
  refine vec_part_bind hp _ (by simp) fun s2 (e2 : _ = p2) => spec_bind (committee_read_spec s2) fun o ho => ?_
  rw [e2] at ho
  rcases o with _ | ro <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail' fun r h _ k => by rw [if_pos (k.2.2.1 ▸ h.committee)] at ho; cases ho
  have fits : CommitteeFits p2 := by by_contra c; rw [if_neg c] at ho; cases ho
  have ero : bytes ro.val = p2 := by rw [if_pos fits] at ho; rw [← e2]; exact congrArg bytes (Option.some.inj ho)
  refine vec_part_bind hp _ (by simp) fun s3 (e3 : _ = p3) => ?_
  obtain ⟨seat, es⟩ := List.length_eq_one_iff.1 ((len e3).trans l3)
  step as ⟨seat', es'⟩
  obtain rfl : seat' = seat := by simp [es', es]
  have e3' : p3 = MoulinMajority.le 1 seat'.val := by rw [← e3, es, le_byte]; rfl
  refine vec_part_bind hp _ (by simp) fun s8 (e8 : _ = p8) => vec_part_bind hp _ (by simp) fun s9 (e9 : _ = p9) => ?_
  refine vec_part_bind hp _ (by simp) fun s10 (e10 : _ = p10) => vec_part_bind hp _ (by simp) fun s1 (e1 : _ = p1) => ?_
  have whole : ∀ x : Array U8 64#usize, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) x () =
    .ok x.to_slice := fun _ => rfl
  rw [whole, bind_tc_ok, Code.slice_eq, bind_tc_ok, Code.to_slice_val, e1]
  refine spec_ite (fun _ => ?_) fun _ => ?_
  swap
  · next no => exact fail' fun r _ hr k => no (decide_eq_true (k.2.1.trans hr))
  next named =>
  refine spec_bind (committee_n_spec (ero ▸ fits)) fun m hm => ?_
  rw [ero] at hm
  have := fits.three; have := fits.le; have := fits.most
  step as ⟨m1, hm1⟩
  step as ⟨m2, hm2⟩
  rw [pair_key_val] at hm2
  refine spec_ite (fun _ => ?_) fun _ => ?_
  swap
  · next no => exact fail' fun r h _ k => no (by
      have := Saved.others_length h
      rw [← k.2.2.1, ← k.2.2.2.2.2.2.2.2.2.2, ← e10] at this
      ((try simp only [Code.nums] at *) <;> omega))
  have l10' : p10.length = 64 * (committeeSize p2 - 1) := by rw [← e10]; ((try simp only [Code.nums] at *) <;> omega)
  refine spec_bind (committee_holds_spec (ero ▸ fits) _) fun c hc => ?_
  simp only [Code.to_slice_val, Array.make, Array.from_val, List.mem_singleton, forall_eq, ero] at hc
  refine spec_ite (fun _ => ?_) fun _ => ?_
  swap
  · next no => exact fail' fun r h _ k => no (hc.2 (by
      have e := congrArg (fun l : Bytes => (l.getD 0 0).val) (e3'.symm.trans k.2.2.2.1)
      have := h.party; have := h.committee.most; have := (byte seat').isLt
      simp only [le_one, List.getD_cons_zero, Fin.val_ofNat, byte_val] at *
      rw [k.2.2.1]; omega))
  next held =>
  have held := hc.1 held
  have hs : SHARE.val = 2944 := by unfold SHARE; rfl
  refine spec_bind (Out.of_p _) fun v hv => spec_bind (Out.fits_spec (hs ▸ hv) (by decide) _ (by simp [Array.make]) s8) fun c hc => ?_
  refine spec_ite (fun _ => ?_) fun _ => ?_
  swap
  · next no => exact fail' fun r _ _ k => no (hc.2 ⟨_, e8.trans k.2.2.2.2.2.2.2.2.1⟩)
  next f8 =>
  obtain ⟨x, hx⟩ := hc.1 f8
  unfold SHARE_Q
  refine spec_bind Out.len_l fun k hk => spec_bind (Out.of_q _) fun v hv => ?_
  refine spec_bind (Out.fits_spec (hk ▸ hv) (by decide) _ (by simp [Array.make]) s9) fun c hc => ?_
  refine spec_ite (fun _ => ?_) fun _ => ?_
  swap
  · next no => exact fail' fun r _ _ k => no (hc.2 ⟨_, e9.trans k.2.2.2.2.2.2.2.2.2.1⟩)
  next f9 =>
  obtain ⟨y, hy⟩ := hc.1 f9
  refine vec_part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => vec_part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => ?_
  refine spec_bind (read_key_spec s4 s5) fun o hk => ?_
  rw [e4, e5] at hk
  rcases o with _ | key <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail' fun r _ _ k => hk _ _ k.2.2.2.2.1 k.2.2.2.2.2.1
  obtain ⟨rho, T, erho, eT, hk⟩ := hk
  refine spec_bind (image_spec hk) fun im him => ?_
  rw [whole, bind_tc_ok]
  refine vec_part_bind hp _ (by simp) fun s6 (e6 : _ = p6) => ?_
  rw [shared_ne, bind_tc_ok, Code.to_slice_val, him, e6]
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · next ne => exact fail' fun r _ _ k => of_decide_eq_true ne (by
      rw [k.2.2.2.2.2.2.1, List.ofFn_injective (erho.symm.trans k.2.2.2.2.1), packT_inj (eT.symm.trans k.2.2.2.2.2.1)])
  next v6 =>
  refine spec_bind (with_own_spec s10 seat' held.1 (by rw [len e10]; omega) (by rw [len e10]; omega)) fun keys hkeys => ?_
  rw [e10] at hkeys
  refine spec_bind (back_p (hx.trans (joined_p x y).symm)) fun sp hsp => spec_bind (back_q (hy.trans (joined_q x y).symm)) fun sq hsq => ?_
  refine vec_part_bind hp _ (by simp) fun s7 (e7 : _ = p7) => ?_
  step as ⟨origin, eo⟩
  simp only [alloc.sync.Arc.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  obtain ⟨k1, k2, k3⟩ := own_place held.1 held.2 l10'
  rw [← hkeys] at k1 k2 k3
  let r : Saved := ⟨bytes a.val, p2, seat'.val, rho, T, p7, joined x y, bytes (alloc.vec.Vec.val keys)⟩
  have rf : r.Fits := ⟨by simp [r], fits, held, hw.imp (fun e => List.length_eq_zero_iff.1 (l7.trans e)) l7.trans, k1⟩
  have rp : r.parts X.toTables = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] := by
    simp only [Saved.parts, r, Saved.others, k3, joined_p, joined_q, List.cons.injEq, and_true, true_and]
    exact ⟨Eq.symm (by simpa using v0), (of_decide_eq_true named).symm, e3'.symm, erho.symm, eT.symm, by simpa using v6,
      hx.symm.trans e8, hy.symm.trans e9⟩
  have rb : r.bytes X.toTables = bytes b.val := by
    have c := closing_split [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] l11
    rw [he] at c
    have := hok.1 yes
    rw [c.2.1, c.2.2] at this
    rw [Saved.bytes, rp, ← he, this]
  have is : KeyShareIs X.toTables ⟨a, ro, seat', key, origin, sp, sq, ⟨keys⟩⟩ r :=
    ⟨rfl, ero, rfl, hk, (congrArg bytes eo).trans e7, hsp, hsq, rfl⟩
  refine spec_bind (keyShare_write_spec is rf) fun g hg => ?_
  rw [rb] at hg
  have lg : (alloc.vec.Vec.val g).length = b.val.length := by rw [← bytes_length, hg, bytes_length]
  step as ⟨u, hu⟩
  step as ⟨z, hz, _⟩
  refine spec_bind (Out.same_spec _ _) fun c hc => ?_
  rw [if_pos (hc.2 (by rw [hz, bytes_drop, hg, elast]; congr 1; ((try simp only [Code.nums] at *) <;> omega))),
    savedIn_eq_some.2 ⟨rf, ⟨k2, joined_cut x y⟩, rfl, rb⟩]
  exact (spec_ok _).2 (.some is)
end Refine.MoulinMajorityFull
