import Refine.Ogive.Proof.Making.Head
import Refine.Ogive.Proof.Circuit
/-! # Toss, Open, Derive and the messages of the layers -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
attribute [local irreducible] Row.program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Making} {m : Making} {y : signer.Signer} {s : Signer} {u : making.Run} {r : Run}

theorem fresh_first (a : Array U8 96#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a ⟨params.SEED⟩ ⦃ v => bytes v.val = (bytes a.val).take 48 ⦄ := by
  have := seed_eq
  step as ⟨v, e, _⟩
  rw [e, this, ← bytes_take]; simp
theorem fresh_second (a : Array U8 96#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a ⟨params.SEED⟩ ⦃ v => bytes v.val = (bytes a.val).drop 48 ⦄ := by
  have := seed_eq
  step as ⟨v, e, _⟩
  rw [e, this, ← bytes_drop]; simp
omit X in
theorem zeros48 : bytes (Array.repeat 48#usize 0#u8).to_slice.val = zeros 48 := by rw [← bytes_zeros]; rfl
omit X in
theorem range_bytes (b : Slice U8) (i j : Usize) {a n : ℕ} (hi : i.val = a) (hj : j.val = a + n) (h : a + n ≤ b.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨i, j⟩ ⦃ v => bytes v.val = part (bytes b.val) a n ⦄ := by
  step as ⟨v, e, _⟩
  rw [e, slice_part, bytes_part, hi, hj, Nat.add_sub_cancel_left]
omit X in
theorem to_bytes (b : Slice U8) (j : Usize) {n : ℕ} (hj : j.val = n) (h : n ≤ b.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b ⟨j⟩ ⦃ v =>
      bytes v.val = (bytes b.val).take n ∧ v.length = n ⦄ := by
  step as ⟨v, e, l⟩
  exact ⟨by rw [e, ← bytes_take, hj]; simp, by omega⟩
omit X in
theorem from_bytes (b : Slice U8) (j : Usize) {n : ℕ} (hj : j.val = n) (h : n ≤ b.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨j⟩ ⦃ v =>
      bytes v.val = (bytes b.val).drop n ∧ v.length = b.length - n ⦄ := by
  step as ⟨v, e, l⟩
  exact ⟨by rw [e, ← bytes_drop, hj], by omega⟩

variable (hX : Computes φ)
include hX
theorem digests_spec {o : Order} {z : making.Order} (h : IsOrder z o) (i : U16) (a b : Slice U8) {β : Type}
    {g : alloc.vec.Vec U8 → Result β} {post : β → Prop}
    (k : ∀ v, Same v (o.digest φ i.val 0 (bytes a.val) ++ o.digest φ i.val 1 (bytes b.val)) → g v ⦃ post ⦄) :
    (making.Order.digest z i 0#u8 a >>= fun a1 => making.Order.digest z i 1#u8 b >>= fun a2 =>
      pack.join a1.to_slice a2.to_slice >>= g) ⦃ post ⦄ := by
  have := usize_big
  refine spec_bind (order_digest_spec hX h _ _ _) fun c ec => spec_bind (order_digest_spec hX h _ _ _) fun d ed =>
    spec_bind (join_spec _ _ (by simp; omega)) fun v e => k v ?_
  rw [Same, e, bytes_append, to_slice_val, to_slice_val, ec, ed]; rfl
theorem toss_spec (h : IsSigner y s) (b : Slice U8) (fresh : Array U8 96#usize) :
    making.Signer.toss y b fresh ⦃ v => Gave (Sends IsMaking) v (s.toss φ (bytes b.val) (bytes fresh.val)) ⦄ := by
  have ht := h.group.terms
  unfold making.Signer.toss Signer.toss
  refine spec_bind (order_read_spec _ b) fun o ho => ?_
  rw [ht.form] at ho
  have hr (o) (e : Order.read s.g.τ.form (bytes b.val) = .ok o) : o.form = s.g.τ.form ∧ (o.form ≠ .three → o.kits = 0) := by
    unfold Order.read at e
    by_cases c : (bytes b.val).length = if s.g.τ.form = .three then 70 else 68
    · rw [need_pos c] at e; cases e; exact ⟨rfl, fun k => if_neg k⟩
    · rw [need_neg c] at e; cases e
  rcases ho.cases with ⟨z, o, rfl, eo, ho⟩ | ⟨e, rfl, eo⟩
  swap
  · simp only [eo, branch_err, bind_tc_ok, residual_err, spec_ok, step_err, gave_err]
  replace hr := hr o eo
  simp only [eo, branch_ok, bind_tc_ok, step_ok, name_ne, ho.gid, h.group.names.2.1]
  by_cases c1 : o.gid = s.g.gid
  swap
  · rw [if_pos (by simpa using c1), need_neg (by tauto)]; exact (spec_ok _).2 rfl
  rw [if_neg (by simpa using c1)]
  refine spec_bind (order_fits_spec ho ht) fun _ e => ?_
  subst e
  by_cases c2 : o.Fits s.g.τ
  swap
  · rw [if_neg (by simpa using c2), need_neg (by tauto)]; exact (spec_ok _).2 rfl
  rw [if_pos (by simpa using c2)]
  refine spec_bind (has_spec _ _) fun t e => ?_
  rw [ho.set, h.party.1] at e
  by_cases c3 : has o.set s.i
  swap
  · rw [if_neg (by rwa [e]), need_neg (by tauto)]; exact (spec_ok _).2 rfl
  rw [if_pos (e.2 c3), need_pos ⟨c1, c2, c3⟩]
  refine spec_bind (fresh_first _) fun f1 e1 => spec_bind (fresh_second _) fun f2 e2 => ?_
  simp only [form_eq, ht.form, form_three, lift, bind_tc_ok, step_ok]
  have fin (v : alloc.vec.Vec U8) {w : Bytes} (hv : Same v w) : (do
      let list1 ← link.places y.g.terms z.set
      let p ← link.place_of list1.deref y.i
      let fresh1 ← wipe.cut 96#usize fresh.to_slice 0#usize
      ok (core.result.Result.Ok ((⟨z, y.i, list1, p, 1#usize, fresh1, alloc.vec.Vec.new U8, none⟩ : making.Making), v))) ⦃ (q : Res _) => Gave (Sends IsMaking) q
        (.ok (⟨s.g.τ, o, s.i, s.g.τ.places o.set, (s.g.τ.places o.set).idxOf s.i, 1, bytes fresh.val, [], none⟩, w)) ⦄ := by
    refine spec_bind (places_spec ht _) fun l el => ?_
    rw [ho.set] at el
    refine spec_bind (place_of_spec _ _ (by rw [deref_val, el, h.party.1]; exact Terms.mem_places.2 c3)) fun p ep =>
      spec_bind (cut_spec _ _ _ (by simp)) fun f ef => (spec_ok _).2 ⟨⟨?_, .inl rfl⟩, hv⟩
    rw [deref_val, el, h.party.1] at ep
    have k : o.kits ≤ 4096 := by
      by_cases t : o.form = .three
      · exact (c2.2.2.2 t).2.2.2
      · rw [hr.2 t]; omega
    exact ⟨ht.fit, ⟨ho, hr.1, c2, k⟩, h.party.1, ⟨el, rfl, ep.1, ep.1 ▸ ep.2⟩, ⟨rfl, show 1 ≤ 4096 by decide⟩,
      by rw [ef, to_slice_val]; simp [part], ⟨rfl, fun k => absurd k (show ¬ 2 ≤ 1 by decide)⟩⟩
  refine spec_bind (same_spec _ _) fun _ e => ?_
  subst e
  rw [e1, zeros48]
  by_cases c4 : (bytes fresh.val).take 48 = zeros 48
  · rw [if_pos (by simpa using c4), need_neg (by tauto)]; exact (spec_ok _).2 rfl
  rw [if_neg (by simpa using c4)]
  by_cases f : s.g.τ.form = .three
  · simp only [f, decide_true, if_true]
    refine spec_bind (same_spec _ _) fun _ e => ?_
    subst e
    rw [e2, zeros48]
    by_cases c5 : (bytes fresh.val).drop 48 = zeros 48
    · rw [if_pos (by simpa using c5), need_neg (by tauto)]; exact (spec_ok _).2 rfl
    rw [if_neg (by simpa using c5)]
    refine spec_bind (same_spec _ _) fun _ e => ?_
    subst e
    rw [e1, e2]
    by_cases c6 : (bytes fresh.val).take 48 = (bytes fresh.val).drop 48
    · rw [if_pos (by simpa using c6), need_neg (by tauto)]; exact (spec_ok _).2 rfl
    rw [if_neg (by simpa using c6), need_pos ⟨c4, fun _ => ⟨c5, c6⟩⟩]
    obtain ⟨g2, q, d2⟩ := spec_imp_exists (fresh_second fresh)
    simp only [q, bind_tc_ok, bind_assoc_eq]
    refine spec_bind (fresh_first _) fun g1 d1 => digests_spec hX ho y.i g1 g2 fun v hv => fin v ?_
    rwa [d1, d2, h.party.1] at hv
  · simp only [f, decide_false, Bool.false_eq_true, if_false]
    rw [need_pos ⟨c4, fun k => k.elim⟩]
    refine spec_bind (Pₘ := fun v => Same v ((bytes fresh.val).take 48)) ?_ fun v hv => fin v hv
    exact spec_bind (fresh_first _) fun g1 d1 => spec_mono (to_vec_spec _) fun v e => by rw [Same, e, d1]

variable (h : IsHead x m)
include h
theorem making_join_spec (hy : IsSigner y s) (hτ : s.g.τ = m.τ) (f : m.τ.form ≠ .three) (b : Slice U8) :
    making.Making.join x y b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.join φ s (bytes b.val)) ⦄ := by
  have := usize_big; have e48 := seed_eq; have p := h.p_lt; have ep := h.places.2.2.1
  have w : m.τ.width = 4 := by rw [Terms.width, if_neg f]
  unfold making.Making.join Making.join
  step as ⟨n, en⟩
  rw [e48] at en
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = 192 := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l)]
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step as ⟨k, ek⟩
  rw [e48] at ei ek
  refine spec_bind (range_bytes b i k (a := 48 * m.p) (n := 48) (by omega) (by omega) (by omega)) fun a ea =>
    spec_bind (fresh_first _) fun c ec => spec_bind (same_spec _ _) fun _ e => ?_
  subst e
  rw [ea, ec, h.fresh, step_ok]
  by_cases c1 : part (bytes b.val) (48 * m.p) 48 = m.fresh.take 48
  swap
  · rw [if_neg (by simpa using c1), need_neg c1]; exact (spec_ok _).2 rfl
  rw [if_pos (by simpa using c1), need_pos c1]
  simp only [lift, bind_tc_ok, step_ok, step_pure]
  refine spec_bind (order_pid_spec hX h.order.1 _ b) fun pid epid => ?_
  have q : (x.at ^^^ 1#usize).val = m.p ^^^ 1 := by rw [UScalar.val_xor, ep]; rfl
  have q4 : m.p ^^^ 1 < m.τ.width := by rw [w] at p ⊢; exact Nat.xor_lt_two_pow (n := 2) p (by decide)
  refine spec_bind (h.at _ (q ▸ q4)) fun t et => ?_
  rw [q] at et
  refine spec_bind (link_new_spec hX hy t (by rw [et, hτ]; exact (h.member q4).1) pid) fun g hg =>
    spec_bind (pool_spec h pid pid _) fun z hz => spec_bind (scaled_spec hy.holds (hτ ▸ f)) fun v hv => ?_
  step as ⟨sh, esh⟩
  rw [empty_bytes] at epid
  rw [← epid, ← et]
  refine hz.2.2.2 sh z.common z.kits _ _ _ _ (by simpa [alloc.slice.Slice.into_vec] using hg) (by simp [f]) (by simp [Signer.link, hτ])
    (by rw [esh, hz.1]; exact .cons (hv.mono (by decide)) .nil) rfl (fun k => absurd k f) hz.2.1 (hz.2.2.1 ▸ .nil) (by simp)
theorem making_open_spec (f : m.τ.form = .three) (hr : m.round = 1) (b : Slice U8) :
    making.Making.open x b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.open φ (bytes b.val)) ⦄ := by
  have := usize_big; have p := h.p_lt; have ep := h.places.2.2.1; have w := h.three f
  unfold making.Making.open Making.open
  step as ⟨n, en⟩
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = 384 := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l)]
  refine spec_bind (fresh_first _) fun f1 e1 => spec_bind (fresh_second _) fun f2 e2 => ?_
  simp only [lift, bind_tc_ok, step_ok]
  refine digests_spec hX h.order.1 x.i f1 f2 fun v ev => ?_
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step as ⟨k, ek⟩
  refine spec_bind (range_bytes b i k (a := 128 * m.p) (n := 128) (by omega) (by omega) (by omega)) fun a ea =>
    spec_bind (same_spec _ _) fun _ e => ?_
  subst e
  rw [ea, deref_val, show bytes v.val = _ from ev, e1, e2, h.fresh, h.i]
  split
  · rename_i c
    rw [need_pos (by simpa using c)]
    simp only [to_vec_eq, bind_tc_ok, step_ok, step_pure]
    have d : (bytes b.val).length = 384 := by rw [bytes_length]; exact l
    exact next_spec (x := { x with digests := ⟨b⟩ }) (m := { m with digests := bytes b.val }) { h with digests := ⟨rfl, fun _ => d⟩ }
      (by show m.round ≤ 4095; omega) d _ _ _ (by rw [Same, vec_mk_val, e1, h.fresh]) fun z ez hz => ⟨hz, by
        rw [ez]; exact .inr ⟨by show m.round + 1 = 2; omega, f⟩⟩
  · rename_i c
    rw [need_neg (by simpa using c)]; exact (spec_ok _).2 rfl
theorem send_spec (f : m.τ.form = .three) (hd : m.digests.length = 384) (layer : Usize) (hl : m.round = layer.val + 1)
    (h1 : 1 ≤ layer.val ∧ layer.val ≤ m.τ.row.program.layers) (k : IsRun m.τ.row m.order.kits (layer.val - 1) u r) (e : r.last = [[], []]) :
    making.Making.send x u layer ⦃ v => Gave (IsMade IsMaking m.τ) v (.ok (m.send φ r layer.val)) ⦄ := by
  have := usize_big; have er := h.round.1
  have sound := k.wires.1.sound
  have top : m.τ.row.program.layers ≤ 2048 := k.wires.1.row.2.2 ▸ sound.sizes.2.2.2.2.2.2.2.2
  unfold making.Making.send
  step as ⟨i, ei⟩
  refine spec_bind (settle_spec k.wires.1 i ei) fun w hw => spec_bind (terms_spec hw layer (by omega)) fun t et => ?_
  step as ⟨j, ej⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, cheat_eq]
  have lt := (wires_lengths r.wires k.wires.1.count.2.1 layer.val 0 0).1
  have et : bytes (alloc.vec.Vec.deref ⟨t.slice⟩).val = r.wires.terms layer.val := by rw [deref_val]; exact et
  have ll : r.wires.len layer.val ≤ 2 ^ 20 := by
    have := r.wires.program.width_le layer.val; have := sound.sizes.2.2.2.1; have := k.wires.1.count.2.2.2
    exact (Nat.mul_le_mul (show _ ≤ 2048 by omega) (show _ ≤ 512 by omega)).trans (by norm_num)
  refine spec_bind (wires_keep_spec hw layer _ (by omega) (by decide) _ (by rw [Slice.length, ← bytes_length, et, lt])) fun w1 hw1 => ?_
  rw [et] at hw1
  step as ⟨j2, ej2⟩
  have k1 : IsRun m.τ.row m.order.kits (layer.val - 1 + 1) { u with wires := w1 }
    { r with wires := r.wires.keep layer.val 0 (r.wires.terms layer.val) } := { k with wires := ⟨hw1, k.wires.2⟩ }
  refine spec_bind (padded_spec hX k1 _ j2 _ (by decide) (by omega) _) fun p ep => ?_
  rw [et, h.i, show j2.val = m.round + 1 by omega] at ep
  simp only [to_vec_eq, bind_tc_ok]
  step
  step as ⟨o, back, eo, eb⟩
  step as ⟨z, ez⟩
  have ez : owned z.val = [r.hide φ 0 (m.round + 1) m.i (r.wires.terms layer.val), []] := by
    have := k.last.trans e
    rw [ez, eb, eo, show r.hide φ 0 _ _ _ = bytes p.val from ep.1.symm]
    simp only [owned] at this ⊢
    simp [List.map_set, this]
  refine spec_bind (both_spec (x := { u with wires := w1, last := z }) ez (by rw [hide_length, lt]; simp; omega)) fun v hv => ?_
  refine next_spec h (by omega) hd _ _ v hv fun q eq hq => ⟨hq, ?_⟩
  rw [eq]
  refine ⟨f, by show 3 ≤ m.round + 1; omega, by show m.round + 1 ≤ m.τ.row.program.layers + 5; omega, ?_,
    fun g => absurd g (by show m.round + 1 ≠ m.τ.row.program.layers + 4; omega)⟩
  show IsRun m.τ.row m.order.kits (min (m.round + 1 - 2) (m.τ.row.program.layers + 1)) _ _
  rw [show min (m.round + 1 - 2) (m.τ.row.program.layers + 1) = layer.val - 1 + 1 by omega]
  exact { k1 with last := ez }
theorem derive_spec (hy : IsSigner y s) (hτ : s.g.τ = m.τ) (f : m.τ.form = .three) (hr : m.round = 2) (b : Slice U8) :
    making.Making.derive x y b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.derive φ s (bytes b.val)) ⦄ := by
  have := usize_big; have e48 := seed_eq; have p := h.p_lt; have w := h.three f
  have hd := h.digests.2 hr.ge
  have n3 := h.fit.three.1 f
  unfold making.Making.derive Making.derive
  step as ⟨n, en⟩
  rw [e48] at en
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = 144 := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l), step_ok]
  refine opens_spec hX h f hd 0#u8 (by decide) b l ?_
  refine spec_bind (order_pid_spec hX h.order.1 _ b) fun pid epid => spec_bind (party_spec h _ (by decide)) fun i ei =>
    spec_bind (link_new_spec hX hy i (by rw [ei, hτ]; exact (h.party _).1) pid) fun g hg => spec_bind (party_spec h _ (by decide)) fun j ej =>
    spec_bind (link_new_spec hX hy j (by rw [ej, hτ]; exact (h.party _).1) pid) fun g' hg' => ?_
  rw [deref_val, show bytes x.digests.val = m.digests from h.digests.1] at epid
  rw [ei, epid] at hg
  rw [ej, epid] at hg'
  simp only [lift, bind_tc_ok, wiped_new, step_pure]
  have links : List.Forall₂ IsLink (alloc.slice.Slice.into_vec (Array.make 2#usize [g, g']).to_slice).val
      [s.link φ (m.party 0) (m.order.pid φ m.digests (bytes b.val)), s.link φ (m.party 1) (m.order.pid φ m.digests (bytes b.val))] := by
    simpa [alloc.slice.Slice.into_vec] using And.intro hg hg'
  have fits := h.order.2.2.1
  have c3 := fits.2.2.2 (h.order.2.1.trans f)
  have eK : (core.convert.num.FromUsizeU16.from x.order.kits).val = m.order.kits := by rw [← h.order.1.kits]; simp
  have k16 : 16 ≤ m.order.kits := (Nat.le_of_dvd fits.2.1 c3.1).trans c3.2.2.1
  refine spec_bind (program_new_spec hy.group.terms.row (hτ ▸ n3)) fun c hc => spec_bind (wires_new_spec hX hy.group.terms.row.1 (hτ ▸ n3) hc
    x.at _ (by rw [h.places.2.2.1]; omega) (by rw [eK]; exact ⟨c3.2.1, k16, c3.2.2.2⟩) _ (by rw [deref_val]; exact links) rfl) fun W hW => ?_
  rw [eK, h.places.2.2.1, hτ] at hW
  rw [hτ]
  refine send_spec hX h f hd 1#usize hr ⟨le_rfl, (program_sound h.fit.1 n3).sizes.2.2.2.2.2.2.2.1⟩
    ⟨epid, ⟨links, rfl, by simp [Signer.link, hτ, f]⟩, ⟨hW, rfl⟩, by simp [epid], by simp [owned], ⟨by simp [owned], by simp⟩,
      ⟨by simp [owned], by simp⟩⟩ rfl
end Refine.Ogive.Pooling
