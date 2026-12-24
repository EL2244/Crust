import Refine.RimeStamped.Proof.Share
import Refine.RimeStamped.Proof.GroupBytes
import Refine.RimeStamped.Abs
import Refine.Mldsa.Proof.Verify
import Refine.Rime87.Proof.GroupNew
/-! # group.rs: the group of public values -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
export MaskedForm.Tie (valueAt read_images_spec sum_images_spec high1 split_spec bitPack_at)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {row : params.Row}

/-! ## Reading -/
theorem read_ids_spec (hr : IsRow row ρ) (r : pack.Reader) (b : Slice U8) (n : U16) (hn : n.val = ρ.n) (h : r.at.val ≤ b.length) :
    group.read_ids r b row n ⦃ res r' => r'.refusal = r.refusal ∧
      if r.at.val + (idsLens φ κ).sum ≤ b.length then r'.at.val = r.at.val + (idsLens φ κ).sum ∧
        ∃ v, res = .Ok v ∧ owned v.val = cuts (idsLens φ κ) ((bytes b.val).drop r.at.val)
      else res = .Err .Malformed ⦄ := by
  have := big; have := hr.sizes
  have ll : (idsLens φ κ).length = ρ.n := by simp [idsLens]
  unfold group.read_ids group.read_ids_loop
  step as ⟨e, he⟩
  refine spec_bind (span_loop steps16 _ (fun k (x : pack.Reader × alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
      x.1.refusal = r.refusal ∧ if x.2.2 then x.1.at.val = r.at.val + ((idsLens φ κ).take (k - 1)).sum ∧ x.1.at.val ≤ b.length ∧
        owned x.2.1.val = cuts ((idsLens φ κ).take (k - 1)) ((bytes b.val).drop r.at.val) ∧ x.2.1.val.length = k - 1
      else ¬ r.at.val + (idsLens φ κ).sum ≤ b.length)
    (fun x => x.1.refusal = r.refusal ∧ if x.2.2 then x.1.at.val = r.at.val + (idsLens φ κ).sum ∧ x.1.at.val ≤ b.length ∧
        owned x.2.1.val = cuts (idsLens φ κ) ((bytes b.val).drop r.at.val) else ¬ r.at.val + (idsLens φ κ).sum ≤ b.length)
    _ _ _ ⟨rfl, by simpa [owned, cuts] using h⟩ ?_ ?_) ?_
  · rintro i it it' ⟨q, ids, fine⟩ h0 hi e ⟨h1, h2⟩
    unfold group.read_ids_loop.body
    simp only [e, bind_tc_ok]
    cases fine with
    | false => exact (spec_ok _).2 (.inl ⟨_, rfl, h1, h2⟩)
    | true =>
      obtain ⟨h2, h3, h4, h5⟩ := h2
      dsimp only at h1 h2 h3 h4 h5
      have h0 : 1 ≤ i.val := h0
      have hk : i.val - 1 < (idsLens φ κ).length := by omega
      have hk' : i.val - 1 < ρ.n := by omega
      have e' : (idsLens φ κ).take (i.val + 1 - 1) = (idsLens φ κ).take (i.val - 1) ++ [idsLen (φ := φ) (κ := κ) ⟨i.val - 1, hk'⟩] := by
        rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.take_succ_eq_append_getElem hk]; simp [idsLens, parties]
      have le : ((idsLens φ κ).take (i.val + 1 - 1)).sum ≤ (idsLens φ κ).sum := (List.take_sublist ..).sum_le_sum (by simp)
      simp only [if_true]
      refine spec_bind (ids_len_row hr (φ := φ) (κ := κ) (i := ⟨i.val - 1, hk'⟩) (show i.val = i.val - 1 + 1 by omega)) fun m hm =>
        spec_bind (reader_take_spec q b m h3) ?_
      rintro ⟨res, q'⟩ ⟨k1, k2⟩
      rw [e', List.sum_append, List.sum_singleton, ← hm] at le
      split at k2
      · obtain ⟨⟨x, rfl, hx⟩, k2⟩ := k2
        step as ⟨ids', hids⟩
        refine .inl ⟨_, rfl, k1.trans h1, ?_⟩
        rw [if_pos rfl, e', List.sum_append, List.sum_singleton, cuts_concat, ← hm, ← h4, List.drop_drop, ← h2, hids]
        exact ⟨by dsimp only; omega, by dsimp only; omega, by simp [owned, hx, bytes_take, bytes_drop], by simp; omega⟩
      · obtain ⟨rfl, -⟩ := k2
        exact (spec_ok _).2 (.inl ⟨_, rfl, k1.trans h1, fun x => by omega⟩)
  · rintro it it' ⟨q, ids, fine⟩ e ⟨h1, h2⟩
    unfold group.read_ids_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    rw [List.take_of_length_le (by simp; omega)] at h2
    cases fine with
    | false => exact h2
    | true => exact ⟨h2.1, h2.2.1, h2.2.2.1⟩
  · rintro ⟨q, ids, fine⟩ ⟨h1, h2⟩
    cases fine with
    | false => exact (spec_ok _).2 ⟨h1, by rw [if_neg h2]⟩
    | true =>
      obtain ⟨h2, h3, h4⟩ := h2
      exact (spec_ok _).2 ⟨h1, by rw [if_pos (h2 ▸ h3)]; exact ⟨h2, ids, rfl, h4⟩⟩
/-- What read_published gives for the public values P. -/
structure IsPublished (x : group.Published) (P : Public (G φ κ)) : Prop where
  (rho : key x.rho = P.rho) (sid : dig x.sid = P.sid) (ids : owned x.ids.val = (parties _).map (idsOf P))
  (images : List.Forall₂ (fun v C => IsVq 8 v.val (P.img C)) x.images.val (pieceSets _))
theorem read_published_spec (hr : IsRow row ρ) (b : Slice U8) : group.read_published row b ⦃ r => if Decodes φ κ (bytes b.val) then
    ∃ x, r = .Ok x ∧ ∀ P : Public (G φ κ), (∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) → bytes b.val = publicBytes (wire φ κ) P →
      IsPublished x P else r = .Err .Malformed ⦄ := by
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  have stop {β : Type} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res group.Published)}
      {Q : Res group.Published → Prop} (hf : f (.Break (.Err .Malformed)) = ok (.Err .Malformed)) (c : ¬ Decodes φ κ (bytes b.val)) :
      (core.result.Result.Insts.CoreOpsTry.branch (.Err .Malformed) >>= f) ⦃ r => if Decodes φ κ (bytes b.val) then Q r else r = .Err .Malformed ⦄ :=
    try_err _ _ (by rw [hf]; exact (spec_ok _).2 (by rw [if_neg c]))
  have dl (c : Decodes φ κ (bytes b.val)) : b.length = 96 + (idsLens φ κ).sum + 5888 * count φ κ := lb ▸ c.1
  have := pieceSets_le (G := G φ κ) hr.sizes.2.2
  unfold group.read_published
  refine spec_bind (reader_new_spec _) fun r ⟨h0, h1⟩ => spec_bind (reader_array_spec _ r b (by omega)) ?_
  rintro ⟨res, r2⟩ ⟨k1, k2⟩
  rw [h0, h1] at *
  split at k2
  swap
  · obtain ⟨rfl, -⟩ := k2
    exact stop (Sess.residual _) fun c => by have := dl c; simp at *; omega
  obtain ⟨⟨rho, rfl, hrho⟩, k2⟩ := k2
  have k2 : r2.at.val = 32 := k2
  refine try_ok _ _ (spec_bind (reader_array_spec _ r2 b (by simp at *; omega)) ?_)
  rintro ⟨res, r4⟩ ⟨m1, m2⟩
  rw [k1, k2] at *
  split at m2
  swap
  · obtain ⟨rfl, -⟩ := m2
    exact stop (Sess.residual _) fun c => by have := dl c; simp at *; omega
  obtain ⟨⟨sid, rfl, hsid⟩, m2⟩ := m2
  have m2 : r4.at.val = 96 := m2
  refine try_ok _ _ (spec_bind (read_ids_spec (φ := φ) (κ := κ) hr r4 b _ hr.n (by simp at *; omega)) ?_)
  rintro ⟨res, r6⟩ ⟨n1, n2⟩
  rw [m1, m2] at *
  split at n2
  swap
  · subst n2
    exact stop (Sess.residual _) fun c => by have := dl c; omega
  obtain ⟨n2, ids, rfl, hids⟩ := n2
  refine try_ok _ _ (spec_bind (pieces_row (φ := φ) (κ := κ) hr) fun v hv => ?_)
  have lv : (alloc.vec.Vec.len v).val = count φ κ := (vec_len_val v).trans hv.length
  refine spec_bind (read_images_spec r6 b _ _ hr.level.k (by rw [lv, count]; omega) (by omega)) ?_
  rintro ⟨res, r8⟩ ⟨o1, o2⟩
  rw [n1, n2, lv] at *
  split at o2
  swap
  · rename_i c'
    subst o2
    exact stop (Sess.residual _) fun c => c' ⟨(dl c).ge, c.2⟩
  rename_i c'
  obtain ⟨o2, images, rfl, i1, i2⟩ := o2
  refine try_ok _ _ (spec_bind (reader_done_spec r8 b) fun res e => ?_)
  subst e
  rw [o1, o2]
  split
  swap
  · exact stop (Sess.residual _) fun c => ‹¬ _› (dl c).symm
  refine try_ok _ _ ((spec_ok _).2 ?_)
  rw [if_pos ⟨lb.trans (Eq.symm ‹_›), c'.2⟩]
  refine ⟨_, rfl, fun P hP e => ?_⟩
  obtain ⟨-, p1, p2, p3, p4⟩ := public_parts hP e
  refine ⟨key_of (by rw [hrho, bytes_take, ← p1]; rfl), dig_of (by rw [hsid, bytes_take, bytes_drop, ← p2]; rfl), hids.trans p3,
    List.forall₂_iff_get.2 ⟨i1, fun m m1 m2 => ?_⟩⟩
  have := i2 m m2
  rw [getElem!_pos _ m m1] at this
  exact ⟨this.1, this.2.1, this.2.2.trans (funext fun i => (congrArg Nat.cast (p4 m m2 i)).trans (ZMod.natCast_zmod_val _))⟩

/-! ## The key and the tables -/
def low1 (x : Fq) : ℤ := low (fun _ : Fin (8 * 256) => x) 0
theorem split_poly_spec (p : Poly) (h : In1 0 q p) :
    group.split_poly p ⦃ x => ∀ k < 256, co1 x.1 k = high1 (co1 p k) ∧ co1 x.2 k = low1 (co1 p k) ⦄ := by
  unfold group.split_poly group.split_poly_loop
  refine index_loop _ (fun m (x : Poly × Poly) => ∀ k < m, co1 x.1 k = high1 (co1 p k) ∧ co1 x.2 k = low1 (co1 p k))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' ⟨x, y⟩ hm e hx
    have hm : m.val < 256 := hm
    unfold group.split_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index p m hm) fun u hu => spec_bind (power2round_spec u (hu ▸ h _ hm)) ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    step as ⟨x', hx'⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [hx', hy', co1_set _ _ hm, co1_set _ _ hm]
    split
    · rename_i c; rw [c, co1, ← hu]; exact ⟨ha, hb⟩
    · exact hx k (by omega)
  · rintro it it' ⟨x, y⟩ e hx
    unfold group.split_poly_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
variable [X : rime.Ext] (hX : Computes φ O)
include hX
omit hX X in
theorem place_tables_spec (hr : IsRow row ρ) (n : Usize) (hn : n.val = 1) : group.place_tables row n
    ⦃ x => (∃ s, x.1.val = [s] ∧ NonceShape s ρ) ∧ ∃ t, x.2.val = [t] ∧ TrialsAre t ρ.Z ⦄ := by
  have := big
  obtain ⟨y, hy, hv, -⟩ := hr.places
  obtain ⟨-, -, -, -, -, hV, -⟩ := masked_facts ρ hr.mem
  unfold group.place_tables group.place_tables_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec gauss.Shape × alloc.vec.Vec (Array U64 64#usize)) => if m = 0 then x.1.val = [] ∧ x.2.val = []
    else (∃ s, x.1.val = [s] ∧ NonceShape s ρ) ∧ ∃ t, x.2.val = [t] ∧ TrialsAre t ρ.Z) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' ⟨x, z⟩ hm e hx
    have hm : m.val = 0 := by omega
    rw [if_pos hm] at hx
    have one : group.nonce_shape row m ⦃ s => NonceShape s ρ ⦄ := by
      unfold group.nonce_shape
      have hl : m.val < row.places.val.length := by simp [hy, hm]
      step as ⟨p, hp⟩
      obtain rfl : p = y := by simp [hp, hy, hm]
      step as ⟨w, hw⟩
      have := Refine.Gauss.new_spec (w, 1#u64) (p.v, 1#u64) row.level.l row.level.k
      rw [hr.level.l', hr.level.k, hw, hv] at this
      exact this (rows_fit' ρ hr.mem).1
    unfold group.place_tables_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind one fun s hs => ?_
    have l1 : x.val.length = 0 := congrArg List.length hx.1
    have l2 : z.val.length = 0 := congrArg List.length hx.2
    step as ⟨x', hx'⟩
    refine spec_bind (z_row hr m hm) fun w hw => spec_bind (show accept.trials w ⦃ t => TrialsAre t ρ.Z ⦄ from
      have := rows_tame' ρ hr.mem; hw ▸ trials_spec w (by omega) (by omega)) fun t ht => ?_
    step as ⟨z', hz'⟩
    exact ⟨_, rfl, by rw [if_neg (by omega)]; exact ⟨⟨s, by rw [hx', hx.1]; rfl, hs⟩, t, by rw [hz', hx.2]; rfl, ht⟩⟩
  · rintro it it' ⟨x, z⟩ e hx
    unfold group.place_tables_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (by omega)] at hx⟩
omit hX X in
theorem wide_shapes_spec {row : params.Row} (hr : IsRow row ρ) : group.wide_shapes row ⦃ v => ∃ s s', v.val = [s, s'] ∧
    Refine.Gauss.IsShape s (ρ.vx1, 1) (ρ.vx2, 1) 7 8 ∧ Refine.Gauss.IsShape s' (ρ.vc1, 1) (ρ.vc2, 1) 7 8 ⦄ := by
  have := big
  have g (k : Usize) (hk : k.val < 4) : row.wide.index_usize k ⦃ y => y.val = [ρ.vx1, ρ.vx2, ρ.vc1, ρ.vc2][k.val]! ⦄ :=
    spec_mono (array_index _ k hk) fun y hy => by rw [← hr.wide, nats_get, hy]
  have new (a b : U64) {v w : ℕ} (ha : a.val = v) (hb : b.val = w) (h : Refine.Gauss.Fits (v, 1) (w, 1) 7 8) :
      gauss.Shape.new (a, 1#u64) (b, 1#u64) row.level.l row.level.k ⦃ s => Refine.Gauss.IsShape s (v, 1) (w, 1) 7 8 ⦄ := by
    have := Refine.Gauss.new_spec (a, 1#u64) (b, 1#u64) row.level.l row.level.k
    rw [hr.level.l', hr.level.k, ha, hb] at this
    exact this h
  obtain ⟨-, -, f1, f2⟩ := rows_fit' ρ hr.mem
  unfold group.wide_shapes
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, hr.has_bases])]
  refine spec_bind (g 0#usize (by decide)) fun a ha => spec_bind (g 1#usize (by decide)) fun b hb => spec_bind (new a b ha hb f1) fun s hs => ?_
  step as ⟨o, ho⟩
  refine spec_bind (g 2#usize (by decide)) fun c hc => spec_bind (g 3#usize (by decide)) fun d hd => spec_bind (new c d hc hd f2) fun s' hs' => ?_
  step as ⟨o', ho'⟩
  exact ⟨s, s', by rw [ho', ho]; rfl, hs, hs'⟩
theorem key_name_at (pid view : Array U8 64#usize) (pub : Slice U8) {P : Public (G φ κ)}
    (h : bytes pub.val = publicBytes (wire φ κ) P) (hl : pub.val.length < 2 ^ 31) :
    group.key_name pid view pub ⦃ r => dig r = hk O (.group (dig pid) (dig view) (hk O (.publicValues P))) ⦄ := by
  have := big
  unfold group.key_name
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_frame "group" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (hk_frame "public" _ (by decide) (by decide)) fun g ⟨b0, m0⟩ => ?_
  refine spec_bind (part_frame b0 _ (by omega)) fun g ⟨b1, _⟩ => spec_bind (public_frame hX b1 _) fun a ha => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1 l2 ⊢; omega)) fun f ⟨a3, _⟩ => spec_mono (public_frame hX a3 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, to_slice_val, to_slice_val, ← dig_bytes pid, ← dig_bytes view, ha, h]; rfl
theorem certified_at (gid : Array U8 64#usize) {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) (boxed : Slice U8)
    {b : Box} (h : bytes boxed.val = boxBytes b) (hl : boxed.val.length < 2 ^ 31) :
    group.certified gid a boxed ⦃ r => dig r = hk O (.certify (dig gid) (number i) b) ⦄ := by
  have := big
  unfold group.certified
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_frame "certify" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1; omega)) fun f ⟨a3, _⟩ => spec_mono (public_frame hX a3 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, ← dig_bytes, ha, h]; rfl
theorem group_new_spec {d p} (hd : IsDesc O d p) (view : Array U8 64#usize) (pub : Slice U8) : group.Group.new d view pub ⦃ r =>
    if Decodes φ κ (bytes pub.val) then ∃ x, r = .Ok x ∧ ∀ P : Public (G φ κ), (∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) →
      bytes pub.val = publicBytes (wire φ κ) P → HoldsKey O p x (hk O (.group (pid O p) (dig view) (hk O (.publicValues P)))) P
    else r = .Err .Malformed ⦄ := by
  have := big; have hr := hd.row
  unfold group.Group.new
  refine spec_bind (read_published_spec (φ := φ) (κ := κ) hr pub) fun r k => ?_
  split at k
  swap
  · subst k
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 (by rw [if_neg ‹_›])
  rename_i c
  obtain ⟨x, rfl, k⟩ := k
  obtain ⟨P, hP, e⟩ := c.exists
  have hx := k P hP e.symm
  have lp : pub.val.length < 2 ^ 31 := by have := c.1; have := publicLen_le (φ := φ) (κ := κ) hr.mem; simp at *; omega
  refine try_ok _ _ (spec_bind (sum_images_spec _ _ hr.level.k (by simpa using hx.images)) fun t ht => ?_)
  rw [← sum_pieceSets] at ht
  refine spec_bind (split_spec _ (by simpa using ht)) ?_
  rintro ⟨t1, t0⟩ ⟨l1, l0, e1, e0⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun w hw => spec_bind (pack_put_spec w _ 10#u32 (by decide) (by simp [hw, l1] at *; omega)) fun pk hpk => ?_
  have epk : bytes pk.val = (groupOf O 0 P).pk.encode := by
    rw [hpk, hw, to_slice_val, ← key_bytes, hx.rho, bitPack_at (by simpa using l1) _ fun i => (coef t1.deref.val i % 2 ^ (10#u32).val).toNat]
    rewrite [PK.encode_form]
    refine congrArg (_ ++ bitPack 10 ·) (funext fun i => ?_)
    rw [deref_val, e1, Int.emod_eq_of_lt (by omega) (by exact_mod_cast (high _ i).isLt)]; rfl
  refine spec_bind (expand_a_spec hX hr.level x.rho) fun a ha => ?_
  rw [hx.rho] at ha
  refine spec_bind (place_tables_spec hr _ (by obtain ⟨y, hy, -⟩ := hr.places; simp [hy])) ?_
  rintro ⟨nonce, trials⟩ ⟨hn, ht'⟩
  have k6 : ¬ d.row.level.k = 6#usize := fun e => by have := hr.level.k; rw [e] at this; cases this
  simp only [group.set_of, if_neg k6, bind_tc_ok]
  refine spec_bind (key_hash_spec hX _) fun tr htr => spec_bind (Refine.Mldsa.with_matrix_spec .MlDsa87 _ a tr) fun o ⟨o1, o2⟩ =>
    spec_bind (piece_shape_row hr) fun s hs => ?_
  rw [deref_val] at o1 o2; rw [epk] at o2
  simp only [group.blur_shapes, hr.form, form_eq, reduceCtorEq, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (wide_shapes_spec hr) fun wide hwide => spec_bind (table_spec a _ ha.columns (by simpa using l0) (by simpa using e0)) fun tb htb =>
    spec_bind (key_name_at hX d.pid view pub e.symm lp) fun gid hgid => ?_
  rw [row_clone, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rw [if_pos c]
  refine ⟨_, rfl, fun P' hP' e' => ?_⟩
  have hx' := k P' hP' e'
  obtain rfl : P = P' := by
    have img : P.img = P'.img := funext fun C => by
      have hk := List.idxOf_lt_length_of_mem (mem_pieceSets C)
      have u := (forall₂_get hx.images hk).2.2
      have u' := (forall₂_get hx'.images hk).2.2
      rw [List.getElem_idxOf] at u u'
      exact u.symm.trans u'
    have ids : P.ids = P'.ids := funext fun j => by
      have u : idsOf P j = idsOf P' j := List.map_inj_left.1 (hx.ids.symm.trans hx'.ids) j (mem_parties j)
      have v := congrArg (chunks 64) u
      rw [idsOf, idsOf, digs, digs, ← List.flatMap_cons, ← List.flatMap_cons, chunks_flatMap (by decide), chunks_flatMap (by decide),
        List.cons.injEq] at v
      exact Prod.ext v.1 (Prod.ext v.2 ((listed_iff.1 (hP j)).2.trans (listed_iff.1 (hP' j)).2.symm))
    cases P; cases P'
    simp only [Public.mk.injEq]
    exact ⟨hx.rho.symm.trans hx'.rho, hx.sid.symm.trans hx'.sid, ids, img⟩
  refine ⟨⟨hr, hd.pid, hd.pid ▸ hgid, ha, hx.images, epk, rfl, ?_, by rw [htr, deref_val, epk]; rfl, htb, hs, hn, hwide, ht'⟩, hx.sid, hP, hx.ids⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (o1.2 ⟨by rw [of_bytes epk, PK.length_encode]; decide, ha.1, ha.2.1⟩)
  exact ⟨k, rfl, (o2 k rfl).1, _, (o2 k rfl).2.2 _ ha⟩
theorem new_group {d p} (hd : IsDesc O d p) (view : Array U8 64#usize) (pub : Slice U8) {P : Public (G φ κ)}
    (h : bytes pub.val = publicBytes (wire φ κ) P) (hP : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) : group.Group.new d view pub
      ⦃ r => Gives r (HoldsKey O p · (hk O (.group (pid O p) (dig view) (hk O (.publicValues P)))) P) ⦄ :=
  spec_mono (group_new_spec hX hd view pub) fun r k => by
    rw [if_pos (h ▸ public_decodes hP)] at k
    obtain ⟨x, rfl, k⟩ := k
    exact ⟨x, rfl, k P hP h⟩
end Rime.Mldsa87.StampedTie
