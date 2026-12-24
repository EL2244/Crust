import Refine.Rime87.Proof.Share
import Refine.Rime87.Proof.GroupBytes
import Refine.Rime87.Proof.Steer
import Refine.Rime87.Proof.Accept
import Refine.Mldsa.Proof.Verify
/-! # group.rs: the group of public values -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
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
/-- Value i of image m, from place a on. -/
abbrev valueAt (b : Bytes) (a m i : ℕ) : ℕ := (streamOf (b.drop (a + 5888 * m))).field 0 23 i
set_option linter.constructorNameAsVariable false in
theorem read_images_spec (r : pack.Reader) (b : Slice U8) (n k : Usize) (hk : k.val = 8) (hn : n.val ≤ 70) (h : r.at.val ≤ b.length) :
    group.read_images r b n k ⦃ res r' => r'.refusal = r.refusal ∧
      if r.at.val + 5888 * n.val ≤ b.length ∧ ∀ m < n.val, ∀ i < 256 * 8, valueAt (bytes b.val) r.at.val m i < q then
        r'.at.val = r.at.val + 5888 * n.val ∧ ∃ v, res = .Ok v ∧ v.val.length = n.val ∧
          ∀ m < n.val, IsVq 8 (v.val[m]!).val fun i => (valueAt (bytes b.val) r.at.val m i : ℕ)
      else res = .Err .Malformed ⦄ := by
  have := big
  let I (k : ℕ) (x : pack.Reader × alloc.vec.Vec (alloc.vec.Vec Poly) × Bool) : Prop :=
    x.1.refusal = r.refusal ∧ if x.2.2 then x.1.at.val = r.at.val + 5888 * k ∧ x.1.at.val ≤ b.length ∧ x.2.1.val.length = k ∧
      ∀ m < k, (∀ i < 256 * 8, valueAt (bytes b.val) r.at.val m i < q) ∧
        IsVq 8 (x.2.1.val[m]!).val fun i => (valueAt (bytes b.val) r.at.val m i : ℕ)
    else ¬ (r.at.val + 5888 * n.val ≤ b.length ∧ ∀ m < n.val, ∀ i < 256 * 8, valueAt (bytes b.val) r.at.val m i < q)
  unfold group.read_images group.read_images_loop
  refine spec_bind (index_loop _ I (I n.val) _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, v, fine⟩ hi e ⟨h1, h2⟩
    unfold group.read_images_loop.body
    simp only [e, bind_tc_ok]
    cases fine with
    | false => exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
    | true =>
      obtain ⟨h2, h3, h4, h5⟩ := h2
      dsimp only at h1 h2 h3 h4 h5
      simp only [if_true]
      refine spec_bind (reader_mod_q_spec u b k h3 (by omega)) ?_
      rintro ⟨res, u'⟩ ⟨k1, k2⟩
      rw [hk, h2] at k2
      split at k2
      · obtain ⟨k2, k3⟩ := k2
        dsimp only at k3
        split at k3
        · rename_i c
          obtain ⟨t, rfl, t1, t2, t3⟩ := k3
          step as ⟨v', hv⟩
          refine ⟨_, rfl, k1.trans h1, k2.trans (by omega), k2.le.trans (by omega), by simp [hv, h4], fun m hm => ?_⟩
          rw [hv]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c' | rfl
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h5 m c'
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h4, Nat.sub_self]
            exact ⟨c, t1, t3, funext fun j => (congrArg Int.cast (t2 j (by omega))).trans (Int.cast_natCast _)⟩
        · rename_i c
          subst k3
          exact (spec_ok _).2 ⟨_, rfl, k1.trans h1, fun x => c (x.2 _ hi)⟩
      · obtain ⟨rfl, -⟩ := k2
        refine (spec_ok _).2 ⟨_, rfl, k1.trans h1, fun x => ?_⟩
        have := x.1
        omega
  · rintro it it' ⟨u, v, fine⟩ e h
    unfold group.read_images_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨u, v, fine⟩ ⟨h1, h2⟩
    cases fine with
    | false => exact (spec_ok _).2 ⟨h1, by rw [if_neg h2]⟩
    | true =>
      obtain ⟨h2, h3, h4, h5⟩ := h2
      exact (spec_ok _).2 ⟨h1, by rw [if_pos ⟨h2 ▸ h3, fun m hm => (h5 m hm).1⟩]; exact ⟨h2, v, rfl, h4, fun m hm => (h5 m hm).2⟩⟩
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
theorem sum_images_spec (images : Slice (alloc.vec.Vec Poly)) (k : Usize) (hk : k.val = 8) {ι : Type} {L : List ι} {f : ι → Vec 8 Fq}
    (h : List.Forall₂ (fun v C => IsVq 8 v.val (f C)) images.val L) : group.sum_images images k ⦃ r => IsVq 8 r.val (L.map f).sum ⦄ := by
  have l := h.length_eq
  unfold group.sum_images group.sum_images_loop
  refine spec_bind (zeros_eq k) fun z hz => index_loop _ (fun m (x : alloc.vec.Vec Poly) => IsVq 8 x.val ((L.take m).map f).sum)
    _ _ _ _ (by simp) (isVq_of (g := fun _ => 0) (by simp [hz, hk]) (fun i _ => by rw [hz, coef_zeros]; rfl) fun i => by simp) ?_ ?_
  · intro m it it' x hm e hx
    have hm : m.val < L.length := by simpa [l] using hm
    have hy := forall₂_get h hm
    unfold group.sum_images_loop.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index images m (by omega)) fun y ey => ?_
    rw [← ey] at hy
    refine spec_bind (add_mod_spec 1#i32 _ x.slice (n := 8) hx (by simpa using hy.1) fun i hi => ?_) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have b1 := in_iff.1 hx.2.1 i (by rw [hx.1]; omega)
      have b2 := in_iff.1 hy.2.1 i (by rw [hy.1]; omega)
      rw [q_int] at b1 b2
      rw [deref_val, show x.slice.val = x.val from rfl, show (1#i32).val = 1 from rfl, one_mul, abs_lt, abs_lt]
      omega
    · rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← hy.2.2]
      simpa using hs
  · intro it it' x e hx
    unfold group.sum_images_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using hx⟩
/-- The two parts of Power2Round on one value. -/
def high1 (x : Fq) : ℤ := (high (fun _ : Fin (8 * 256) => x) 0).val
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
theorem split_spec (v : Slice Poly) {t : Vec 8 Fq} (h : IsVq 8 v.val t) : group.split v ⦃ x => x.1.val.length = 8 ∧ x.2.val.length = 8 ∧
    (∀ i : Fin (8 * 256), coef x.1.val i = (high t i).val) ∧ vz 8 x.2.val = low t ⦄ := by
  have := big
  obtain ⟨l, hr, rfl⟩ := h
  unfold group.split group.split_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec Poly × alloc.vec.Vec Poly) => x.1.val.length = m ∧ x.2.val.length = m ∧
    ∀ j < m, ∀ k < 256, co1 x.1.val[j]! k = high1 (co1 v.val[j]! k) ∧ co1 x.2.val[j]! k = low1 (co1 v.val[j]! k))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' ⟨x, y⟩ hm e ⟨l1, l2, hx⟩
    have hm : m.val < v.val.length := by simpa using hm
    dsimp only at l1 l2 hx
    unfold group.split_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v m hm) fun u hu => spec_bind (split_poly_spec u (hu ▸ hr _ (get_mem hm))) ?_
    rintro ⟨a, b⟩ hab
    step as ⟨x', hx'⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [hx', l1], by simp [hy', l2], fun j hj k hk => ?_⟩
    simp only [hx', hy', List.getElem!_eq_getElem?_getD] at hx ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; exact hx j c k hk
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l1, l2, Nat.sub_self,
        ← List.getElem!_eq_getElem?_getD (l := v.val), ← hu]
      exact hab k hk
  · rintro it it' ⟨x, y⟩ e ⟨l1, l2, hx⟩
    unfold group.split_loop.body
    simp only [e, bind_tc_ok]
    have l' : (Slice.len v).val = 8 := by simpa using l
    rw [l'] at l1 l2 hx
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, fun i => (hx (i / 256) (by omega) (i % 256) (by omega)).1,
      funext fun i => (hx (i / 256) (by omega) (i % 256) (by omega)).2⟩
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
      exact this (anyK rows_fit (fun _ _ x => x) ρ (masked_rows hr.mem)).1
    unfold group.place_tables_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind one fun s hs => ?_
    have l1 : x.val.length = 0 := congrArg List.length hx.1
    have l2 : z.val.length = 0 := congrArg List.length hx.2
    step as ⟨x', hx'⟩
    refine spec_bind (z_row hr m hm) fun w hw => spec_bind (trials_row (masked_rows hr.mem) w hw) fun t ht => ?_
    step as ⟨z', hz'⟩
    exact ⟨_, rfl, by rw [if_neg (by omega)]; exact ⟨⟨s, by rw [hx', hx.1]; rfl, hs⟩, t, by rw [hz', hx.2]; rfl, ht⟩⟩
  · rintro it it' ⟨x, z⟩ e hx
    unfold group.place_tables_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (by omega)] at hx⟩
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
omit hX X in
theorem bitPack_at {n : ℕ} (h : n = 8) (b : ℕ) (f : ℕ → ℕ) :
    bitPack b (fun i : Fin (n * 256) => f i) = bitPack b fun i : Fin (8 * 256) => f i := by subst h; rfl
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
  simp only [group.blur_shapes, group.wide_shapes, hr.form, masked_open, bind_tc_ok, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc]
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, hr.bases]), bind_tc_ok]
  refine spec_bind (table_spec a _ ha.columns (by simpa using l0) (by simpa using e0)) fun tb htb =>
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
  refine ⟨⟨hr, hd.pid, hd.pid ▸ hgid, ha, hx.images, epk, rfl, ?_, by rw [htr, deref_val, epk]; rfl, htb, hs, hn, ht'⟩, hx.sid, hP, hx.ids⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (o1.2 ⟨by rw [of_bytes epk, PK.length_encode]; decide, ha.1, ha.2.1⟩)
  exact ⟨k, rfl, (o2 k rfl).1, _, (o2 k rfl).2.2 _ ha⟩
theorem new_group {d p} (hd : IsDesc O d p) (view : Array U8 64#usize) (pub : Slice U8) {P : Public (G φ κ)}
    (h : bytes pub.val = publicBytes (wire φ κ) P) (hP : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) : group.Group.new d view pub
      ⦃ r => Gives r (HoldsKey O p · (hk O (.group (pid O p) (dig view) (hk O (.publicValues P)))) P) ⦄ :=
  spec_mono (group_new_spec hX hd view pub) fun r k => by
    rw [if_pos (h ▸ public_decodes hP)] at k
    obtain ⟨x, rfl, k⟩ := k
    exact ⟨x, rfl, k P hP h⟩
end Rime.Mldsa87.MaskedForm.Tie
