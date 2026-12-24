import Refine.RimeOpen.Proof.GroupNew
import Refine.RimeOpen.Proof.Links
import Refine.RimeOpen.Proof.Bridge
import Refine.Rime.Proof.Group
/-! # group.rs: Check, and Recover of share.rs -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {row : params.Row} {p : Description (G φ κ)}

theorem public_len_row (hr : IsLine row ℓ) : params.Row.public_len row ⦃ r => r.val = publicLen φ κ ⦄ := by
  have := big; have := hr.sizes; have hn := hr.n
  have b1 := idsLens_le (φ := φ) (κ := κ) hr.mem
  have b2 := pieceSets_le (G := G φ κ) hr.sizes.2.2
  have ll : (idsLens φ κ).length = ℓ.n := by simp [idsLens]
  have ids : params.Row.all_ids_len row row.n ⦃ r => r.val = (idsLens φ κ).sum ⦄ := by
    unfold params.Row.all_ids_len params.Row.all_ids_len_loop
    step as ⟨e, he⟩
    refine span_loop steps16 _ (fun k (x : Usize) => x.val = ((idsLens φ κ).take (k - 1)).sum) _ _ _ _ (by simp) ?_ ?_
    · intro i it it' x h0 hi e hx
      have h0 : 1 ≤ i.val := h0
      have hk : i.val - 1 < (idsLens φ κ).length := by omega
      have hk' : i.val - 1 < ℓ.n := by omega
      have e' : (idsLens φ κ).take (i.val + 1 - 1) = (idsLens φ κ).take (i.val - 1) ++ [idsLen (φ := φ) (κ := κ) ⟨i.val - 1, hk'⟩] := by
        rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.take_succ_eq_append_getElem hk]; simp [idsLens, parties]
      have le : ((idsLens φ κ).take (i.val + 1 - 1)).sum ≤ (idsLens φ κ).sum := (List.take_sublist ..).sum_le_sum (by simp)
      unfold params.Row.all_ids_len_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (ids_len_row hr (φ := φ) (κ := κ) (i := ⟨i.val - 1, hk'⟩) (show i.val = i.val - 1 + 1 by omega)) fun m hm => ?_
      rw [e', List.sum_append, List.sum_singleton, ← hm, ← hx] at le ⊢
      step as ⟨y, hy⟩
      exact .inl ⟨_, rfl, hy⟩
    · intro it it' x e hx
      unfold params.Row.all_ids_len_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hx⟩
  unfold params.Row.public_len
  refine spec_bind (image_len_row hr) fun a ha => spec_bind (pieces_row (φ := φ) (κ := κ) hr) fun v hv => ?_
  have lv : (alloc.vec.Vec.len v).val = (pieceSets (G φ κ)).length := (vec_len_val v).trans hv.length
  refine spec_bind (Usize.mul_spec (by rw [ha, lv]; omega)) fun m hm => spec_bind (Usize.add_spec (by rw [hm, ha, lv]; simp; omega)) fun n hn' =>
    spec_bind ids fun s hs => spec_mono (Usize.add_spec (by rw [hn', hm, ha, lv, hs]; simp; omega)) fun r hr' => ?_
  rw [hr', hn', hm, ha, lv, hs, publicLen, imagesAt0, count]; simp; omega
theorem head_length (p : Description (G φ κ)) : (headBytes p).length = 4 + (paramsBytes (wire φ κ) p).length := by simp [headBytes]
variable [X : rime.Ext] (hX : Computes φ O)
include hX
theorem all_certify_spec {d} (hd : IsDesc O d p) (gid : Array U8 64#usize) (boxes sigs : Slice (alloc.vec.Vec U8))
    {c : Party (G φ κ) → Box × B 4627} (hb : owned boxes.val = (parties _).map fun j => boxBytes (c j).1)
    (hs : owned sigs.val = (parties _).map fun j => (c j).2.bytes) (hl : ∀ j, (boxBytes (c j).1).length < 2 ^ 31) :
    group.all_certify d gid boxes sigs ⦃ r => r = true ↔ ∀ j, φ.verify (p.keys j) (context "certify")
      (hk O (.certify (dig gid) (number j) (c j).1)).bytes (c j).2 = true ⦄ := by
  have := hd.row.sizes
  have l1 : boxes.val.length = ℓ.n := by simpa [owned] using congrArg List.length hb
  have l2 : sigs.val.length = ℓ.n := by simpa [owned] using congrArg List.length hs
  unfold group.all_certify group.all_certify_loop
  refine spec_mono (all_loop _ (fun m => ∀ j : Party (G φ κ), j.val = m → φ.verify (p.keys j) (context "certify")
    (hk O (.certify (dig gid) (number j) (c j).1)).bytes (c j).2 = true) _ _ _ (by simp) ?_ ?_) fun r hr =>
      hr.trans ⟨fun k j => k.2 j (by simp) (by simpa [l1] using j.isLt) j rfl, fun k => ⟨rfl, fun _ _ _ j _ => k j⟩⟩
  · intro m it it' f _ hm e
    have hm : m.val < ℓ.n := by simpa [l1] using hm
    unfold group.all_certify_loop.body
    simp only [e, bind_tc_ok, lift]
    cases f with
    | false => exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    | true =>
      have c1 := cast16 m (by omega)
      simp only [if_true]
      refine spec_bind (U16.add_spec (by rw [c1]; simp [U16.max_eq]; omega)) fun a ha => spec_bind (slice_index boxes m (by omega)) fun x hx =>
        spec_bind (slice_index sigs m (by omega)) fun y hy => ?_
      have pa : IsParty a (⟨m.val, hm⟩ : Party (G φ κ)) := by rw [IsParty, ha, c1]; rfl
      have ex : bytes x.val = boxBytes (c ⟨m.val, hm⟩).1 := by
        rw [hx, ← owned_get, hb, getElem!_pos _ _ (by simpa using hm)]; simp [parties]
      have ey : bytes y.val = (c ⟨m.val, hm⟩).2.bytes := by
        rw [hy, ← owned_get, hs, getElem!_pos _ _ (by simpa using hm)]; simp [parties]
      unfold group.certifies
      simp only [lift, bind_tc_ok, LawfulMonad.bind_assoc]
      refine spec_bind (key_desc hd pa) fun k hk' => spec_bind (certified_at hX gid pa _ (by simpa using ex)
        (by rw [deref_val, of_bytes ex]; exact hl _)) fun t ht => spec_bind (verify_as hX "certify" k _ _ _ (by decide) (by decide)) fun z hz =>
          (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hz, fixed, fixed, hk', deref_val, ey, fix_B, fix_B, to_slice_val, ← dig_bytes, ht]
      have l3 : k.length = 2592 := (of_bytes hk').trans (length_B _)
      have l4 : y.deref.length = 4627 := (congrArg List.length (deref_val y)).trans ((of_bytes ey).trans (length_B _))
      refine ⟨fun u => ⟨trivial, fun j e => by obtain rfl : j = ⟨m.val, hm⟩ := Fin.ext e; exact u.2.2⟩, fun u => ⟨l3, l4, u.2 _ rfl⟩⟩
  · intro it it' f e
    unfold group.all_certify_loop.body
    simp [e]
/-- What Check gives for the recovery data y. -/
structure IsChecked (O : Oracles φ κ) (p : Description (G φ κ)) (x : group.Checked) (y : RecoveryData (G φ κ)) : Prop where
  (key : HoldsKey O p x.g (gidAt O p y) y.publicValues) (description : IsDesc O x.description p)
  (boxes : owned x.boxes.val = (parties _).map fun j => boxBytes (y.certifications j).1)
theorem check_spec (hℓ : ℓ ∈ lines) (hp : Names p) (b : Slice U8) (hb : headBytes p <+: bytes b.val) : group.check b ⦃ r =>
    ((∀ y, ¬ IsRecord p (bytes b.val) y) → r = .Err .Malformed) ∧ ∀ y, IsRecord p (bytes b.val) y →
      if ∀ j, Certified O p y j then ∃ x, r = .Ok x ∧ IsChecked O p x y else r = .Err .Nobody ⦄ := by
  have := big
  obtain ⟨c, hc⟩ := hb
  have lp := params_length p
  have := hp.1; have := line_bounds ℓ hℓ
  have lb : b.length = 4 + (paramsBytes (wire φ κ) p).length + c.length := by
    rw [← head_length, ← List.length_append, hc]; exact (Rust.bytes_length _).symm
  have parts {y} (h : IsRecord p (bytes b.val) y) := (h.parts).imp fun c' h' =>
    And.intro (List.append_cancel_left (hc.trans h'.1)) h'.2
  have stop {β : Type} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res group.Checked)}
      {Q : Res group.Checked → RecoveryData (G φ κ) → Prop} (hf : f (.Break (.Err .Malformed)) = ok (.Err .Malformed))
      (n : ¬ Framed (φ := φ) (κ := κ) c) : (core.result.Result.Insts.CoreOpsTry.branch (.Err .Malformed) >>= f) ⦃ r =>
        ((∀ y, ¬ IsRecord p (bytes b.val) y) → r = .Err .Malformed) ∧ ∀ y, IsRecord p (bytes b.val) y → Q r y ⦄ :=
    try_err _ _ (by rw [hf]; exact (spec_ok _).2 ⟨fun _ => rfl, fun y h => let ⟨_, e, k, _⟩ := parts h; absurd (e ▸ k) n⟩)
  unfold group.check
  refine spec_bind (reader_new_spec _) fun r ⟨h0, h1⟩ => spec_bind (reader_array_spec _ r b (by omega)) ?_
  rintro ⟨res, r2⟩ ⟨k1, k2⟩
  rw [h0, h1] at *
  rw [if_pos (by show 4 ≤ b.length - 0; omega)] at k2
  obtain ⟨⟨a, rfl, ha⟩, k2⟩ := k2
  have k2 : r2.at.val = 4 := k2
  have ea : (UScalar.cast .Usize (core.num.U32.from_le_bytes a)).val = (paramsBytes (wire φ κ) p).length := by
    have : (core.num.U32.from_le_bytes a).val = (paramsBytes (wire φ κ) p).length := by
      rw [u32_from_le, ha, bytes_take, List.drop_zero, ← hc, headBytes, List.append_assoc]
      erw [List.take_left' (le_length ..)]
      rw [number_le]
      exact Nat.mod_eq_of_lt (show _ < 256 ^ 4 by omega)
    rw [← this]; scalar_tac
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (reader_take_spec r2 b _ (by omega)) ?_
  rintro ⟨res, r4⟩ ⟨m1, m2⟩
  rw [k1, k2, ea] at *
  rw [if_pos (by omega)] at m2
  obtain ⟨⟨v, rfl, hv⟩, m2⟩ := m2
  have drop' : (bytes b.val).drop (4 + (paramsBytes (wire φ κ) p).length) = c := by rw [← hc, ← head_length, List.drop_left]
  refine try_ok _ _ (spec_bind (read_desc hX hℓ hp _ (by
    rw [deref_val, hv, bytes_take, bytes_drop, ← hc, headBytes, List.append_assoc, List.drop_left' (le_length ..), List.take_left])) ?_)
  rintro _ ⟨d, rfl, hd⟩
  refine try_ok _ _ (spec_bind (reader_array_spec _ r4 b (by omega)) ?_)
  rintro ⟨res, r7⟩ ⟨n1, n2⟩
  rw [m1, m2] at *
  split at n2
  swap
  · obtain ⟨rfl, -⟩ := n2
    exact stop (Sess.residual _) fun u => by have := u.1; simp at *; omega
  rename_i c64
  have c64 : 64 ≤ b.length - (4 + (paramsBytes (wire φ κ) p).length) := c64
  obtain ⟨⟨view, rfl, hview⟩, n2⟩ := n2
  have n2 : r7.at.val = 4 + (paramsBytes (wire φ κ) p).length + 64 := n2
  refine try_ok _ _ (spec_bind (public_len_row (φ := φ) (κ := κ) hd.row) fun len hlen =>
    spec_bind (reader_take_spec r7 b len (by omega)) ?_)
  rintro ⟨res, r9⟩ ⟨o1, o2⟩
  rw [n1, n2, hlen] at *
  split at o2
  swap
  · obtain ⟨rfl, -⟩ := o2
    exact stop (Sess.residual _) fun u => by have := u.1; omega
  obtain ⟨⟨pub, rfl, hpub⟩, o2⟩ := o2
  have epub : bytes pub.val = (c.drop 64).take (publicLen φ κ) := by rw [hpub, bytes_take, bytes_drop, ← List.drop_drop, drop']
  have bl := boxLen_le hℓ
  have sl := secret_len (φ := φ) (κ := κ) ⟨0, by show 0 < ℓ.n; omega⟩
  refine try_ok _ _ (spec_bind (secret_len_row hd.row (φ := φ) (κ := κ) ⟨0, by show 0 < ℓ.n; omega⟩) fun s hs =>
    spec_bind (Usize.add_spec (by simp; omega)) fun t ht => spec_bind (read_boxes_spec r9 b t _ (by omega)) ?_)
  have et : t.val = boxLen ℓ := by rw [ht, hs, ← sl]; rfl
  rintro ⟨fine, r10, all⟩ ⟨q1, q2⟩
  rw [o1, o2, et, hd.row.n] at *
  split at q2
  swap
  · obtain rfl : fine = false := q2
    refine (spec_ok _).2 ⟨fun _ => rfl, fun y h => ?_⟩
    obtain ⟨_, rfl, k, -⟩ := parts h
    have := k.1; omega
  obtain ⟨rfl, q2, q3, q4⟩ := q2
  dsimp only at q1 q2 q3 q4
  rw [Nat.add_assoc, ← List.drop_drop, drop'] at q3 q4
  refine spec_bind (reader_done_spec r10 b) fun res e => ?_
  subst e
  rw [q1, q2]
  split
  swap
  · exact stop (Sess.residual _) fun u => by have := u.1; omega
  refine try_ok _ _ (spec_bind (group_new_spec hX hd view _) fun r k => ?_)
  rw [deref_val, epub] at k
  split at k
  swap
  · subst k
    exact stop (Sess.residual _) fun u => ‹¬ _› u.2
  obtain ⟨g, rfl, k⟩ := k
  have fr : Framed (φ := φ) (κ := κ) c := ⟨by omega, ‹_›⟩
  obtain ⟨y0, hy0⟩ := fr.exists (p := p)
  rw [hc] at hy0
  have facts {y} (h : IsRecord p (bytes b.val) y) : IsChecked O p ⟨g, d, all.boxes⟩ y ∧
      owned all.sigs.val = (parties _).map fun j => (y.certifications j).2.bytes := by
    obtain ⟨_, rfl, -, e1, e2, e3⟩ := parts h
    have bl (j) : (boxBytes (y.certifications j).1).length = boxLen ℓ := by
      rw [boxBytes, List.length_append, length_B, (h.1 j).2, secret_len]
    have ev : dig view = y.view := dig_of (by rw [hview, bytes_take, bytes_drop, drop', ← e1]; rfl)
    rw [e3, List.map_map] at q3 q4
    exact ⟨⟨by have := k _ (fun j => (h.1 j).1) e2; rwa [ev] at this, hd, q3.trans (List.map_congr_left fun j _ => List.take_left' (bl j))⟩,
      q4.trans (List.map_congr_left fun j _ => List.drop_left' (bl j))⟩
  have cert {y} (h : IsRecord p (bytes b.val) y) : group.all_certify d g.gid all.boxes.deref all.sigs.deref
      ⦃ r => r = true ↔ ∀ j, Certified O p y j ⦄ := by
    have := all_certify_spec hX hd g.gid all.boxes.deref all.sigs.deref (by simpa using (facts h).1.boxes) (by simpa using (facts h).2)
      fun j => by rw [boxBytes, List.length_append, length_B, (h.1 j).2, secret_len]; omega
    rwa [(facts h).1.key.gid] at this
  obtain ⟨z, ez, -⟩ := spec_imp_exists (cert hy0)
  have hz {y} (h : IsRecord p (bytes b.val) y) : z = true ↔ ∀ j, Certified O p y j := by have := cert h; rwa [ez, spec_ok] at this
  refine try_ok _ _ ?_
  simp only [ez, bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨fun n => absurd hy0 (n _), fun y h => by rw [if_pos ((hz h).1 ‹_›)]; exact ⟨_, rfl, (facts h).1⟩⟩
  · exact (spec_ok _).2 ⟨fun n => absurd hy0 (n _), fun y h => by rw [if_neg (mt (hz h).2 ‹_›)]⟩
theorem check_for_spec (hℓ : ℓ ∈ lines) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p) (b : Slice U8) :
    group.check_for d b ⦃ r => (¬ headBytes p <+: bytes b.val → r = .Err .Refused) ∧ (headBytes p <+: bytes b.val →
      (∀ y, ¬ IsRecord p (bytes b.val) y) → r = .Err .Malformed) ∧ ∀ y, IsRecord p (bytes b.val) y →
      if ∀ j, Certified O p y j then ∃ x, r = .Ok x ∧ IsChecked O p x y else r = .Err .Nobody ⦄ := by
  unfold group.check_for
  refine spec_bind (holds_spec d b (by have := params_small hℓ hp hd; omega)) fun r e => ?_
  rw [of_bytes hd, hd, ← headBytes] at e
  subst e
  split
  · exact try_ok _ _ (spec_mono (check_spec hX hℓ hp b ‹_›) fun r h => ⟨fun n => absurd ‹_› n, fun _ => h.1, h.2⟩)
  · rename_i n
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun u => absurd u n, fun y h => let ⟨c, e, _⟩ := h.parts; absurd ⟨c, e.symm⟩ n⟩
theorem recover_spec (hℓ : ℓ ∈ lines) (hp : Names p) (s : Array U8 32#usize) (b : Slice U8) (hb : headBytes p <+: bytes b.val) :
    share.recover s b ⦃ r => ((∀ y, ¬ IsRecord p (bytes b.val) y) → Refuses r .malformed) ∧ ∀ y, IsRecord p (bytes b.val) y →
      ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
        Matches r ((run O () (Rime.recover (T := T φ κ) p (key s) i y)).filter fun z => φ.made z.2.ks) (recoverBlame O p (key s) i y) fun x z => IsGroup O p x.1 z.1 ∧ IsShare x.2.1 z.2 ⦄ := by
  by_cases hy : ∃ y, IsRecord p (bytes b.val) y
  swap
  · unfold share.recover
    refine spec_bind (check_spec hX hℓ hp b hb) fun r ⟨k, _⟩ => ?_
    obtain rfl := k (not_exists.1 hy)
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun y h => absurd ⟨y, h⟩ hy⟩
  suffices ∀ y, IsRecord p (bytes b.val) y → share.recover s b ⦃ r => ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧
      ∀ i, Lists O p i (key s) → Matches r ((run O () (Rime.recover (T := T φ κ) p (key s) i y)).filter fun z => φ.made z.2.ks) (recoverBlame O p (key s) i y)
        fun x z => IsGroup O p x.1 z.1 ∧ IsShare x.2.1 z.2 ⦄ by
    obtain ⟨y0, h0⟩ := hy
    obtain ⟨r, e, -⟩ := spec_imp_exists (this y0 h0)
    rw [e]
    exact (spec_ok _).2 ⟨fun n => absurd h0 (n _), fun y h => by have := this y h; rwa [e, spec_ok] at this⟩
  intro y h
  unfold share.recover
  refine spec_bind (check_spec hX hℓ hp b hb) fun r ⟨_, k⟩ => ?_
  replace k := k y h
  simp only [Rime.recover, recoverBlame, run_bind, run_check O () p y h, run_pure]
  split at k
  swap
  · subst k
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun i _ => by rw [if_neg ‹_›]; exact ⟨_, rfl, rfl⟩⟩
  obtain ⟨x, rfl, k⟩ := k
  simp only [if_pos ‹∀ j, Certified O p y j›, Option.bind_some]
  refine try_ok _ _ (spec_bind (party_of_desc hX k.description s) fun r ⟨u1, u2⟩ => ?_)
  by_cases hi : ∃ i, Lists O p i (key s)
  swap
  · obtain ⟨e, rfl, he⟩ := u1 (not_exists.1 hi)
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ => ⟨e, rfl, he⟩, fun i u => absurd ⟨i, u⟩ hi⟩
  obtain ⟨i, hi⟩ := hi
  obtain ⟨a, rfl, ha⟩ := u2 i hi
  have sole {α : Type} {Q : Res α → Party (G φ κ) → Prop} {m : Result (Res α)} (h : m ⦃ r => Q r i ⦄) :
      m ⦃ r => ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ j, Lists O p j (key s) → Q r j ⦄ :=
    spec_mono h fun r h => ⟨fun n => absurd hi (n i), fun j hj => hp.2 (hi.2.trans hj.2.symm) ▸ h⟩
  refine try_ok _ _ (sole ?_)
  have ha' : a.val = i.val + 1 := ha
  have h2 : i.val < ℓ.n := i.isLt
  have lb : x.boxes.val.length = ℓ.n := by simpa [owned] using congrArg List.length k.boxes
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.sub_spec (by rw [from16]; simp; omega)) fun m ⟨hm, _⟩ => ?_
  have em : m.val = i.val := by rw [hm, from16]; simp; omega
  refine spec_bind (vec_index _ m (by omega)) fun v hv => ?_
  have ev : bytes v.val = boxBytes (y.certifications i).1 := by
    rw [hv, ← owned_get, k.boxes, em, getElem!_pos _ _ (by simpa using h2)]; simp [parties]
  have le : (y.certifications i).1.1.length ≤ 32 * (G φ κ).width := (h.1 i).2 ▸ Nat.mul_le_mul_left _ (secretLength_le i)
  refine spec_bind (open_box_at hX s x.g.gid ha _ (by simpa using ev) le hℓ) fun r u => ?_
  rw [k.key.gid] at u
  have len : ∀ z ∈ run O () (unbox (T := T φ κ) (key s) (gidAt O p y) (number i) (y.certifications i).1), z.length = 32 * secretLength i := by
    intro z hz
    rw [run_unbox] at hz
    split at hz
    · rw [← Option.some.inj hz, unmasked, xorBytes_length, length_B, min_eq_left le, (h.1 i).2]
    · cases hz
  dsimp only [groupOf]
  generalize run O () (unbox (T := T φ κ) (key s) (gidAt O p y) (number i) (y.certifications i).1) = o at u len
  cases o with
  | none =>
    obtain ⟨e, rfl, he⟩ := u
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | some z =>
    obtain ⟨w, rfl, hw⟩ := u
    have lz := len z rfl
    refine try_ok _ _ (spec_bind (load_spec k.key hX ha _ (l := keys z) (by rw [deref_val, hw, keys_eq]; exact (flatMap_chunks z lz).symm)
      (by rw [keys_eq, chunks_length]; omega)) fun r u => ?_)
    simp only [Option.bind_some, Option.elim_some]
    generalize run O () (load (T := T φ κ) y.publicValues i (keys z)) = o at u
    have no (u : Refuses r (loadBlame O y.publicValues i (keys z))) {Q : Res (group.Group × share.Share × Array U8 64#usize) → Prop}
        (q : ∀ e, why e = loadBlame O y.publicValues i (keys z) → Q (.Err e)) {f} (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) :
        (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ Q ⦄ := by
      obtain ⟨e, rfl, he⟩ := u
      exact try_err _ _ (by rw [hf]; exact (spec_ok _).2 (q e he))
    cases o with
    | none => exact no u (fun e he => ⟨e, rfl, he⟩) fun _ => Sess.residual _
    | some t =>
      simp only [Option.bind_some, Option.filter_some] at u ⊢
      split at u
      · obtain ⟨w, rfl, hw⟩ := u
        refine try_ok _ _ (spec_bind (Usize.sub_spec (by rw [from16]; simp; omega)) fun m' ⟨hm', _⟩ => ?_)
        obtain rfl : m' = m := UScalar.eq_of_val_eq (hm'.trans hm.symm)
        refine spec_bind (vec_index _ m' (by omega)) fun v' hv' => ?_
        have lv := of_bytes ((congrArg (bytes ·.val) (hv'.trans hv.symm)).trans ev)
        exact spec_bind (mac_of_spec _ (by rw [deref_val, lv, boxBytes, List.length_append, length_B]; omega)) fun _ _ =>
          (spec_ok _).2 (by rw [if_pos ‹_›]; exact ⟨_, rfl, k.key.group, hw⟩)
      · exact no u (fun e he => by rw [if_neg ‹_›]; exact ⟨e, rfl, he⟩) fun _ => Sess.residual _

/-! ## What sessions read -/
omit hX X in
theorem IsGroup.keyed {x g} (h : IsGroup O p x g) : Keyed O x g :=
  ⟨h.row.isRowOpen, h.gid, h.a, h.tr, h.steer, h.nonce, h.blur, h.images, h.vs⟩
omit hX X in
theorem IsSigner.ready {x g a} (h : IsSigner O p x g a) : Ready O x g a :=
  ⟨h.1.keyed, h.2.i, h.2.root, h.2.session, fun _ _ hs hS => scaled_spec h.1.row h.2 hs hS⟩
end Rime.Tie.OpenTie
