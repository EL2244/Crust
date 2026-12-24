import Sylvanite.Proof.Leak.Said.Core
import Sylvanite.Spec.Traced.Says.Tokens
/-! What comparisons, base64url and the reader of wallets declassify. -/
open Aeneas Aeneas.Std Result sylvanite_tokens sylvanite_core.Shipped
namespace Sylvanite.Leak.Said
open Of.sylvanite_tokens Impl LeakCode LeakCode.Tokens Says.Tokens Plain
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem bytes_ct_eq (a b) : pubs (bytes.ct_eq.tr a b) = differ a.val b.val := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Tok.ct_eq_spec a b)
  read_marks []
  unfold bytes.ct_eq at e
  unfold differ
  dsimp only at e
  split
  · rw [if_neg (by scalar_tac)]
  rw [if_neg ‹_›] at e
  obtain ⟨x, h, e⟩ := bind_eq_ok e
  rw [if_pos (by scalar_tac), h, given_ok, top_bit]
  exact verdict (hr ▸ e) Tok.bytesV_inj

theorem mac_check (k m t) : pubs (mac.check.tr Of.shake.tr k m t) = check k m t := by
  read_marks []; simp only [check, Array.val_to_slice]

theorem ct_eq_dec (a b : Slice U8) : bytes.ct_eq.dec a b = ok (differ a.val b.val) := by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Tok.ct_eq_spec a b)
  rw [(bytes.ct_eq.dec.sound a b).run e, bytes_ct_eq]

/-- The two tests for padding, and whether encoding the result gives another string. -/
theorem b64_decode (s : Slice U8) : pubs (b64.decode.tr s) = decode s := by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Tok.decode_spec s)
  simp only [decode, e, given_ok]
  refine of_dec (b64.decode.dec.sound s) e ?_
  unfold b64.decode at e
  unfold b64.decode.dec
  dsimp only at e ⊢
  obtain ⟨p, h0, e⟩ := bind_eq_ok e
  obtain ⟨a, h1, e⟩ := bind_eq_ok e
  obtain ⟨n, h2, e⟩ := bind_eq_ok e
  obtain ⟨t, h3, e⟩ := bind_eq_ok e
  obtain ⟨o, h4, e⟩ := bind_eq_ok e
  obtain ⟨v, h5, e⟩ := bind_eq_ok e
  obtain ⟨b, h6, e⟩ := bind_eq_ok e
  have eq {α} {m : Result α} {x} {P : α → Prop} (h : m = ok x) (s : m ⦃ y => P y ⦄) : P x := by
    rw [h] at s; exact (WP.spec_ok _).1 s
  have ha := eq h1 (Tok.loose_spec s)
  have la : a.val.length = 3 * (s.val.length / 4) := by
    rw [← Tok.bytesV_len, ha, Sylvanite.Tok.length_loose, Tok.bytesV_len]
  have hb := eq h6 (Tok.ct_eq_spec _ _)
  simp only [Tok.bytesV_inj] at hb
  have lp : p.val ≤ 2 ∧ (s.length < 4 → p.val = 0) ∧ ∃ d, (if s.len < 4#usize then ok [] else do
      let i ← s.len - 2#usize
      let i1 ← s.index_usize i
      let b ← sylvanite_ct.public_bool (decide (i1 = 61#u8))
      if b = true then ok [[(decide (i1 = 61#u8)).toNat]] else do
        let i2 ← s.len - 1#usize
        let i3 ← s.index_usize i2
        ok ([[(decide (i1 = 61#u8)).toNat]] ++ [[(decide (i3 = 61#u8)).toNat]])) = ok d ∧
      d = if s.length < 4 then [] else [[(decide (s.val[s.length - 2]! = 61#u8)).toNat]] ++
        if s.val[s.length - 2]! = 61#u8 then [] else [[(decide (s.val[s.length - 1]! = 61#u8)).toNat]] := by
    split at h0
    · cases Result.ok_injective h0
      exact ⟨by simp, by simp, _, if_pos ‹_›, (if_pos (by scalar_tac)).symm⟩
    rename_i c
    obtain ⟨i, g1, h0⟩ := bind_eq_ok h0
    obtain ⟨x, g2, h0⟩ := bind_eq_ok h0
    have hi : i.val = s.length - 2 := by have := eq g1 (Usize.sub_spec (by scalar_tac)); scalar_tac
    have hx : x = s.val[s.length - 2]! := by
      rw [eq g2 (Slice.index_usize_spec s i (by scalar_tac)), ← hi, getElem!_pos _ _ (by scalar_tac)]
    simp only [sylvanite_ct.public_bool, bind_tc_ok] at h0 ⊢
    simp only [if_neg c, g1, g2, bind_tc_ok, if_neg (show ¬ s.length < 4 by scalar_tac), ← hx]
    split at h0
    · cases Result.ok_injective h0
      exact ⟨by simp, fun _ => absurd (by scalar_tac) c, by simp [of_decide_eq_true ‹decide (x = _) = true›]⟩
    rename_i q
    have q : ¬ x = 61#u8 := by simpa using q
    obtain ⟨j, g3, h0⟩ := bind_eq_ok h0
    obtain ⟨y, g4, h0⟩ := bind_eq_ok h0
    have hj : j.val = s.length - 1 := by have := eq g3 (Usize.sub_spec (by scalar_tac)); scalar_tac
    have hy : y = s.val[s.length - 1]! := by
      rw [eq g4 (Slice.index_usize_spec s j (by scalar_tac)), ← hj, getElem!_pos _ _ (by scalar_tac)]
    simp only [g3, g4, bind_tc_ok, ← hy]
    refine ⟨?_, fun _ => absurd (by scalar_tac) c, by by_cases w : y = 61#u8 <;> simp [q, w]⟩
    split at h0 <;> cases Result.ok_injective h0 <;> simp
  obtain ⟨l1, l2, d, hd, rfl⟩ := lp
  have hn : n.val = a.val.length - p.val := by have := eq h2 (Usize.sub_spec (by scalar_tac)); scalar_tac
  have lv : v.val.length = 4 * (s.val.length / 4) := by
    have lt := (eq h3 (alloc.vec.Vec.index_RangeTo_spec a ⟨n⟩ (by scalar_tac))).2
    have lo : o.deref.val.length = n.val := by
      rw [show o.deref.val = o.val by simp [alloc.vec.Vec.deref], eq h4 (Tok.to_vec_spec t)]; exact lt
    have ls : s.val.length ≤ Usize.max := s.property
    have k : 4 * ((n.val + 2) / 3) = 4 * (s.val.length / 4) := by simp only [Slice.length] at l2; omega
    rw [← Tok.bytesV_len, eq h5 (Tok.encode_spec _ (by simp only [Slice.length]; omega)), Sylvanite.Tok.length_b64,
      Tok.bytesV_len, lo, k]
  simp only [hd, h0, h1, h2, h3, h4, h5, bind_tc_ok, ct_eq_dec, differ]
  have dv : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  rw [dv] at hb ⊢
  split at e <;> cases Result.ok_injective e
  · have : v.val = s.val := of_decide_eq_true (hb ▸ ‹b = true›)
    simp [this, show s.val.length % 4 = 0 by rw [← this, lv]; omega]
  · have : v.val ≠ s.val := fun w => ‹¬ b = true› (hb ▸ decide_eq_true w)
    simp only [lv, Option.isNone_none, Slice.length, decide_eq_true_eq]
    congr 2
    by_cases q : s.val.length % 4 = 0
    · simp [q, show 4 * (s.val.length / 4) = s.val.length by omega, this]
    · simp [q, show ¬ 4 * (s.val.length / 4) = s.val.length by omega]

theorem get_be_dec {b n p} (e : message.get_be b n = ok (some p)) : message.get_be.dec b n = ok [[p.1.val]] := by
  unfold message.get_be at e
  obtain ⟨o, h, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨x, r⟩
  · cases Result.ok_injective e
  obtain ⟨i, h1, e⟩ := bind_eq_ok e
  simp only [sylvanite_ct.public64, bind_tc_ok] at e
  cases Result.ok_injective e
  simp [message.get_be.dec, h, h1]

theorem get_token_dec {b p} (e : message.get_token b = ok (some p)) : message.get_token.dec b =
    ok ([[p.1.kind.val]] ++ whole p.1.key_id.val) := by
  unfold message.get_token at e
  obtain ⟨o, h0, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨k, b1⟩; · cases Result.ok_injective e
  obtain ⟨o, h1, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨x1, b2⟩; · cases Result.ok_injective e
  obtain ⟨o, h2, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨x2, b3⟩; · cases Result.ok_injective e
  obtain ⟨o, h3, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨x3, b4⟩; · cases Result.ok_injective e
  obtain ⟨o, h4, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨x4, b5⟩; · cases Result.ok_injective e
  obtain ⟨o, h5, h6⟩ := WP.spec_imp_exists (Tok.get_be_spec b 2#usize (by decide))
  obtain rfl := Result.ok_injective (h5.symm.trans h0)
  have := Tok.cast16 h6
  simp only [lift, sylvanite_ct.public_slice, bind_tc_ok, uncurry_apply_pair] at e
  cases Result.ok_injective e
  simp [message.get_token.dec, get_be_dec h0, h0, h1, h2, h3, h4, lift, sylvanite_ct.public_slice, whole, Word.word, this]

theorem get_vec_dec {b p} (e : message.get_vec b 2#usize = ok (some p)) :
    message.get_vec.dec b 2#usize = ok [[p.1.length]] := by
  unfold message.get_vec at e
  obtain ⟨o, h0, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨k, r⟩; · cases Result.ok_injective e
  obtain ⟨o, h5, h6⟩ := WP.spec_imp_exists (Tok.get_len_spec r k)
  obtain rfl := Result.ok_injective (h5.symm.trans e)
  have : p.1.val.length = k.val := by simpa using ((Sylvanite.Tok.reads_getN _ _ _ _).1 h6).1
  simp [message.get_vec.dec, get_be_dec h0, this]

theorem get_held_dec {b p} (e : record.get_held b = ok (some p)) : record.get_held.dec b = ok (held p.1) := by
  unfold record.get_held at e
  obtain ⟨o, h0, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨t, b1⟩; · cases Result.ok_injective e
  obtain ⟨o, h1, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨x, b2⟩; · cases Result.ok_injective e
  obtain ⟨o, h4, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨z, b3⟩; · cases Result.ok_injective e
  simp only [sylvanite_ct.public_slice, bind_tc_ok, uncurry_apply_pair] at e
  split at e
  · obtain ⟨v, h2, e⟩ := bind_eq_ok e
    obtain ⟨v', h3, hv⟩ := WP.spec_imp_exists (Tok.to_vec_spec x)
    obtain rfl := Result.ok_injective (h3.symm.trans h2)
    cases Result.ok_injective e
    simp [record.get_held.dec, get_token_dec h0, h0, get_vec_dec h1, h1, get_be_dec h4, h4, held, whole, Word.word, hv, alloc.vec.Vec.length]
    scalar_tac
  · cases Result.ok_injective e

theorem held_loop {n x xs out rest}
    (h : Iter (fun (a, b, c, d) => record.get_all_held_loop.body n a b c d) x xs (out, rest, true))
    (hx : x.2.2.2.val ≤ n.val) :
    ∃ l, out.val = x.1.val ++ l ∧ x.2.2.2.val + l.length = n.val ∧
      pubs (xs.flatMap fun (a, b, c, d) => record.get_all_held_loop.body.tr n a b c d) = l.flatMap held := by
  generalize hy : (out, rest, true) = y at h
  induction h with
  | @done x y e =>
    obtain ⟨a, b, c, d⟩ := x
    have := of_dec (w := []) (record.get_all_held_loop.body.dec.sound n a b c d) e
    subst hy
    dsimp only at e
    unfold record.get_all_held_loop.body at e
    unfold record.get_all_held_loop.body.dec at this
    split at e
    · split at e
      · obtain ⟨_, _, e⟩ := bind_eq_ok e
        obtain ⟨_, _, e⟩ := bind_eq_ok e
        obtain ⟨_, _, e⟩ := bind_eq_ok e
        cases Result.ok_injective e
      · cases Result.ok_injective e
        exact ⟨[], by simp, by simp at *; scalar_tac, by simpa using this (by simp [*])⟩
    · cases Result.ok_injective e
  | @cont x x' xs y e it ih =>
    obtain ⟨a, b, c, d⟩ := x
    have := fun w => of_dec (w := w) (record.get_all_held_loop.body.dec.sound n a b c d) e
    dsimp only at e
    unfold record.get_all_held_loop.body at e
    unfold record.get_all_held_loop.body.dec at this
    split at e
    · split at e
      · obtain ⟨o, h0, e⟩ := bind_eq_ok e
        obtain ⟨⟨o1, r1, k1⟩, h1, e⟩ := bind_eq_ok e
        obtain ⟨i, h2, e⟩ := bind_eq_ok e
        cases Result.ok_injective e
        obtain ⟨i', h3, hi⟩ := WP.spec_imp_exists (U64.add_spec (x := d) (y := 1#u64) (by scalar_tac))
        obtain rfl := Result.ok_injective (h3.symm.trans h2)
        rcases o with _ | ⟨t, more⟩
        · cases Result.ok_injective h1
          cases it with
          | done e => simp [record.get_all_held_loop.body] at e; subst hy; simp at e
          | cont e _ => simp [record.get_all_held_loop.body] at e
        · obtain ⟨o2, h4, h1⟩ := bind_eq_ok h1
          cases Result.ok_injective h1
          obtain ⟨l, e1, e2, e3⟩ := ih (by simp at *; scalar_tac) hy
          have p : o1.val = a.val ++ [t] := by
            unfold alloc.vec.Vec.push at h4; dsimp only at h4; split at h4
            · cases Result.ok_injective h4; simp
            · exact absurd h4 fail_not_ok
          refine ⟨t :: l, by simp [e1, p], by simp at *; omega, ?_⟩
          simp only [List.flatMap_cons, pubs_append, e3]
          rw [this _ (by simp only [*, if_true]; exact get_held_dec h0)]
      · cases Result.ok_injective e
    · cases Result.ok_injective e

theorem read_wallet (b w) (e : record.read_wallet b = ok (some w)) : pubs (record.read_wallet.tr b) =
    if b.length = 0 then [] else [[w.version.val], [w.held.length]] ++ w.held.val.flatMap held := by
  refine of_dec (record.read_wallet.dec.sound b) e ?_
  unfold record.read_wallet at e
  unfold record.read_wallet.dec
  dsimp only at e ⊢
  split at e
  · rw [if_pos ‹_›, if_pos (by scalar_tac)]
  rw [if_neg ‹_›, if_neg (by scalar_tac)]
  obtain ⟨o, h0, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨v, b1⟩; · cases Result.ok_injective e
  obtain ⟨o, h1, e⟩ := bind_eq_ok e
  rcases o with _ | ⟨hs, b2⟩; · cases Result.ok_injective e
  simp only [uncurry_apply_pair] at e
  split at e <;> cases Result.ok_injective e
  unfold record.get_all_held at h1
  obtain ⟨o, h2, h1⟩ := bind_eq_ok h1
  rcases o with _ | ⟨n, b3⟩; · cases Result.ok_injective h1
  obtain ⟨⟨out, rest, k⟩, h3, h1⟩ := bind_eq_ok h1
  simp only [uncurry_apply_pair] at h1
  split at h1 <;> cases Result.ok_injective h1
  subst k
  have c : message.get_be b1 2#usize = ok (some (n, b3)) := by
    unfold record.get_count at h2
    obtain ⟨o, h4, h2⟩ := bind_eq_ok h2
    rcases o with _ | ⟨m, b4⟩; · cases Result.ok_injective h2
    simp only [lift, bind_tc_ok, uncurry_apply_pair] at h2
    split at h2 <;> cases Result.ok_injective h2
    exact h4
  have d := (record.get_all_held_loop.dec.sound _ _ _ _ _).run h3
  obtain ⟨xs, it⟩ := Iter.of_ok h3
  obtain ⟨l, e1, e2, e3⟩ := held_loop it (by simp)
  rw [record.get_all_held_loop.tr, it.tr, e3] at d
  have e1 : hs.val = l := by simpa using e1
  have e2 : l.length = n.val := by simpa using e2
  simp [get_be_dec h0, h0, record.get_all_held.dec, record.get_count.dec, get_be_dec c, h2, d, e1, e2, alloc.vec.Vec.length]

theorem message_get_be (b n) : pubs (message.get_be.tr b n) = number b n := by
  read_marks []
  simp only [number, message.get_be, givenSome, given_bind]
  congr 1; funext o; rcases o with _ | ⟨_, _⟩
  · rfl
  · simp only [Option.elim, uncurry_apply_pair, given_bind, sylvanite_ct.public64, given_ok]
theorem message_get_token (b) : pubs (message.get_token.tr b) =
    number b 2#usize ++ givenSome (message.get_token b) fun x => whole x.1.key_id.val := by
  read_marks []
  simp only [message.get_token, givenSome, given_bind]
  congr 2
  iterate 5
    funext o; rcases o with _ | ⟨_, _⟩
    · rfl
    simp only [Option.elim, uncurry_apply_pair, given_bind, lift, sylvanite_ct.public_slice, given_ok, Array.val_to_slice]
    congr 1
theorem one_held (b) (n : ℕ) : pubs (record.get_held.tr b) ++ givenSome (record.get_held b) (fun x => partly n x.2) = partly (n + 1) b := by
  rw [partly]; congr 1
  read_marks []
  obtain ⟨o, e, -⟩ := WP.spec_imp_exists (Tok.get_token_spec b)
  rw [e, List.append_assoc]; cases o <;> rfl

theorem partly_loop {n x xs y} (h : Iter (fun (a, b, c, d) => record.get_all_held_loop.body n a b c d) x xs y)
    (hx : x.2.2.2.val ≤ n.val) :
    (xs.flatMap fun s => if s.2.2.1 then if s.2.2.2 < n then pubs (record.get_held.tr s.2.1) else [] else []) =
      if x.2.2.1 then partly (n.val - x.2.2.2.val) x.2.1 else [] := by
  induction h with
  | @done x y e =>
    obtain ⟨a, b, c, d⟩ := x
    dsimp only at e hx ⊢
    unfold record.get_all_held_loop.body at e
    split at e
    · split at e
      · obtain ⟨_, _, e⟩ := bind_eq_ok e
        obtain ⟨_, _, e⟩ := bind_eq_ok e
        obtain ⟨_, _, e⟩ := bind_eq_ok e
        cases Result.ok_injective e
      · simp [*, show n.val - d.val = 0 by scalar_tac, show ¬ d.val < n.val by scalar_tac, partly]
    · simp [*]
  | @cont x x' xs y e it ih =>
    obtain ⟨a, b, c, d⟩ := x
    dsimp only at e hx ⊢
    unfold record.get_all_held_loop.body at e
    split at e
    swap; · cases Result.ok_injective e
    split at e
    swap; · cases Result.ok_injective e
    obtain ⟨o, h0, e⟩ := bind_eq_ok e
    obtain ⟨⟨o1, r1, k1⟩, h1, e⟩ := bind_eq_ok e
    obtain ⟨i, h2, e⟩ := bind_eq_ok e
    cases Result.ok_injective e
    obtain ⟨i', h3, hi⟩ := WP.spec_imp_exists (U64.add_spec (x := d) (y := 1#u64) (by scalar_tac))
    obtain rfl := Result.ok_injective (h3.symm.trans h2)
    rw [List.flatMap_cons, ih (by scalar_tac), show n.val - d.val = n.val - i'.val + 1 by scalar_tac, ← one_held, h0]
    simp only [*, if_true]
    rcases o with _ | ⟨t, more⟩
    · cases Result.ok_injective h1; rfl
    · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
      cases Result.ok_injective h1; rfl

theorem damaged (b : Slice U8) (e : record.read_wallet b = ok none) : pubs (record.read_wallet.tr b) =
    number b 8#usize ++ givenSome (message.get_be b 8#usize) fun (_, b) =>
      number b 2#usize ++ givenSome (record.get_count b record.MAX_HELD) fun (n, b) => partly n.val b := by
  read_marks [record.get_held]
  unfold record.read_wallet at e
  dsimp only at e
  split
  · rw [if_pos ‹_›] at e; cases Result.ok_injective e
  rw [if_neg ‹_›] at e
  obtain ⟨o, h0, e⟩ := bind_eq_ok e
  rw [h0]
  rcases o with _ | ⟨v, b1⟩; · rfl
  obtain ⟨o, h1, -⟩ := bind_eq_ok e
  unfold record.get_all_held at h1
  obtain ⟨o, h2, h1⟩ := bind_eq_ok h1
  simp only [givenSome, given_ok, Option.elim, h2]
  rcases o with _ | ⟨n, b2⟩; · rfl
  obtain ⟨_, h3, -⟩ := bind_eq_ok h1
  obtain ⟨xs, it⟩ := Iter.of_ok h3
  congr 2
  exact (each_iter it).trans (partly_loop it (by simp))

theorem record_read_wallet (b) : pubs (record.read_wallet.tr b) = readWallet b := by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Tok.read_wallet_spec b)
  unfold readWallet
  rcases r with _ | w <;> simp only [e]
  exacts [damaged b e, read_wallet b w e]

end Sylvanite.Leak.Said
