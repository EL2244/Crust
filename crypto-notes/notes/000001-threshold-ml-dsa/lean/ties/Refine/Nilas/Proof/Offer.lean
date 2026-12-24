import Refine.Nilas.Proof.Bridge
import Refine.Nilas.Proof.Certificate
import Refine.Nilas.Proof.Commit
import Refine.Nilas.Proof.Draw
import Refine.Nilas.Proof.Foreign
import Refine.Nilas.Proof.Vector
import Common.Tools.RingRot
/-! # Offer, Commit and the vouch of a party (party.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas
variable {O : Oracles} {grp : list.Group} {P : Nilas.Params} {L : Nilas.Committee Bytes} {set : ℕ}

/-! ## The vouch -/

theorem GroupIs.list (h : GroupIs O grp P L set) : ListHolds O set L grp.list := by
  obtain ⟨a, b, c, d, e, f, g, i, j, -⟩ := h
  refine ⟨a, b, c, d, e, f, g, i, ?_⟩
  rw [j]; exact ofFn_fix _ _ (first_length _ _)

theorem vouches (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Vouches O set P L := by
  intro X grp st id rnd hR hG h1 h2 h3
  have hn : st.party.val - 1 < L.keys.length := by have := hG.1.2.2.2.2; omega
  have hL : L.key st.party.val = some (L.keys.getD (st.party.val - 1) []) := by
    simp [Nilas.Committee.key, show st.party.val ≠ 0 by omega, List.getElem?_eq_getElem hn]
  unfold party.Statement.vouch
  apply spec_bind (digest_at_spec _ _ _ (by simpa using h3))
  intro b hb
  rw [deref_val, hG.2.2.2.2.2.2.2.2.1] at hb
  cases b
  · exact (spec_ok _).2 (by rw [if_pos (show fix 64 (bytes st.bytes.val) ≠ _ from fun c => nomatch hb.2 c)])
  rw [if_pos rfl]
  simp only [if_neg (not_not.2 (show fix 64 (bytes st.bytes.val) = _ from hb.1 rfl))]
  apply spec_bind (hG.list.key st.party)
  intro k hk
  rw [if_pos ⟨h1, h2⟩] at hk
  apply spec_bind (public_key_spec id)
  intro s hs
  rw [ne_of_eq _ (slice_eq _ _), hL, ← hk, ← hs]
  simp only [bind_tc_ok, Option.some.injEq, bytes_inj]
  by_cases c : k.val = s.val
  · simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true, lift, bind_tc_ok]
    refine spec_mono (identity_sign_any_spec hR id _ _ rnd) fun r hr => ?_
    rw [if_pos (by simp), to_slice_val, vouch_label, deref_val] at hr
    exact hr
  · simp [c]

/-! ## Draws into a vector -/

theorem draw_into (x : Slice U8) (a : Usize) (w : Std.Array I32 6#usize) (v : Slice Ints) (n : Usize) (N : ℕ)
    (hN : n.val = N) (hn : v.val.length = N) (hw : ∀ m, (weights w m).natAbs ≤ 2 ^ 13)
    (h : a.val + 4096 * used (weights w) * N ≤ x.val.length) :
    draw.vector x a w v n ⦃ r => r.val.length = N ∧ intVec N r.val = drawnVec N (weights w) (bytes x.val) a.val ∧
      Small q N r.val ⦄ := by
  subst hN
  refine spec_mono (vector_spec x a w v n hn.ge (fun m => (hw m).trans (by norm_num)) h) fun r ⟨h1, h2, _⟩ => ?_
  refine ⟨h1.trans hn, funext h2, fun i hi => ?_⟩
  rw [h2 ⟨i, by omega⟩]
  exact (drawn_abs hw _ _ _).trans_lt (by norm_num [q])

theorem Small.mono {m m' n : ℕ} {v : List Ints} (h : Small m n v) (hm : m ≤ m') : Small m' n v :=
  fun i hi => (h i hi).trans_le hm
theorem Within.mono {m m' n : ℕ} {v : List Words} (h : Within m n v) (hm : m ≤ m') : Within m' n v :=
  fun i hi => (h i hi).trans_le hm
theorem ofFn_array {N : Usize} (n : ℕ) (a : Std.Array U8 N) (h : N.val = n) : List.ofFn (Rust.fixed n a.val) = bytes a.val :=
  ofFn_fixed _ _ (a.property.trans h)
theorem eval_offer (f : (x : Nilas.Point Bytes P.b) → x.Ans) (a : Rho × Mat) (p i : ℕ) (s : Pair) (op : Seed) :
    eval f (Nilas.offer P a p L i s op) = some (⟨p, L, f (.list L), i, s, op, (f (.share (f (.list L)) i op)).1, none, none,
      fun _ => none, 0, 0, 0, fun _ => 0, []⟩, (f (.share (f (.list L)) i op)).1,
      image a.2 s + (f (.share (f (.list L)) i op)).2) := rfl
theorem ans_share (O : Oracles) (set b : ℕ) (h : Dig) (i : ℕ) (op : Seed) : ans O set b (.share h i op) =
    O.gq (label "nilas/share") (List.ofFn h ++ Nilas.le 1 i ++ List.ofFn op) := rfl
theorem ans_nonce (O : Oracles) (set b : ℕ) (k : Dig) (i : ℕ) (op : Seed) : ans O set b (.nonce k i op) =
    (fix 64 (first (O.g (label "nilas/nonce") (List.ofFn k ++ Nilas.le 1 i ++ List.ofFn op)) 64),
      padOf b (O.g (label "nilas/nonce") (List.ofFn k ++ Nilas.le 1 i ++ List.ofFn op))) := rfl

/-! ## Offer -/

theorem offers (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Offers O set P L := by
  intro X grp i seed lasting p hR hG
  obtain ⟨-, -, -, -, -, -, hn, -, hh, -, -, -, -, -, hrow, hρ, hA, -⟩ := hG
  obtain ⟨-, -, -, -, -, -, -, hw⟩ := hrow
  have big := usize_big
  have u1 := used_le (weights grp.row.s1)
  have u2 := used_le (weights grp.row.s2)
  have l1 := seed.property
  have l2 := lasting.property
  have l3 := grp.list.hash.property
  unfold party.Offer.new
  rw [K_val, L_val]
  split
  · simp_all
  step as ⟨j, hj⟩
  have ej : j.val = i.val := by rw [hj]; simp
  split
  · exact (spec_ok _).2 ⟨rfl, by scalar_tac⟩
  have r1 : 1 ≤ i.val := by scalar_tac
  have r2 : i.val ≤ L.n := by scalar_tac
  simp only [lift, bind_tc_ok, Array.to_slice_mut, to_vec_eq]
  apply spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)); intro in0 h0
  replace h0 : in0.val = seed.val := by simpa [alloc.vec.Vec.with_capacity] using h0
  apply spec_bind (extend_spec _ _ (by simp [h0]; omega)); intro in1 h1
  rw [h0] at h1
  apply spec_bind (extend_spec _ _ (by simp [h1]; omega)); intro in2 h2
  apply spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [h2, h1]; omega)); intro in3 h3
  apply spec_bind (length_spec _ _ (by simp; omega)); intro f hf
  step as ⟨i1, hi1⟩
  apply spec_bind (length_spec _ _ (by simp; omega)); intro f2 hf2
  step as ⟨i3, hi3⟩
  apply spec_bind (g_spec hR _ _ _); rintro bs ⟨hb, eb⟩
  have e5 : (5#usize).val = 5 := rfl
  have e6 : (6#usize).val = 6 := rfl
  rw [e5] at hf; rw [e6] at hf2
  have hin : bytes in3.deref.val = bytes seed.val ++ bytes lasting.val ++
      List.ofFn (ans O set P.b (.list L)) ++ Nilas.le 1 i.val := by
    rw [← hh, ofFn_array 64 _ rfl, le_one']; simp [h3, h2, h1]
  rw [to_slice_val, draw_share_label, hin, hi3, hi1, hf, hf2] at eb
  apply spec_bind (opening_from_spec _ _ (by simp; omega)); intro op hop
  step as ⟨sl, hsl, lsl⟩
  step as ⟨cp, hcp⟩
  have a0 := Array.from_slice_val (Array.repeat 64#usize 0#u8) cp (by rw [hcp]; simpa using lsl)
  generalize Array.from_slice (Array.repeat 64#usize 0#u8) cp = hd at a0 ⊢
  have hhd : Rust.fixed 64 hd.val = fix 64 ((bytes bs.deref.val).drop (48#usize).val) := by
    rw [a0, hcp, hsl, Rust.fixed, ← fix_of_take 64 (List.drop _ _)]
    simp [List.slice, bytes, List.map_take, List.map_drop]
  apply spec_bind (draw_into _ _ _ _ _ 5 rfl (by simp) (fun m => (hw m).1) (by simp; omega)); rintro v1 ⟨n1, d1, b1⟩
  step as ⟨i4, hi4⟩
  apply spec_bind (draw_into _ _ _ _ _ 6 rfl (by simp) (fun m => (hw m).2.1) (by simp; omega)); rintro v2 ⟨n2, d2, b2⟩
  apply spec_bind (vec_zeroize_spec _ _); intro _ _
  apply spec_bind (vec_zeroize_spec _ _); intro _ _
  have a1 := Array.from_slice_val (Array.repeat 5#usize (Array.repeat 256#usize 0#i32)) v1 n1
  have a2 := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#i32)) v2 n2
  apply spec_bind (image_spec _ _ _ _ hA (by rwa [a1]) (by rwa [a2])); rintro t ⟨wt, ht⟩
  apply spec_bind (pad_mod_q_spec hR _ _ _ _ (by simp; omega)); rintro ⟨dg, body⟩ ⟨hdg, wb, hbody⟩
  apply spec_bind (add_rotated_spec _ _ _ wb wt (by simp)); rintro body1 ⟨w1, e1⟩
  apply spec_bind (array_zeroize_spec _ _); intro _ _
  apply spec_bind (array_zeroize_spec _ _); intro _ _
  have hQ : vector.Q_BITS.val = 23 := by unfold vector.Q_BITS; rfl
  apply spec_bind (packed_len_spec _ _ (by omega) (by simp [hQ]; omega)); intro room hroom
  replace hroom : room.val ≤ 8192 := by rw [hroom, hQ]; simp
  step as ⟨room', _⟩
  apply spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)); intro head hhead
  replace hhead : head.val = dg.val := by simpa [alloc.vec.Vec.with_capacity] using hhead
  apply spec_bind (put_polys_spec _ _ _ _ (by simp) (by omega) (by omega)
    (by rw [hQ, to_slice_val]; exact w1.mono (by norm_num [q])) (by simp [hQ, hhead]; omega)); intro reply hr
  apply spec_bind (ct.open_spec _ _); intro a5 h5
  rw [deref_val, eb] at hop hhd d1 d2
  rw [hi4, hf] at d2
  have D : (intVec 5 v1.val, intVec 6 v2.val) = (shareDraw O grp.row (bytes seed.val) (bytes lasting.val)
      (ans O set P.b (.list L)) i.val).1 := by rw [d1, d2]; rfl
  have Do : Rust.fixed 48 op.val = (shareDraw O grp.row (bytes seed.val) (bytes lasting.val)
      (ans O set P.b (.list L)) i.val).2.1 := hop
  have Dh : Rust.fixed 64 hd.val = (shareDraw O grp.row (bytes seed.val) (bytes lasting.val)
      (ans O set P.b (.list L)) i.val).2.2 := by rw [hhd]; funext k; simp [fix, shareDraw]
  simp only [spec_ok, h5, eval_offer]
  generalize shareDraw O grp.row (bytes seed.val) (bytes lasting.val) (ans O set P.b (.list L)) i.val = d at D Do Dh ⊢
  rw [a1, a2, D] at ht
  simp only [to_slice_val, share_label] at hdg hbody
  rw [← ofFn_array 64 grp.list.hash rfl, hh, ← ofFn_array 48 op rfl, Do, ← ans_share O set P.b] at hdg hbody
  refine ⟨Dh, ⟨⟨rfl, rfl, rfl, r1, r2⟩, hh, hρ, ?_, ?_, Do, hdg, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ?_⟩
  · rw [a1, ← D]
  · rw [a1]; exact b1.mono (by norm_num [q])
  · rw [hr, hQ, hhead, to_slice_val, ← ofFn_array 64 dg rfl, hdg, e6, packed_body w1, e1, ht, hbody,
      show ((0#u16).val : ZMod 512) = 0 from rfl, rot_zero, add_comm]

/-! ## Commit -/

theorem commit_spec {X : nilas.Ext} (hR : Runs X O) (hG : GroupIs O grp P L set) (x : party.Share)
    (r : Nilas.Run Bytes P.b) (o : Nilas.Opened) (hS : HoldsShare O set P L x r o) (seed : Std.Array U8 64#usize) :
    @party.commit X x grp seed ⦃ out =>
      let d := nonceDraw O grp.row (bytes seed.val) (bytes x.secret.hedge.val) o.kid r.made
      let y := ans O set P.b (.nonce o.kid r.i d.2)
      if r.made < P.cap then ∃ n reply m, out = (.Ok (n, reply), { x with made := m }) ∧ m.val = r.made + 1 ∧
        HoldsNonce P n o.kid x.place.val ⟨d.1, d.2, y.1, none⟩ ∧
        bytes reply.val = List.ofFn y.1 ++ padBytes (ShortLived.enc P.b (image (aOf O).2 d.1) + y.2)
      else out = (.Err .Budget, x) ⦄ := by
  obtain ⟨T, cap, B, b, R, sh, no⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, hh, -, hcap, -, hb, -, hrow, hρ, hA, -⟩ := hG
  obtain ⟨⟨-, rh, ri, -⟩, xl, xρ, xS, -, -, hpl, hk, -, -, -, hm, -⟩ := hS
  dsimp only at hcap hb
  subst hb
  obtain ⟨w1, w2, -, -, -, hc, -, hw⟩ := hrow
  have big := usize_big
  have u1 := used_le (weights grp.row.y1)
  have u2 := used_le (weights grp.row.y2)
  have l1 := seed.property
  have l2 := x.secret.hedge.property
  have l3 := x.kid.property
  have l4 := (core.num.U32.to_le_bytes x.made).property
  have el : grp.list.hash = x.list := by
    rw [Array.eq_iff, ← fixed_inj (n := 64) (by simp) (by simp), hh, xl, rh]
  have eρ : grp.basis.rho = x.rho := by
    rw [Array.eq_iff, ← fixed_inj (n := 32) (by simp) (by simp), hρ, xρ]
  have hp : x.place.val < x.signers.val.length := by rw [← xS] at hpl; simpa [nats] using hpl
  unfold party.commit
  rw [K_val, L_val]
  simp only [array_ne, el, eρ, ne_eq, not_true, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  have hlt : r.made < cap := by scalar_tac
  simp only [lift, bind_tc_ok, Array.to_slice_mut, to_vec_eq, hlt, if_true]
  apply spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)); intro in0 h0
  replace h0 : in0.val = seed.val := by simpa [alloc.vec.Vec.with_capacity] using h0
  apply spec_bind (extend_spec _ _ (by simp [h0]; omega)); intro in1 h1
  rw [h0] at h1
  apply spec_bind (extend_spec _ _ (by simp [h1]; omega)); intro in2 h2
  apply spec_bind (extend_spec _ _ (by simp [h2, h1]; omega)); intro in3 h3
  step as ⟨m, em⟩
  apply spec_bind (length_spec _ _ (by simp; omega)); intro f hf
  step as ⟨i1, hi1⟩
  apply spec_bind (length_spec _ _ (by simp; omega)); intro f2 hf2
  step as ⟨i3, hi3⟩
  apply spec_bind (g_spec hR _ _ _); rintro bs ⟨hb, eb⟩
  have e5 : (5#usize).val = 5 := rfl
  have e6 : (6#usize).val = 6 := rfl
  rw [e5] at hf; rw [e6] at hf2
  have hin : bytes in3.deref.val = bytes seed.val ++ bytes x.secret.hedge.val ++ List.ofFn o.kid ++ Nilas.le 4 r.made := by
    rw [← hk, ofFn_array 64 _ rfl, le_eq, ← hm, ← u32_to_le]; simp [h3, h2, h1]
  rw [to_slice_val, draw_nonce_label, hin, hi3, hi1, hf, hf2] at eb
  apply spec_bind (opening_from_spec _ _ (by simp; omega)); intro op hop
  apply spec_bind (draw_into _ _ _ _ _ 5 rfl (by simp) (fun m => (hw m).2.2.1) (by simp; omega)); rintro v1 ⟨n1, d1, b1⟩
  step as ⟨i4, hi4⟩
  apply spec_bind (draw_into _ _ _ _ _ 6 rfl (by simp) (fun m => (hw m).2.2.2) (by simp; omega)); rintro v2 ⟨n2, d2, b2⟩
  apply spec_bind (vec_zeroize_spec _ _); intro _ _
  apply spec_bind (vec_zeroize_spec _ _); intro _ _
  have a1 := Array.from_slice_val (Array.repeat 5#usize (Array.repeat 256#usize 0#i32)) v1 n1
  have a2 := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#i32)) v2 n2
  apply spec_bind (image_spec _ _ _ _ hA (by rwa [a1]) (by rwa [a2])); rintro t ⟨wt, ht⟩
  apply spec_bind (enc_vector_spec _ _ w2 wt); rintro u ⟨wu, hu⟩
  step as ⟨i5, hi5⟩
  have e5' : i5.val = r.i := by rw [ri, hi5]; simp [nats, hp]
  apply spec_bind (pad_bits_spec vectors hR _ _ _ _ _ (by simp; omega) w1 w2); rintro ⟨dg, body⟩ ⟨hdg, wb, hbody⟩
  apply spec_bind (add_rotated_bits_spec _ _ _ _ w2 wu (by simp)); rintro body1 ⟨wb1, e1⟩
  apply spec_bind (array_zeroize_spec _ _); intro _ _
  apply spec_bind (array_zeroize_spec _ _); intro _ _
  apply spec_bind (array_zeroize_spec _ _); intro _ _
  apply spec_bind (packed_len_spec _ _ w1 (by simp; omega)); intro room hroom
  replace hroom : room.val ≤ 8192 := by rw [hroom]; simp; omega
  step as ⟨room', _⟩
  apply spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)); intro head hhead
  replace hhead : head.val = dg.val := by simpa [alloc.vec.Vec.with_capacity] using hhead
  apply spec_bind (put_polys_spec _ _ _ _ (by simp) w1 w2 (by rw [to_slice_val]; exact wb1) (by simp [hhead]; omega)); intro reply hr
  apply spec_bind (ct.open_spec _ _); intro a5 h5
  rw [deref_val, eb] at hop d1 d2
  rw [hi4, hf] at d2
  have D : (intVec 5 v1.val, intVec 6 v2.val) =
      (nonceDraw O grp.row (bytes seed.val) (bytes x.secret.hedge.val) o.kid r.made).1 := by rw [d1, d2]; rfl
  have Do : Rust.fixed 48 op.val = (nonceDraw O grp.row (bytes seed.val) (bytes x.secret.hedge.val) o.kid r.made).2 := hop
  rw [spec_ok, h5]
  generalize nonceDraw O grp.row (bytes seed.val) (bytes x.secret.hedge.val) o.kid r.made = d at D Do ⊢
  rw [a1, a2, D] at ht
  simp only [to_slice_val, nonce_label] at hdg hbody
  rw [← ofFn_array 64 x.kid rfl, hk, ← ofFn_array 48 op rfl, Do, e5'] at hdg hbody
  refine ⟨_, _, m, rfl, by omega, ⟨hk, rfl, ?_, ?_, Do, hdg, rfl⟩, ?_⟩
  · rw [a1, ← D]
  · rw [a1]; exact b1.mono (by norm_num [q])
  · rw [hr, hhead, to_slice_val, ← ofFn_array 64 dg rfl, hdg, e6, packed_pad wb1, e1, hu, ht, hbody,
      show ((0#u16).val : ZMod 512) = 0 from rfl, rot_zero, add_comm, ans_nonce]

theorem eval_commit (f : (x : Nilas.Point Bytes P.b) → x.Ans) (a : Rho × Mat) (y : Pair) (op : Seed)
    (r : Nilas.Run Bytes P.b) (o : Nilas.Opened) (ho : r.opened = some o) :
    eval f (Nilas.commit P a y op r) = some (if r.made < P.cap then
      (.ok ((f (.nonce o.kid r.i op)).1, ShortLived.enc P.b (image a.2 y) + (f (.nonce o.kid r.i op)).2),
        { r with nonces := Function.update r.nonces r.made (some ⟨y, op, (f (.nonce o.kid r.i op)).1, none⟩),
                 made := r.made + 1 })
      else (.error .budget, r)) := by
  unfold Nilas.commit
  rw [ho]
  dsimp only
  split <;> rfl

/-- A further nonce keeps the share's relation to its run. -/
theorem HoldsShare.made {x : party.Share} {r : Nilas.Run Bytes P.b} {o : Nilas.Opened} (h : HoldsShare O set P L x r o)
    (m : U32) (hm : m.val = r.made + 1) (hc : r.made < P.cap) (e : Nilas.Nonce P.b) :
    HoldsShare O set P L { x with made := m }
      { r with nonces := Function.update r.nonces r.made (some e), made := r.made + 1 } o := by
  obtain ⟨a, b, c, d, f, g, i, j, k, l, n, -, -, s⟩ := h
  refine ⟨a, b, c, d, f, g, i, j, k, l, n, hm, hc, fun n hn => ?_⟩
  have : r.made + 1 ≤ n := hn
  exact (Function.update_of_ne (by omega) _ _).trans (s n (by omega))

theorem commits (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Commits O set P L := by
  constructor
  · rintro X grp x r seed hR hG ⟨o, ho, hk, hS, rest⟩
    unfold party.Opened.commit
    apply spec_bind (commit_spec hR hG x.share r o hS seed)
    rintro ⟨res, s⟩ h
    refine (spec_ok _).2 ?_
    dsimp only at h ⊢
    by_cases c : r.made < P.cap
    · rw [if_pos c] at h
      obtain ⟨n, reply, m, e, hm, hn, hr⟩ := h
      cases e
      refine ⟨rfl, o, ho, ?_⟩
      rw [eval_commit _ _ _ _ r o ho, if_pos c]
      exact ⟨⟨o, ho, hk, hS.made m hm c _, rest⟩, ⟨_, Function.update_self .., hn⟩, hr⟩
    · rw [if_neg c] at h
      cases h
      refine ⟨rfl, o, ho, ?_⟩
      rw [eval_commit _ _ _ _ r o ho, if_neg c]
      exact ⟨rfl, o, ho, hk, hS, rest⟩
  · rintro X grp x r seed hR hG ⟨o, t, ho, hk, hS, rest⟩
    unfold party.Signer.commit
    apply spec_bind (commit_spec hR hG x.share r o hS seed)
    rintro ⟨res, s⟩ h
    refine (spec_ok _).2 ?_
    dsimp only at h ⊢
    by_cases c : r.made < P.cap
    · rw [if_pos c] at h
      obtain ⟨n, reply, m, e, hm, hn, hr⟩ := h
      cases e
      refine ⟨rfl, o, ho, ?_⟩
      rw [eval_commit _ _ _ _ r o ho, if_pos c]
      exact ⟨⟨o, t, ho, hk, hS.made m hm c _, rest⟩, ⟨_, Function.update_self .., hn⟩, hr⟩
    · rw [if_neg c] at h
      cases h
      refine ⟨rfl, o, ho, ?_⟩
      rw [eval_commit _ _ _ _ r o ho, if_neg c]
      exact ⟨rfl, o, t, ho, hk, hS, rest⟩

end Refine.Nilas
