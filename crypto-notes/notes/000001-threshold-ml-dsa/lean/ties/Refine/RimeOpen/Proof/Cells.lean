import Refine.RimeOpen.Proof.Wraps
/-! # Lengths, places, high parts and picks at a line of the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
omit X in
theorem bits_open {row : params.Row} (hr : IsRowOpen row ℓ) : params.Row.bits row ⦃ r => r.val = bits ℓ.t ⦄ := by
  have s := line_sizes ℓ hr.mem
  have ht := hr.t
  unfold params.Row.bits
  simp only [hr.form, form_eq, decide_true, bind_tc_ok, if_true, lift]
  have hb : bits 2 = 11 ∧ bits 3 = 12 ∧ bits 4 = 12 ∧ bits 5 = 13 := by decide
  step as ⟨j, hj⟩
  have : ℓ.t = 2 ∨ ℓ.t = 3 ∨ ℓ.t = 4 ∨ ℓ.t = 5 := by omega
  rcases this with e | e | e | e <;> rw [e] at ht ⊢ <;> simp only [hb] <;> [
    (obtain rfl : j = 2046#u32 := UScalar.eq_of_val_eq (by simp [hj, ht]); have lz : (core.num.U32.leading_zeros 2046#u32).val = 21 := by decide);
    (obtain rfl : j = 3069#u32 := UScalar.eq_of_val_eq (by simp [hj, ht]); have lz : (core.num.U32.leading_zeros 3069#u32).val = 20 := by decide);
    (obtain rfl : j = 4092#u32 := UScalar.eq_of_val_eq (by simp [hj, ht]); have lz : (core.num.U32.leading_zeros 4092#u32).val = 20 := by decide);
    (obtain rfl : j = 5115#u32 := UScalar.eq_of_val_eq (by simp [hj, ht]); have lz : (core.num.U32.leading_zeros 5115#u32).val = 19 := by decide)] <;>
  · have b32 : core.num.U32.BITS.val = 32 := rfl
    step as ⟨r, hr⟩
    rw [hr, lz]; rfl
omit X in
theorem part_len_open {row : params.Row} (hr : IsRowOpen row ℓ) : params.Row.part_len row ⦃ r => r.val = 192 * bits ℓ.t ⦄ := by
  have s := line_sizes ℓ hr.mem
  have := hr.level.k
  unfold params.Row.part_len
  refine spec_bind (bits_open hr) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  simp at ha; rw [hc, ha, hb, this]; ring
omit X in
theorem at_open {row : params.Row} (hr : IsRowOpen row ℓ) {S : Finset (Fin ℓ.n)} (hS : S.card = ℓ.t) {s b : U16} {i : Fin ℓ.n}
    (hs : IsSet s S) (hb : IsParty b i) (hi : i ∈ S) : params.Row.at row s b ⦃ m => AtPlace ℓ m (placeOf ℓ i S) ⦄ := by
  have s6 := line_sizes ℓ hr.mem
  have hl := hr.places.length_eq
  unfold params.Row.at
  refine spec_bind (place_model hs hb) fun p hp => ?_
  have hr' := rank_lt hi
  have hpos : 0 < row.places.val.length := by omega
  step as ⟨m, hm⟩
  have hm' : m.val = rank S i % ℓ.places.length := by rw [hm, hp, ← hl]; rfl
  unfold AtPlace placeOf Line.place
  rw [hm', show (S.filter (· < i)).card = rank S i from rfl]
  rcases s6.2.2.2.2.2.2.1 with e | e
  · obtain ⟨x, hx⟩ : ∃ x, ℓ.places = [x] := by
      rcases hx : ℓ.places with _ | ⟨x, _ | _⟩ <;> simp [hx] at e; exact ⟨x, rfl⟩
    rw [hx, show [x].length = 1 from rfl, Nat.mod_one]
    rcases Nat.eq_zero_or_pos (rank S i) with z | z
    · simp [z]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show [x].length ≤ rank S i by rw [List.length_singleton]; exact z)]; rfl
  · have hlt : rank S i < ℓ.places.length := by rw [e, ← hS]; exact hr'
    rw [Nat.mod_eq_of_lt hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
omit X in
theorem z_open {row : params.Row} (hr : IsRowOpen row ℓ) {m : Usize} {P : Place} (h : AtPlace ℓ m P) : params.Row.z row m ⦃ z => z.val = P.Z ⦄ := by
  have hl := hr.places.length_eq
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hp : IsPlace row.places.val[m.val] ℓ.places[m.val] := hr.places.get (by omega) hm
  have sane := places_sane ℓ hr.mem _ (List.getElem_mem hm)
  have hd := hr.d
  unfold params.Row.z
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨p, hp'⟩
  step as ⟨z, hz⟩
  all_goals try (rw [hp', hp.v, hb, ha, hd]; unfold Sane at sane; scalar_tac)
  rw [hz, hp', hp.v, hb, ha, hd, Place.Z]; try ring
omit X in
/-- Each string of the right length is a list of padded values. That the list is unique is wraps_inj_t. -/
theorem wraps_any {t K : ℕ} (ht : 0 < bits t ∧ bits t ≤ 25) (b : Bytes) (hb : b.length = 192 * bits t * K) :
    ∃ x : Fin K → Wrap t, wraps x = b := ⟨_, wraps_of_t ht.2 b hb⟩
omit X in
theorem wraps_len {t K : ℕ} (x : Fin K → Wrap t) : (wraps x).length = 192 * bits t * K := wraps_len_t x
theorem mu_open (hX : Computes φ O) (h : Keyed O y g) (ctx msg : Slice U8) (hc : ctx.val.length < 256)
    (hl : 66 + ctx.val.length + msg.val.length ≤ Usize.max) : group.Group.mu y ctx msg ⦃ r =>
      bytes r.val = take 64 (hashAt O (take 64 (hashAt O g.pk.encode) ++ format (bytes ctx.val) (bytes msg.val))) ⦄ := by
  refine spec_mono (message_hash_spec hX y.tr ctx msg hc hl) fun r hr => ?_
  rw [hr, h.tr]
  exact (cut_take _ (by norm_num)).symm
/-! ## High parts, and the opened sums of the open form -/
omit X in
theorem high_open {row : params.Row} (hr : IsRowOpen row ℓ) (w : I32) (h : 0 ≤ w.val ∧ w.val < q) :
    session.high row w ⦃ r => r.val = w.val / 2 ^ 13 ⦄ := by
  unfold session.high
  simp only [hr.form, form_eq, decide_true, bind_tc_ok, if_true]
  step as ⟨a, ha⟩
  rw [ha, Int.shiftRight_eq_div_pow]; rfl
omit X in
theorem high_all_open {row : params.Row} (hr : IsRowOpen row ℓ) (w : Slice Poly) (h : Red w.val) :
    session.high_all row w ⦃ r => r.val.length = w.val.length ∧ ∀ i < 256 * w.val.length, coef r.val i = coef w.val i / 2 ^ 13 ⦄ :=
  Sess.map_polys (session.high_poly row) (fun x => x / 2 ^ 13) w fun p hp =>
    Sess.map_poly (session.high row) (fun x => x / 2 ^ 13) p fun k hk => high_open hr _ (h p hp k hk)
omit X in
theorem open_value_open {row : params.Row} (hr : IsRowOpen row ℓ) (x : I32) (h : 0 ≤ x.val ∧ x.val < 2 ^ 13) :
    session.open_value row x ⦃ r => r.val = ((2 * x.val + ℓ.t) * 2 ^ 12) % q ⦄ := by
  have hq : (q : ℤ) = 8380417 := rfl
  have ht := hr.t; have := line_sizes ℓ hr.mem
  have e1 : (IScalar.hcast .U32 x).val = x.val := by scalar_tac
  have e2 : (IScalar.hcast .U64 fips.Q).val = 8380417 := by unfold fips.Q; rfl
  unfold session.open_value
  simp only [hr.form, form_eq, decide_true, bind_tc_ok, if_true, lift]
  have f1 : (core.convert.num.FromU64U32.from (IScalar.hcast .U32 x)).val = (IScalar.hcast .U32 x).val := by scalar_tac
  have f2 : (core.convert.num.FromU64U16.from row.t).val = ℓ.t := by scalar_tac
  generalize core.convert.num.FromU64U32.from (IScalar.hcast .U32 x) = u at f1 ⊢
  generalize core.convert.num.FromU64U16.from row.t = t at f2 ⊢
  generalize IScalar.hcast .U64 fips.Q = Q at e2 ⊢
  have hu : u.val < 2 ^ 13 := by omega
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  have : e.val < 8380417 := by rw [he, e2]; exact Nat.mod_lt _ (by norm_num)
  have e3 : (UScalar.hcast .I32 e).val = e.val := by
    rw [UScalar.hcast_val_eq]; show Int.bmod _ (2 ^ 32) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [e3, he, hc, hb, ha, e2, Nat.shiftLeft_eq, hq, f1, f2]
  push_cast; rw [e1]
  have : (2 * x.val + (ℓ.t : ℤ)) * 4096 < U64.size := by norm_num [U64.size, U64.numBits]; omega
  rw [Int.emod_eq_of_lt (by omega) this]
omit X in
theorem open_all_open {row : params.Row} (hr : IsRowOpen row ℓ) (x : Slice Poly) (h : In 0 (2 ^ 13) x.val) :
    session.open_all row x ⦃ r => r.val.length = x.val.length ∧ ∀ i < 256 * x.val.length, coef r.val i = ((2 * coef x.val i + ℓ.t) * 2 ^ 12) % q ⦄ :=
  Sess.map_polys (session.open_poly row) (fun x => ((2 * x + ℓ.t) * 2 ^ 12) % q) x fun p hp =>
    Sess.map_poly (session.open_value row) (fun x => ((2 * x + ℓ.t) * 2 ^ 12) % q) p fun k hk => open_value_open hr _ (h p hp k hk)
omit X in
theorem unpad_open {b : ℕ} (hb : 0 < b ∧ b ≤ 25) (bits' : U32) (hb' : bits'.val = b) (pads : Slice (alloc.vec.Vec U8)) (a len : Usize)
    (hlen : len.val = 192 * b) (hp : ∀ p ∈ pads.val, a.val + 192 * b ≤ p.val.length) (x : Slice Poly) (hx : x.val.length = 6)
    (hx' : In 0 (2 ^ b) x.val) :
    session.unpad pads a len bits' x ⦃ r => r.val.length = 6 ∧ In 0 (2 ^ b) r.val ∧ ∀ i < 1536, (coef r.val i : ZMod (2 ^ b)) =
      coef x.val i - ((owned pads.val).map fun p => (((streamOf p).field a.val b i : ℕ) : ZMod (2 ^ b))).sum ⦄ := by
  unfold session.unpad session.unpad_loop
  refine index_loop _ (fun k (s : Slice Poly) => s.val.length = 6 ∧ In 0 (2 ^ b) s.val ∧ ∀ i < 1536, (coef s.val i : ZMod (2 ^ b)) =
    coef x.val i - (((owned pads.val).take k).map fun p => (((streamOf p).field a.val b i : ℕ) : ZMod (2 ^ b))).sum)
    _ _ _ _ (by simp) ⟨hx, hx', by simp⟩ ?_ ?_
  · rintro m it it' s hm e ⟨h1, -, h3⟩
    have hm' : m.val < pads.val.length := by simpa using hm
    have hw := hp _ (List.getElem_mem hm')
    have := pads.val[m.val].property
    unfold session.unpad_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨w, ew⟩
    subst ew
    step as ⟨i, hi⟩
    step as ⟨c, hc, hc'⟩
    have lc : c.val.length = 192 * b := by simp only [Slice.length] at hc'; omega
    refine spec_bind (pack_take_spec c bits' s.len (by omega) (by simp [h1, lc, hb']; ring_nf; omega)) fun pad ⟨p1, p2, _⟩ => ?_
    refine spec_bind (pack_add_wrapped_spec _ _ s bits' (by omega) (by simpa using p1)) fun s' ⟨q1, q2⟩ =>
      (spec_ok _).2 ⟨_, rfl, by simpa [h1] using q1, Sess.in_of fun i hi => ?_, fun j hj => ?_⟩
    · rw [q2 i (by simp only [Slice.length] at q1 ⊢; omega), hb']
      exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    · have f := field_take (n := 192) (b := b) ((bytes pads.val[m.val].val).drop a.val) hb.2 (show j < 8 * 192 from hj)
      rw [q2 j (by simp [Slice.length, h1]; omega), deref_val, p2 j (by simp [h1]; omega), List.take_add_one,
        List.getElem?_eq_getElem (by simpa [owned] using hm'), List.map_append, List.sum_append, ← sub_sub, ← h3 j hj, hc, List.slice,
        bytes_take, bytes_drop, show i.val - a.val = b * 192 by omega]
      simp only [hb', f, field_drop]
      rw [show (2 : ℤ) ^ b = (2 ^ b : ℕ) by norm_cast, ZMod.intCast_mod]
      simp [owned, sub_eq_add_neg]
  · rintro it it' s e h
    unfold session.unpad_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le, owned] using h⟩
omit X in
theorem field_after (u v : Bytes) (c b i : ℕ) : (streamOf (u ++ v)).field (u.length + c) b i = (streamOf v).field c b i := by
  rw [← field_drop, List.drop_left]
omit X in
theorem sum_listOf {n : ℕ} {M : Type} [AddCommMonoid M] (S : Finset (Fin n)) (f : Fin n → M) : ((listOf S).map f).sum = ∑ j ∈ S, f j := by
  rw [← List.sum_toFinset _ (listOf_nodup S)]
  congr 1; ext j; simp
omit X in
theorem forall2_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) :
    ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => cases hx
  | cons r _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨y, hy, h⟩ := ih hx; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
omit X in
theorem forall2_map {α β γ : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (f : α → γ) (g : β → γ)
    (e : ∀ x y, R x y → f x = g y) : l₁.map f = l₂.map g := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [e _ _ r, ih]
theorem opened_sum_open (h : Keyed O y g) (sum : Slice U8) {sm : Fin ℓ.K → Wrap ℓ.t} (hsum : bytes sum.val = wraps sm)
    (pads : Slice (alloc.vec.Vec U8)) {S : SignerSet (G φ κ)} {pick : Key} {sd : Fin ℓ.n → Seed}
    (hp : AreLivePads O g.gid S pick pads.val (listOf S.1) sd) (k : Usize) (hk : k.val < ℓ.K) :
    session.opened_sum y sum pads k ⦃ r => IsVq 6 r.val (dec ℓ.t (sm ⟨k.val, hk⟩ -
      (∑ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).2) (live ℓ.K pick ⟨k.val, hk⟩))) ⦄ := by
  obtain ⟨-, -, -, -, hK, -, -, hb1, hb2⟩ := line_sizes ℓ h.row.mem; have := Sess.big; have h6 := h.row.level.k
  have hb : 0 < bits ℓ.t ∧ bits ℓ.t ≤ 25 := by omega
  have ls : sum.val.length = 192 * bits ℓ.t * ℓ.K := by rw [Sess.of_bytes hsum, wraps_len_t]
  unfold session.opened_sum
  refine spec_bind (part_len_open h.row) fun n hn => ?_
  refine spec_bind (bits_open h.row) fun bb hbb => ?_
  simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have hnk : n.val * (k.val + 1) ≤ 192 * 13 * 125 := by
    rw [hn]; have : k.val + 1 ≤ 125 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb2) this
  have hmx : 192 * 13 * 125 + 64 ≤ Usize.max := by scalar_tac
  have hnk1 : n.val * k.val ≤ 192 * 13 * 125 := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hnk
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hnk2 : n.val * i1.val ≤ 192 * 13 * 125 := by rw [hi1]; exact hnk
  step as ⟨i2, hi2⟩
  have hii : i.val ≤ i2.val := by rw [hi, hi2, hi1]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hi2l : i2.val ≤ sum.val.length := by
    rw [hi2, hi1, ls, hn]; nlinarith [hk]
  rw [hn] at hi hi2
  step as ⟨c, hc, hc'⟩
  have lc : c.val.length = 192 * bits ℓ.t := by
    simp only [Slice.length] at hc'; rw [hi2, hi1, hi] at hc'; rw [hc', Nat.mul_succ]; omega
  refine spec_bind (pack_take_spec c bb _ (by omega) (by simp [h6, lc, hbb]; ring_nf; omega)) fun x ⟨x1, x2, x3⟩ => ?_
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [hn] at hi3
  refine spec_bind (unpad_open hb bb hbb pads i4 n hn (fun p hp' => ?_) x.slice (x1.trans h6) (hbb ▸ x3)) fun s ⟨s1, s2, s3⟩ => ?_
  · obtain ⟨j, -, hj, e⟩ := forall2_left hp hp'
    have := congrArg List.length e
    rw [Rust.bytes_length, List.length_append, length_B, wraps_len_t] at this
    rw [hi4, hi3, this]
    have : (k.val + 1) * (192 * bits ℓ.t) ≤ ℓ.K * (192 * bits ℓ.t) := Nat.mul_le_mul_right _ hk
    nlinarith
  have s2' : In 0 (2 ^ 13) s.val := fun a ha m hm => ⟨(s2 a ha m hm).1, lt_of_lt_of_le (s2 a ha m hm).2
    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb2)⟩
  refine spec_bind (open_all_open h.row s s2') fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
  have hq : (0 : ℤ) < q := by norm_num [q]
  refine ⟨r1.trans s1, Sess.in_of fun i hi => ?_, funext fun j => ?_⟩
  · rw [show (alloc.vec.Vec.mk r).val = r.val from rfl] at hi ⊢
    rw [r2 i (r1 ▸ hi)]
    exact ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩
  · have hj : j.val < 1536 := j.isLt
    set W := sm ⟨k.val, hk⟩ - (∑ jj ∈ S.1, (hs O (.cm g.gid jj S (sd jj))).2) (live ℓ.K pick ⟨k.val, hk⟩) with hW
    have pads_eq : (owned pads.val).map (fun p => (((streamOf p).field i4.val (bits ℓ.t) j : ℕ) : ZMod (2 ^ bits ℓ.t))) =
        (listOf S.1).map fun jj => (hs O (.cm g.gid jj S (sd jj))).2 (live ℓ.K pick ⟨k.val, hk⟩) j := by
      unfold owned; rw [List.map_map]
      refine forall2_map hp _ _ fun p jj ⟨hd, e⟩ => ?_
      simp only [Function.comp]
      have fa := field_after (B.bytes hd) (wraps fun m : Fin ℓ.K => (hs O (.cm g.gid jj S (sd jj))).2 (live ℓ.K pick m))
        (192 * bits ℓ.t * k.val) (bits ℓ.t) j.val
      rw [length_B] at fa
      rw [e, hi4, hi3, fa, field_wraps_t hb.2 _ ⟨k.val, hk⟩ j, ZMod.natCast_zmod_val]
    have e : (coef s.val j : ZMod (2 ^ bits ℓ.t)) = W j := by
      have f := field_take (n := 192) (b := bits ℓ.t) ((wraps sm).drop i.val) hb.2 (show j.val < 8 * 192 from hj)
      rw [s3 j hj, show (x.slice).val = x.val from rfl, x2 j (by omega), hc, List.slice, bytes_take, bytes_drop, hsum,
        show i2.val - i.val = bits ℓ.t * 192 by rw [hi2, hi, hi1, Nat.mul_succ]; omega]
      simp only [hbb, f, field_drop]
      rw [hi, add_zero, show 192 * bits ℓ.t * k.val = 192 * bits ℓ.t * (⟨k.val, hk⟩ : Fin ℓ.K).val from rfl,
        field_wraps_t hb.2 sm ⟨k.val, hk⟩ j, pads_eq, sum_listOf, Int.cast_natCast, ZMod.natCast_zmod_val, hW, Pi.sub_apply]
      congr 1; exact (Finset.sum_apply (live ℓ.K pick ⟨k.val, hk⟩) S.1 fun c => (hs O (.cm g.gid c S (sd c))).2).symm ▸ (Finset.sum_apply j S.1 _).symm
    have b := Sess.In.coef s2 (i := j) (by omega)
    have e' : coef s.val j = (W j).val := by
      rw [← e, ZMod.val_intCast, Int.emod_eq_of_lt b.1 (by exact_mod_cast b.2)]
    rw [vq, show (alloc.vec.Vec.mk r).val = r.val from rfl, r2 j (by omega), e', ZMod.intCast_mod, dec]
    push_cast; ring
theorem put_highs_open (h : Keyed O y g) (x : arith.Pair) {N : Pair} (hx : IsPair (2 ^ 21) x N) (out : alloc.vec.Vec Poly)
    (hl : out.val.length + 6 ≤ Usize.max) : session.put_highs y x out ⦃ r => ∃ v, r.val = out.val ++ v ∧ v.length = 6 ∧
      ∀ i : Fin (6 * 256), coef v i = (encodeHigh (Common.image g.A N) i).val ⦄ := by
  unfold session.put_highs
  refine spec_bind (image_spec y.a h.matrix x hx (by norm_num)) fun w hw => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (high_all_open h.row w.slice hw.2.1) fun s ⟨h1, h2⟩ => ?_
  have h6 : s.val.length = 6 := h1.trans hw.1
  refine spec_mono (extend_spec' _ (fun a => ?_) _ _ (by simpa [h6] using hl)) fun r hr => ⟨s.val, by simpa using hr, h6, fun i => ?_⟩
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun _ _ => rfl)
    exact e
  · have e := Sess.vq_val hw i
    have b := ZMod.val_lt (Common.image g.A N i)
    have := h2 i (by rw [show (w.slice).val = w.val from rfl, hw.1]; exact i.isLt)
    rw [this, show (w.slice).val = w.val from rfl, e, encodeHigh, Fin.val_ofNat, Nat.mod_eq_of_lt (by unfold q at b; omega)]
    push_cast; rfl
omit X in
theorem cm_read (gid : Dig) (j : Fin ℓ.n) (S : SignerSet (G φ κ)) (sd : Seed) (k : Index ℓ) :
    (hs O (.cm gid j S sd)).2 k = (O.shake256 (inputOpen (W := φ.world κ) (.cm gid j S sd))).wrap ℓ.t (64 + 192 * bits ℓ.t * k) := rfl
omit X in
theorem field_cm (hb : bits ℓ.t ≤ 25) (gid : Dig) (j : Fin ℓ.n) (S : SignerSet (G φ κ)) (sd : Seed) (k : Index ℓ) (i : Fin (6 * 256)) :
    (streamOf ((cmBytes O gid j S sd).drop 64)).field 0 (bits ℓ.t) (1536 * k + i) = ((hs O (.cm gid j S sd)).2 k i).val := by
  rw [cm_read, wrap_val_t, show 1536 * k.val + i.val = 8 * (192 * k) + i by ring, field_shift, field_drop]
  refine field_congr (n := 192) hb i.isLt fun p hp => ?_
  have : 192 * bits ℓ.t * (k.val + 1) ≤ 192 * bits ℓ.t * (ℓ.K + 4) := Nat.mul_le_mul_left _ k.isLt
  unfold cmBytes first
  rw [streamOf, getD_B _ ⟨64 + (0 + bits ℓ.t * (192 * k)) + p, by nlinarith⟩]; simp [Stream.cut]; ring_nf
/-- The padded commitments: the pad of the stream plus the high parts, as Commit sends them. -/
theorem padded_open (h : Keyed O y g) {j : Fin ℓ.n} {S : SignerSet (G φ κ)} {sd : Seed} (pad highs : Slice Poly) (b : U32) (hb : b.val = bits ℓ.t)
    (hi : Index ℓ → High) (h1 : highs.val.length = 6 * (ℓ.K + 4) ∧ ∀ (k : Index ℓ) (i : Fin (6 * 256)), coef highs.val (1536 * k + i) = (hi k i).val)
    (h2 : pad.val.length = 6 * (ℓ.K + 4) ∧ ∀ i < 1536 * (ℓ.K + 4),
      coef pad.val i = (streamOf ((cmBytes O g.gid j S sd).drop 64)).field 0 (bits ℓ.t) i) :
    pack.add_wrapped 1#i32 highs b pad ⦃ r => r.val.length = 6 * (ℓ.K + 4) ∧
      bitPack (bits ℓ.t) (fun i : Fin (r.val.length * 256) => (coef r.val i % 2 ^ bits ℓ.t).toNat) =
        wraps fun k : Index ℓ => (hi k).wrap + (hs O (.cm g.gid j S sd)).2 k ⦄ := by
  obtain ⟨-, -, -, -, hK, -, -, hb1, hb2⟩ := line_sizes ℓ h.row.mem
  refine spec_mono (pack_add_wrapped_spec 1#i32 highs pad b (by omega) (by simp [Slice.length, h1.1, h2.1])) fun r ⟨r1, r2⟩ => ?_
  have rl : r.val.length = 6 * (ℓ.K + 4) := by simpa [Slice.length, h2.1] using r1
  refine ⟨rl, ?_⟩
  rw [show r.val.length * 256 = 8 * (192 * (ℓ.K + 4)) by rw [rl]; ring]
  refine bitPack_wraps_t (by omega) _ (fun i => (coef r.val i % 2 ^ bits ℓ.t).toNat) (fun k i => ?_) rfl
  have hi' : 1536 * k.val + i.val < 256 * pad.val.length := by rw [h2.1]; have := k.isLt; have := i.isLt; omega
  rw [r2 _ (by simpa [Slice.length] using hi'), hb, h2.2 _ (by rw [h2.1] at hi'; omega), h1.2 k i, field_cm (by omega)]
  have hv : ((hi k i).val : ℕ) < 2 ^ bits ℓ.t := lt_of_lt_of_le (hi k i).isLt (by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ bits ℓ.t := Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [Pi.add_apply, ZMod.val_add, High.wrap, ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  rw [show ((1#i32).val : ℤ) = 1 from rfl, one_mul, add_comm ((_ : ℕ) : ℤ)]
  norm_cast
  exact Nat.mod_mod _ _
set_option maxRecDepth 20000 in
theorem steer_all_open (hX : Computes φ O) (h : Keyed O y g) (mu : Array U8 64#usize) (sum : Slice U8) {sm : Fin ℓ.K → Wrap ℓ.t}
    (hsum : bytes sum.val = wraps sm) (pads : Slice (alloc.vec.Vec U8)) {S : SignerSet (G φ κ)} {pick : Key} {sd}
    (hp : AreLivePads O g.gid S pick pads.val (listOf S.1) sd) : session.steer_all y mu sum pads ⦃ r =>
      let W (m : Fin ℓ.K) := dec ℓ.t (sm m - (∑ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).2) (live ℓ.K pick m))
      ArePicks g r.val (bytes mu.val) W fun m => steerAt (hashAt O) g.A g.key ℓ.hidden (bytes mu.val) (W m) ⦄ := by
  obtain ⟨-, -, -, -, hK', hh, -⟩ := line_sizes ℓ h.row.mem
  have := Sess.big; have hK := h.row.attempts
  let W (m : Fin ℓ.K) := dec ℓ.t (sm m - (∑ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).2) (live ℓ.K pick m))
  show session.steer_all y mu sum pads ⦃ r => ArePicks g r.val (bytes mu.val) W fun m => steerAt (hashAt O) g.A g.key ℓ.hidden (bytes mu.val) (W m) ⦄
  unfold session.steer_all session.steer_first session.steer_first_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec (Option rime.steer.Pick)) => v.val.length = m ∧ ∀ k : Fin ℓ.K, k.val < m →
    Option.Rel (fun x z => IsPick x (cells g.A ℓ.hidden (W k)) (bytes mu.val) z) v.val[k.val]!
      (steerAt (hashAt O) g.A g.key ℓ.hidden (bytes mu.val) (W k))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' v hm e ⟨h1, h2⟩
    unfold session.steer_first_loop.body session.steer_one
    simp only [e, bind_tc_ok, bind_assoc_eq]
    refine spec_bind (opened_sum_open h sum hsum pads hp m (by omega)) fun w hw => ?_
    refine spec_bind (steer_spec hX _ _ _ _ _ mu _ h.row.level h.table (by rw [h.row.hidden]; omega) h.row.filter rfl
      (W := W ⟨m.val, by omega⟩) (by rw [deref_val]; exact hw)) fun o ho => ?_
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, h1], fun k hk => ?_⟩
    rw [hv]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | c
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      exact h2 k c
    · have hmK : m.val < ℓ.K := by omega
      obtain rfl : k = ⟨m.val, hmK⟩ := Fin.ext c
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [h1]), h1, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      have hh' : y.row.hidden.val = ℓ.hidden := h.row.hidden
      rw [hh'] at ho
      exact ho
  · rintro it it' v e ⟨h1, h2⟩
    unfold session.steer_first_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.trans hK, fun k => h2 k (by rw [hK]; exact k.isLt)⟩
omit X in
theorem ArePicks.isSome {picks : Slice (Option rime.steer.Pick)} {mu W p} (h : ArePicks g picks.val mu W p) (k : Fin ℓ.K) :
    (picks.val[k.val]!).isSome = (p k).isSome := by
  have := h.2 k
  generalize picks.val[k.val]! = a, p k = b at this
  cases this <;> rfl
omit X in
theorem some_open {picks : Slice (Option rime.steer.Pick)} {mu W p} (h : ArePicks g picks.val mu W p) :
    session.some picks ⦃ r => r = true ↔ ∃ k, (p k).isSome ⦄ := by
  unfold session.some session.some_loop
  refine index_loop _ (fun m (b : Bool) => b = true ↔ ∃ k : Fin ℓ.K, k.val < m ∧ (p k).isSome) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro m it it' b hm e hb
    have hm' : m.val < ℓ.K := by simpa [h.1] using hm
    unfold session.some_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks m (by rw [h.1]; exact hm')) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_true, hb, ho, show ∀ o : Option rime.steer.Pick, core.option.Option.is_some o = o.isSome from fun _ => rfl,
      h.isSome ⟨m.val, hm'⟩]
    refine ⟨fun c => c.elim (fun ⟨k, a, b⟩ => ⟨k, by omega, b⟩) fun b => ⟨_, by simp, b⟩, fun ⟨k, a, b⟩ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 a with c | c
    exacts [.inl ⟨k, c, b⟩, .inr (by rwa [show (⟨m.val, hm'⟩ : Fin ℓ.K) = k from Fin.ext c.symm])]
  · intro it it' b e hb
    unfold session.some_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb.trans ⟨fun ⟨k, _, b⟩ => ⟨k, b⟩, fun ⟨k, b⟩ => ⟨k, by simp [h.1], b⟩⟩⟩
end Rime.Tie.OpenTie
