import Refine.Rime.Proof.Gated.Session
/-! # Bound sessions: the order for two signers, and all claims on a signer -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess Keygen
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

theorem clear_spec (u w : Slice U8) (hu : u.val.length = 128) (hw : w.val.length = 128) : gate.clear_other u w ⦃ r =>
    bytes r.val = xorBytes ((bytes u.val).take 48) ((bytes w.val).drop 80) ++ ((bytes u.val).drop 48).take 32 ⦄ := by
  unfold gate.clear_other gate.PASS gate.GATE
  step as ⟨s, hs, _⟩
  refine spec_bind (to_vec_spec _) fun o ho => ?_
  have lo : o.val.length = 80 := by simp [ho, hs, hu]
  step as ⟨s1, back, h1, l1, hb⟩
  step as ⟨i, hi⟩
  step as ⟨s2, h2, _⟩
  have ei : i.val = 80 := by simp at hi; omega
  refine spec_bind (xor_spec _ _ (by simp [h1, h2, lo, hw, ei])) fun s3 h3 => (spec_ok _).2 ?_
  have l3 : s3.val.length = 48 := by rw [of_bytes h3, xorBytes_length]; simp [h1, h2, lo, hw, ei]
  rw [hb, List.setSlice!]
  simp only [List.take_zero, List.nil_append, zero_add, l3, lo, Nat.sub_zero, show min 48 80 = 48 from rfl]
  rw [List.take_of_length_le l3.le, bytes_append, h3, h1, h2, ho, hs, ei]
  simp [List.slice, bytes_take, bytes_drop, List.take_take, List.drop_take]
/-- With two signers, the peer is the one co-signer. -/
theorem one_beside {S : SignerSet (G φ κ)} {i : Fin ρ.n} (hi : i ∈ S.1) (t2 : ρ.t = 2) :
    ∃ p, beside i S = [p] ∧ ∀ j ∈ S.1, j ≠ i → j = p := by
  have := beside_length hi
  obtain ⟨p, e⟩ := List.length_eq_one_iff.1 (show (beside i S).length = 1 by omega)
  exact ⟨p, e, fun j hj n => List.mem_singleton.1 (e ▸ (mem_listOf ..).2 (Finset.mem_erase.2 ⟨n, hj⟩))⟩
variable [X : rime.Ext]
theorem early_spec [Gates] (hX : Computes φ O) (h : Ready O x g a) (q : session.Pending) {z hd S cms sum ctx msg}
    (hq : IsAsked g a q z (.reveal hd S cms sum ctx msg)) (y : Array U8 64#usize) (s : U16) (c m other : Slice U8) :
    pair.Signer.reveal_early x q y s c m other ⦃ r => if ρ.t ≠ 2 ∨ other.length ≠ 128 then r = .Err .Malformed else
      if ¬ (dig y = g.gid ∧ Approves s c m S ctx msg) then r = .Err .Refused else
        let y := sessionOf O g S cms sum ctx msg z.2.2; let w := valueAt a S z.1.sd y.ssid; let e := early a.i w (bytes other.val)
        ∃ r' o b, r = .Ok (r', o, b) ∧ bytes o.val = valueBytes a.i S w ∧ IsOpened g a r' hd (z.1, y) ∧
          bytes b.val = signRequest a.i hd S e.1 e.2 ⦄ := by
  have := big
  have mem : a.i ∈ S.1 := hq.2.2.1
  unfold pair.Signer.reveal_early session.Pending.impl.signers session.Signer.handle wipe.Wiped.new
  simp only [h.keyed.row.bound, Gates.on, if_true, bind_tc_ok, bind_assoc_eq, lift]
  refine spec_bind (value_len_any _) fun n hn => ?_
  have e : ((other.len != n || x.g.row.t != 2#u16) = true) ↔ ρ.t ≠ 2 ∨ other.length ≠ 128 := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, UScalar.eq_equiv, hn, h.keyed.row.t, or_comm]; simp
  refine spec_ite (fun d => (spec_ok _).2 (by rw [if_pos (e.1 d)])) fun d => ?_
  have d' := mt e.2 d
  simp only [if_neg d']
  have t2 : ρ.t = 2 := by omega
  have lo : other.val.length = 128 := by simp only [Slice.length] at d'; omega
  refine spec_bind (place_model hq.2.2.2.1.1 h.party) fun i hi => spec_bind (reveal_spec hX h q hq y s c m) fun r hr => ?_
  by_cases ap : ¬ (dig y = g.gid ∧ Approves s c m S ctx msg)
  · rw [if_pos ap] at hr; subst hr
    exact try_err _ _ (by simp only [Sess.residual, if_pos ap]; exact (spec_ok _).2 rfl)
  simp only [if_neg ap] at hr ⊢
  obtain ⟨⟨r', o⟩, rfl, z1, z2⟩ := hr
  generalize valueAt a S z.1.sd (sessionOf O g S cms sum ctx msg z.2.2).ssid = w at z1 ⊢
  obtain ⟨p, ep, lone⟩ := one_beside mem t2
  have ew : bytes o.val = w.1.bytes ++ (w.2 p).bytes := by rw [z1, valueBytes, ep]; simp
  have lw : o.val.length = 128 := by rw [of_bytes ew]; simp
  refine try_ok _ _ (spec_bind (clear_spec other o.deref lo (by simpa using lw)) fun th hth => ?_)
  refine spec_bind (Pₘ := fun u : alloc.vec.Vec U8 => bytes u.val = xorBytes ((bytes o.val).take 48) ((bytes other.val).drop 80) ++
    ((bytes o.val).drop 48).take 32) (spec_mono (clear_spec o.deref other (by simpa using lw) lo) fun _ e => by simpa using e) fun mine hm => ?_
  rw [deref_val] at hth
  have x1 : (xorBytes ((bytes other.val).take 48) ((bytes o.val).drop 80)).length = 48 := by simp [xorBytes_length, lo, lw]
  have x2 : (xorBytes ((bytes o.val).take 48) ((bytes other.val).drop 80)).length = 48 := by simp [xorBytes_length, lo, lw]
  have l1 : th.val.length = 80 := by rw [of_bytes hth, List.length_append, x1]; simp [lo]
  have l2 : mine.val.length = 80 := by rw [of_bytes hm, List.length_append, x2]; simp [lw]
  step as ⟨s2, e3, _⟩
  step as ⟨s3, e4, _⟩
  have own : bytes s2.val = (xor w.1 (fix 48 ((bytes other.val).drop 80))).bytes := by
    rw [e3, List.slice, List.drop_zero, bytes_take, hm, List.take_left' x2, bytes_xor, bytes_fix_self _ (by simp [lo]), ew,
      List.take_left' (length_B _)]
  have peer : bytes s3.val = (xor (fix 48 (bytes other.val)) ((w.2 p).drop 32 48)).bytes := by
    rw [e4, List.slice, List.drop_zero, bytes_take, hth, List.take_left' x1, bytes_xor, bytes_fix _ (by simp [lo]), gate_bytes, ew,
      List.drop_append, List.drop_of_length_le (by simp), length_B, List.nil_append]
  have l3 := of_bytes own; have l4 := of_bytes peer
  rw [length_B] at l3 l4
  refine spec_bind (Pₘ := fun u => bytes u.val = if rank S.1 a.i = 0 then bytes s2.val ++ bytes s3.val else bytes s3.val ++ bytes s2.val) ?_
    fun sds e5 => ?_
  · unfold pair.ordered
    refine spec_ite (fun c => ?_) fun c => ?_ <;> refine spec_mono (pack_join_spec _ _ (by simp; omega)) fun u hu => ?_ <;>
      simp only [decide_eq_true_eq, UScalar.eq_equiv, hi] at c
    · rw [hu, if_pos (by simpa using c), bytes_append]
    · rw [hu, if_neg (by simpa using c), bytes_append]
  have l5 : sds.val.length = 96 := by rw [of_bytes e5]; split_ifs <;> simp <;> omega
  refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun u hu => ?_
  step as ⟨s5, e6, _⟩
  refine spec_bind (pack_join_spec _ _ (by simp [hu, e6]; omega)) fun b hb => (spec_ok _).2 ⟨_, _, _, rfl, z1, z2, ?_⟩
  rw [own, peer, ← pair_seeds S.1 (S.2.trans t2) mem] at e5
  rw [hb, deref_val, hu, e6, bytes_append, bytes_append, deref_val, e5, to_slice_val, ← dig_bytes, z2.c.hd, bytes_drop, hth,
    List.drop_left' x1, signRequest, signBytes, ep, List.flatMap_singleton, early, bytes_fix _ (by simp [lo])]
  refine congrArg (fun y => _ ++ y ++ _) (List.flatMap_congr fun j hj => ?_)
  dsimp only
  split_ifs with c
  exacts [rfl, by rw [lone j ((mem_listOf ..).1 hj) c]]
omit X in
theorem OnAt.sign {α : Type} {b hd v c} {z : Res α} {P Q} {st : Store φ κ} (h : OnAt O g a hd v c b z P)
    (hs : st.revealed hd = some (v, c)) (f : ∀ sd x y, P sd x y → Q x y) : OnSign O g a st hd c b z Q := by
  refine ⟨h.1, fun hd' sd t e => ?_⟩
  have := h.2 hd' sd t e
  rw [step_sign, hs]
  split_ifs at this ⊢
  exacts [this, matches_mono this (f sd)]
omit X in
theorem revealed_at {q z hd S cms sum ctx msg} (hq : IsAsked g a q z (.reveal hd S cms sum ctx msg)) {st : Store φ κ}
    (hs : st.committed hd = some z) : let y := step O g a () (.reveal hd S cms sum ctx msg) st; let c := sessionOf O g S cms sum ctx msg z.2.2
    y.1 = some (valueAt a S z.1.sd c.ssid) ∧ y.2.1.revealed hd = some (z.1, c) := by
  rw [step_reveal O a () g st hd S cms sum ctx msg hq.2.2.1 hq.2.2.2.2.1, hs, Option.elim_some, if_pos hq.2.1]
  dsimp only
  rw [if_pos hq.2.2.2.2.2]
  exact ⟨rfl, Function.update_self ..⟩
/-- Reveal, and then a call f on the Sign request that refuses outside the mode μ. -/
theorem pair_claim [Gates] {α β : Type} (hX : Computes φ O) (h : Ready O x g a) {q z hd S cms sum ctx msg}
    (hq : IsAsked g a q z (.reveal hd S cms sum ctx msg)) {st : Store φ κ} (hs : st.committed hd = some z)
    (id : Array U8 64#usize) (s : U16) (c m other : Slice U8) (μ : Mode) (f : session.Revealed → Slice U8 → Result (Res α)) {P}
    (h1 : Form.mode ≠ μ → ∀ r b, f r b = ok (.Err .Refused))
    (h2 : Form.mode = μ → ∀ r c b, IsOpened g a r hd (z.1, c) → f r b ⦃ y => OnAt O g a hd z.1 c (bytes b.val) y fun _ => P ⦄)
    (k : alloc.vec.Vec U8 → core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res β)) {Q}
    (h3 : ∀ w y u, w.val.length = 128 → P y u → k w (.Continue y) ⦃ r => Gives r (Q (bytes w.val) · u) ⦄)
    (h4 : ∀ w e, k w (.Break (.Err e)) = ok (.Err e))
    (n : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) _ → Result (Res β))
    (h5 : ∀ z w b, n (.Continue (z, w, b)) = f z (alloc.vec.Vec.deref b) >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k w)
    (h6 : ∀ e, n (.Break (.Err e)) = ok (.Err e)) :
    (pair.Signer.reveal_early x q id s c m other >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= n) ⦃ r =>
      OnPair O μ g a st (dig id = g.gid ∧ Approves s c m S ctx msg) hd S cms sum ctx msg other r Q ⦄ := by
  have mr := revealed_at (O := O) hq hs
  unfold OnPair
  refine spec_bind (early_spec hX h q hq id s c m other) fun r hr => ?_
  by_cases d1 : ρ.t ≠ 2 ∨ other.length ≠ 128
  · rw [if_pos d1] at hr; subst hr
    exact try_err _ _ (h6 _ ▸ (spec_ok _).2 ((if_pos d1).mpr ⟨_, rfl, rfl⟩))
  by_cases d2 : ¬ (dig id = g.gid ∧ Approves s c m S ctx msg)
  · rw [if_neg d1, if_pos d2] at hr; subst hr
    exact try_err _ _ (h6 _ ▸ (spec_ok _).2 ((if_neg d1).mpr ((if_pos (.inl d2)).mpr ⟨_, rfl, rfl⟩)))
  simp only [if_neg d1, if_neg d2] at hr ⊢
  obtain ⟨r', w, b, rfl, z1, z2, z3⟩ := hr
  refine try_ok _ _ ?_
  rw [h5]
  by_cases md : Form.mode = μ
  swap
  · rw [h1 md, bind_tc_ok]
    exact try_err _ _ (h4 _ _ ▸ (spec_ok _).2 ((if_pos (.inr md)).mpr ⟨_, rfl, rfl⟩))
  simp only [if_neg (not_or.2 ⟨d2, not_not.2 md⟩)]
  have lw : w.val.length = 128 := by have := value_length hq.2.2.1 (valueAt a S z.1.sd (sessionOf O g S cms sum ctx msg z.2.2).ssid)
                                     have := of_bytes z1; omega
  refine spec_bind (h2 md r' _ _ z2) fun y hy => ?_
  have hy := (hy.sign mr.2 fun _ _ _ p => p).2 _ _ _ (by rw [deref_val]; exact z3)
  rw [if_neg (not_not.2 rfl)] at hy
  suffices (core.result.Result.Insts.CoreOpsTry.branch y >>= k w) ⦃ r => Matches r _ _ (Q (bytes w.val)) ⦄ from
    spec_mono this fun r hr => ⟨_, mr.1, _, mr.2, z1 ▸ hr⟩
  generalize (step O g a () (.sign hd _ _) _).1 = o at hy ⊢
  cases o
  · obtain ⟨e, rfl, u⟩ := hy
    exact try_err _ _ (h4 _ _ ▸ (spec_ok _).2 ⟨_, rfl, u⟩)
  · obtain ⟨y, rfl, u⟩ := hy
    exact try_ok _ _ (h3 w y _ lw u)
theorem signs [Gates] (hX : Computes φ O) (R : Links φ κ) (h1 : R.offer = IsOffer) (h2 : R.stamped = IsStamped) (h3 : R.asked = IsAsked)
    (h4 : R.opened = IsOpened) (h5 : R.flagged = IsFlagged O) (h : Ready O x g a) (st : Store φ κ) : Signs O R x g a st := by
  refine ⟨guards hX _ h1 h5 h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [h1, h2, h3, h4, h5]
  · intro fresh
    refine spec_mono (offer_spec hX h fresh) ?_
    rintro ⟨o, m⟩ ⟨e1, e2⟩
    exact ⟨_, congrArg Prod.fst (step_offer O a g st _), e1, e2⟩
  · intro o hd b fresh ho hs
    refine spec_mono (commit_spec hX h o ho b fresh) fun r ⟨c1, c2⟩ => ⟨c1, fun hd' salt S hds e => ?_⟩
    have := c2 _ _ _ _ e
    by_cases d : hd' ≠ hd ∨ a.i ∉ S.1 ∨ hds a.i ≠ hd
    · rwa [if_pos d] at this ⊢
    rw [if_neg d] at this ⊢
    simp only [not_or, not_not] at d
    rw [step_commit, if_pos ⟨hs, d.2⟩]
    dsimp only at this ⊢
    split_ifs at this ⊢
    · obtain ⟨z, e, p1, p2, p3⟩ := this
      exact ⟨z, e, p1, p2, _, Function.update_self .., p3⟩
    · exact this
  · exact fun c hd z b hc => read_claim h hc b
  · rintro q z hd S cms sum ctx msg ⟨-, -, -, ⟨s, -, -, e1, e2, -⟩, -⟩
    exact ⟨(spec_ok _).2 s, (spec_ok _).2 (by simpa using e1), (spec_ok _).2 (by simpa using e2)⟩
  · intro q z hd S cms sum ctx msg k s c m hq hs
    refine spec_mono (reveal_spec hX h q hq k s c m) fun r hr => ?_
    have := revealed_at (O := O) hq hs
    split_ifs at hr ⊢
    exacts [⟨_, this.1, _, this.2, hr⟩, ⟨_, hr, rfl⟩]
  · rintro r hd ⟨v, c⟩ b hr hs
    by_cases md : Form.mode = .plain
    · exact spec_mono (sign_on hX h md hr b) fun z hz => (if_neg (not_not.2 md)).mpr (hz.sign hs fun _ _ _ p => p.1)
    · rw [sign_other h md]; exact (spec_ok _).2 ((if_pos md).mpr ⟨_, rfl, rfl⟩)
  · rintro r hd ⟨v, c⟩ b hr hs
    by_cases md : Form.mode = .flags
    · exact spec_mono (flag_on hX h md hr b) fun z hz => (if_neg (not_not.2 md)).mpr (hz.sign hs fun _ _ _ p => p)
    · rw [flag_other h md]; exact (spec_ok _).2 ((if_pos md).mpr ⟨_, rfl, rfl⟩)
  · exact fun c b => wanted_other h Gates.mode c b
  · intro c hd z b hc
    refine spec_mono (read_pair_any h c b (P := fun b r => OnReveal a hd z b r fun y q => IsAsked g a q z y) (read_claim h hc) (L := 128)
      (by rw [Gates.on]; rfl)) fun r hr => ?_
    split_ifs at hr ⊢
    · exact ⟨_, hr, rfl⟩
    obtain ⟨e, rfl, p1, p2⟩ | ⟨q, w, rfl, ⟨p1, p2⟩, e⟩ := hr
    · refine ⟨fun n => ?_, fun hd' S cms sum ctx msg y => ?_⟩
      · obtain ⟨_, c, u⟩ := p1 n
        cases c; exact ⟨_, rfl, u⟩
      · have := p2 _ _ _ _ _ _ y
        split_ifs at this ⊢ <;> obtain ⟨_, c, u⟩ := this <;> cases c <;> exact ⟨_, rfl, u⟩
    · refine ⟨fun n => ?_, fun hd' S cms sum ctx msg y => ?_⟩
      · obtain ⟨_, c, _⟩ := p1 n
        cases c
      · have := p2 _ _ _ _ _ _ y
        split_ifs at this ⊢ <;> obtain ⟨_, c, u⟩ := this <;> cases c
        exact ⟨_, rfl, u, e⟩
  · intro q z hd S cms sum ctx msg k s c m other hq hs
    have := big
    refine pair_claim hX h hq hs k s c m other .plain _ (sign_other h) (fun md _ _ b hr => sign_on hX h md hr b) _ (fun w y u lw p => ?_)
      (fun _ => Sess.residual) _ (fun _ _ _ => rfl) Sess.residual
    refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    beta_reduce
    rw [ho, bytes_append, deref_val, deref_val, p.1]
  · intro q z hd S cms sum ctx msg k s c m other hq hs
    have := big; have := sizes ρ h.keyed.row.mem
    refine pair_claim hX h hq hs k s c m other .flags _ (flag_other h) (fun md _ _ b hr => flag_on hX h md hr b) _ (fun w y u lw p => ?_)
      (fun _ => Sess.residual) _ (fun _ _ _ => rfl) Sess.residual
    obtain ⟨fl, bits⟩ := y
    have lb := of_bytes p.1
    refine spec_bind (pack_join_spec _ _ (by simp at lb ⊢; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, p.2⟩
    rw [ho, bytes_append, deref_val, deref_val, p.1]
end Rime.Tie.Gated
