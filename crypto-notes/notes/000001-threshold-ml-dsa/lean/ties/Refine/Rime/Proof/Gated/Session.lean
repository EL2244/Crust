import Refine.Rime.Proof.Gated.Passes
/-! # The claims on a party in a bound session -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess Keygen
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

section
variable (g : Group (G φ κ)) (a : Held (G φ κ))
structure IsStamped (c : session.Committed) (hd : Dig) (z : Stamped φ κ) : Prop extends Commits g a c hd z.1 where
  (set : IsSet c.s z.2.1.1) (handles : bytes c.handles.val = members z.2.1.1 (z.2.2 ·))
def IsAsked (q : session.Pending) (z : Stamped φ κ) : Req φ κ → Prop
  | .reveal hd S cms sum ctx msg => IsStamped g a q.c hd z ∧ z.2.1 = S ∧ a.i ∈ S.1 ∧ Asks q S cms sum ctx msg ∧ ctx.length < 256 ∧
    cms a.i = z.1.commit
  | _ => False
structure IsOpened (r : session.Revealed) (hd : Dig) (z : Masked.Values ρ × Session φ κ) : Prop
    extends Reveals g a r hd (z.1, bare z.2) where
  full : r.c.handles.val ≠ []
end
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
theorem IsStamped.full (hρ : ρ ∈ served) {c hd z} (h : IsStamped g a c hd z) : c.handles.val.length = 64 * ρ.t ∧ c.handles.val ≠ [] := by
  have := sizes ρ hρ
  have l : c.handles.val.length = 64 * ρ.t := (of_bytes h.handles).trans (members_length ..)
  exact ⟨l, fun e => by rw [e] at l; simp at l; omega⟩
theorem set_small (hρ : ρ ∈ served) (S : Finset (Fin ρ.n)) : setNo S < 2 ^ 16 := by
  have := sizes ρ hρ
  exact (setNo_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem set_same {S S' : SignerSet (G φ κ)} (h : setNo S.1 = setNo S'.1) : S = S' := Subtype.ext (setNo_injective h)
theorem request_length (hd salt) (S : SignerSet (G φ κ)) (hds) : (commitRequest hd salt S hds).length = 98 + 64 * ρ.t := by
  simp only [commitRequest, List.length_append, members_length, length_B, le16, List.length_cons, List.length_nil]
theorem value_length {S : SignerSet (G φ κ)} {i : Fin ρ.n} (h : i ∈ S.1) (w) : (valueBytes i S w).length + 32 = 80 * ρ.t := by
  have := beside_length h
  rw [valueBytes, List.length_append, row_length, length_B]; omega
theorem sign_length {S : SignerSet (G φ κ)} {i : Fin ρ.n} (h : i ∈ S.1) (hd sd t) : (signRequest i hd S sd t).length = 32 + 80 * ρ.t := by
  have := beside_length h; have : S.1.card = ρ.t := S.2
  rw [signRequest, signBytes, List.length_append, List.length_append, row_length, row_length, listOf_length, length_B]; omega

variable [X : rime.Ext]
/-! ## Commit and Reveal -/
theorem commit_spec [Gates] (hX : Computes φ O) (h : Ready O x g a) (o : session.Offer) {hd : Dig} (ho : IsOffer g a o hd) (b : Slice U8)
    (fresh : Array U8 48#usize) : session.Signer.commit x o b fresh ⦃ r =>
      ((∀ hd' salt S hds, bytes b.val ≠ commitRequest (φ := φ) (κ := κ) hd' salt S hds) →
        Refuses r (if b.length = 96 ∨ b.length = 98 + 64 * ρ.t then .refused else .malformed)) ∧
      ∀ hd' salt S hds, bytes b.val = commitRequest hd' salt S hds → if hd' ≠ hd ∨ a.i ∉ S.1 ∨ hds a.i ≠ hd then Refuses r .refused else
        let v := stampedAt O a g hd salt S hds (seed fresh); let hd' : Dig := Tie.hs O (.handle (seed fresh))
        if ∀ k, (v.nonce k).isSome then Gives r fun z => bytes z.2.2.val = commitBytes (v.commit, paddedAt g v, hd') ∧
          IsOffer g a z.2.1 hd' ∧ IsStamped g a z.1 hd (v, S, hds) else Refuses r .nobody ⦄ := by
  have hρ := h.keyed.row.mem
  have len {hd' salt S hds} (e : bytes b.val = commitRequest (φ := φ) (κ := κ) hd' salt S hds) : b.length = 98 + 64 * ρ.t :=
    (of_bytes e).trans (request_length ..)
  refine spec_mono (commit_any hX h o b fresh) ?_
  rintro r (⟨rfl, c1, c2⟩ | ⟨q, ⟨q1, -, q3⟩ | ⟨q1, q2, q3, q4⟩, u⟩)
  · exact ⟨fun _ => ⟨_, rfl, by rw [if_neg (not_or.2 ⟨c1, c2⟩)]; rfl⟩, fun _ _ _ _ e => absurd (len e) c2⟩
  · rw [if_neg fun w => by rw [q1, Gates.on] at w; cases w.2.2.2] at u
    have l : b.length = 96 := by have := of_bytes q3; simpa using this
    exact ⟨fun _ => by rwa [if_pos (.inl l)], fun _ _ _ _ e => by have := len e; omega⟩
  refine ⟨fun no => ?_, fun hd' salt S hds e => ?_⟩
  · rw [if_pos (.inr q3)]
    rwa [if_neg fun w => ?_] at u
    obtain ⟨S, s1, s2, -⟩ := w.2.2.1 q1
    refine no (dig q.hd) (key q.salt) ⟨S, s2⟩ (fun j => fix 64 ((bytes q.handles.val).drop (64 * (listOf S).idxOf j))) ?_
    rw [commitRequest, members_eq S fun j => fix 64 ((bytes q.handles.val).drop (64 * (listOf S).idxOf j)),
      row_of _ (listOf_nodup S) _ (by rw [Rust.bytes_length, q2, listOf_length, s2]), dig_bytes, key_bytes, ← s1]
    exact q4
  rw [q4, commitRequest] at e
  obtain ⟨e, e4⟩ := List.append_inj e (by simp [le16])
  obtain ⟨e, e3⟩ := List.append_inj e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have st : IsSet q.s S.1 := Sess.le16_inj (by scalar_tac) (set_small hρ _) e3
  obtain rfl := dig_of e1
  obtain rfl : key q.salt = salt := inj_B.1 ((key_bytes _).trans e2)
  have li : Lists' a q ↔ a.i ∈ S.1 ∧ hds a.i = dig q.hd := by
    refine ⟨fun w => ?_, fun w _ => ⟨S.1, st, S.2, w.1, by rw [e4, members_slot hds w.1, w.2, dig_bytes]⟩⟩
    obtain ⟨S', s1, -, s3, s4⟩ := w q1
    obtain rfl : S' = S.1 := setNo_injective (s1.symm.trans st)
    exact ⟨s3, inj_B.1 (by rw [← members_slot hds s3, ← e4, s4, dig_bytes])⟩
  by_cases d : dig q.hd ≠ hd ∨ a.i ∉ S.1 ∨ hds a.i ≠ hd
  · rw [if_pos d]
    rwa [if_neg fun w => by have := li.1 w.2.2.1; have := w.1.trans ho.2; grind] at u
  rw [if_neg d]
  simp only [not_or, not_not] at d
  obtain ⟨rfl, d2, d3⟩ := d
  have tk : valuesOf O g a (tokenOf O g a q (seed fresh)) = stampedAt O a g (dig q.hd) (key q.salt) S hds (seed fresh) := by
    rw [tokenOf, q1, e4, st, ← dig_bytes, ← key_bytes]; rfl
  rw [if_pos ⟨ho.2.symm, ho.1, li.2 ⟨d2, d3⟩, q1.trans Gates.on.symm⟩, tk] at u
  dsimp only at u ⊢
  split_ifs at u ⊢
  · obtain ⟨z, e, p1, p2, p3, p4, p5⟩ := u
    exact ⟨z, e, p1, p2, p3, p4 ▸ st, p5 ▸ e4⟩
  · exact u
theorem read_claim (h : Ready O x g a) {c hd z} (hc : IsStamped g a c hd z) (b : Slice U8) :
    session.Signer.read_reveal x c b ⦃ r => OnReveal a hd z (bytes b.val) r fun y q => IsAsked g a q z y ⦄ := by
  have full := (hc.full h.keyed.row.mem).2
  refine spec_mono (read_reveal_spec h c b) fun r ⟨h1, h2⟩ => ⟨fun n => h1 fun y e => ?_, fun hd' S cms sum ctx msg e => ?_⟩
  · cases y with
    | reveal hd S cms sum ctx msg => exact n (.reveal hd S cms sum ctx msg) e
    | _ => cases e
  have := h2 hd' S cms sum ctx msg e
  rw [hc.hd, hc.commit, hc.set] at this
  by_cases d : hd' ≠ hd ∨ S ≠ z.2.1
  · rw [if_pos d]
    rwa [if_neg fun w => d.elim (· w.1) fun n => n (set_same (w.2.2.resolve_left full))] at this
  rw [if_neg d]
  simp only [not_or, not_not] at d
  obtain ⟨rfl, rfl⟩ := d
  rw [if_pos ⟨rfl, hc.owner, .inr rfl⟩] at this
  by_cases f : cms a.i = z.1.commit
  · rw [if_pos f] at this
    obtain ⟨q, e', rfl, ak⟩ := this
    rw [if_neg (not_not.2 f)]
    exact ⟨q, e', hc, rfl, e.1, ak, e.2.1, f⟩
  · rw [if_pos f]; rwa [if_neg f] at this
theorem reveal_spec (hX : Computes φ O) (h : Ready O x g a) (q : session.Pending) {z hd S cms sum ctx msg}
    (hq : IsAsked g a q z (.reveal hd S cms sum ctx msg)) (k : Array U8 64#usize) (s : U16) (c m : Slice U8) :
    session.Signer.reveal x q k s c m ⦃ r => if ¬ (dig k = g.gid ∧ Approves s c m S ctx msg) then r = .Err .Refused else Gives r fun w =>
        let y := sessionOf O g S cms sum ctx msg z.2.2
        bytes w.2.val = valueBytes a.i S (valueAt a S z.1.sd y.ssid) ∧ IsOpened g a w.1 hd (z.1, y) ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  obtain ⟨cm, rfl, mem, ⟨st, e1, e2, rfl, rfl, room⟩, hc, -⟩ := hq
  obtain ⟨lh, full⟩ := cm.full h.keyed.row.mem
  unfold session.Signer.reveal
  refine spec_bind (under_spec h _ _) fun o ho => spec_ite (fun ok => ?_) fun no => (spec_ok _).2 (by
    rw [if_pos fun w => no (ho.2 ⟨w.1, cm.owner⟩)])
  have hk := (ho.1 ok).1
  refine spec_bind (approves_spec ..) fun u hu => ?_
  rw [deref_val, deref_val, st] at hu
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by rw [if_pos (show ¬ (_ ∧ Approves s c m _ _ _) from fun w => d (hu.2 w.2))])
  simp only [if_neg (not_not.2 (show dig k = g.gid ∧ Approves s c m _ _ _ from ⟨hk, hu.1 d⟩))]
  refine spec_bind (mu_spec hX h.keyed _ _ (by simpa using hc) (by simpa using room)) fun mu hm => ?_
  rw [deref_val, deref_val] at hm
  refine spec_bind (Pₘ := fun r => dig r = (sessionOf O g z.2.1 cms sum (bytes q.ctx.val) (bytes q.msg.val) z.2.2).ssid) ?_ fun id hid => ?_
  · have l3 := of_bytes e1; have l4 := of_bytes e2
    rw [members_length] at l3; rw [wraps_length] at l4
    unfold session.Signer.session_id
    simp only [lift, bind_tc_ok]
    refine spec_bind (h_frame "session" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
    refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
    refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
    refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, l3⟩ => ?_
    refine spec_bind (part_frame a3 _ (by simp at l1 l2 ⊢; omega)) fun f ⟨a4, l4⟩ => ?_
    refine spec_bind (part_frame a4 _ (by simp at l1 l2 l4 ⊢; omega)) fun f ⟨a5, l5⟩ => ?_
    step as ⟨e, he⟩
    rw [if_neg (by simp [he, full])]
    refine spec_bind (part_frame a5 _ (by simp at l1 l2 l4 l5 ⊢; omega)) fun f ⟨a6, _⟩ => ?_
    refine spec_mono (public_frame hX a6 _) fun r hr => dig_of ?_
    rw [hr, to_slice_val, to_slice_val, deref_val, deref_val, deref_val, ← dig_bytes x.g.gid, h.keyed.gid, st, e1, e2, hm, cm.handles]
    rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun w hw => ?_
  step as ⟨e, he⟩
  rw [if_neg (by simp [he, full])]
  refine spec_bind (gate_spec hX h st mem id w (sd := z.1.sd) (by rw [hw, to_slice_val, ← seed_bytes, cm.sd])) fun w' hw' => ?_
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  exact (spec_ok _).2 ⟨_, rfl, hid ▸ hw', ⟨cm.1, mem, st, hm, hid, e1, e2⟩, full⟩

/-! ## Sign -/
variable {r : session.Revealed} {hd : Dig} {v : Masked.Values ρ} {c : Session φ κ}
omit X in
theorem taggers_spec (h : Ready O x g a) (hr : IsOpened g a r hd (v, c)) :
    session.Signer.taggers x r ⦃ o => AreParties o.val (beside a.i c.S) ⦄ := by
  have := sizes ρ h.keyed.row.mem
  unfold session.Signer.taggers
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, hr.full])]
  exact others_in_model (n := ρ.n) (by omega) hr.set h.party
variable (a c) in
/-- The first co-signer whose tag is false. -/
def untagged (t : Fin ρ.n → Key) : Option (Fin ρ.n) :=
  (beside a.i c.S).find? fun j => @decide (t j ≠ (φ.F (a.pairKeys j) 4 (j.val + 1) c.ssid).cut 0 32) (propDecidable _)
theorem pads_short (h : Ready O x g a) (hr : IsOpened g a r hd (v, c)) (b : Slice U8) (l : b.length ≠ 32 + 80 * ρ.t) :
    session.Signer.pads x r b ⦃ z => z = .Err .Malformed ⦄ := by
  have := sizes ρ h.keyed.row.mem
  have lS : (listOf c.S.1).length = ρ.t := by rw [listOf_length, c.S.2]
  have lb := beside_length (S := c.S) hr.mem
  unfold session.Signer.pads
  refine spec_bind (members_model (n := ρ.n) (S := c.S.1) (by omega) hr.set) fun ms hm => spec_bind (taggers_spec h hr) fun os ho => ?_
  have lm : ms.val.length = (listOf c.S.1).length := by simpa only [nats_length, List.length_map] using congrArg List.length hm
  have lo : os.val.length = (beside a.i c.S).length := by simpa only [nats_length, List.length_map] using congrArg List.length ho
  refine spec_bind (read_sign_spec _ _ ⟨by simp; omega, by simp; omega⟩ b) ?_
  rintro _ (⟨hd, sds, t, rfl, l1, l2, e⟩ | ⟨rfl, -⟩)
  · have := of_bytes e
    simp at this l1 l2 l; omega
  · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 rfl)
theorem pads_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsOpened g a r hd (v, c)) (b : Slice U8) {hd' sd t}
    (hb : bytes b.val = signRequest a.i hd' c.S sd t) : session.Signer.pads x r b ⦃ z => if hd' ≠ hd then z = .Err .Refused else
      (unopened O g (listOf c.S.1) sd c.commits).elim
        ((untagged a c t).elim (∃ p, z = .Ok p ∧ ArePads g O p.val (listOf c.S.1) sd) fun _ => Refuses z .nobody)
        fun _ => Refuses z .nobody ⦄ := by
  have := sizes ρ h.keyed.row.mem
  have lS : (listOf c.S.1).length = ρ.t := by rw [listOf_length, c.S.2]
  have lb := beside_length (S := c.S) hr.mem
  have l := (of_bytes hb).trans (sign_length (S := c.S) hr.mem ..)
  unfold session.Signer.pads
  refine spec_bind (members_model (n := ρ.n) (S := c.S.1) (by omega) hr.set) fun ms hm => spec_bind (taggers_spec h hr) fun os ho => ?_
  have lm : ms.val.length = (listOf c.S.1).length := by simpa only [nats_length, List.length_map] using congrArg List.length hm
  have lo : os.val.length = (beside a.i c.S).length := by simpa only [nats_length, List.length_map] using congrArg List.length ho
  refine spec_bind (read_sign_spec _ _ ⟨by simp; omega, by simp; omega⟩ b) ?_
  rintro _ (⟨hd1, sds, ts, rfl, l1, l2, e⟩ | ⟨rfl, e⟩)
  swap; · simp at e; omega
  rw [hb, signRequest, signBytes] at e
  obtain ⟨e, e3⟩ := List.append_inj e (by rw [List.length_append, row_length, lS]; simp at l1 ⊢; omega)
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u hu => spec_bind (owns_spec h _) fun w hw => ?_
  have hu' : (u && w) = true ↔ hd' = hd := by
    rw [Bool.and_eq_true, hw, hu, decide_eq_true_eq, to_slice_val, to_slice_val, dig_inj, hr.c.hd, dig_of e1.symm]
    exact and_iff_left hr.c.owner
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by rw [if_pos (mt hu'.2 d)])
  simp only [if_neg (not_not.2 (hu'.1 d))]
  refine spec_bind (open_seeds_spec hX h.keyed _ (l := listOf c.S.1) (by simpa using hm) (by omega) _ _ (sd := sd) (d := c.commits)
    (by simpa using e2.symm) (by rw [deref_val, hr.cms]; exact members_eq ..)) ?_
  rintro ⟨pads, bad⟩ ⟨p1, p2⟩
  dsimp only at p1 p2
  generalize unopened O g (listOf c.S.1) sd c.commits = z at p2 ⊢
  cases z with
  | none =>
    refine spec_ite (fun d => absurd (UScalar.eq_of_val_eq p2 : bad = 0#u16) (bne_iff_ne.1 d)) fun _ => ?_
    refine spec_bind (untagged_spec hX h (S := c.S) (by simpa using ho) _ (t := t) (by simpa using e3.symm) _) fun y hy => ?_
    rw [show dig r.ssid = c.ssid from hr.ssid] at hy
    change y.val = (untagged a c t).elim 0 (·.val + 1) at hy
    generalize untagged a c t = z at hy ⊢
    cases z with
    | none => rw [if_pos (UScalar.eq_of_val_eq hy)]; exact (spec_ok _).2 ⟨_, rfl, p1⟩
    | some j =>
      have hy' : y.val = j.val + 1 := hy
      rw [if_neg fun e => by rw [e] at hy'; simp at hy']
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  | some j =>
    have p2' : bad.val = j.val + 1 := p2
    have nz : bad ≠ 0#u16 := fun e => by rw [e] at p2'; simp at p2'
    refine spec_ite (fun _ => ?_) fun d => absurd (bne_iff_ne.2 nz) d
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun e he => ?_
    unfold session.unopened
    rw [he, List.isEmpty_eq_false_iff.2 hr.full, if_neg Bool.false_ne_true, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem steer_at (hX : Computes φ O) (h : Ready O x g a) (hr : IsOpened g a r hd (v, c)) (b : Slice U8) {hd' sd t}
    (hb : bytes b.val = signRequest a.i hd' c.S sd t) : session.Signer.steer x r b ⦃ z => if hd' ≠ hd then z = .Err .Refused else
      Matches z (signedAt O a g c v sd t) (signBlame O g.gid a c sd t) (Steers O g a v (bare c) sd) ⦄ := by
  unfold session.Signer.steer
  refine spec_bind (pads_spec hX h hr b hb) fun z hz => ?_
  by_cases d : hd' ≠ hd
  · rw [if_pos d] at hz; subst hz
    exact try_err _ _ (by simp only [Sess.residual, if_pos d]; exact (spec_ok _).2 rfl)
  simp only [if_neg d] at hz ⊢
  have blame : signBlame O g.gid a c sd t = (unopened O g (listOf c.S.1) sd c.commits).elim
      ((untagged a c t).elim .refused fun _ => .nobody) fun _ => .nobody := by
    unfold signBlame
    cases e : unopened O g (listOf c.S.1) sd c.commits with
    | none =>
      rw [if_neg fun ⟨j, hj, n⟩ => List.find?_eq_none.1 e j ((mem_listOf ..).2 hj) (decide_eq_true n)]
      show ((untagged a c t).map _).getD _ = _
      cases untagged a c t <;> rfl
    | some j =>
      rw [if_pos ⟨j, (mem_listOf ..).1 (List.mem_of_find?_eq_some e), by have := List.find?_some e; exact of_decide_eq_true this⟩]
      rfl
  have tg : Tagged a c t ↔ untagged a c t = none := by
    simp only [Tagged, untagged, passAt, tag_cut, List.find?_eq_none, beside, mem_listOf, decide_eq_true_eq, ne_eq, not_not]; rfl
  simp only [signedAt, signAt, pad_eq, opens_iff, blame, tg]
  change Option.elim (unopened O g (listOf (bare c).S.1) sd (bare c).commits) _ _ at hz
  change _ ⦃ z => Matches z _ (Option.elim (unopened O g (listOf (bare c).S.1) sd (bare c).commits) _ _) _ ⦄
  generalize unopened O g (listOf (bare c).S.1) sd (bare c).commits = u at hz ⊢
  generalize untagged a c t = u' at hz ⊢
  cases u with
  | some j =>
    obtain ⟨e, rfl, he⟩ := hz
    rw [if_neg (c := _ ∧ _) (by simp), ite_self]
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 ⟨e, rfl, he⟩)
  | none =>
    cases u' with
    | some j =>
      obtain ⟨e, rfl, he⟩ := hz
      rw [if_neg (by simp)]
      exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 ⟨e, rfl, he⟩)
    | none =>
      obtain ⟨pads, rfl, hp⟩ := hz
      rw [if_pos rfl]
      refine try_ok _ _ (spec_bind (open_pads_spec _) fun _ _ => spec_bind (steer_all_spec hX h.keyed r.mu _ (l := listOf (bare c).S.1)
        (by simpa using hr.sum) _ (by rw [deref_val]; exact hp)) fun pk hk => ?_)
      rw [hr.mu] at hk
      refine spec_bind (some_spec (picks := pk.deref) (by simpa using hk)) fun s hs => spec_ite (fun e => ?_) fun e => ?_
      · rw [if_pos ⟨rfl, hs.1 e⟩]
        refine spec_bind (challenges_spec hX h.keyed r.ssid (picks := pk.deref) (by simpa using hk)) fun lb hl => ?_
        exact (spec_ok _).2 ⟨_, rfl, hk, funext fun k => by
          rw [hl, hr.ssid]; unfold answersAt answersBy picksAt; with_reducible rfl⟩
      · rw [if_neg fun w => e (hs.2 w.2)]
        exact (spec_ok _).2 ⟨_, rfl, rfl⟩
omit X in
theorem sign_of {S : SignerSet (G φ κ)} {i : Fin ρ.n} (hi : i ∈ S.1) (b : Bytes) (h : b.length = 32 + 80 * ρ.t) :
    ∃ hd sd t, b = signRequest i hd S sd t := by
  have := beside_length hi
  obtain ⟨hd, sd, e⟩ := Sess.sign_of S (b.take (64 + 48 * ρ.t)) (by rw [List.length_take]; omega)
  exact ⟨hd, sd, fun j => fix 32 ((b.drop (64 + 48 * ρ.t)).drop (32 * (beside i S).idxOf j)), by
    rw [signRequest, ← e, row_of (beside i S) (listOf_nodup _) _ (by rw [List.length_drop]; omega), List.take_append_drop]⟩
variable (O g a hd v c) in
/-- The claim OnSign, with the model's step as an expression. -/
def OnAt {α : Type} (b : Bytes) (z : Res α) (P : (Fin ρ.n → Seed) → α → (Fin ρ.K → Option (Vec 5 Fq)) → Prop) : Prop :=
  (b.length ≠ 32 + 80 * ρ.t → Refuses z .malformed) ∧ ∀ hd' sd t, b = signRequest a.i hd' c.S sd t →
    if hd' ≠ hd then Refuses z .refused else Matches z (signedAt O a g c v sd t) (signBlame O g.gid a c sd t) (P sd)
theorem steer_on (hX : Computes φ O) (h : Ready O x g a) (hr : IsOpened g a r hd (v, c)) (b : Slice U8) :
    session.Signer.steer x r b ⦃ z => OnAt O g a hd v c (bytes b.val) z (Steers O g a v (bare c)) ⦄ := by
  by_cases l : b.length = 32 + 80 * ρ.t
  · obtain ⟨hd₀, sd₀, t₀, e₀⟩ := sign_of (S := c.S) hr.mem (bytes b.val) (by simpa using l)
    obtain ⟨z, e, -⟩ := spec_imp_exists (steer_at hX h hr b e₀)
    rw [e]
    refine (spec_ok _).2 ⟨fun n => absurd (by simpa using l) n, fun hd' sd t e' => ?_⟩
    have := spec_same (steer_at hX h hr b e') e
    by_cases d : hd' ≠ hd
    · rw [if_pos d] at this ⊢; exact ⟨_, this, rfl⟩
    · rwa [if_neg d] at this ⊢
  · refine spec_mono (steer_err r b (P := (· = .Malformed)) (spec_mono (pads_short h hr b l) fun z e => ⟨_, e, rfl⟩)) ?_
    rintro _ ⟨_, rfl, rfl⟩
    exact ⟨fun _ => ⟨_, rfl, rfl⟩, fun hd' sd t e => absurd ((of_bytes e).trans (sign_length (S := c.S) hr.mem ..)) l⟩
omit X in
theorem on_bind {α β : Type} {b : Bytes} {z : Res α} {P Q} (hi : a.i ∈ c.S.1) (hz : OnAt O g a hd v c b z P)
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res β))
    (h1 : ∀ y sd w, P sd y w → f (.Continue y) ⦃ r => Gives r (Q sd · w) ⦄) (h2 : ∀ e, f (.Break (.Err e)) = ok (.Err e)) :
    (core.result.Result.Insts.CoreOpsTry.branch z >>= f) ⦃ r => OnAt O g a hd v c b r Q ⦄ := by
  cases z with
  | Err e =>
    refine try_err _ _ (h2 e ▸ (spec_ok _).2 ⟨fun l => ?_, fun hd' sd t l => ?_⟩)
    · obtain ⟨_, u, w⟩ := hz.1 l; cases u; exact ⟨_, rfl, w⟩
    · have := hz.2 hd' sd t l
      split_ifs at this ⊢
      · obtain ⟨_, u, w⟩ := this; cases u; exact ⟨_, rfl, w⟩
      · generalize signedAt O a g c v sd t = o at this ⊢
        cases o <;> obtain ⟨_, u, w⟩ := this <;> cases u
        exact ⟨_, rfl, w⟩
  | Ok y =>
    have get (hd' sd t) (l : b = signRequest a.i hd' c.S sd t) : ¬ hd' ≠ hd ∧ ∃ w, signedAt O a g c v sd t = some w ∧ P sd y w := by
      have := hz.2 hd' sd t l
      split_ifs at this with d
      · obtain ⟨_, u, -⟩ := this; cases u
      · generalize signedAt O a g c v sd t = o at this ⊢
        cases o <;> obtain ⟨_, u, w⟩ := this <;> cases u
        exact ⟨d, _, rfl, w⟩
    have l : b.length = 32 + 80 * ρ.t := by by_contra n; obtain ⟨_, u, -⟩ := hz.1 n; cases u
    obtain ⟨hd₀, sd₀, t₀, e₀⟩ := sign_of hi b l
    obtain ⟨-, w₀, -, p₀⟩ := get _ _ _ e₀
    obtain ⟨r, e, -⟩ := spec_imp_exists (h1 y _ _ p₀)
    refine try_ok _ _ (e ▸ (spec_ok _).2 ⟨fun n => absurd l n, fun hd' sd t l => ?_⟩)
    obtain ⟨d, w, e', p⟩ := get _ _ _ l
    rw [if_neg d, e']; exact spec_same (h1 y _ _ p) e
theorem sign_on (hX : Computes φ O) (h : Ready O x g a) (md : Form.mode = .plain) (hr : IsOpened g a r hd (v, c)) (b : Slice U8) :
    session.Signer.sign x r b ⦃ z => OnAt O g a hd v c (bytes b.val) z fun _ m y => bytes m.val = answerBytes y ∧ m.val.length ≤ 2 ^ 20 ⦄ := by
  unfold session.Signer.sign
  simp only [form_at h.keyed.row, shaped_at h.keyed.row, masked_ne, h.keyed.row.wanted, bind_tc_ok]
  rw [if_neg (by simp [md])]
  refine spec_bind (steer_on hX h hr b) fun z hz => on_bind hr.mem hz _ ?_ Sess.residual
  rintro ⟨picks, lb⟩ sd w ⟨h1, rfl⟩
  exact spec_bind (Sess.signed_spec hX h hr.1 lb _ (by simpa using h1)) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
theorem flag_on (hX : Computes φ O) (h : Ready O x g a) (md : Form.mode = .flags) (hr : IsOpened g a r hd (v, c)) (b : Slice U8) :
    session.Signer.flag x r b ⦃ z => OnAt O g a hd v c (bytes b.val) z fun _ o y =>
      bytes o.2.val = flagBytes (fun k => (y k).isSome) ∧ IsFlagged O g a o.1 hd y ⦄ := by
  have := sizes ρ h.keyed.row.mem
  unfold session.Signer.flag
  simp only [form_at h.keyed.row, shaped_at h.keyed.row, flags_ne, bind_tc_ok]
  rw [if_neg (by simp [md])]
  refine spec_bind (steer_on hX h hr b) fun z hz => on_bind hr.mem hz _ ?_ Sess.residual
  rintro ⟨picks, lb⟩ sd w ⟨h1, rfl⟩
  refine spec_bind (bits_spec hX h hr.1 lb _ (by simpa using h1)) fun bits hb =>
    spec_bind (flags_spec _ (by omega) _ (by rw [deref_val]; exact hb)) fun o ho => (spec_ok _).2 ⟨_, rfl, ho, ?_⟩
  exact ⟨hr.c.owner, hr.c.hd, c.S, v, _, _, _, hr.mem, hr.set, h1, hr.c.nonces, rfl, hb⟩
end Rime.Tie.Gated
