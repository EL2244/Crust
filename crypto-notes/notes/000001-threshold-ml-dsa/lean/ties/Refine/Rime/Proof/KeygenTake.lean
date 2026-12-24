import Refine.Rime.Proof.KeygenThird
import Refine.Rime.Proof.Relay
/-! # keygen.rs: a reply is read, and the run certifies its key -/
noncomputable section
namespace Rime.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

def heardOf : Reply (G φ κ) → Heard φ κ | .one e => .one e | .two e => .two e | .three e x => .three e fun j _ => x j | .four e => .four e
theorem heard_listed (y : Reply (G φ κ)) : (heardOf y).listed = Reply.listed y := by cases y <;> rfl
theorem heard_facts {i : Party (G φ κ)} {k y} (h : Fits i k y) : (heardOf y).round = k ∧ ∀ j, Shaped j ((heardOf y).entry j) := by
  cases y
  exacts [⟨h.1.symm, h.2⟩, ⟨Eq.symm h, fun _ => trivial⟩, ⟨h.1.symm, h.2.1⟩, ⟨h.1.symm, h.2⟩]
theorem replyWire_le {row : params.Row} (hr : IsRow row ρ) (i : Party (G φ κ)) (k : ℕ) : (replyWire i k).sum ≤ 2 ^ 18 := by
  have := hr.sizes; have : i.val < ρ.n := i.2
  have := sum_le (parties (G φ κ)) (wireLen k) _ (wireLen_le hr k)
  have := sum_le (if k = 3 then below i else []) (parcelLen · i) _ (parcelLen_le hr · i)
  have : (if k = 3 then below i else []).length ≤ 5 := by split <;> simp; omega
  rw [parties_len] at *
  rw [replyWire, List.sum_append]; omega

variable (hX : Computes φ O) {i : Party (G φ κ)} {s : Key} {a : keygen.KeyGen} {draw rs : Dig} (h : Core O p i s a draw rs)
include h
theorem read_reply_spec (b : Slice U8) : keygen.KeyGen.read_reply a b ⦃ r => if (replyWire i a.run.round.val).sum = b.val.length then
    Gives r fun v => owned v.val = cuts (replyWire i a.run.round.val) (bytes b.val) else r = .Err .Coordinator ⦄ := by
  unfold keygen.KeyGen.read_reply keygen.KeyGen.put_received_lens keygen.KeyGen.put_received_lens_loop
  have := small h.desc.row i i; have := usize_big; have hi : a.i.val = i.val + 1 := h.party
  simp only [row_eq, bind_tc_ok]
  refine spec_bind (succ_n h.desc.row) fun n hn => spec_bind (listed_lens_spec (φ := φ) (κ := κ) h.desc.row n hn) fun v hv => ?_
  have he : keygen.KeyGen.senders a ⦃ e => e.val = 1 + (if a.run.round.val = 3 then below i else []).length ⦄ := by
    unfold keygen.KeyGen.senders
    split_ifs with c1 c2 c2
    · simp [hi, add_comm]
    · exact absurd (congrArg UScalar.val c1) c2
    · exact absurd (UScalar.eq_of_val_eq c2) c1
    · simp
  refine spec_bind he fun e he => ?_
  have hl := congrArg List.length hv
  rw [nats_length, List.length_map, parties_len] at hl
  refine spec_bind (push_loop steps16 (fun y : alloc.vec.Vec Usize => nats y.val) (if a.run.round.val = 3 then below i else []) (parcelLen · i)
    _ _ _ _ (by simpa using he) ?_ ?_) fun l hl' => ?_
  · intro c it it' y k hk e1 e' hy
    unfold keygen.KeyGen.put_received_lens_loop.body keygen.KeyGen.received_len
    simp only [e', bind_tc_ok, row_eq]
    have h3 : a.run.round.val = 3 := by by_contra c; simp [c] at hk
    simp only [h3, if_true] at hk hy ⊢
    refine spec_bind (private_len_spec h.desc.row (i := (below i)[k]) (by rw [IsParty, rising_below i k hk, e1]; simp; omega) h.party)
      fun z hz => ?_
    simp [hl] at hy
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, nats, hz]⟩
  · intro it it' y e'
    unfold keygen.KeyGen.put_received_lens_loop.body
    simp [e']
  have h1 : nats (alloc.vec.Vec.deref l).val = replyWire i a.run.round.val := by rw [deref_val, hl', hv]; rfl
  have := replyWire_le h.desc.row i a.run.round.val
  have := split_spec b (alloc.vec.Vec.deref l) .Coordinator (by rw [h1]; omega)
  rwa [h1] at this
include hX
section
variable {vw₁ vw₂ : Dig} (hv : (a.run.views.val.map dig)[2]? = some vw₂) (hz : dig a.dz = hk O (.draw draw vw₁ .kem))
  {e : Party (G φ κ) → ThirdEntry (G φ κ)} {x : Party (G φ κ) → Parcel (G φ κ)}
include hv hz
theorem receive_spec {b : U16} {j : Party (G φ κ)} (hb : IsParty b j) (hj : j < i) (u v : Slice U8) (hs : Shaped j (.three (e j)))
    (hu : bytes u.val = eb (.three (e j))) (hx : (x j).2.length = (sent j i).length) (hv' : bytes v.val = parcelBytes (x j)) :
    keygen.KeyGen.receive a b u v ⦃ r => (r.holds = true ↔ Tagged O i draw vw₁ vw₂ x e j) ∧
      bytes r.seeds.val = flat (gotAt O i draw vw₁ vw₂ x j) ∧ key r.key = hk O (.pairKey (hk O (.give (downAt O i draw vw₁ vw₂ x j)))) ∧
      dig r.ps = downAt O i draw vw₁ vw₂ x j ⦄ := by
  unfold keygen.KeyGen.receive
  have := kem_val; have := small h.desc.row j i; have := usize_big
  have hi : a.i.val = i.val + 1 := h.party
  have hb' : b.val = j.val + 1 := hb
  have hj' : j.val < i.val := hj
  have : i.val < ρ.n := i.2
  have l1 := (length_of hv').trans (parcel_length hx)
  unfold parcelLen at l1
  step as ⟨ct, hct, _⟩
  step as ⟨y, hy, _⟩
  have e1 : bytes ct.val = B.bytes (n := 1568) (x j).1 := by
    rw [hct, kem_val, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, hv', parcelBytes, List.take_left' (length_B _)]
  have e2 : bytes y.val = flat (x j).2 := by rw [hy, kem_val, bytes_drop, hv', parcelBytes, List.drop_left' (length_B _)]
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  have h5 := hX.dec a.dz ct (slice_length e1)
  rw [fixed_of e1, hz] at h5
  refine spec_bind h5 fun k hk' => spec_bind (views_spec 2#usize hv) fun w hw => ?_
  refine spec_bind (pair_secret_spec hX k w hb h.party _ e1) fun ps hps => ?_
  rw [hk', hw] at hps
  step as ⟨x5, h5⟩
  have ht : i.val - j.val - 1 < (e j).tags.length := by rw [hs.1]; omega
  have : x5.val ≤ u.length := by
    rw [Slice.length, length_of hu, eb, entryBytes, List.length_append, List.length_append, digs_length]; omega
  step as ⟨t, ht1, _⟩
  have e3 : bytes t.val = (e j).tags[i.val - j.val - 1].bytes := by
    rw [ht1, List.slice, bytes_take, bytes_drop, hu, h5, Nat.add_sub_cancel_left, eb, entryBytes, List.append_assoc,
      show x4.val = 64 * (i.val - j.val - 1) by omega, List.drop_append_of_le_length (by rw [digs_length]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, digs_length]; omega), digs_get _ ht]
  refine spec_bind (tag_spec hX ps _ e2 (by omega)) fun m hm => ?_
  simp only [lift, bind_tc_ok, row_eq]
  refine spec_bind (same_spec _ _) fun c hc => spec_bind (padded_spec hX ps _ e2 (hx ▸ sent_width j i)) fun z hz' => ?_
  refine spec_bind (pair_key_spec hX h.desc.row ps) fun q hq => (spec_ok _).2 ?_
  rw [hps] at hm hz' hq
  refine ⟨?_, hz', hq, hps⟩
  rw [hc, decide_eq_true_eq, same_dig e3 hm, Tagged, above_idxOf j i hj, List.getElem?_eq_getElem ht, Option.some.injEq]; rfl
variable (l : Slice transcript.Listed) (q : Slice (alloc.vec.Vec U8)) (hl : AreListed l.val fun j => .three (e j))
  (hx : ∀ j ∈ below i, (x j).2.length = (sent j i).length) (hq : owned q.val = (below i).map fun j => parcelBytes (x j))
include hl hx hq
theorem receive_all_spec : keygen.KeyGen.receive_all a l q ⦃ f d k g => f.val = leastIn (below i) (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) ∧
    owned d.val = (below i).map (fun j => flat (gotAt O i draw vw₁ vw₂ x j)) ∧
    bytes k.val = flat ((below i).map fun j => hk O (.pairKey (hk O (.give (downAt O i draw vw₁ vw₂ x j))))) ∧
    bytes g.val = digs ((below i).map (downAt O i draw vw₁ vw₂ x)) ⦄ := by
  unfold keygen.KeyGen.receive_all keygen.KeyGen.receive_all_loop
  have := small h.desc.row i i; have := usize_big; have h0 := hl.length
  have h1 : q.val.length = i.val := by simpa [owned] using congrArg List.length hq
  step as ⟨y, hy⟩
  simp only [wiped_eq, bind_tc_ok]
  step as ⟨y', hy'⟩
  simp only [flat_map, digs_map]
  refine list_loop stepsSize (below i).length _ (fun m (z : U16 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    z.1.val = leastIn ((below i).take m) (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) ∧
    owned z.2.1.val = ((below i).take m).map (fun j => flat (gotAt O i draw vw₁ vw₂ x j)) ∧
    bytes z.2.2.1.val = ((below i).take m).flatMap (fun j => B.bytes (n := 32) (hk O (.pairKey (hk O (.give (downAt O i draw vw₁ vw₂ x j)))))) ∧
    bytes z.2.2.2.val = ((below i).take m).flatMap (fun j => (downAt O i draw vw₁ vw₂ x j).bytes) ∧
    z.2.1.val.length ≤ m ∧ z.2.2.1.val.length ≤ 32 * m ∧ z.2.2.2.val.length ≤ 64 * m) _ _ _ _ (by simp [h1]) (by simp [leastIn, owned]) ?_ ?_
  · rintro c it it' ⟨f, d, k, g⟩ m hm e1 e' ⟨h2, h3, h4, h5, l1, l2, l3⟩
    obtain rfl : m = c.val := by simpa using e1.symm
    unfold keygen.KeyGen.receive_all_loop.body
    simp only [e', bind_tc_ok, lift, whole]
    dsimp only at h2 h3 h4 h5 l1 l2 l3
    have hm' : c.val < i.val := by simpa using hm
    have hp : c.val < (parties (G φ κ)).length := by rw [parties_len]; omega
    have hb : (parties (G φ κ))[c.val] = (below i)[c.val] := Fin.ext (by rw [rising_parties _ hp, rising_below i _ hm])
    have := cast16 c (by omega)
    step as ⟨b, hb'⟩
    step as ⟨u, hu⟩
    refine spec_bind (slice_index q c (by omega)) fun v hv' => ?_
    refine spec_bind (receive_spec hX h hv hz (e := e) (x := x) (j := (below i)[c.val]) (by rw [IsParty, rising_below i _ hm]; omega)
      ((mem_below ..).1 (List.getElem_mem hm)) _ _ (hl.2 _) (by rw [deref_val, hu, ← hb]; exact hl.get _ hp) (hx _ (List.getElem_mem hm))
      (by rw [deref_val, hv']; exact owned_get hq hm)) fun r ⟨r1, r2, r3, r4⟩ => ?_
    step as ⟨b2, hb2⟩
    step as ⟨w, hw⟩
    refine spec_bind (extend_bytes rfl (key_slice _) (by simp; omega)) fun k' hk' => ?_
    refine spec_bind (extend_bytes rfl (dig_slice _) (by simp; omega)) fun g' hg => ?_
    step as ⟨d', hd⟩
    have m3 := length_of hk'; have m4 := length_of hg
    simp only [List.length_append, Rust.bytes_length, length_B] at m3 m4
    refine ⟨_, rfl, ?_, ?_, by rw [flatMap_take_succ _ _ hm, hk', h4, r3], by rw [flatMap_take_succ _ _ hm, hg, h5, r4],
      by simp [hd]; omega, by dsimp only; omega, by dsimp only; omega⟩
    · rw [leastIn_take _ _ hm, ← h2, rising_below i _ hm]
      exact first_turn hw (r1.trans not_not.symm) (by omega)
    · rw [List.take_succ_eq_append_getElem hm, List.map_append, ← h3, hd]; simp [owned, r2]
  · rintro it it' ⟨f, d, k, g⟩ e' ⟨h2, h3, h4, h5, -⟩
    unfold keygen.KeyGen.receive_all_loop.body
    simp only [e', bind_tc_ok]
    rw [List.take_length] at h2 h3 h4 h5
    exact (spec_ok _).2 ⟨_, rfl, h2, h3, h4, h5⟩
theorem take_deals_spec {e₁ : Party (G φ κ) → FirstEntry} (h1 : Holds a.run 1 fun j => .one (e₁ j)) : keygen.KeyGen.take_deals a l q ⦃ r a' =>
    (unnamed (below i) (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) <|> unnamed (below i) fun j => ¬ Dealt O p i draw vw₁ vw₂ x e₁ j).elim
      (r = .Ok () ∧ ∃ k g d, a' = { a with lower := k, lower_links := g, deals := d } ∧
        owned d.val = (below i).map (fun j => flat (gotAt O i draw vw₁ vw₂ x j)) ∧
        bytes k.val = flat ((below i).map fun j => hk O (.pairKey (hk O (.give (downAt O i draw vw₁ vw₂ x j))))) ∧
        bytes g.val = digs ((below i).map (downAt O i draw vw₁ vw₂ x))) (Refuses r) ⦄ := by
  unfold keygen.KeyGen.take_deals
  refine spec_bind (receive_all_spec hX h hv hz l q hl hx hq) ?_
  rintro ⟨f, d, k, g⟩ ⟨h2, h3, h4, h6⟩
  refine spec_bind (require_spec f _ _ h2) fun r hr => ?_
  generalize unnamed (below i) (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) = o at hr ⊢
  rcases o with _ | w
  swap
  · obtain ⟨y, rfl, hy⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨y, rfl, hy⟩
  obtain rfl : r = .Ok () := hr
  simp only [branch_ok, bind_tc_ok]
  have hf : keygen.KeyGen.false_deal a (alloc.vec.Vec.deref d) ⦃ r => r.val = leastIn (below i) fun j => ¬ Dealt O p i draw vw₁ vw₂ x e₁ j ⦄ := by
    unfold keygen.KeyGen.false_deal keygen.KeyGen.false_deal_loop
    have := small h.desc.row i i
    have h5 : d.val.length = (below i).length := by simpa [owned] using congrArg List.length h3
    refine first_loop _ _ _ _ ((Slice.len_val _).trans ((congrArg List.length (deref_val d)).trans h5)) ?_ ?_
    · intro c it it' y hm e'
      unfold keygen.KeyGen.false_deal_loop.body keygen.KeyGen.opens_deal
      simp only [e', bind_tc_ok, lift]
      have hm' : c.val < i.val := hm.trans_eq (below_length i)
      have := cast16 c (by omega)
      have := small h.desc.row (below i)[c.val] i
      step as ⟨b, hb⟩
      step as ⟨b2, hb2⟩
      refine spec_bind (slice_index _ c (by rw [deref_val, h5]; exact hm)) fun v hv' => ?_
      refine spec_bind (opens_deal_spec hX h.desc h1 (i := (below i)[c.val]) (by rw [IsParty, rising_below i _ hm]; omega) h.party
        ((mem_below ..).1 (List.getElem_mem hm)) _ (by rw [deref_val, hv', deref_val]; exact owned_get h3 hm) (by
          rw [gotAt, hide_length _ _ (hx _ (List.getElem_mem hm) ▸ sent_width _ i), hx _ (List.getElem_mem hm)]; omega)) fun z hz' => ?_
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [rising_below i _ hm]
      exact first_turn hw (hz'.trans not_not.symm) (by omega)
    · intro it it' y e'
      unfold keygen.KeyGen.false_deal_loop.body
      simp [e']
  refine spec_bind hf fun f2 h5 => spec_bind (require_spec f2 _ _ h5) fun r hr => ?_
  generalize unnamed (below i) (fun j => ¬ Dealt O p i draw vw₁ vw₂ x e₁ j) = o at hr ⊢
  rcases o with _ | w
  · obtain rfl : r = .Ok () := hr
    simp only [branch_ok, bind_tc_ok, spec_ok]; exact ⟨rfl, k, g, d, rfl, h3, h4, h6⟩
  · obtain ⟨y, rfl, hy⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨y, rfl, hy⟩
end
omit hX in
theorem take_none (b : Slice U8) (hb : (replyWire i a.run.round.val).sum ≠ b.val.length) :
    keygen.KeyGen.take a b ⦃ r _ => r = .Err .Coordinator ⦄ := by
  unfold keygen.KeyGen.take
  refine spec_bind (read_reply_spec h b) fun r hr => ?_
  rw [if_neg hb] at hr
  subst hr
  simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
/-- The steps of take up to the list of entries, on bytes that encode the reply y. -/
theorem take_front (b : Slice U8) {y : Reply (G φ κ)} (hk : Bare a.run.round.val) (hy : Fits i a.run.round.val y) (hb : replyBytes i y = bytes b.val)
    {post : Res Unit × keygen.KeyGen → Prop} (own : Reply.listed y i ≠ bytes a.mine.val → post (.Err .Coordinator, a))
    (third : a.run.round.val = 3 → ∀ l (q : Slice (alloc.vec.Vec U8)), Reply.listed y i = bytes a.mine.val → AreHeard l.val (heardOf y) →
      owned q.val = Reply.parcels i y → keygen.KeyGen.take_deals a (alloc.vec.Vec.deref l) q ⦃ r a1 => (∀ e, r = .Err e → post (.Err e, a1)) ∧
        (r = .Ok () → transcript.Transcript.close a1.run l ⦃ r3 t => post (r3, { a1 with run := t }) ⦄) ⦄)
    (rest : a.run.round.val ≠ 3 → ∀ l, Reply.listed y i = bytes a.mine.val → AreHeard l.val (heardOf y) →
      transcript.Transcript.close a.run l ⦃ r t => post (r, { a with run := t }) ⦄) :
    keygen.KeyGen.take a b ⦃ post ⦄ := by
  unfold keygen.KeyGen.take
  have h1 := reply_lengths hy
  have h2 := reply_flatten i y
  refine spec_bind (read_reply_spec h b) fun r hr => ?_
  rw [replyWire_eq i hk, if_pos (by rw [← h1, ← List.length_flatten, ← h2, hb, Rust.bytes_length]), ← hb, h2, ← h1, cuts_flatten] at hr
  obtain ⟨v, rfl, hv⟩ := hr
  have := h.desc.row.sizes; have hn := h.desc.row.n; have hi : a.i.val = i.val + 1 := h.party
  have : i.val < ρ.n := i.2
  have hl := congrArg List.length hv
  rw [owned_length, List.length_append, List.length_map, parties_len] at hl
  simp only [branch_ok, bind_tc_ok, row_eq]
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨w, hw⟩
  have e3 : bytes w.val = Reply.listed y i := by
    have := congrArg (·[i.val]?) hv
    simp only [owned, List.getElem?_map] at this
    rw [List.getElem?_append_left (by simp), parties_map, List.getElem?_eq_getElem (by omega)] at this
    simpa [hw, show x2.val = i.val by omega] using this
  refine spec_bind (same_spec _ _) fun c hc => ?_
  rw [deref_val, deref_val] at hc
  split_ifs with c1 c2
  rotate_left 2
  · exact (spec_ok _).2 (own fun d => c1 (by rw [hc, decide_eq_true_eq, ← Rust.bytes_inj, e3, d]))
  all_goals
    have e4 : Reply.listed y i = bytes a.mine.val := by rw [← e3, Rust.bytes_inj]; simpa [hc] using c1
    step as ⟨n, hn'⟩
    step as ⟨u, hu, _⟩
    have e5 : owned u.val = (parties _).map (heardOf y).listed := by
      rw [heard_listed, hu, List.slice, List.drop_zero, Nat.sub_zero, owned, List.map_take]
      exact (congrArg _ hv).trans (List.take_left' (by simp; omega))
    refine spec_bind (all_listed_spec h.desc.row u (heard_facts hy).1.symm e5 (heard_facts hy).2) fun l hl' => ?_
  · step as ⟨q, hq, _⟩
    refine spec_bind (third (congrArg UScalar.val c2) l q e4 hl'
      (by rw [hq, owned, List.map_drop]; exact (congrArg _ hv).trans (List.drop_left' (by simp; omega)))) ?_
    rintro ⟨_ | e, a1⟩ ⟨r1, r2⟩
    · simp only [uncurry, branch_ok, bind_tc_ok]
      exact spec_bind (r2 rfl) fun ⟨r3, t⟩ h3 => (spec_ok _).2 h3
    · simp only [uncurry, branch_err, bind_tc_ok, residual_err, spec_ok]; exact r1 e rfl
  · exact spec_bind (rest (fun c => c2 (UScalar.eq_of_val_eq c)) l e4 hl') fun ⟨r3, t⟩ h3 => (spec_ok _).2 h3
section
variable {ps : Party (G φ κ) → Dig} {got : Party (G φ κ) → List Key}
  (h1 : bytes a.lower.val = flat ((below i).map fun j => hk O (.pairKey (ps j))))
  (h2 : bytes a.upper.val = flat ((above i).map fun j => hk O (.pairKey (ps j))))
  (h3 : owned a.deals.val = (below i).map fun j => flat (got j)) (h4 : ∀ j ∈ below i, (got j).length = (sent j i).length)
include h3 h4 in
theorem held_seed_spec {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) (hC : C ∈ held i) :
    keygen.KeyGen.held_seed a c ⦃ r => key r = heldSeedAt O i rs got C ⦄ := by
  unfold keygen.KeyGen.held_seed heldSeedAt
  obtain ⟨j, hj, le⟩ := dealer_le ((mem_held i C).1 hC)
  have hi : a.i.val = i.val + 1 := h.party
  refine spec_bind (dealer_model hc hj) fun b hb => ?_
  have hb' : b.val = j.val + 1 := hb
  rw [hj, Option.elim_some]
  split_ifs with c1 c2 c2
  · exact dealt_seed_spec hX h hc
  · exact absurd (Fin.ext (by rw [c1] at hb'; omega)) c2
  · exact absurd (UScalar.eq_of_val_eq (by rw [hb', hi, c2])) c1
  have lt : j < i := lt_of_le_of_ne le c2
  have lt' : j.val < i.val := lt
  have := small h.desc.row j i; have := usize_big
  have hk := List.idxOf_lt_length_of_mem ((mem_sent j i C).2 ⟨hj, (mem_held i C).1 hC⟩)
  have h5 : a.deals.val.length = i.val := by simpa [owned] using congrArg List.length h3
  simp only [row_eq, bind_tc_ok]
  refine spec_bind (sent_row h.desc.row hb h.party) fun v hv => spec_bind (index_spec _ _) fun k hk' => ?_
  rw [deref_val, hv.idxOf hc] at hk'
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  refine spec_bind (vec_index a.deals x2 (by omega)) fun w hw => ?_
  step as ⟨x3, e3⟩
  have hm : j.val < (below i).length := by simpa using lt'
  have e4 := owned_get h3 hm
  rw [show (below i)[j.val] = j from Fin.ext (rising_below i _ hm)] at e4
  have hk2 : (sent j i).idxOf C < (got j).length := h4 j ((mem_below ..).2 lt) ▸ hk
  refine spec_mono (cut_key _ (deref_bytes (by rw [hw, show x2.val = j.val by omega, e4])) x3 hk2 (by omega)) fun r hr => ?_
  rw [hr, List.getD_eq_getElem _ _ hk2]
include h1 h2 h3 h4
theorem secret_spec : keygen.KeyGen.secret a ⦃ r => bytes r.val = flat (secretAt O i rs ps got) ⦄ := by
  unfold keygen.KeyGen.secret keygen.KeyGen.put_keys keygen.KeyGen.put_held_seeds keygen.KeyGen.put_held_seeds_loop
  have := small h.desc.row i i; have := h.desc.row.sizes
  simp only [row_eq, bind_tc_ok, wiped_eq, whole, LawfulMonad.bind_assoc]
  refine spec_bind (secret_len_row h.desc.row i) fun n _ => spec_bind (keys_row h.desc.row) fun k hk' => ?_
  have k0 : k > 0#usize := by scalar_tac
  have k1 : k > 1#usize := by scalar_tac
  simp only [k0, k1, if_true, LawfulMonad.bind_assoc]
  refine spec_bind (own_root_spec hX h) fun w hw => ?_
  refine spec_bind (extend_bytes (x := []) (by simp) (key_slice w) (by simp)) fun o1 e1 => ?_
  refine spec_bind (extend_bytes e1 (deref_bytes h1) (by simp [flat_length]; omega)) fun o2 e2 => ?_
  refine spec_bind (extend_bytes e2 (deref_bytes h2) (by simp [flat_length]; omega)) fun o3 e3 => ?_
  refine spec_bind (held_row h.desc.row h.party) fun v hv => ?_
  have hl := hv.length
  have l3 := length_of e3
  simp [flat_length] at l3
  refine spec_bind (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (held i) (fun C => (heldSeedAt O i rs got C).bytes)
    _ _ _ _ (by simp [hl]) ?_ ?_) fun r hr => (spec_ok _).2 ?_
  · intro m it it' x k hk e4 e' hx
    obtain rfl : k = m.val := by simpa using e4.symm
    unfold keygen.KeyGen.put_held_seeds_loop.body
    simp only [e', bind_tc_ok, whole]
    refine spec_bind (slice_index _ m (by simpa [hl] using hk)) fun c hc => ?_
    refine spec_bind (held_seed_spec hX h h3 h4 (by rw [hc, deref_val]; exact hv.get hk) (List.getElem_mem hk)) fun y hy => ?_
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp at hx
    exact spec_bind (extend_bytes rfl (key_slice y) (by simp; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, hy ▸ hu⟩
  · intro it it' x e'
    unfold keygen.KeyGen.put_held_seeds_loop.body
    simp [e']
  · rw [hr, e3, hw, secretAt, others_eq]; simp [flat, List.flatMap_map]
theorem certify_spec {vw P} (hb : IsBoard O p a.run (.five vw P)) : let bx := boxAt O s i (keyNameAt O p vw P) (flat (secretAt O i rs ps got))
    keygen.KeyGen.certify a ⦃ r => Matches r ((run O () (load P i (secretAt O i rs ps got))).bind fun _ =>
      φ.sign (hk O (.identity s)) (context "certify") (B.bytes (n := 64) (hk O (.certify (keyNameAt O p vw P) (number i) bx)))
        (hk O (.draw draw vw .sig))) ((run O () (load P i (secretAt O i rs ps got))).elim (loadBlame O P i (secretAt O i rs ps got)) fun _ => .nobody)
      fun m x => bytes m.val = certBytes (bx, x) ⦄ := by
  intro bx
  unfold keygen.KeyGen.certify
  obtain ⟨b1, b2, b3⟩ := hb.shows
  have hρ := h.desc.row.mem; have := usize_big; have := secret_small h.desc.row i; have hw := secretLength_le i
  have hl := (flat_length _).trans (congrArg (32 * ·) (secretAt_length O i rs ps got))
  refine spec_bind (view_spec b1) fun v hv => spec_bind (new_group hX h.desc v _ (deref_bytes b2) b3) ?_
  rintro _ ⟨g, rfl, hg⟩
  rw [hv] at hg
  replace hg : HoldsKey O p g (keyNameAt O p vw P) P := hg
  simp only [branch_ok, bind_tc_ok, lift]
  refine spec_bind (secret_spec hX h h1 h2 h3 h4) fun w hw' => ?_
  refine spec_bind (close_box_at hX _ _ h.party _ (by rw [deref_val, length_of hw', hl]; omega) hρ) fun x hx => ?_
  rw [h.seed, hg.gid, deref_val, hw'] at hx
  change bytes x.val = boxBytes bx at hx
  have hb1 : bx.1.length ≤ 32 * secretLength i := by simp only [bx, boxAt, xorBytes_length, hl]; omega
  refine spec_bind (open_box_at hX _ _ h.party _ (deref_bytes hx) (by omega) hρ) fun r hr => ?_
  rw [h.seed, hg.gid, show run O () (unbox _ _ _ bx) = _ from unbox_boxAt O s i _ _ (by rw [hl]; omega)] at hr
  obtain ⟨y, rfl, hy⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (load_spec hg hX h.party _ (deref_bytes hy) (secretAt_length ..)) fun r hr => ?_
  rcases hL : run O () (load P i (secretAt O i rs ps got)) with _ | z <;> rw [hL] at hr
  · obtain ⟨e, rfl, he⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨e, rfl, he⟩
  obtain ⟨sh, rfl, -⟩ := hr
  simp only [branch_ok, bind_tc_ok, Option.bind_some, Option.elim_some]
  refine spec_bind (draw_spec h.root b1 "sig" _ (by decide) (by decide)) fun f hf => spec_bind (secret_frame hX hf.1 _) fun rnd hrnd => ?_
  have hrnd' : key rnd = hk O (.draw draw vw .sig) := key_of hrnd
  have l1 : (boxBytes bx).length ≤ 2 ^ 10 := by simp [boxBytes]; omega
  refine spec_bind (certified_at hX _ h.party _ (deref_bytes hx) (by rw [deref_val, length_of hx]; omega)) fun m hm => ?_
  refine spec_bind (sign_as hX "certify" _ _ _ _ (by decide) (by decide)) fun r hs => ?_
  rw [h.seed, dig_slice, hm, hg.gid, hrnd'] at hs
  generalize φ.sign _ _ _ _ = o at hs ⊢
  rcases o with _ | sg
  · obtain ⟨e, rfl, he⟩ := hs
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨e, rfl, he⟩
  · obtain ⟨u, rfl, hu⟩ := hs
    simp only [branch_ok, bind_tc_ok]
    exact spec_bind (join_bytes (deref_bytes hx) (deref_bytes hu) (by rw [length_B]; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
end
end Rime.Tie.Keygen
