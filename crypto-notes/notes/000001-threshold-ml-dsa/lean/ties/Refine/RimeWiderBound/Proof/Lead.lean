import Refine.RimeWiderBound.Proof.Party
/-! # The coordinator -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open Desks
open Heads
open Session (H_length bytes_part)
open AllLive.Tie (vec_range slice_index vec_index)
open Ends (bind_ok)

structure IsLead (x : named.bound.Session) (n : Lead) : Prop where
  gid : bytes x.gid.val = n.gid ∧ n.ρ ∈ rows
  set : setOf x.set.val = n.S ∧ nats x.signers.val = members n.S ∧ n.ρ.Quorum n.S
  nm : bytes x.«name».val = n.nm
  hds : bytes x.handles.val = n.hds
  ssid : bytes x.session.val = n.ssid
  inner : Option.Rel IsDesk x.inner n.d ∧ ∀ d ∈ n.d, d.gid = n.gid ∧ d.ρ = n.ρ ∧ d.S = n.S
theorem IsLead.step {x : named.bound.Session} {n : Lead} (h : IsLead x n) {y : coordinator.Session} {d : Desk} (k : IsDesk y d)
    (e : d.gid = n.gid ∧ d.ρ = n.ρ ∧ d.S = n.S) : IsLead { x with inner := some y } { n with d := some d } :=
  ⟨h.gid, h.set, h.nm, h.hds, h.ssid, .some k, fun _ c => by cases c; exact e⟩
theorem fit_spec (signers : Slice U16) (vs : Values) (len : Usize) {S : Parties} (hs : nats signers.val = members S)
    (h0 : 0 ∉ members S) (hl : vs.val.length = (members S).length) : named.bound.fit signers vs len ⦃ r =>
      Gives (fun _ _ => ∀ i ∈ members S, (valueOf S (owned vs.val) i).length = len.val) r
        (blame (members S) fun i => (valueOf S (owned vs.val) i).length = len.val) ⦄ := by
  unfold named.bound.fit
  refine spec_bind (show named.bound.fit_loop ⟨0#usize, vs.len⟩ signers vs len 0#u16 ⦃ _ ⦄ from misfit_spec signers vs len hs h0 hl)
    fun j hj => ?_
  rcases blame_cases (P := fun i => (valueOf S (owned vs.val) i).length = len.val) h0 (by simp) hj with ⟨a, e, k⟩ | ⟨a, e⟩
  · rw [if_pos (by scalar_tac), e]; exact (spec_ok _).2 k
  · rw [if_neg (by scalar_tac), e]; exact (spec_ok _).2 (by rw [Gives, why, hj])
theorem flatten_length {S : Parties} {w : List Bytes} {n : ℕ} (l : w.length = (members S).length)
    (h : ∀ i ∈ members S, (valueOf S w i).length = n) : ∀ b ∈ w, b.length = n := fun b hb => by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
  rw [← getElem!_pos w m hm, ← valueOf_get S w (l ▸ hm)]
  exact h _ (List.getElem_mem _)

variable [rime_wider.Bound] {φ : Fns} (hX : Computes φ) (hB : Hashes φ)
include hB in
theorem uncover_spec (ss : Array U8 64#usize) (signers : Slice U16) (vs : Values) {S : Parties} (hs : nats signers.val = members S)
    (c64 : S.card ≤ 64) (hl : vs.val.length = (members S).length)
    (hv : ∀ i ∈ members S, (valueOf S (owned vs.val) i).length = 48 + 32 * (S.card - 1)) (m : Usize) (hm : m.val < (members S).length) :
    named.bound.uncover ss signers vs m ⦃ seed sum => bytes seed.val = seedIn φ (bytes ss.val) S (owned vs.val) (members S)[m.val] ∧
      bytes sum.val = gatesIn S (owned vs.val) (members S)[m.val] ⦄ := by
  have big := usize_big
  have ls : signers.val.length = (members S).length := by rw [← hs, nats_length]
  have cS := members_length S
  have val (k : ℕ) (hk : k < (members S).length) : valueOf S (owned vs.val) (members S)[k] = bytes (vs.val[k]'(hl ▸ hk)).val := by
    rw [valueOf_get S _ hk, owned_get _ (hl ▸ hk)]
  have len (k : ℕ) (hk : k < (members S).length) : (vs.val[k]'(hl ▸ hk)).val.length = 48 + 32 * (S.card - 1) := by
    rw [← bytes_length, ← val k hk]; exact hv _ (List.getElem_mem hk)
  unfold named.bound.uncover named.bound.uncover_loop
  step as ⟨v, ev⟩
  refine spec_bind (Dealer.vec_to v 48#usize (by rw [ev, len _ hm]; simp)) fun s es => spec_bind (to_vec_spec s) fun z ez => ?_
  generalize hj : (members S)[m.val] = j
  have z0 : bytes z.val = (valueOf S (owned vs.val) j).take 48 := by rw [ez, es, bytes_take, ← hj, val _ hm, ev]; rfl
  have lz : z.val.length = 48 := by rw [ez, es, List.length_take, ev, len _ hm]; simp
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × Array U8 32#usize) => y.1.val.length = 48 ∧ bytes y.1.val = (upTo S j k).foldl
    (fun y l => xorBytes y (cover φ (bytes ss.val) l j (gateIn S (owned vs.val) l j))) ((valueOf S (owned vs.val) j).take 48) ∧
    bytes y.2.val = (upTo S j k).foldl (fun y l => xorBytes y (gateIn S (owned vs.val) l j)) (List.replicate 32 0)) _ _ _ (z, _) (by simp)
    ⟨lz, by simpa [upTo] using z0, by simp [upTo, bytes]; rfl⟩ ?_ ?_
  · rintro k it it' ⟨y, t⟩ hk e ⟨I0, I1, I2⟩
    have hk : k.val < (members S).length := by simpa [ls] using hk
    dsimp only at I0 I1 I2
    unfold named.bound.uncover_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [upTo_succ _ hk]
    by_cases c : k = m
    · subst c
      rw [if_neg (by simp), if_pos hj, List.append_nil]; exact (spec_ok _).2 ⟨_, rfl, I0, I1, I2⟩
    have ne : k.val ≠ m.val := fun q => c (UScalar.eq_of_val_eq q)
    rw [if_pos (by simpa using c), if_neg fun q : (members S)[k.val] = j =>
      ne ((Sets.members_nodup S).getElem_inj_iff.1 (q.trans hj.symm))]
    refine spec_bind (Pₘ := fun p : Usize => p.val = if m.val < k.val then m.val else m.val - 1) ?_ fun p ep => ?_
    · split <;> rename_i d
      · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
      · rw [if_neg (by scalar_tac)]; step*
    have pl : p.val + 1 ≤ S.card - 1 := by rw [ep]; split <;> omega
    step as ⟨i, ei⟩
    step as ⟨q, eq⟩
    step as ⟨u, eu⟩
    step as ⟨q', eq'⟩
    refine spec_bind (vec_range u q q' (by omega) (by rw [eu, len _ hk]; omega)) fun gt eg => ?_
    have eg' : bytes gt.val = gateIn S (owned vs.val) (members S)[k.val] j := by
      rw [gateIn, ← hj, idx_erase (Sets.members_nodup S) hk hm ne, ← ep, val _ hk, eg, eu, bytes_take, bytes_drop,
        show q'.val - q.val = 32 by omega, show q.val = 48 + 32 * p.val by omega]; rfl
    have lg : gt.val.length = 32 := by rw [eg, List.length_take, List.length_drop, eu, len _ hk]; omega
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, Array.to_slice_mut, AllLive.Tie.array_full]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    refine spec_bind (hB.cover ss a1 a2 gt) fun w ew => spec_bind (xor_spec _ _ (by simp; exact I0.le)) fun s2 ⟨l2, x2⟩ =>
      spec_bind (xor_spec _ gt (by simp [lg])) fun s4 ⟨l4, x4⟩ => (spec_ok _).2 ⟨_, rfl, l2.trans I0, ?_, ?_⟩
    · show bytes s2.val = _
      rw [x2, to_slice_val, ew, eg', e1, e2, signer_get hs _ hk, signer_get hs _ hm, hj, List.foldl_append, ← I1]; rfl
    · show bytes (Array.from_slice t s4).val = _
      rw [Array.from_slice_val _ _ (by simpa using l4), x4, to_slice_val, eg', List.foldl_append, ← I2]; rfl
  · rintro it it' ⟨y, t⟩ e ⟨_, I1, I2⟩
    simp only [named.bound.uncover_loop.body, e, bind_tc_ok]
    rw [show signers.len.val = (members S).length by simpa using ls, upTo_all] at I1 I2
    exact (spec_ok _).2 ⟨_, rfl, I1, I2⟩

variable {y : group.Group} {g : Group} (hg : IsGroup φ y g)
include hg in
theorem offered_spec (s : U64) (nm : Array U8 16#usize) (v : Values) : named.bound.Session.offered y s nm v
    ⦃ (Gives (Sends IsLead) · (Lead.offered φ g (setOf s.val) (bytes nm.val) (owned v.val))) ⦄ := by
  have big := usize_big
  have ⟨_, tn, n64, _⟩ := (tame hg.row.listed).sizes
  unfold named.bound.Session.offered Lead.offered
  refine spec_bind (fills_spec hg s _) fun b hb => ?_
  rw [owned_length]
  split <;> rename_i c
  swap
  · rw [need_neg fun k => c (hb.2 ⟨k.1, by simpa using k.2⟩), err_bind]; exact (spec_ok _).2 rfl
  have ⟨hq, lv⟩ := hb.1 c
  have lv : v.val.length = g.ρ.T := by simpa using lv
  have lm : (members (setOf s.val)).length = g.ρ.T := by rw [members_length, hq.1]
  rw [need_pos ⟨hq, lv⟩, ok_bind, OFFER_val, HANDLE_val]
  refine spec_bind (members_spec s) fun signers hsig => ?_
  have hs' : nats signers.deref.val = members (setOf s.val) := by rw [deref_val]; exact hsig
  simp only [lift, bind_tc_ok]
  refine spec_bind (bodies_spec _ _ nm v hs' (zero_not_mem hq) (by rw [lm, lv])) fun r k => ?_
  obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind]; exact (spec_ok _).2 rfl
  have lo : o.val.length = g.ρ.T := by rw [← owned_length, k, bodies_length e, owned_length, lv]
  erw [e]
  simp only [try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (fit_spec _ o.deref _ hs' (zero_not_mem hq) (by rw [deref_val, lm, lo])) fun r k' => ?_
  rw [deref_val, k] at k'
  obtain ⟨_, _, rfl, e', all⟩ | ⟨e, rfl, k''⟩ := k'.cases
  swap
  · erw [k'']; simp only [try_err, passed_on, bind_tc_ok, err_bind]; exact (spec_ok _).2 rfl
  erw [e']
  have each := flatten_length (by rw [← k, owned_length, lo, lm]) all
  simp only [try_ok, bind_tc_ok, ok_bind, lift, named.bound.Group.id, group.Group.id]
  refine spec_bind (to_vec_spec _) fun w ew => ?_
  have w8 : bytes w.val = le 8 (bitset (setOf s.val)) := by rw [ew, to_slice_val, u64_to_le, bitset_setOf (by scalar_tac)]
  unfold named.bound.Session.offered_loop
  refine spec_bind (index_loop _ (fun n (u : alloc.vec.Vec U8) => u.val.length = 8 + 48 * n ∧ bytes u.val = bytes w.val ++ (z.take n).flatten)
    (fun u : alloc.vec.Vec U8 => u.val.length = 8 + 48 * g.ρ.T ∧ bytes u.val = bytes w.val ++ z.flatten) _ _ _ (by simp)
    ⟨by simp [ew], by simp⟩ ?_ ?_) fun u ⟨lu, eu⟩ => ?_
  · intro m it it' u hm e ⟨I1, I2⟩
    have hm : m.val < o.val.length := by simpa using hm
    unfold named.bound.Session.offered_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t, et⟩
    have lt : t.val.length = 48 := by
      rw [← bytes_length]; exact each _ (k ▸ et ▸ List.mem_map_of_mem (List.getElem_mem hm))
    refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun u' eu' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [eu', List.length_append, deref_val]; omega
    · rw [eu', bytes_append, I2, deref_val, ← k, take_succ_owned _ hm, et]; simp
  · intro it it' u e ⟨I1, I2⟩
    simp only [named.bound.Session.offered_loop.body, e, bind_tc_ok]
    rw [vec_len_val, lo] at I1 I2
    exact (spec_ok _).2 ⟨_, rfl, I1, by rw [I2, List.take_of_length_le (by rw [← k, owned_length, lo])]⟩
  refine spec_bind (Dealer.vec_from u 8#usize (by rw [lu]; simp)) fun t et => spec_bind (to_vec_spec t) fun hd eh =>
    spec_bind (headed_spec _ _ nm u (m := _) rfl (by rw [bytes_length]; omega)) fun out eo => (spec_ok _).2 ⟨⟨⟨hg.gid, hg.row.listed⟩,
      ⟨rfl, hsig, hq⟩, rfl, ?_, by simp [bytes]; rfl, .none, nofun⟩, ?_⟩
  · show bytes hd.val = _
    rw [eh, et, bytes_drop, eu]; exact List.drop_left' (by simp [w8])
  · rwa [eu, w8, COMMIT_val] at eo
variable {x : named.bound.Session} {n : Lead} (hx : IsLead x n) (fit : n.gid = g.gid φ → n.ρ = g.ρ)
include hg hx fit
theorem committed_spec (v : Values) : x.committed y v ⦃ r x' => Moves (fun _ _ => True) IsLead n (n.committed φ g (owned v.val)) r x' ⦄ := by
  have l : x.signers.len.val = n.S.card := by rw [vec_len_val, ← nats_length, hx.set.2.1, members_length]
  have same : y.gid.val = x.gid.val ↔ g.gid φ = n.gid := by rw [← hg.gid, ← hx.gid.1, bytes_inj]
  unfold named.bound.Session.committed Lead.committed
  simp only [named.bound.Group.id, group.Group.id, bind_tc_ok, AllLive.Tie.array_full, AllLive.Tie.slice_ne, to_slice_val, owned_length]
  have no (k : ¬ (n.d = none ∧ g.gid φ = n.gid ∧ v.val.length = n.S.card)) {f : Unit → Except Why (Unit × Lead)} :
      Moves (fun _ _ => True) IsLead n (need (n.d = none ∧ g.gid φ = n.gid ∧ v.val.length = n.S.card) .refused >>= f)
        (.Err .Refused : Res Unit) x := by rw [need_neg k, err_bind]; exact moves_err (e := .Refused) hx
  have i := hx.inner.1
  split_ifs with c1 c2 c3
  · refine (spec_ok _).2 (no fun k => ?_)
    rw [k.1] at i
    generalize x.inner = o at i c1
    cases i; cases c1
  · exact (spec_ok _).2 (no fun k => by simp [same.2 k.2.1] at c2)
  · exact (spec_ok _).2 (no fun k => by have := k.2.2; scalar_tac)
  have d0 : n.d = none := by
    generalize x.inner = o at i c1
    generalize n.d = d at i
    cases i
    exacts [absurd rfl c1, rfl]
  have eg := same.1 (by simpa using c2)
  have lv : v.val.length = n.S.card := by scalar_tac
  rw [need_pos ⟨d0, eg, lv⟩, ok_bind, COMMIT_val]
  simp only [lift, bind_tc_ok]
  refine spec_bind (bodies_spec _ _ _ v (by rw [deref_val]; exact hx.set.2.1) (zero_not_mem hx.set.2.2) (by rw [members_length, lv]))
    fun r k => ?_
  rw [hx.nm] at k
  obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind]; exact (spec_ok _).2 (moves_err (P := fun (_ _ : Unit) => True) hx)
  erw [e]
  simp only [try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (Desks.committed_spec hg x.set o.deref) fun r k' => ?_
  rw [deref_val, k, hx.set.1] at k'
  obtain ⟨o, d, rfl, e, k⟩ | ⟨e, rfl, k''⟩ := k'.cases
  · rw [e]
    simp only [try_ok, bind_tc_ok, ok_bind]
    refine (spec_ok _).2 (moves_ok (P := fun (_ _ : Unit) => True) trivial (hx.step k ?_))
    iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact ⟨eg, (fit eg.symm).symm, rfl⟩
  · rw [k'']; simp only [try_err, passed_on, bind_tc_ok, err_bind]; exact (spec_ok _).2 (moves_err (P := fun (_ _ : Unit) => True) hx)
omit hg fit in
/-- Before Commit each later step refuses, and after it the step has an inner state. -/
theorem inner_cases : (x.inner = none ∧ n.d = none) ∨ ∃ u d, x.inner = some u ∧ n.d = some d ∧ IsDesk u d ∧
    (d.gid = n.gid ∧ d.ρ = n.ρ ∧ d.S = n.S) ∧ ∀ {u'}, IsDesk u' d → IsLead { x with inner := some u' } n := by
  have ⟨i, k⟩ := hx.inner
  rcases e : x.inner with _ | u <;> rcases e' : n.d with _ | d <;> rw [e, e'] at i <;> cases i
  · exact .inl ⟨rfl, rfl⟩
  · rename_i i
    exact .inr ⟨u, d, rfl, rfl, i, k d e', fun j => ⟨hx.gid, hx.set, hx.nm, hx.hds, hx.ssid, e' ▸ .some j, k⟩⟩
omit fit in
theorem before' {u d} (hs : IsDesk u d) (eS : d.S = n.S) (st : U8) (v : Values) :
    (∃ e, u.expects y st v.len = ok (.Err e) ∧ d.ready φ g st.val (owned v.val).length = .error (why e)) ∨
    u.expects y st v.len = ok (.Ok ()) ∧ d.ready φ g st.val (owned v.val).length = .ok () ∧
      named.bodies st x.signers.deref x.session.to_slice v
      ⦃ (Gives (owned ·.val = ·) · (bodiesOf st.val n.S n.ssid (owned v.val))) ⦄ := by
  refine (before hg hs st x.session v).imp_right fun ⟨a, b, _⟩ => ⟨a, b, ?_⟩
  have := bodies_spec st x.signers.deref x.session v (by rw [deref_val]; exact hx.set.2.1) (zero_not_mem hx.set.2.2)
    (by rw [members_length, ← eS, ← owned_length]; exact (Ends.need_ok b).2.2)
  rwa [hx.ssid] at this
include hX hB
theorem reveal_spec' (ctx msg : Slice U8) :
    x.reveal y ctx msg ⦃ r x' => Moves Same IsLead n (n.reveal φ g (bytes ctx.val) (bytes msg.val)) r x' ⦄ := by
  have big := usize_big
  unfold named.bound.Session.reveal Lead.reveal
  obtain ⟨e1, e2⟩ | ⟨u, d, e1, e2, hs, ⟨g1, g2, g3⟩, kept⟩ := inner_cases hx <;> rw [e1, e2]
  · exact (spec_ok _).2 (moves_err (e := .Refused) hx)
  have ⟨t3, tn, n64, _⟩ := (tame hs.gid.2).sizes
  have ⟨_, _, b10, b11, _, _, k210⟩ := (tame hs.gid.2).session
  have wr : 192 * d.ρ.bits * d.ρ.K ≤ 192 * 11 * 210 := Nat.mul_le_mul (by omega) k210
  refine spec_bind (Desks.reveal_spec hg hX hs ctx msg) ?_
  rintro ⟨r, u'⟩ k
  rw [Session.must_some]
  obtain ⟨o, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k
  swap
  · rw [k']; simp only [uncurry_apply_pair, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept k2)
  rw [e]
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨mu, em, e⟩ := bind_ok e
  cases e
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok, ok_bind, REVEAL_val]
  refine spec_bind (mu_spec hX hg ctx msg) fun r k => ?_
  rw [em] at k
  obtain ⟨m, _, rfl, ⟨⟩, k⟩ | ⟨_, _, ⟨⟩⟩ := k.cases
  have l : x.signers.len.val = d.ρ.T := by rw [vec_len_val, ← nats_length, hx.set.2.1, members_length, g2, hx.set.2.2.1]
  have lo := Dealer.same_length k1
  simp only [List.length_append, le_length, hs.digests.2, hs.sum.2] at lo
  simp only [try_ok, bind_tc_ok, lift]
  step as ⟨i1, a1⟩
  step as ⟨i2, a2⟩
  refine spec_bind (vec_range o 8#usize i2 (by simp; omega) (by omega)) fun s es => spec_bind (Dealer.vec_from o i2 (by omega)) fun s1 es1 =>
    spec_bind (hB.session _ _ _ _ _ _) fun a ea => spec_bind (Dealer.vec_from o 8#usize (by simp; omega)) fun s3 es3 =>
    spec_bind (headed_slice _ _ _ s3 (by rw [es3, List.length_drop]; omega)) fun w ew => (spec_ok _).2 ?_
  have t8 : (bytes o.val).drop 8 = d.digests ++ d.sum := by rw [(k1 : _ = _), List.append_assoc]; exact List.drop_left' (le_length ..)
  have d1 : bytes s.val = d.digests := by
    rw [es, bytes_take, bytes_drop, show i2.val - (8#usize).val = 64 * d.ρ.T by simp; omega]
    erw [t8]; exact List.take_left' hs.digests.2
  have d2 : bytes s1.val = d.sum := by
    rw [es1, bytes_drop, show i2.val = 8 + 64 * d.ρ.T by omega, ← List.drop_drop, t8]; exact List.drop_left' hs.digests.2
  have st := hx.step k2 ⟨g1, g2, g3⟩
  refine moves_ok ?_ ⟨st.gid, st.set, st.nm, st.hds, ?_, st.inner⟩
  · rw [es3, bytes_drop, hx.nm] at ew
    erw [t8] at ew; exact ew
  · show bytes a.val = _
    rw [ea, d1, d2, deref_val, hx.gid.1, hx.hds, k, ssidOf, ← hx.set.1, bitset_setOf (by scalar_tac)]; rfl
theorem revealed_spec' (v : Values) : x.revealed y v ⦃ r x' => Moves (owned ·.val = ·) IsLead n (n.revealed φ g (owned v.val)) r x' ⦄ := by
  have big := usize_big
  unfold named.bound.Session.revealed Lead.revealed
  obtain ⟨e1, e2⟩ | ⟨u, d, e1, e2, hs, ⟨g1, g2, g3⟩, kept⟩ := inner_cases hx <;> rw [e1, e2]
  · exact (spec_ok _).2 (moves_err (e := .Refused) hx)
  have ⟨t3, tn, n64, _⟩ := (tame hx.gid.2).sizes
  have cS := hx.set.2.2.1
  have lm := members_length n.S
  have hs' : nats x.signers.deref.val = members n.S := by rw [deref_val]; exact hx.set.2.1
  rw [Session.must_some, REVEAL_val]
  rcases before' hg hx hs g3 2#u8 v with ⟨e, a, b⟩ | ⟨a, b, c⟩
  · erw [b]; simp only [a, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  erw [b]
  simp only [a, lift, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind c fun r k => ?_
  obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  have lo : o.val.length = n.S.card := by rw [← owned_length, k, bodies_length e, ← g3]; exact (Ends.need_ok b).2.2
  have lo' : o.len.val = n.S.card := by simpa using lo
  erw [e]
  simp only [try_ok, bind_tc_ok, ok_bind]
  step as ⟨i2, a2⟩
  step as ⟨i3, a3⟩
  step as ⟨i4, a4⟩
  refine spec_bind (fit_spec _ o.deref i4 hs' (zero_not_mem hx.set.2.2) (by rw [deref_val, lm, lo])) fun r k' => ?_
  rw [deref_val, k, show i4.val = 48 + 32 * (n.S.card - 1) by omega] at k'
  obtain ⟨_, _, rfl, e', all⟩ | ⟨e, rfl, k''⟩ := k'.cases
  swap
  · erw [k'']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  erw [e']
  simp only [try_ok, bind_tc_ok, ok_bind]
  unfold named.bound.Session.revealed_loop0 named.bound.Session.revealed_loop1
  refine spec_bind (index_loop _ (fun m (p : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Array U8 32#usize)) =>
      owned p.1.val = ((members n.S).take m).map (seedIn φ n.ssid n.S z) ∧
      p.2.val.map (bytes ·.val) = ((members n.S).take m).map (gatesIn n.S z))
    (fun p : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Array U8 32#usize) => owned p.1.val = (members n.S).map (seedIn φ n.ssid n.S z) ∧
      p.2.val.map (bytes ·.val) = (members n.S).map (gatesIn n.S z)) _ _ (_, _) (by simp) ⟨by simp [owned], by simp⟩ ?_ ?_) ?_
  · rintro m it it' ⟨p, q⟩ hm e ⟨I1, I2⟩
    have hm : m.val < (members n.S).length := by omega
    have l1 : p.val.length = m.val := by rw [← owned_length, I1]; simp; omega
    have l2 : q.val.length = m.val := by have := congrArg List.length I2; simp at this; omega
    unfold named.bound.Session.revealed_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (uncover_spec hB x.session _ o.deref hs' (by omega) (by rw [deref_val, lm, lo]) (by rw [deref_val, k]; exact all) m hm) ?_
    rintro ⟨sd, sm⟩ ⟨s1, s2⟩
    rw [deref_val, k] at s1 s2
    rw [hx.ssid] at s1
    step as ⟨p', ep⟩
    step as ⟨q', eq⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [ep, List.take_succ_eq_append_getElem hm, List.map_append, ← I1, List.map_singleton, ← s1]; simp [owned]
    · dsimp only
      rw [eq, List.take_succ_eq_append_getElem hm, List.map_append, List.map_append, I2, List.map_singleton, List.map_singleton, s2]
  · rintro it it' ⟨p, q⟩ e I
    simp only [named.bound.Session.revealed_loop0.body, e, bind_tc_ok]
    rw [lo', ← lm, List.take_length] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  rintro ⟨seeds, sums⟩ ⟨s1, s2⟩
  refine spec_bind (Desks.revealed_spec hg hX hs (fun c => g2.trans (fit (g1 ▸ c))) seeds.deref) ?_
  rintro ⟨r, u'⟩ k'
  rw [deref_val, s1] at k'
  obtain ⟨t, ⟨body, d'⟩, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k'
  swap
  · rw [k']; exact (spec_ok _).2 (moves_err (e := .Nobody) (kept k2))
  rw [e]
  have ⟨lz, same⟩ : body.length = 48 * d.ρ.T ∧ d'.gid = d.gid ∧ d'.ρ = d.ρ ∧ d'.S = d.S := by
    have l := k2.seeds.2
    iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact ⟨l le_rfl, rfl, rfl, rfl⟩
  rw [g2] at lz
  simp only [uncurry_apply_pair, FLAG_val]
  refine spec_bind (headed_spec _ _ x.session t k1 (by show body.length < _; omega)) fun al ea => ?_
  rw [hx.ssid] at ea
  have la := Dealer.same_length ea
  have lh : (head 3 0 n.ssid).length = 67 := hx.ssid ▸ long_length ..
  have ls : sums.val.length = n.S.card := by have := congrArg List.length s2; simpa [lm] using this
  refine spec_bind (index_loop _ (fun m (p : alloc.vec.Vec (alloc.vec.Vec U8)) =>
      owned p.val = ((members n.S).take m).map (head 3 0 n.ssid ++ body ++ gatesIn n.S z ·))
    (fun p : alloc.vec.Vec (alloc.vec.Vec U8) => owned p.val = (members n.S).map (head 3 0 n.ssid ++ body ++ gatesIn n.S z ·)) _ _ _ (by simp)
    (by simp [owned, alloc.vec.Vec.with_capacity]) ?_ ?_) fun out eo =>
    (spec_ok _).2 (moves_ok eo (hx.step k2 ⟨same.1.trans g1, same.2.1.trans g2, same.2.2.trans g3⟩))
  · intro m it it' p hm e I
    have hm : m.val < sums.val.length := by simpa using hm
    have hm' : m.val < (members n.S).length := by omega
    have l1 : p.val.length = m.val := by rw [← owned_length, I]; simp; omega
    unfold named.bound.Session.revealed_loop1.body
    simp only [e, bind_tc_ok, lift, Rows.clone_vec core.clone.CloneU8 al fun _ => rfl]
    step as ⟨a, ea'⟩
    refine spec_bind (extend_spec al _ (by erw [la]; simp [lh]; omega)) fun q eq => ?_
    step as ⟨p', ep⟩
    refine ⟨_, rfl, ?_⟩
    have : bytes a.val = gatesIn n.S z (members n.S)[m.val] := by
      have := congrArg (·[m.val]?) s2
      simpa [hm, hm', ea'] using this
    rw [ep, List.take_succ_eq_append_getElem hm', List.map_append, ← I, List.map_singleton, ← this]
    erw [← ea]
    simp [owned, eq, bytes_append]
  · intro it it' p e I
    simp only [named.bound.Session.revealed_loop1.body, e, bind_tc_ok]
    rw [vec_len_val, ls, ← lm, List.take_length] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩
omit hB in
theorem flagged_spec' (v : Values) : x.flagged y v ⦃ r x' => Moves (Option.Rel Same) IsLead n (n.flagged φ g (owned v.val)) r x' ⦄ := by
  unfold named.bound.Session.flagged Lead.flagged
  obtain ⟨e1, e2⟩ | ⟨u, d, e1, e2, hs, ⟨g1, g2, g3⟩, kept⟩ := inner_cases hx <;> rw [e1, e2]
  · exact (spec_ok _).2 (moves_err (e := .Refused) hx)
  rw [Session.must_some, FLAG_val]
  rcases before' hg hx hs g3 3#u8 v with ⟨e, a, b⟩ | ⟨a, b, c⟩
  · erw [b]; simp only [a, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  erw [b]
  simp only [a, lift, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind c fun r k => ?_
  obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  erw [e]
  simp only [try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (Desks.flagged_spec hX hg hs (fun c => g2.trans (fit (g1 ▸ c))) o.deref) ?_
  rintro ⟨r, x'⟩ k'
  rw [deref_val, k] at k'
  obtain ⟨o, ⟨m, d'⟩, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k'
  swap
  · rw [k']; simp only [uncurry_apply_pair, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept k2)
  have ⟨lz, same⟩ : (∀ b ∈ m, b.length < 2 ^ 31) ∧ d'.gid = n.gid ∧ d'.ρ = n.ρ ∧ d'.S = n.S := by
    iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨e3, e4⟩ := Prod.mk.inj (Except.ok.inj e)
    refine ⟨fun b hb => ?_, e4 ▸ ⟨g1, g2, g3⟩⟩
    rw [← e3] at hb
    split at hb
    · cases hb
    · cases hb
      rw [List.length_flatMap]
      simp only [le_length, List.map_const', List.sum_replicate, List.length_take, smul_eq_mul]
      omega
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok, e, ok_bind, RESPOND_val]
  cases k1 with
  | none => exact (spec_ok _).2 (moves_ok .none (hx.step k2 same))
  | some k1 =>
    refine spec_bind (headed_spec _ _ _ _ k1 (lz _ rfl)) fun v ev => (spec_ok _).2 (moves_ok (.some ?_) (hx.step k2 same))
    rwa [hx.ssid] at ev
omit hX hB fit in
theorem responded_spec' (v : Values) :
    x.responded y v ⦃ r x' => Moves (Option.Rel Same) IsLead n (n.responded φ g (owned v.val)) r x' ⦄ := by
  unfold named.bound.Session.responded Lead.responded
  obtain ⟨e1, e2⟩ | ⟨u, d, e1, e2, hs, ⟨g1, g2, g3⟩, kept⟩ := inner_cases hx <;> rw [e1, e2]
  · exact (spec_ok _).2 (moves_err (e := .Refused) hx)
  rw [Session.must_some, RESPOND_val]
  rcases before' hg hx hs g3 4#u8 v with ⟨e, a, b⟩ | ⟨a, b, c⟩
  · erw [b]; simp only [a, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  erw [b]
  simp only [a, lift, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind c fun r k => ?_
  obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err hx
  erw [e]
  simp only [try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (Desks.responded_spec hg hs o.deref) ?_
  rintro ⟨r, x'⟩ k'
  rw [deref_val, k] at k'
  obtain ⟨o, ⟨m, d'⟩, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k'
  · rw [e]
    refine (spec_ok _).2 (moves_ok k1 (hx.step k2 ?_))
    iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact ⟨g1, g2, g3⟩
  · rw [k']; exact (spec_ok _).2 (moves_err (kept k2))
omit hx fit in
theorem leadClaims {R : Links} {B : States} (e : B.lead = IsLead) (F : FrontClaims φ R y g) : LeadClaims φ B y g where
  ask := F.ask
  offered := e ▸ offered_spec hg
  steps x n hx fit := by
    rw [e] at hx ⊢
    exact ⟨reveal_spec' hX hB hg hx fit, fun v => ⟨committed_spec hg hx fit v, revealed_spec' hX hB hg hx fit v,
      flagged_spec' hX hg hx fit v, responded_spec' hg hx v⟩⟩
  shows x n hx := by
    rw [e] at hx
    unfold named.bound.Session.passed named.bound.Session.tried
    refine and_assoc.1 ⟨?_, (spec_ok _).2 (by rw [deref_val]; exact hx.set.2.1)⟩
    obtain ⟨e1, e2⟩ | ⟨u, d, e1, e2, hs, -⟩ := inner_cases hx <;> rw [e1, e2]
    exacts [⟨(spec_ok _).2 rfl, (spec_ok _).2 rfl⟩, ⟨(spec_ok _).2 hs.counts.1, (spec_ok _).2 hs.counts.2⟩]
end Refine.RimeWider.Bound
