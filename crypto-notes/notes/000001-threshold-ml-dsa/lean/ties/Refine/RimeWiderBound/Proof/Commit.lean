import Refine.RimeWider.Proof.All
import Refine.RimeWiderBound.Statement.Calls
/-! # Offer and Commit -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open AllLive.Tie (word vec_range slice_range)
open Refine.Mldsa (Poly SignedPoly)
open Session

structure IsOffered (x : party.bound.Offered) (o : Offered) : Prop where
  owner : IsOwner x.owner o.owner
  v : bytes x.secret.val = o.v
  hd : bytes x.handle.val = o.hd
structure IsListed (x : party.bound.Listed) (l : Listed) : Prop where
  c : IsCommitted x.c l.c
  set : setOf x.set.val = l.S ∧ nats x.signers.val = members l.S ∧ l.c.owner.ρ.Quorum l.S ∧ l.c.owner.i ∈ l.S
  hds : bytes x.handles.val = l.hds
theorem HANDLE_val : labels.bound.HANDLE = 48#usize := by unfold labels.bound.HANDLE; rfl

variable [rime_wider.Bound] {φ : Fns} (hX : Computes φ) (hB : Hashes φ) {x : party.Signer} {a : Signer} (h : IsKeyed φ x a)
theorem loop_eq (it tk) (g : group.Group) (c n b) : party.bound.Signer.commit_on_loop it tk g.row.form g.row.t g.row.n g.row.f g.row.family
    g.row.grid g.row.piece g.row.noise g.row.estimates g.row.test g.row.variance g.row.bits g.row.hidden g.row.attempts g.row.proved g.gid
    g.pk g.key g.fraction g.salt g.head g.origin g.digests g.holders g.low g.steer g.nonce g.pad g.trials c n b =
    party.Signer.commit_loop it g.row g.gid g.pk g.key g.fraction g.salt g.head g.origin g.digests g.holders g.low g.steer g.nonce g.pad
      g.trials tk c n b := rfl
include hB h in
theorem offer_spec (nm : Array U8 16#usize) (fresh : Array U8 48#usize) :
    party.bound.Signer.offer x nm fresh ⦃ (IsOffered · (offer φ a (bytes nm.val) (bytes fresh.val))) ⦄ := by
  unfold party.bound.Signer.offer
  simp only [AllLive.Tie.array_full, bind_tc_ok]
  refine spec_bind (key_spec h x.i (h.party.1 ▸ h.party.2)) fun key ek => spec_bind (hB.offer x.g.gid x.i key nm fresh) fun y ey =>
    spec_bind (cut_spec _ _ _ (by simp)) fun w ew => spec_bind (ct.open_spec _ w) fun w' e' =>
    spec_bind (cut_spec _ _ _ (by simp)) fun v ev => (spec_ok _).2 ?_
  rw [ek, h.group.gid, h.party.1] at ey
  refine ⟨⟨h.group.gid, h.party.1, h.group.row.listed⟩, ?_, ?_⟩
  · show bytes v.val = List.take 64 _
    rw [ev, bytes_part, to_slice_val, ey]; rfl
  · show bytes w'.val = List.drop 64 _
    rw [e', ew, bytes_part, to_slice_val, ey]
    exact List.take_of_length_le (by rw [List.length_drop, H_length]; rfl)
include hX h in
theorem commit_on_spec {o : party.Owner} {w : Owner} (ho : IsOwner o w) (eρ : w.ρ = a.g.ρ) (tk : Array U8 64#usize) :
    party.bound.Signer.commit_on x o tk ⦃ (Gives (Sends IsCommitted) · (commitOn φ a w (bytes tk.val))) ⦄ := by
  have hg := h.group
  have hρ := hg.row.listed
  have ⟨_, _, b10, b11, _, _, hK⟩ := (tame hρ).session
  have eK := hg.row.session.2.2.2.1
  have eb := hg.row.session.2.1
  have big := usize_big
  unfold party.bound.Signer.commit_on
  simp only [AllLive.Tie.array_full, bind_tc_ok, lift, K_val, alloc.vec.Vec.deref_mut]
  refine spec_bind (hX.seed tk) fun sd es => spec_bind (padded_len_spec hg.row) fun len el =>
    spec_bind (hX.commitPad x.g.gid x.i _ 0#usize _ len (by rw [eK]; show 0 + _ ≤ _; omega) (by omega)) fun pads ep => ?_
  rw [Same, to_slice_val, hg.gid, h.party.1, eK, el] at ep
  step as ⟨n, en⟩
  have lp : pads.val.length = 192 * a.g.ρ.bits * a.g.ρ.K := by
    rw [← bytes_length, ep, List.length_flatMap]; simp [H_length, mul_comm]
  refine spec_bind (take_spec pads.deref _ n (by omega) (by omega) (by rw [deref_val, lp, en, eK, eb]; exact le_of_eq (by ring)))
    fun v ⟨v1, _, v3⟩ => spec_bind (wiped_new_spec _ _) fun cells ec =>
    spec_bind ((loop_eq ..).symm ▸ commit_loop_spec hX hg tk cells (by rw [ec, v1, en, eK]) rfl) ?_
  rintro ⟨c, ns, good⟩ ⟨c1, c2, g1, n1, c3⟩
  unfold commitOn
  dsimp only
  simp only [uncurry_apply_pair]
  rw [← show bytes sd.val = φ.H _ _ 48 from es]
  generalize hY : (fun k => sample ((32 * a.g.ρ.V, 1), (a.g.ρ.V, 1)) (φ.flow "nonce" [bytes tk.val, le 2 k])) = Y
  replace g1 : good = true ↔ ∀ k ∈ List.range a.g.ρ.K, (Y k).isSome := by simp only [List.mem_range]; rw [← hY]; exact g1
  refine spec_bind (ct.open_spec _ good) fun b eb' => ?_
  subst eb'
  split
  swap
  · rename_i c0
    rw [every_none (mt g1.2 c0), must_none]
    exact refuses rfl
  rename_i c0
  rw [every_some (g1.1 c0), must_some]
  generalize hy : (fun m => if m ∈ List.range a.g.ρ.K then (Y m).getD 0 else 0) = y
  have c4 (k : ℕ) (hk : k < a.g.ρ.K) : IsVec (ns.val[k]!).val (y k) ∧ Small (reach a.g.ρ.nonce) (y k) ∧ ∀ p < 1536,
      word c.val (1536 * k + p) = (word cells.val (1536 * k + p) + a.g.cell (entry (image (a.g.A φ) (y k)) p)) % 2 ^ a.g.ρ.bits := by
    obtain ⟨z, z1, z2, z3, z4⟩ := c3 k hk
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 (g1.1 c0 k (List.mem_range.2 hk))
    have : y k = z := by
      rw [← hy]; dsimp only
      rw [if_pos (List.mem_range.2 hk), eu, Option.getD_some]; exact z3 u (by rw [← hY] at eu; exact eu)
    exact this ▸ ⟨z1, z2, z4⟩
  refine spec_bind (hX.commit x.g.gid x.i _) fun d ed => spec_bind (ct.open_spec _ d) fun d' e' =>
    spec_bind (padded_len_spec hg.row) fun len' el' => ?_
  subst e'
  rw [to_slice_val, hg.gid, h.party.1] at ed
  have m1 : x.g.row.attempts.val * len'.val ≤ 210 * 2112 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by show 64 + _ ≤ _; omega)) fun i3 e3 =>
    spec_bind (alloc.vec.from_elem_spec _ 0#u8 i3 rfl) fun out ⟨o1, _⟩ => ?_
  replace e3 : i3.val = 64 + i2.val := e3
  have lo : out.val.length = 64 + 32 * a.g.ρ.bits * (6 * a.g.ρ.K) := by rw [o1, List.length_replicate, e3, e2, eK, el']; ring
  refine spec_bind (AllLive.Tie.vec_upto_mut out 64#usize (by rw [lo]; simp)) ?_
  rintro ⟨s2, back⟩ ⟨b1, b2⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s2 _ (by simp [b1])) fun s4 e4 => ?_
  have l4 : s4.val = d'.val := by rw [e4, to_slice_val]
  have lb : (back s4).val = d'.val ++ out.val.drop 64 := by rw [b2 s4 (by rw [l4]; simp), l4]; rfl
  have lb' : (back s4).val.length = out.val.length := by rw [lb, List.length_append, List.length_drop, lo]; simp
  refine spec_bind (put_spec c.deref _ (back s4).slice 64#usize (by omega) (by omega) (by rw [deref_val, c1, eb]; exact c2)
    (by rw [deref_val, c1, eb]; exact (lb'.trans lo).ge)) fun z hz => ?_
  rw [deref_val, c1, eb] at hz
  refine (spec_ok _).2 ⟨⟨ho, rfl, show Nonces w.ρ ns.val y from eρ ▸ ⟨n1, fun k hk => ⟨(c4 k hk).1, (c4 k hk).2.1⟩⟩, rfl, ed⟩, ?_⟩
  show bytes z.val = _
  have w64 : (bytes (back s4).val).take 64 = bytes d'.val := by rw [lb, bytes_append]; exact List.take_left' (by simp)
  rw [hz.1, List.drop_of_length_le, List.append_nil]
  · refine congrArg₂ (· ++ ·) (w64.trans ed) ?_
    rw [packed_eq]
    refine AllLive.Tie.packed_congr fun p hp => ?_
    have e := (c4 (p / 1536) (by omega)).2.2 (p % 1536) (by omega)
    have f := unpack_pads (fun k => φ.flow "commit-pad" [a.g.gid φ, le 2 a.i, bytes sd.val, le 2 k]) a.g.ρ.bits a.g.ρ.K 0 (p / 1536)
      (p % 1536) (by omega) (by omega)
    rw [Nat.div_add_mod] at e f
    rw [zero_add] at f
    have f' : word cells.val p = a.g.pad φ a.i (bytes sd.val) (p / 1536) (p % 1536) := by
      rw [ec, v3 p (by rw [en, eK]; exact hp), deref_val, ep, eb]; exact f
    rw [e, f', add_comm]
  · rw [bytes_length, packed_eq, AllLive.Tie.packed_length]; exact (lb'.trans lo).le
include hX hB h in
theorem commit_spec {serves : Parties → Prop} (hs : ∀ s : U64, x.serves s = ok (decide (serves (setOf s.val)))) (u : party.bound.Offered)
    (o : Offered) (b : Slice U8) (fresh : Array U8 48#usize) (hu : IsOffered u o) (hf : Fit φ a o.owner) :
    party.bound.Signer.commit_listed x u b fresh
      ⦃ (Gives (Sends IsListed) · (commit φ a serves o (bytes b.val) (bytes fresh.val))) ⦄ := by
  have hg := h.group
  have ⟨_, tn, n64, _⟩ := (tame hg.row.listed).sizes
  have big := usize_big
  unfold party.bound.Signer.commit_listed commit
  dsimp only
  refine spec_bind (owns_spec h hu.owner) fun y hy => ?_
  by_cases own : a.Owns φ o.owner
  swap
  · rw [hy, if_neg own, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  have eρ := hf own.1
  rw [hy, if_pos own, need_pos own, bytes_length]
  simp only [try_ok, bind_tc_ok, Std.lift, to_vec_eq, AllLive.Tie.array_full, AllLive.Tie.slice_ne, HANDLE_val]
  refine spec_bind (reader_new_spec _) fun r0 ⟨a0, f0⟩ => spec_bind (reader_take_spec r0 b _ (by omega)) ?_
  rintro ⟨y1, r1⟩ ⟨f1, t1⟩
  rw [a0, f0, show (8#usize : Usize).val = 8 from rfl, zero_add] at t1
  split_ifs at t1 with c1
  swap
  · rw [need_neg c1]; simp only [t1, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a1, w, rfl, ew⟩ := t1
  rw [need_pos c1]
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (signer_set_spec hg.row x.i w (by rw [ew, part, List.length_take, List.length_drop]; omega)) fun y hy => ?_
  rw [ew, bytes_part, h.party.1] at hy
  rw [num]
  split_ifs at hy with c2
  swap
  · rw [hy, need_neg fun k => c2 ⟨k.1, k.2.1⟩]; exact refuses rfl
  obtain ⟨s, v, rfl, es, ev⟩ := hy
  rw [← es] at c2 ⊢
  simp only [uncurry_apply_pair, hs s, bind_tc_ok, decide_eq_true_eq]
  split_ifs with c0
  swap
  · rw [need_neg fun k => c0 k.2.2]; exact refuses rfl
  rw [need_pos ⟨c2.1, c2.2, c0⟩]
  have lv : v.val.length = a.g.ρ.T := by rw [← nats_length, ev, members_length, c2.1.1]
  refine spec_bind (Usize.mul_spec (by rw [vec_len_val, lv]; show 48 * _ ≤ _; omega)) fun l1 e1 =>
    spec_bind (reader_take_spec r1 b l1 (by omega)) ?_
  replace e1 : l1.val = 48 * a.g.ρ.T := by rw [e1, vec_len_val, lv]; rfl
  rintro ⟨y2, r2⟩ ⟨f2, t2⟩
  rw [a1, e1, f1, f0] at t2
  split_ifs at t2 with c3
  swap
  · rw [need_neg (by omega)]; simp only [t2, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a2, ds, rfl, eds⟩ := t2
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (reader_done_spec r2 b) fun y4 t4 => ?_
  rw [t4, a2, f2, f1, f0]
  split
  swap
  · rename_i c5
    rw [need_neg (by omega)]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  rename_i c5
  rw [need_pos c5.symm]
  simp only [try_ok, bind_tc_ok]
  have e_ds : bytes ds.val = (bytes b.val).drop 8 := by
    rw [eds, part, List.take_of_length_le (by rw [List.length_drop]; omega), bytes_drop]
  have l_ds : ds.val.length = 48 * a.g.ρ.T := by rw [eds, part, List.length_take, List.length_drop]; omega
  rw [← e_ds]
  refine spec_bind (place_spec s x.i) fun j ej => ?_
  rw [h.party.1, ← idxOf_members c2.2] at ej
  have jT : j.val < a.g.ρ.T := by
    rw [ej, ← c2.1.1, ← members_length]; exact List.idxOf_lt_length_iff.2 (mem_members.2 c2.2)
  refine spec_bind (Usize.mul_spec (by show 48 * _ ≤ _; omega)) fun p ep => ?_
  replace ep : p.val = 48 * j.val := ep
  step as ⟨p', ep'⟩
  refine spec_bind (vec_range ⟨ds⟩ p p' (by omega) (by rw [vec_mk_val]; omega)) fun t et => ?_
  have mine : t.val = u.handle.to_slice.val ↔ part (bytes ds.val) (48 * (members (setOf s.val)).idxOf a.i) 48 = o.hd := by
    rw [← bytes_inj, et, ep', Nat.add_sub_cancel_left, vec_mk_val, ep, ej, to_slice_val, hu.hd, bytes_take, bytes_drop]; rfl
  by_cases c6 : part (bytes ds.val) (48 * (members (setOf s.val)).idxOf a.i) 48 = o.hd
  swap
  · rw [need_neg c6, if_pos (by simpa only [mine, Bool.not_eq_true', decide_eq_false_iff_not] using c6)]; exact refuses rfl
  rw [need_pos c6, if_neg (by simpa only [mine, Bool.not_eq_true', decide_eq_false_iff_not, not_not] using c6)]
  refine spec_bind (hB.token _ _ _ s _ fresh) fun tk et => spec_bind (commit_on_spec hX h hu.owner eρ tk) fun r k => ?_
  rw [et, deref_val, vec_mk_val, hg.gid, h.party.1, hu.v, ← bitset_setOf (n := s.val) (by scalar_tac)] at k
  obtain ⟨⟨c, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · simp only [try_err, passed_on, bind_tc_ok]; erw [k']; exact refuses rfl
  have ez : z.1.owner = o.owner := by
    obtain ⟨_, -, e⟩ := Ends.bind_ok e
    cases e; rfl
  simp only [try_ok, bind_tc_ok]
  erw [e]
  exact (spec_ok _).2 ⟨⟨k1, ⟨rfl, ev, by rw [ez, eρ]; exact c2.1, by rw [ez, own.2]; exact c2.2⟩, rfl⟩, k2⟩
end Refine.RimeWider.Bound
