import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Proof.Engine.Fit
import Refine.MoulinHelped.Proof.Key.KernelsWide
import Refine.MoulinHelped.Proof.Open.Spec
open Common MoulinMajority MoulinMajority.Check MoulinHelped
/-! # Facts on the states of key generation past the commit point -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Pts
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {ρ : ℕ} {y : Bytes} {sid : Dig} {keep : OutputShares} {s : keygen.KeyGen} {H : Here G}
  {l : Link G} {d : wire.Landed} {x : Cut G} {common : Bytes}

theorem fields_at (ht : l.task = .keygen ρ) (h0 : l.attempts = 0) :
    (l.n = 23 → l.fields = [.sum l.task.partyList [(false, 4269), (true, 2629)]]) ∧ (l.n = 24 → l.fields = [.echo "omega" l.task.partyList l.task.partyList [(false, 12)]]) ∧
    (l.n = 25 → l.fields = [.batched "Tz" (false, 1536)]) ∧
    (l.n = 26 → l.fields = [.echo "T" l.task.partyList l.task.partyList [(false, l.task.groups 1536), (false, 2), (false, 21), (true, 21)]]) ∧
    (l.n = 31 → l.fields = [.echo "stored" l.task.partyList l.task.partyList]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;> rw [Link.fields, if_pos h0, ht, hn] <;> rfl
/-- What a reply after the first leaves as it was. -/
structure After (H H' : Here G) (r : Broadcast G) : Prop where
  (t : H'.l.task = H.l.task) (party : H'.l.party = H.l.party) (attempts : H'.l.attempts = H.l.attempts) (rid : H'.l.sid = H.l.sid) (n : H'.l.n = H.l.n + 1)
  (keys : H'.keys = H.keys) (past : H'.past.headD {} = r)
theorem after_of (hn : H.l.n ≠ 0) (o x common) : After H (H.afterAt X o x common) (H.landingAt X x common).r := by
  have e : (H.landingAt X x common).n = H.l.n := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp only [Here.afterAt, Here.tailAt, e, if_neg hn, Here.linkAt, Here.ridAt]
theorem Lately.after {H' r c} (h : Lately role ρ y sid keep s H) (a : After H H' r) (hc : ChannelIs role false 0 c H') :
    Lately role ρ y sid keep { s with ch := c } H' :=
  ⟨h.runs, h.laid, hc, a.t ▸ h.task, a.attempts ▸ h.attempts, by rw [a.n]; omega, a.rid ▸ h.named, h.committee,
    ⟨h.kept.tied, h.kept.gram, h.kept.bits, h.kept.masks, h.kept.masksQ, h.kept.seeds, h.kept.extra⟩, by rw [a.t, a.party, a.keys]; exact h.keys⟩
theorem Lately.sending (h : Lately role ρ y sid keep s H) (b e li sp u m w o) :
    Lately role ρ y sid keep { s with sums := u, matrix := m, weights := w, own := o } (H.sending b e li sp .other) :=
  ⟨h.runs, h.laid, h.ch.sending .., h.task, h.attempts, h.past, h.named, h.committee,
    ⟨h.kept.tied, h.kept.gram, h.kept.bits, h.kept.masks, h.kept.masksQ, h.kept.seeds, h.kept.extra⟩, h.keys⟩
/-- The same state, read at the last round. -/
theorem Lately.last (h : Lately role ρ y sid keep s H) (hn : H.l.n = 27) :
    Lately role ρ y sid keep s { H with l := { H.l with n := 31, start := H.l.start + 4 } } :=
  have c := h.ch
  ⟨h.runs, h.laid, ⟨c.group, c.member, c.me, fun _ => c.session h.past, fun _ => c.view h.past, by have := c.round; show _ + (H.l.start + 4) = 31 + 1 + 0; omega,
    c.small, c.keys, c.own, c.runs, c.erased, c.tail⟩, h.task, h.attempts, by simp, h.named, h.committee, h.kept, h.keys⟩
theorem Lately.plain (h : Lately role ρ y sid keep s H) : H.l.task.slots = 0 ∧ H.l.task.receivers = ∅ ∧ H.l.task.committee = ρ := by rw [h.task]; exact ⟨rfl, rfl, rfl⟩
theorem Lately.live (h : Lately role ρ y sid keep s H) (hr : role ≠ .follower) : role = .live := by
  have := h.runs; cases role <;> simp_all
/-- A round with one field, which all parties send. -/
theorem Lately.staged (h : Lately role ρ y sid keep s H) {f : MoulinHelped.Field G} (hf : H.l.fields = [f]) (hs : f.senders H.l.task = H.l.task.partyList)
    (hk : (f matches .sum .. | .batched ..) ∧ (f matches .sum .. → H.l.fast = false) ∨ ∃ w F, f = .echo w H.l.task.partyList H.l.task.partyList F) (he : isTagged f → H.echo = H.l.task.parties)
    (hp : role = .live → ∀ w x, f = .batched w x → ∀ j ∈ H.l.task.parties, H.l.last.entry j = codeword H.l.task.f (cut (span x) H.l.last.toCoordinator) (G.point j))
    (hb : role = .live → H.ReadsBack X) : Staged X role H := by
  have seat := mem_olds.2 h.party
  refine ⟨⟨roundOk_session h.ch.group.sound h.attempts (.inl (by rw [h.task]; rfl)), fun r _ => ⟨h.past, by subst r; exact h.keyed⟩, fun g hg ht j hj => ?_, fun r w x hg => ?_⟩,
    sized_of_values fun g hg => ?_, ?_, hb, by simp [hf]⟩
  · obtain rfl : g = f := by simpa [hf] using hg
    rw [he ht, ← mem_olds, ← hs]
    cases g <;> first | exact (List.mem_filter.1 hj).1 | cases ht
  · exact hp r w x (by simpa [hf] using hg : _ = f).symm
  · obtain rfl : g = f := by simpa [hf] using hg
    rcases hk with hk | ⟨w, F, rfl⟩
    · cases g <;> simp_all
    · simp
  · unfold Here.IsLast
    rw [hf]
    rcases hk with hk | ⟨w, F, rfl⟩
    · have := h.task; cases f <;> simp_all [Task.receivers, Task.attempts]
    · simp [seat]
theorem skip_zero (v : Vals) : skip (0, 0) v = v := funext fun i => by simp [skip]
theorem per_zero (f : ℕ) : ceilDiv 0 (f + 1) = 0 := by simp [ceilDiv]
/-- The lists of an echo from all parties, vector by vector. -/
theorem rows_echo {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} (S : Side L b) (hd : LandedIs role H.l d x common)
    {w M} (hf : H.l.fields = [.echo w H.l.task.partyList H.l.task.partyList M]) (v : Usize) {cnt} (hv : M[v.val]? = some (b, cnt)) :
    RowsAre L d 0#usize v H.l.task H.l.task.partyList cnt fun j => skip (Form.span (M.take v.val)) ((H.landingAt X x common).r.list j) := fun p hp => by
  have := hd.rows_spec S (n := 0#usize) (v := v) (f := .echo w H.l.task.partyList H.l.task.partyList M) (by rw [hf]; rfl) rfl (ls := H.l.task.partyList) (fun _ u => u)
    (hd.ok.sound.olds_le.trans (by omega)) hp (cnt := cnt) (fun j _ => by rw [echo_entry]; exact hv) (l' := H.linkAt X x common) rfl
    { pk := fun _ => [] } (H.auditAt X x) common
  simp only [echo_entry] at this
  exact this
theorem list_cut (hd : LandedIs role H.l d x common) {w M} (hf : H.l.fields = [.echo w H.l.task.partyList H.l.task.partyList M]) :
    ∀ j ∈ H.l.task.parties, (H.landingAt X x common).r.list j = cut (Form.span M) ((H.landingAt X x common).r.list j) := fun j hj => by
  obtain ⟨p, hp, -⟩ := hd.cut
  have := list_eq hd.ok hp (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common (f := .echo w H.l.task.partyList H.l.task.partyList M)
    (by simp [hf]) rfl (mem_olds.2 hj)
  rw [echo_entry] at this
  rw [show (H.landingAt X x common).r.list j = _ from this]; exact Check.unpack_cut ..
/-- The bytes of points that a follower does not hold. -/
theorem entry_any {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} (S : Side L b) {p : Slice F} {n z}
    (hp : if role = .follower then p.val = [] else HoldsIn L b p.val n z) (hn : n ≤ 2 ^ 11) : channel.entry I p ⦃ r =>
      (alloc.vec.Vec.val r).length ≤ 2 ^ 14 ∧ (role ≠ .follower → bytes (alloc.vec.Vec.val r) = MoulinHelped.pack [(b, n)] z) ⦄ := by
  have big := Rust.usize_big
  have w := width_le b
  have sz : ∀ n ≤ 2 ^ 11, ∀ r : List U8, bytes r = MoulinHelped.pack [(b, n)] z → r.length ≤ 2 ^ 14 := fun n hn r e => by
    have := congrArg List.length e
    rw [bytes_length, pack_size] at this
    have : n * width b ≤ 2 ^ 11 * 44 := Nat.mul_le_mul hn w.2
    simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    omega
  split at hp
  · have : HoldsIn L b p.val 0 z := by rw [hp]; exact row_holds.2 (row_nil _)
    exact spec_mono (entry_spec S this (by omega)) fun r e => ⟨sz 0 (by omega) _ e, fun u => absurd ‹_› u⟩
  · exact spec_mono (entry_spec S hp (by omega)) fun r e => ⟨sz n hn _ e, fun _ => e⟩
theorem entry_vec {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} (S : Side L b) {p : alloc.vec.Vec F} {n z}
    (hp : if role = .follower then p.val = [] else HoldsIn L b p.val n z) (hn : n ≤ 2 ^ 11) : channel.entry I (alloc.vec.Vec.deref p) ⦃ r =>
      (alloc.vec.Vec.val r).length ≤ 2 ^ 14 ∧ (role ≠ .follower → bytes (alloc.vec.Vec.val r) = MoulinHelped.pack [(b, n)] z) ⦄ :=
  entry_any S (by rw [deref_val]; exact hp) hn
theorem points_p {p : List U64} {n z} (h : PointsP role p n z) : if role = .follower then p = [] else HoldsIn fpLaws false p n z := by
  unfold PointsP at h; split_ifs at h ⊢; exacts [h, holdsIn_p.2 h]
theorem why_fit (ht : H.l.task = .keygen ρ) (h0 : H.l.attempts = 0) (hn : H.l.n = 25 ∨ H.l.n = 26) : H.why = .inconsistent := by
  unfold Here.why
  rcases hn with hn | hn <;> simp only [h0, hn, ht, ne_eq, not_true, if_false] <;> rfl
theorem why_image (ht : H.l.task = .keygen ρ) (h0 : H.l.attempts = 0) (hn : H.l.n = 27) : H.why =
    (fit G.point H.l.task.parties H.l.task.f (H.past.headD {}).list).elim .inconsistent fun c => if Small H.l.task c then .falseRelation else .retry := by
  unfold Here.why
  simp only [h0, hn, ne_eq, not_true, if_false]
  have e : (H.l.task.rounds.getD (27 - 1) []).head? = some (.echo "T" H.l.task.partyList H.l.task.partyList
    [(false, H.l.task.groups 1536), (false, 2), (false, 21), (true, 21)]) := by rw [ht]; rfl
  rw [e]
  show Option.elim _ _ _ = _
  congr 1; funext c
  refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun k hk => ?_))) rfl rfl
  simp [tzOf, cut, hk]
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T Abort) = ok (.Continue v) := rfl
theorem try_err {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T Abort) = ok (.Break (.Err a)) := rfl
theorem residual_eq (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by step*
/-- The symbols of a vector of n values mod P are no more than its groups. -/
theorem symbols_cut (t : MoulinHelped.Task G) (n e : ℕ) (v : Vals) :
    codeword t.f (cut (n, 0) v) e = cut (t.groups n, 0) (codeword t.f (cut (n, 0) v) e) := funext fun k => twin_ext fun b => by
  rw [half_cut]
  split_ifs with u w w
  · rfl
  · rw [codeword, half_curve]; exact sum_eq_zero fun i _ => by rw [half_cut, if_neg (by simp [u]), mul_zero]
  · rfl
  · rw [codeword, half_curve]
    refine sum_eq_zero fun i _ => ?_
    have := (groups_bounds t n).2
    have : t.groups n * (t.f + 1) ≤ (t.f + 1) * k := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by simpa [u] using w)
    rw [half_cut, if_neg (by simp only [u]; simp; omega), mul_zero]
/-- A test on values mod P alone. -/
theorem fit_iff_p {S : Finset (Party G)} {f n : ℕ} {w : Party G → Vals} (hw : ∀ j ∈ S, w j = cut (n, 0) (w j)) :
    (fit G.point S f w).isSome ↔ FitsIn false S f n w := (fit_iff_halves hw).trans (and_iff_left fitsIn_zero)
theorem goes_send {S : Outgoing G OutputShares} {k m} {s' : keygen.KeyGen} (e1 : s'.ch = s.ch) (st : S.step = .other)
    (hm : MessageIs X role (H.sending (S.body keep) S.echo S.lists S.spread .other) (S.body keep) m)
    (hf : Staged X role (H.sending (S.body keep) S.echo S.lists S.spread .other))
    (ha : LateAt X role ρ y sid keep s' (H.sending (S.body keep) S.echo S.lists S.spread .other) k) :
    LateGoes X role ρ y sid keep s H (.send S k) (.Ok m, s') := ⟨e1, m, rfl, st, st ▸ hm, st ▸ hf, st ▸ ha⟩
/-- The counts of further values in the sums of round 24. -/
theorem extra_sums {f : committee.Form} {t : ℕ} (h : OwnForm f t) (i : Usize) (hi : i.val < 2) :
    Array.index_usize f.key_extra 1#usize ⦃ a => a.index_usize i ⦃ x => x.val = if i.val = 0 then 2968 else 1328 ⦄ ⦄ := by
  have ke : f.key_extra.val.map (nats ·.val) = [[3024, 1440], [2968, 1328]] := h.2.2.2.2.2
  step as ⟨a, ha⟩
  have := List.getElem_of_eq ke (i := 1) (by simp)
  simp only [List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero] at this
  have e : nats a.val = [2968, 1328] := by rw [ha]; exact this
  step as ⟨x, hx⟩
  have := List.getElem_of_eq e (i := i.val) (by simpa using hi)
  simp only [nats, List.getElem_map] at this
  rw [hx, this]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with c | c <;> simp [c]
end Refine.Helped.Key
