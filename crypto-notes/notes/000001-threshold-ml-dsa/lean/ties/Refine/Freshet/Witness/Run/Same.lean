import Refine.Freshet.Witness.Run.Local
/-! # The steps that read values agree on both sets of calls -/
noncomputable section
namespace Refine.Freshet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.RangeKeys (A32 A64 Wide Gives Red fq yes no more vto branch_ok branch_err zref)
open Refine.QuorumLock (Elem elem Reduced)
variable (K : Outer) (Q : quorum_lock.Ext)

theorem digest_same : @label.digest (made K Q) = @label.digest total := rfl
theorem ballot_same : @holding.Holding.ballot (made K Q) = @holding.Holding.ballot total := rfl
theorem challenge_same : @notarization.Opened.challenge (made K Q) = @notarization.Opened.challenge total := rfl
theorem open_same : @lock.Tally.open (made K Q) = @lock.Tally.open total := rfl
theorem ranked_same : @finalization.Shares.ranked (made K Q) = @finalization.Shares.ranked total := rfl
theorem others_same : @table.Table.decode (made K Q) = @table.Table.decode total ∧
    @members.Members.new (made K Q) = @members.Members.new total ∧ @notarization.Rows.new (made K Q) = @notarization.Rows.new total ∧
    @notarization.Rows.open (made K Q) = @notarization.Rows.open total ∧
    @notarization.Claim.check (made K Q) = @notarization.Claim.check total ∧
    @finalization.Shares.new (made K Q) = @finalization.Shares.new total ∧ @card.Carded.check (made K Q) = @card.Carded.check total :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem notarize_same (hw : Wide) (h : holding.Holding) (T : table.Table) {M : Slice U8} (hM : Short M.val)
    (p : Plenty "freshet/multipliers" (digest oracles (bytes h.tab.val) (bytes M.val)) 18) :
    @holding.Holding.notarize (made K Q) h T M = @holding.Holding.notarize total h T M := by
  unfold holding.Holding.notarize
  rw [digest_same, ballot_same]
  refine bind_same fun b _ => ?_
  split
  · rfl
  refine bind_same fun _ _ => bind_same fun c _ => ?_
  rcases c with _ | _
  swap; · rfl
  refine bind_same fun _ _ => bind_same fun c _ => ?_
  rcases c with _ | _
  swap; · rfl
  refine bind_same fun dig e => ?_
  rw [multipliers_same K Q (post (label_digest_spec (X := total) total_runs hw h.tab M hM) e ▸ p)]
variable [Lock]
theorem finalize_same (hw : Wide) {T : table.Table} (hT : TableGood T) {h : holding.Holding} (g : HoldingGood (tableOf T) h)
    (M : Slice U8) {o : notarization.Opened} (hM : Short o.message.val) (same : o.n.val = (tableOf T).s.n)
    (p : ∀ ch row column, (openedOf o).challenge oracles (tableOf T) = .ok ch →
      (holdingOf h).parts (tableOf T) ch.place 3 1 = .ok (row, column) →
      Plenty "freshet/pad" (bytes o.dig.val ++ le 1 h.me.val ++ enc ((tableOf T).across column 0)) (tableOf T).s.width) :
    @holding.Holding.finalize (made K Q) h T M o = @holding.Holding.finalize total h T M o := by
  have hme := g.me.2
  have hn := hT.setting.ok.2
  unfold holding.Holding.finalize
  rw [challenge_same, ballot_same]
  refine bind_same fun b _ => ?_
  split
  · rfl
  refine bind_same fun _ _ => bind_same fun b _ => ?_
  split
  · rfl
  refine bind_same fun r e => ?_
  have hc := post (challenge_spec (X := total) total_runs hw o hT hM same) e
  rcases r with ch | _
  swap; · simp only [branch_err, bind_tc_ok]
  obtain ⟨c1, -, hv, -⟩ := hc
  simp only [branch_ok, bind_tc_ok]
  refine bind_same fun r e => ?_
  have hr := post (parts_spec hT g ch.place 3#usize 1#usize hv (by simp)) e
  rcases r with ⟨row, column⟩ | _
  swap; · simp only [branch_err, bind_tc_ok]
  obtain ⟨r1, r2, r3⟩ := hr
  simp only [branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, zref]
  rcases mark_spec h.second.slice ch.place ch.mu (g.second ▸ hv) with ⟨k, e2, -⟩ | ⟨m, e2, -, hl⟩ <;>
    simp only [e2, bind_tc_ok, uncurry_apply_pair, branch_ok, branch_err]
  refine bind_same fun ⟨out, key⟩ e => ?_
  obtain ⟨-, -, b3, b4⟩ := post (ballot_spec (X := total) total_runs hw hT (g.set_second ⟨m⟩ hl) 1#u8 o.dig row.val.deref column.val.deref
    (by simpa using r2) (by simpa using r3)) e
  refine bind_same fun i e => ?_
  have hi : i.val = (tableOf T).s.width := by
    obtain ⟨w, ew, hw⟩ := Refine.RangeKeys.times 256#usize 256 T.setting.groups (by
      have := usize_big; have := hT.setting.ok.sizes; have := hT.setting.groups; omega)
    rw [ok_inj (e.symm.trans ew), hw, hT.setting.groups]; rfl
  rw [pad_same K Q b3 (by
    rw [b4, hi, deref_val, show (UScalar.cast .U8 h.me).val = h.me.val by scalar_tac]; exact p _ _ _ c1 r1)]

variable {s : Setting} {x : setting.Setting}
theorem uncover_same (hx : SettingIs x s) (y : finalization.Shares) {keys : Slice Elem} (red : ∀ a ∈ keys.val, Reduced a)
    {P : Slice U32} (p : ∀ i ∈ nats P.val, i ≤ 128 ∧
      Plenty "freshet/pad" (bytes y.dig.val ++ le 1 i ++ enc (valueAt (elems keys.val) i)) s.width) {z}
    (e : @finalization.Shares.uncover total y x keys P = ok z) : @finalization.Shares.uncover (made K Q) y x keys P = ok z := by
  unfold finalization.Shares.uncover finalization.Shares.uncover_loop at e ⊢
  refine loop_same (fun u => u.2.dig = y.dig) ?_ rfl e
  rintro ⟨it, u⟩ hu
  dsimp only at hu ⊢
  unfold finalization.Shares.uncover_loop.body
  constructor
  · refine bind_same fun ⟨o, _⟩ _ => ?_
    rcases o with _ | k <;> simp only [uncurry_apply_pair, lift, bind_tc_ok]
    refine bind_same fun a ea => ?_
    refine bind_same fun _ _ => bind_same fun b _ => ?_
    split
    · rfl
    have m : a.val ∈ nats P.val := by
      by_cases c : k.val < P.val.length
      · rw [post (Slice.index_usize_spec P k c) ea]; exact List.mem_map_of_mem (List.getElem_mem _)
      · simp [Slice.index_usize, List.getElem?_eq_none (not_lt.1 c)] at ea
    obtain ⟨p1, p2⟩ := p _ m
    have ca : (UScalar.cast .Usize a).val = a.val := by scalar_tac
    refine bind_same fun v ev => bind_same fun w ew => ?_
    obtain ⟨v1, v2⟩ := post (value_at_spec keys _ red (by rw [ca]; exact p1.trans_lt (by decide))) ev
    have hw : w.val = s.width := by
      obtain ⟨w, ew', hw⟩ := Refine.RangeKeys.times 256#usize 256 x.groups (by have := usize_big; have := hx.ok.sizes; have := hx.groups; omega)
      rw [ok_inj (ew.symm.trans ew'), hw, hx.groups]; rfl
    rw [pad_same K Q v1 (by rwa [v2, hw, hu, ca, show (UScalar.cast .U8 (UScalar.cast .Usize a)).val = a.val by scalar_tac])]
  · intro v e
    obtain ⟨⟨o, _⟩, -, e⟩ := bind_inv e
    rcases o with _ | k <;> simp only [uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut] at e
    · exact nomatch ok_inj e
    iterate 3 obtain ⟨_, -, e⟩ := bind_inv e
    split at e
    · rw [← ControlFlow.cont.inj (ok_inj e)]; exact hu
    iterate 4 obtain ⟨_, -, e⟩ := bind_inv e
    obtain ⟨⟨_, _⟩, -, e⟩ := bind_inv e
    simp only [uncurry_apply_pair] at e
    iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
    obtain ⟨⟨_, _⟩, -, e⟩ := bind_inv e
    simp only [uncurry_apply_pair] at e
    rw [← ControlFlow.cont.inj (ok_inj e)]; exact hu
theorem assemble_first (hw : Wide) {y : finalization.Shares} (hy : SharesGood oracles s y) {T : table.Table}
    (o : notarization.Opened) (coins : A32) (order : Slice Usize) (hT : TableGood T) (es : (tableOf T).s = s) (hM : Short o.message.val)
    (same : o.n.val = (tableOf T).s.n)
    (h1 : y.tally.tests.val < 2 ^ 61) {σ} (f : FirstTry oracles s (sharesOf y) (tableOf T) (openedOf o) (nats order.val) σ) :
    @finalization.Shares.assemble (made K Q) y T o coins order ⦃ r _ => ∃ a b, r = some (a, b) ∧ bytes a.val = σ ∧ b.val = [] ⦄ := by
  have big := usize_big
  obtain ⟨c1, c2, c3, c4, c5, ch', c6, c7⟩ := f
  have V : Under total oracles T.setting s := ⟨hw, total_runs, es ▸ hT.setting⟩
  have h := V.setting
  obtain ⟨-, f42, -, -, -, -, s5, -, d1, d2, -⟩ := h.ok.sizes
  have hd := h.degree
  unfold finalization.Shares.assemble
  rw [open_same, challenge_same, ranked_same]
  simp only [digests_ne, bind_tc_ok]
  rw [if_neg (by rw [decide_eq_true_eq]; exact not_not.2 c1), if_neg (by rw [decide_eq_true_eq]; exact not_not.2 c2)]
  apply spec_bind (tally_open_spec (X := total) V hy.tally order h1)
  rintro ⟨r, t⟩ ⟨t1, t2, t3, t4⟩
  have good : SharesGood oracles s { y with tally := t } := ⟨t3 ▸ hy.lock, t2, hy.values,
    fun i v hv => ⟨(hy.shares i v hv).1, fun c => (hy.shares i v hv).2 ((has_congr (t1 ▸ open_ballots ..) _).1 c)⟩, hy.clear,
    fun i hi c => by have f := hy.fits i hi c; rwa [t1, open_keeps f.1], hy.failed, hy.count⟩
  have e1 : { sharesOf y with tally := (sharesOf y).tally.open oracles s (nats order.val) } = sharesOf { y with tally := t } := by
    simp only [sharesOf, t1]
  rw [e1] at c3 c4 c5 c7
  have m0 : (sharesOf { y with tally := t }).spent = (sharesOf y).spent := rfl
  have m1 : (sharesOf { y with tally := t }).dig = (sharesOf y).dig := rfl
  have m3 : ({ y with tally := t } : finalization.Shares).tally = t := rfl
  rw [← m0] at c4
  rw [← m1] at c5
  simp only [uncurry_apply_pair]
  generalize ({ y with tally := t } : finalization.Shares) = y1 at *
  replace c3 : t.opened.val ≠ [] := fun c => c3 (List.map_eq_nil_iff.2 (m3.symm ▸ c))
  rcases r with _ | keys
  · simp [c3] at t4
  have ek : keys.val = t.opened.val := by simpa [c3] using t4
  simp only [branch_some, copy_vec _ clone_elem, bind_tc_ok]
  apply spec_bind (challenge_spec (X := total) total_runs hw o hT hM same)
  rintro (ch | k) hch
  swap
  · cases c6.symm.trans hch
  obtain ⟨ch1, ch2, ch3, -⟩ := hch
  cases c6.symm.trans ch1
  apply spec_bind (ranked_spec (X := total) V good order)
  rintro ⟨P, y2⟩ ⟨p1, p2, p3, p4⟩
  have perm := p1 ▸ ranked_perm (O := oracles) (sharesOf y1) (by simpa [sharesOf, tallyOf] using good.tally.length) (nats order.val)
  rw [← p1, ← p2] at c4 c5 c7
  rw [← p2] at perm
  have nd : (nats P.val).Nodup := perm.nodup_iff.2 (nodup_parties.filter _)
  have fits (i : ℕ) (hi : i ∈ nats P.val) : (tallyOf y2.tally).Fits oracles i := of_decide_eq_true (List.mem_filter.1 (perm.subset hi)).2
  have op := p3.tally.opened.resolve_left (by rwa [p4, m3])
  have lP : s.t ≤ P.val.length := by rw [← nats_length, perm.length_eq]; exact op.2
  simp only [uncurry_apply_pair]
  rw [nats_length] at c4
  rw [if_neg fun c => c4 (show P.val.length = y2.spent.val by scalar_tac)]
  obtain ⟨d, ed, hd'⟩ := more T.setting.degree (by omega)
  rw [ed, bind_tc_ok]
  apply spec_bind (vto P d (by omega))
  rintro J ⟨j1, -⟩
  have eJ : nats J.val = (nats P.val).take (s.degree + 1) := by rw [j1, nats_take, hd', hd]
  have ek2 : (alloc.vec.Vec.deref ⟨keys⟩).val = y2.tally.opened.val := by rw [deref_val, vec_mk_val, ek, p4, m3]
  have fJ (i : ℕ) (hi : i ∈ nats J.val) := fits i (List.mem_of_mem_take (eJ ▸ hi))
  obtain ⟨y3, e3, u1, u2, u3, -⟩ := spec_imp_exists (uncover_spec (X := total) V p3 _ J ek2 fJ)
  rw [uncover_same K Q h y2 (ek2 ▸ op.1.2) (fun i hi => ⟨(mem_parties.1 (p3.tally.party (fJ i hi).has)).2.trans h.ok.2,
    ek2 ▸ c5 i (eJ ▸ hi)⟩) e3, bind_tc_ok]
  rw [← eJ, ← u1] at c7
  apply spec_bind (final_sign_spec ⟨hT, es, ch2, ch3⟩ u2 o (bytes coins.val) P.deref (by rwa [deref_val])
    (by rw [deref_val, u3]; exact fun i hi => (fits i hi).has) (by rw [deref_val]; omega))
  intro r hσ
  rw [deref_val] at hσ
  obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 (hσ.trans (c7 _))
  exact (spec_ok _).2 ⟨a, _, rfl, e, rfl⟩

end Refine.Freshet.Run
