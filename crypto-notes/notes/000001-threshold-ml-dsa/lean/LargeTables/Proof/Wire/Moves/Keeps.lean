import LargeTables.Proof.Wire.Moves.Facts
import LargeTables.Proof.Wire.Rare.Probes

/-! # Tests read few cells, their replies are strict, and each post keeps the record good -/
noncomputable section
namespace LargeTables.Wire.Moves
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_each)
open LargeTables.Wire.Rare (coversC held_of_run reads_holds)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {S : Side R} {T : Cells R} {j : p.Party} {v : View p}

theorem reads_covers (v : View p) : Reads Probed (coversC (R := R) v) := reads_each fun _ => by split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem reads_probe_check (q : Probe R) : Reads Probed (q.check C C') := by
  cases q with
  | key c k => exact ⟨trivial, fun _ => trivial⟩
  | keeper g v π J chals => exact (reads_covers v).bind fun _ => reads_holds fun _ _ => trivial
theorem reads_probe (ok : Prop) (q : Probe R) (S : Side R) : Reads Probed (second C C' (.probe ok q) S) := by
  rw [second]; split_ifs; exacts [(reads_probe_check q).map _, trivial]
theorem reads_test (π : Proof R) : Reads Probed (testC C C' j v π B S) := by
  unfold testC
  cases B.jobs (.number (numbered v)) with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]; split_ifs
    exacts [((reads_covers v).map _).bind fun _ => reads_probe .., reads_probe ..]
theorem mem_probe {ok : Prop} {q : Probe R} {r} (hr : r ∈ (lawWith (ro Cell.law) (second C C' (.probe ok q) S) T).support) :
    r.1.2.opened = S.opened ∧ (r.1.1 → ok ∧ (r.1.1, r.2) ∈ (lawWith (ro Cell.law) (q.check C C') T).support) := by
  rw [second] at hr; split_ifs at hr with c
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨rfl, fun _ => ⟨c, hx⟩⟩
  · cases mem_lawWith_pure.1 hr; exact ⟨rfl, False.elim⟩
theorem mem_hash {z : Hash R} {M : Mem R} {r} (hr : r ∈ (lawWith (ro Cell.law) (hashC C C' z M S) T).support) : r.1.2.opened = S.opened := by
  unfold hashC at hr
  cases e : M.set z with
  | some y => rw [e] at hr; cases mem_lawWith_pure.1 hr; rfl
  | none =>
    rw [e, Option.elim_none] at hr
    rw [second] at hr; split_ifs at hr
    · split at hr
      · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
      · obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
        split_ifs at hr <;> (obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hr; rfl)
    · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
theorem mem_holds {π : Proof R} {y : Numbers R} {r} (hr : r ∈ (lawWith (ro Cell.law) (onTables (π.holds C v j y)) T).support) (t : r.1) :
    π.senders ⊆ v.list.signers.erase j ∧ #π.senders = p.f ∧ ∀ i : Fin 16, i.val < v.list.positions.length →
      ((R.long.tr (π.at j y (R.long.slots.a R.base) i)).val : Long) = v.numbers.getD i 0 := by
  simp only [onTables, Proof.holds, via_bind, via_pure] at hr
  obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  exact ⟨t.1, t.2.1, t.2.2.2⟩
theorem most_le : p.most ≤ 16 := by unfold Profile.most; split <;> omega
theorem mem_test (F : Fine (R := R) C C') (h : Good C B S.opened) {π : Proof R} (a : B.Allows C (.test j v π)) {r}
    (hr : r ∈ (lawWith (ro Cell.law) (testC C C' j v π B S) T).support) : r.1.2.opened = S.opened ∧ B.Strict (.test j v π) r.1.1 := by
  obtain ⟨s, -, J, chals, e, b, len⟩ := h.number _ _ a.1
  rw [testC, e, Option.elim_some] at hr
  dsimp only at hr
  split_ifs at hr with c
  swap; · exact ⟨(mem_probe hr).1, fun t => ((mem_probe hr).2 t).1.elim⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨o, k⟩ := mem_probe hr
  refine ⟨o, fun t => ?_⟩
  obtain ⟨ok, hc⟩ := k t
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hx
  rw [Probe.check, lawWith_seq, (held_of_run hz).run, PMF.pure_bind] at hc
  obtain ⟨h₁, h₂, h₃⟩ := mem_holds hc t
  have l := h.list _ _ b
  exact ⟨c, _, e, Sums.numbers_of_agrees (by have := F.rings.majority; omega) F.card (F.card ▸ card_le_card F.sub) l.1 s (l.2.1.trans most_le) len a.2.2.2
    (fun i _ => Sums.tr_masked J chals z.1 i) ok h₁ h₂ h₃⟩
/-- **Each allowed post gives a strict reply and a good record.** -/
theorem keeps (F : Fine (R := R) C C') {f : Sender R} {x : Post R} {s : St R} (h : Good C s.1 s.2.2.opened) (a : s.1.Allows C x) {r}
    (hr : r ∈ (lawWith (ro Cell.law) (host C C' f x s) T).support) :
    s.1.Strict x r.1.1 ∧ r.1.2.1 = s.1.after C x r.1.1 ∧ Good C r.1.2.1 r.1.2.2.2.opened := by
  rw [host.eq_def, if_pos a] at hr
  cases x with
  | hash z => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨trivial, rfl, (mem_hash hy).symm ▸ h⟩
  | send j l J chals => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨trivial, rfl, h.sent a⟩
  | test j v π =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨o, k⟩ := mem_test F h a hy
    exact ⟨k, rfl, o.symm ▸ h.test k⟩
  | «show» j v i k =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨o, k⟩ := mem_probe hy
    exact ⟨fun t => (k t).1, rfl, o.symm ▸ h⟩

end LargeTables.Wire.Moves
