import Refine.MoulinMajorityFull.Proof.BatchRules
import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.OnlineAnswer
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OnlineRunLaws
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareLast
import Refine.MoulinMajorityFull.Proof.ReshareLoops
open Common _root_.Rust Shared.Gauss MoulinMajority
open moulin_majority_full.field.Fq.Insts moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem last_spec (cnt : Usize) (hc : 1280 * cnt.val ≤ UScalar.max UScalarTy.Usize) :
    last cnt ⦃ c => ∀ (t : MoulinMajority.Task G) n, FieldIs t n false c (.toCoordinator t.partyList [(true, 1280 * cnt.val)]) ⦄ := by
  unfold last
  refine spec_bind Fips.len_l_spec fun l hl => ?_
  refine spec_bind (UScalar.mul_spec (x := l) (y := cnt) (by rw [hl]; exact hc)) fun n hn => ?_
  refine spec_bind (vector_values_q_spec n) fun v hv => ?_
  refine spec_mono (reshare_field_new_spec _ _) fun c ⟨k, nm, e, oe, fr, tt⟩ t m => ?_
  refine ⟨by rw [fr]; rfl, fun _ => by rw [fr, tt]; simp [routeFrom, routeTo], ?_⟩
  refine ⟨by rw [k]; rfl, ?_, oe⟩
  show List.Forall₂ VecIs c.entry.val [(true, 1280 * cnt.val)]
  rw [e]
  rw [show 1280 * cnt.val = n.val by rw [hn, hl]]
  exact List.Forall₂.cons hv List.Forall₂.nil

omit X in
theorem w6_fq_bits : field.Scalar.BITS Moulin_majority_fullFieldScalar = ok 23#u32 := by
  show ok Moulin_majority_fullFieldScalar.BITS = ok 23#u32
  unfold Moulin_majority_fullFieldScalar.BITS; rfl

omit X in
theorem w6_bytes {keep : OutputShares} {taken : List ℕ} {ch : ℕ → Chal} {pts : alloc.vec.Vec field.Fq}
    (hpts : Audit.Tab IsQ pts.val (1280 * taken.length) (byAttempt taken 1280 fun τ => nth (zOf keep τ (ch τ))))
    (hl : taken.length ≤ 255) :
    wire.write_values Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref pts) ⦃ v =>
      bytes v.val = MoulinMajority.pack [(true, 1280 * taken.length)] (ofQ (byAttempt taken 1280 fun τ => nth (zOf keep τ (ch τ)))) ⦄ := by
  have hd : (alloc.vec.Vec.deref pts).val = pts.val := by simp [alloc.vec.Vec.deref]
  refine spec_mono (Bits.write_values_spec fqLaws w6_fq_bits (by decide) _ (fun a ha => ?_) ?_) fun v hv => ?_
  · rw [hd] at ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (hpts.2 i hi).1
  · rw [hd, hpts.1]; scalar_tac
  · rw [hv, Bits.pack_one, show width true = 23 from rfl, hd]
    congr 1
    refine List.ext_getElem (by simp [Bits.residues, hpts.1]) fun i h1 h2 => ?_
    simp only [Bits.residues, List.getElem_map, Bits.wordsOf, List.getElem_range, if_true, ofQ]
    rw [(hpts.2 i (by simpa [Bits.residues] using h1)).2]

theorem w6_meets (ok : G.Ok) {x : link.Link} {H : Here G} {keep : OutputShares} {d : Duty G} {taken : List ℕ}
    {c : ℕ → Option Chal} {pts : alloc.vec.Vec field.Fq} {cnt : Usize}
    (hx : LinkRel .committed x H) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsmall : Small H.l.task)
    (hseat : H.l.party ∈ H.l.task.parties) (htr : H.l.attempts ≠ 0) (hfields : H.l.fields = [.toCoordinator H.l.task.partyList [(true, 1280 * taken.length)]])
    (hcnt : cnt.val = taken.length) (hlen : taken.length ≤ 255)
    (hpts : Audit.Tab IsQ pts.val (1280 * taken.length) (byAttempt taken 1280 fun τ => nth (zOf keep τ ((c τ).getD 0)))) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind
      (do
        let f ← last cnt
        let s ← Std.lift (Array.make 1#usize [f] (by simp)).to_slice
        let v2 ← wire.write_values Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref pts)
        let v3 ← one v2
        let v4 ← x.last s v3
        Result.ok (core.result.Result.Ok (some v4), x))
      ((lateP (partyRole X.K) keep (serve d keep) (w6 taken c)).run H) x.line
      fun r x' v => ∃ b, r = .Ok (some b) ∧ x' = x ∧ ∃ m, v.1 = .last m ∧ bytes b.val = m := by
  obtain ⟨hx', hn, hb, hsl⟩ := hx
  have hN : 1280 * cnt.val ≤ UScalar.max UScalarTy.Usize := by rw [hcnt]; scalar_tac
  refine Check.meets_step (last_spec (G := G) cnt hN) fun fc hfc => ?_
  simp only [Std.lift, bind_tc_ok]
  refine Check.meets_step (w6_bytes hpts hlen) fun v2 hv2 => ?_
  have hone : one v2 = Result.ok (vecOne v2) := by
    unfold one
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.push, bind_tc_ok]
    split
    · rfl
    · rename_i h; exfalso; apply h
      simp only [alloc.vec.Vec.new, Bool.or_eq_true, decide_eq_true_eq]
      right; show ([] : List (alloc.vec.Vec U8)).length + 1 ≤ Usize.max; simp only [List.length_nil, zero_add]; scalar_tac
  rw [hone, bind_tc_ok]
  set sn : Outgoing G OutputShares := { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth fun k =>
    (o (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (o .key k).2) k) } } with hsn
  have hf0 : (H.staged sn.step).l.fields = H.l.fields := rfl
  have hone' : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.toCoordinator H.l.task.partyList [(true, 1280 * taken.length)]][i]? = some f → i = 0 ∧
      f = .toCoordinator H.l.task.partyList [(true, 1280 * taken.length)] := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry (sn.body keep) (.toCoordinator H.l.task.partyList [(true, 1280 * taken.length)]))
      (MoulinMajority.pack [(true, 1280 * taken.length)] (sn.body keep).toCoordinator) := by
    simp only [Here.entry]
    exact gives_pure (X := X.toTables) _
  have hF : Round X.toTables (vecOne fc) (vecOne v2) H (sn.body keep) sn.echo sn.lists sn.spread sn.step := by
    refine round_of_formed X.toTables ⟨false, by rw [hf0, hfields, vecOne_val, ← hcnt]; exact .cons (hfc _ _) .nil⟩
      (by simp [vecOne_val]) ?_ ?_ ?_ ?_ ?_
    · intro i hi f hf hs
      rw [hf0, hfields] at hf
      obtain ⟨rfl, rfl⟩ := hone' hf
      simp only [vecOne_val, List.getElem_cons_zero]
      rw [hv2]; exact hy
    · refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hfields] at h
    · intro i f hf _ htag _
      rw [hf0, hfields] at hf
      obtain ⟨rfl, rfl⟩ := hone' hf
      simp [tagCount] at htag
    · intro cr i hi w' xf hf
      rw [hf0, hfields] at hf
      obtain ⟨-, h⟩ := hone' hf
      cases h
    · intro i hi f hf hm
      rw [hf0, hfields] at hf
      obtain ⟨-, rfl⟩ := hone' hf
      cases hm
  have hfit : FormFits (vecOne fc) H sn.step := by
    have hall := allParties_length_le ok htOk
    obtain ⟨-, -, -, h1, h2⟩ := hfc H.l.task H.l.n
    have hl1 : fc.entry.val.length = 1 := by simpa using h1.length_eq
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hfields], ?_⟩
    · rw [vecOne_val, List.mem_singleton] at hc'
      subst hc'
      rw [h2, hl1]
      scalar_tac
    · rw [hf0, hfields]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hS : H.l.party ∈ (Field.toCoordinator H.l.task.partyList [(true, 1280 * taken.length)] : MoulinMajority.Field G).senders H.l.task := by
        simpa [Field.senders] using (mem_olds (t := H.l.task)).2 hseat
      have hsize : entrySize (H.staged sn.step).l H.l.party (.toCoordinator H.l.task.partyList [(true, 1280 * taken.length)] : MoulinMajority.Field G) =
          Form.size [(true, 1280 * taken.length)] := by
        have := entry_length X.toTables H (sn.body keep) (.toCoordinator H.l.task.partyList [(true, 1280 * taken.length)]) hS (by simp)
          (by simp) (by simp) (by simp) hy
        exact this.symm.trans (Byte.pack_length _ _)
      rw [if_pos hS, hsize]
      simp [tagCount, Form.size, show width true = 23 from rfl]
      scalar_tac
  have hno : ¬ HasReply (H.staged sn.step) := by
    unfold HasReply; rw [hf0, hfields]; simp; exact decide_eq_true (show ¬ H.l.attempts = 0 from htr)
  have hs : (Array.make 1#usize [fc] (by simp)).to_slice = alloc.vec.Vec.deref (vecOne fc) := rfl
  have ecode : (x.last (alloc.vec.Vec.deref (vecOne fc)) (vecOne v2) >>= fun v4 =>
      (Result.ok (core.result.Result.Ok (some v4), x) : Result (core.result.Result (Option (alloc.vec.Vec U8)) End × link.Link))) =
      ((do let v ← x.last (alloc.vec.Vec.deref (vecOne fc)) (vecOne v2); Result.ok (core.result.Result.Ok v, x)) >>= fun y =>
        match y.1 with
        | .Ok v => Result.ok (core.result.Result.Ok (some v), y.2)
        | .Err e => Result.ok (core.result.Result.Err e, y.2)) := by
    rw [LawfulMonad.bind_assoc]
    congr 1; funext v; rw [bind_tc_ok]
  rw [hs, ecode, w6, lateP_send_round, StateT.run_bind]
  refine meets_bind_fun (last_meets ok hx' htOk hnp hsmall hF hfit hno) ?_ ?_
  · rintro r' L' ⟨m', H'⟩ ⟨b, rfl, rfl, mm, hm, hb', -⟩
    simp only at hm
    subst hm
    exact meets_pure rfl rfl ⟨b, rfl, rfl, mm, rfl, hb'.symm⟩
  · rintro r' L' h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, rfl, ?_⟩
    cases e <;> first | exact hk | (rename_i cc; cases cc <;> exact hk)

end Refine.MoulinMajorityFull.Online
