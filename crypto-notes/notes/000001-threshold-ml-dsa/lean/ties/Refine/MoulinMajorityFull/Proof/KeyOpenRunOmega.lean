import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.OpenLand
import Refine.MoulinMajorityFull.Proof.ReshareCoin
import Refine.MoulinMajorityFull.Proof.ReshareListReads
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem omega_fields_from : key.omega_fields ⦃ l => ∀ c ∈ l.val, c.from = Side.Old ⦄ := by
  unfold key.omega_fields
  step as ⟨v, hv⟩
  refine spec_bind (field_new_spec _ _) fun c hc => ?_
  step*
  intro c' hc'
  rw [y_post] at hc'
  have hv1 := vecOne_val c
  unfold vecOne at hv1
  rw [hv1] at hc'
  have e : c' = c := List.mem_singleton.1 hc'
  rw [e, hc.2.2.2.2.1]
  rfl

theorem omega_reads (hok : G.Ok) {ρ : ℕ} {H1 H'' : Here G} {y : Landing G} {fs : alloc.vec.Vec wire.Field}
    {ld : link.received.Received} (hK : KeygenAt H1 ρ 24) (hO : SendOut fs ld H'' y) (hf : HeadFrame H1 H'' false y)
    (hfs : key.omega_fields = ok fs) :
    ∃ z ok, AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar (fun a v => fpLaws.good a ∧ fpLaws.val a = v) ld 0#usize .Old 0#usize 12
      z ok ∧ (ok ↔ (fit G.point H1.l.task.parties H1.l.task.f y.lst).isSome) ∧
      ∀ c, fit G.point H1.l.task.parties H1.l.task.f y.lst = some c → ∀ k < 12, z k = (c 0 k).1 := by
  have hfl : H1.l.task.rounds.getD H1.l.n [] = [.echo "omega" H1.l.task.partyList H1.l.task.partyList [(false, 12)] []] := by
    rw [hK.task, hK.count]; simp [Task.rounds, checkRounds]
  obtain ⟨kept, common, priv, hL, hc, hld, hlst⟩ := landed_one_listed hO hf hK.attempts hfl
    (by simpa [Field.senders] using olds_nodup H1.l.task) (Or.inr ⟨_, _, _, _, _, rfl⟩)
  have hfr : ∀ c ∈ fs.val, c.from = Side.Old := by
    have h := omega_fields_from; rw [hfs] at h; exact (spec_ok _).1 h
  have hfrom : ∀ h0, (ld.fields.val[0]'h0).from = Side.Old := fun h0 => by
    subst hld; exact hfr _ (List.getElem_mem h0)
  have hr := olds_reads hok hK.ok hK.np fpLaws (fun _ => rfl) fp_bits (by decide) hL hc (Or.inr ⟨_, _, _, _, _, rfl⟩)
    hfrom 0#usize (pre := []) (post := []) (y := (false, 12)) (by intro j _; simp [Field.entry]) rfl (by simp [width])
    (by simp [Form.size, width]; scalar_tac) (by norm_num) (fun v g => (v g).1)
    (fun bs hl g hg => by rw [Bits.taken_unpack false hl (by simpa using hg)]; simp)
    (numL_olds_nodup halfP hok hK.ok) hlst
  have hsend : (Field.echo "omega" H1.l.task.partyList H1.l.task.partyList [(false, 12)] [] : MoulinMajority.Field G).senders H1.l.task = H1.l.task.partyList := by
    simp [Field.senders]
  have hcut := olds_cut (x := [(false, 12)]) hsend (fun j _ => by simp [Field.entry]) hlst
  obtain ⟨hiff, hval⟩ := olds_fit hok hK.ok (s := (12, 0)) (lst := y.lst) (by simpa [Form.span, span] using hcut)
  have hcol : ∀ j g, g < 12 → (cut (span (false, 12)) (skip (Form.span ([] : Form)) (y.lst j)) g).1 = (y.lst j g).1 :=
    fun j g hg => by simpa [Form.span] using rd_fst 12 (Form.span ([] : Form)) (y.lst j) hg
  refine ⟨_, _, hr, ?_, fun c hc k hk => ?_⟩
  · rw [hiff]
    constructor
    · intro h
      refine ⟨fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      obtain ⟨c, hc⟩ := h k hk
      exact ⟨c, fun j hj => (hcol j k hk).symm.trans (hc j hj)⟩
    · rintro ⟨h, -⟩ k hk
      obtain ⟨c, hc⟩ := h k hk
      exact ⟨c, fun j hj => (hcol j k hk).trans (hc j hj)⟩
  · rw [(hval c hc k).1]
    congr 1
    funext j
    exact hcol j k hk
end Refine.MoulinMajorityFull
