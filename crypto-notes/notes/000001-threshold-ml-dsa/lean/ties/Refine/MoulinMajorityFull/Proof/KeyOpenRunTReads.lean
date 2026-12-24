import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.ReshareCoin
import Refine.MoulinMajorityFull.Proof.ReshareListReads
open Common MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

abbrev tForm (t : MoulinMajority.Task G) : Form := [(false, t.groups 1536), (false, 2), (false, 21), (true, 21)]

theorem t_read_vec (hok : G.Ok) {ρ : ℕ} {H1 H'' : Here G} {y : Landing G} {fs : alloc.vec.Vec wire.Field}
    {ld : link.received.Received} (hK : KeygenAt H1 ρ 26) (hO : SendOut fs ld H'' y) (hf : HeadFrame H1 H'' false y)
    (hfr : ∀ c ∈ fs.val, c.from = Side.Old) {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (hzc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x) {b : U32} (hB : I.BITS = ok b)
    (hb : b.val ≤ 64) (vector : Usize) (pre post : Form) (yv : Bool × ℕ) (hform : tForm H1.l.task = pre ++ yv :: post)
    (hv : vector.val = pre.length) (hw : b.val = width yv.1) (hnb : yv.2 ≤ 256) (rd : Vals → ℕ → ZMod m)
    (hrd : ∀ bs : Bytes, bs.length = Form.size [yv] → ∀ g (hg : g < yv.2),
      rd (MoulinMajority.unpack [yv] bs) g = (((Bits.taken (width yv.1) yv.2 bs)[g]'(by simpa using hg)) : ZMod m))
    (hnd : (numL (H1.l.task.partyList.map G.point) : List (ZMod m)).Nodup) :
    AtZero I (fun a v => L.good a ∧ L.val a = v) ld 0#usize .Old vector yv.2
      (fun g => Check.zeroOf G.point H1.l.task.partyList H1.l.task.f fun j => rd (cut (span yv) (skip (Form.span pre) (y.lst j))) g)
      (Check.Cols G.point H1.l.task.partyList H1.l.task.f yv.2 fun j g => rd (cut (span yv) (skip (Form.span pre) (y.lst j))) g) := by
  have hfl : H1.l.task.rounds.getD H1.l.n [] = [.echo "T" H1.l.task.partyList H1.l.task.partyList (tForm H1.l.task) []] := by
    rw [hK.task, hK.count]; simp [Task.rounds, checkRounds]
  obtain ⟨kept, common, priv, hL, hc, hld, hlst⟩ := landed_one_listed hO hf hK.attempts hfl
    (by simpa [Field.senders] using olds_nodup H1.l.task) (Or.inr ⟨_, _, _, _, _, rfl⟩)
  have hfrom : ∀ h0, (ld.fields.val[0]'h0).from = Side.Old := fun h0 => by
    subst hld; exact hfr _ (List.getElem_mem h0)
  have hg : H1.l.task.groups 1536 ≤ 1536 := by unfold Task.groups Check.ceilDiv; exact Nat.div_le_of_le_mul (by omega)
  have hsz : 8 * Form.size (pre ++ yv :: post) + 64 ≤ Usize.max := by
    rw [← hform]; simp [Form.size, width]; scalar_tac
  exact olds_reads hok hK.ok hK.np L hzc hB hb hL hc (Or.inr ⟨_, _, _, _, _, rfl⟩) hfrom vector
    (fun j _ => by simp [Field.entry, hform]) hv hw hsz hnb rd hrd hnd hlst

end Refine.MoulinMajorityFull
