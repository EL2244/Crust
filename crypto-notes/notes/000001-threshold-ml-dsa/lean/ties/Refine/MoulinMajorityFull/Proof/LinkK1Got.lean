import Refine.MoulinMajorityFull.Proof.AuditDrawLoops
import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.GreetCaps
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.QuorumWeight
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

abbrev privSize (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) (k : ℕ) : ℕ := formsSize (formsOf (privateForms t j) (fs.take k))

theorem k1_keys_loop_spec {x : link.received.Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)}
    {common private' : Bytes} (h : LandedIs x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (c : Usize) (hc : c.val = fs.length)
    (h1 : 1 ≤ fs.length) :
    k1_keys_loop { start := 1#usize, «end» := c } x (alloc.vec.Vec.new U8) ⦃ r =>
      bytes r.val = (private'.drop (privSize t j fs 1)).take (privSize t j fs fs.length - privSize t j fs 1) ⦄ := by
  unfold k1_keys_loop
  refine Turns.span_loop _ (fun k (g : alloc.vec.Vec U8) => 1 ≤ k ∧
      bytes g.val = (private'.drop (privSize t j fs 1)).take (privSize t j fs k - privSize t j fs 1))
    (fun (r : alloc.vec.Vec U8) => bytes r.val = (private'.drop (privSize t j fs 1)).take
      (privSize t j fs fs.length - privSize t j fs 1)) 1#usize c (alloc.vec.Vec.new U8) (by simp; omega)
    ⟨le_rfl, by simp [bytes]⟩ ?_ ?_
  · rintro i it it' g hi e ⟨I0, I⟩
    unfold k1_keys_loop.body
    simp only [Turns.nextOf] at e
    simp only [e, bind_tc_ok]
    have hi' : i.val < fs.length := hc ▸ hi
    refine spec_bind (landed_private_spec h hj hp i hi') fun s hs => ?_
    have hmono : privSize t j fs 1 ≤ privSize t j fs i.val := by
      unfold privSize
      have := formsSize_take_le (privateForms t j) (fs.take i.val) 1
      rwa [List.take_take, Nat.min_eq_left I0] at this
    have hsucc : privSize t j fs (i.val + 1) = privSize t j fs i.val + formsSize (fieldForms (privateForms t j) fs i.val) := by
      unfold privSize
      rw [formsSize_take_succ _ _ _ hi', fieldForms_eq]
    have hall : privSize t j fs (i.val + 1) ≤ private'.length := by
      unfold privSize; rw [← hp]; exact formsSize_take_le _ _ _
    have hlen : g.val.length + s.val.length ≤ Usize.max := by
      have := h.short.2
      have e1 : g.val.length ≤ privSize t j fs i.val - privSize t j fs 1 := by
        have := congrArg List.length I; simp [bytes] at this; omega
      have e2 : s.val.length ≤ formsSize (fieldForms (privateForms t j) fs i.val) := by
        have := congrArg List.length hs; simp [bytes, bytesOf] at this; omega
      omega
    refine spec_bind (Audit.extend_any core.clone.CloneU8 (fun _ => rfl) g s hlen) fun g' hg' => ?_
    refine (spec_ok _).2 ⟨g', rfl, by omega, ?_⟩
    rw [show bytes g'.val = bytes g.val ++ bytes s.val by rw [hg']; simp [bytes], I, hs]
    rw [hsucc, bytesOf, show privSize t j fs i.val + formsSize (fieldForms (privateForms t j) fs i.val) - privSize t j fs 1 =
      (privSize t j fs i.val - privSize t j fs 1) + formsSize (fieldForms (privateForms t j) fs i.val) by omega,
      List.take_add, List.drop_drop, show privSize t j fs 1 + (privSize t j fs i.val - privSize t j fs 1) =
        privSize t j fs i.val by omega]
  · rintro it it' g e ⟨-, I⟩
    unfold k1_keys_loop.body
    simp only [Turns.nextOf] at e
    simp only [e, bind_tc_ok]
    rw [hc] at I
    exact (spec_ok _).2 ⟨g, rfl, I⟩

omit X in
theorem k1_privateFits_of_cut {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    PrivateFits l.task l.party l.fields private' := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨z1, -, z2, h2, -⟩ := hx
  have := (Check.cutBy_pieces h2).2
  rw [cut_private_forms] at this
  exact this
end Refine.MoulinMajorityFull
