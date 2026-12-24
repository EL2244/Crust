import Refine.RangeKeys.Proof.SignerOpen
import Refine.RangeKeys.Proof.SignerAnswer
/-! # signer.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

@[step] theorem signer_new_spec [X : Ext] (hX : Runs X O) (s : echo.Session) (plan : A64) (pk : alloc.vec.Vec U8)
    (v : Slice U32) (y : lot.Layout) (ns : alloc.vec.Vec signer.Nonce) (hv : Red v.val) (hl : v.val.length = 1280) :
    signer.Signer.new s plan pk v y ns ⦃ r => r.session = s ∧ r.layout = y ∧ r.nonces = ns ∧ r.share.val.length = 5 ∧ Within q 5 r.share.val ∧
      signerOf r = ⟨sessionOf s, bytes plan.val, bytes pk.val, take 64 (O.h (bytes pk.val)), vec5 (fq v.val), layoutOf y,
        ns.val.map nonceOf, 0⟩ ⦄ :=
  new_spec hX s plan pk v y ns hv hl
theorem forget_spec (x : signer.Signer) (hx : Own g x.session.group (SignerGood g x)) (v : Usize) : signer.Signer.forget x v ⦃ y =>
    signerOf y = (signerOf x).forget v.val ∧ Own g y.session.group (SignerGood g y) ⦄ := by
  unfold signer.Signer.forget
  dsimp only
  split
  swap
  · exact (spec_ok _).2 ⟨by rw [Signer.forget, if_neg fun c => ‹¬ _› (by simpa using c.1)], hx⟩
  have hv : v.val < x.nonces.val.length := by scalar_tac
  step as ⟨n, hn⟩
  have hget : (signerOf x).nonces[v.val]! = nonceOf n := by rw [nonces_get x hv, hn]
  simp only [stage_eq, bind_tc_ok]
  split
  swap
  · exact (spec_ok _).2 ⟨by rw [Signer.forget, hget, if_neg fun c => ‹¬ decide _ = true› (decide_eq_true c.2)], hx⟩
  have c : n.stage = .Charged := of_decide_eq_true ‹_›
  step as ⟨n1, k1, hn1, hk1⟩
  step with vec_zeroize_empty as ⟨a, ha⟩
  let e : signer.Nonce := { n with share := a }
  have hset : (k1 { n1 with share := a }).val = x.nonces.val.set v.val e := by simp [hk1, hn1, e, hn]
  refine ⟨?_, fun h => ?_⟩
  · rw [put_eq x v.val e _ hset, Signer.forget, hget, if_pos ⟨by simpa using hv, c⟩]
    simp [nonceOf, e, ha]
  · have old := (hx h).2.2.2.1.2.2 n (hn ▸ List.getElem_mem _)
    exact good_set (hx h) e ⟨⟨by simp [nonceOf, e, ha], old.1.2.1, by simp [nonceOf, e, c], by simp [nonceOf, e, c]⟩,
      by simp [e, ha], old.2.2⟩ _ hset
theorem signing (O : Oracles) (g : Group) : Signing O g := fun _ U x hx =>
  ⟨fun req ctx M u h => echo_spec U x hx req ctx M u h, open_spec U x hx, answer_spec U x hx, forget_spec x hx,
    (spec_ok _).2 (by rw [deref_val]; rfl), (spec_ok _).2 rfl, (spec_ok _).2 (by simp), (spec_ok _).2 ⟨rfl, rfl⟩⟩

end Refine.RangeKeys
