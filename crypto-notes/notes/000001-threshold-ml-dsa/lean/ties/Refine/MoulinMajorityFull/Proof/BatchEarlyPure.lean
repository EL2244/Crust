import Refine.MoulinMajorityFull.Proof.BatchImages
import Refine.MoulinMajorityFull.Proof.OnlinePure
open Common MoulinMajority
attribute [-step] Rust.extend_spec Rust.to_vec_spec
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem fresh_of_spec (hub : Option batch.CoordinatorPart) (k : Usize) (hk : k.val < 2) :
    batch.fresh_of hub k ⦃ r => r.val = match hub with | some h => (h.fresh.val[k.val]!).val | none => [] ⦄ := by
  unfold batch.fresh_of
  cases hub with
  | none => simp
  | some h =>
    simp only
    step as ⟨a, ha⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨v, hv⟩
    have e := congrArg (fun s : Slice U8 => s.val) hv
    subst ha
    simp at e
    rw [getElem!_pos h.fresh.val k.val (by simp; omega), e]; rfl

def imagesOf (A : Mat) (dy : ℕ → Fq) (live : List ℕ) : ℕ → Fq :=
  byAttempt live 1536 fun c => nth (imageOf A fun g => dy (2816 * c + g))

omit X in
theorem images_of_spec {key : fips.PublicKey} {rho : Shared.Gauss.Key} {A : Mat} {T : Vec 6 Fq} (hk : PublicKeyIs key rho A T)
    {dy : Slice field.Fq} {K : ℕ} {dyv : ℕ → Fq} (hdy : Audit.Tab IsQ dy.val (2816 * K) dyv) {live : Slice Usize}
    (hlive : ∀ j (hj : j < live.val.length), live.val[j].val < K) (hsmall : 1536 * live.val.length ≤ Usize.max) :
    batch.images_of key dy live ⦃ r => Audit.Tab IsQ r.val (1536 * live.val.length) (imagesOf A dyv (live.val.map (·.val))) ⦄ := by
  unfold batch.images_of
  refine Fips.range_loop _ live.val.length (fun c (v : alloc.vec.Vec field.Fq) =>
    Audit.Tab IsQ v.val (1536 * c) (imagesOf A dyv (live.val.map (·.val)))) _ _ _ (by simp) (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro c it it' v hc en hv
    simp only [batch.images_of_loop.body, en, bind_tc_ok]
    step as ⟨i1, hi1⟩
    have hlt := hlive c.val hc
    rw [← hi1] at hlt
    have hb : 2816 * (i1.val + 1) ≤ dy.val.length := by rw [hdy.1]; exact Nat.mul_le_mul_left _ hlt
    refine spec_bind (candidate_spec i1 hb) fun s ⟨hs, hsl⟩ => ?_
    have hx : Audit.Tab IsQ s.val 2816 fun g => dyv (2816 * i1.val + g) := by
      rw [hs]
      have := hdy.slice (a := 2816 * i1.val) (b := 2816 * (i1.val + 1)) (Nat.mul_le_mul_left _ hlt)
      rwa [show 2816 * (i1.val + 1) - 2816 * i1.val = 2816 by ring_nf; omega] at this
    refine spec_bind (Online.image_spec hk hx) fun f hf => ?_
    step as ⟨v1, hv1⟩
    subst hv1
    have hlen : v.val.length + (alloc.vec.Vec.deref v1).val.length ≤ Usize.max := by
      rw [Audit.deref_val, hv.1, hf.1]
      have : 1536 * (c.val + 1) ≤ 1536 * live.val.length := Nat.mul_le_mul_left _ hc
      omega
    refine spec_bind (Check.extend_spec field.Fq.Insts.CoreCloneClone (fun _ => rfl) v _ hlen) fun r hr => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr, Audit.deref_val, show 1536 * (c.val + 1) = 1536 * c.val + 1536 by ring]
    refine hv.append (hf.congr fun j hj => ?_)
    rw [imagesOf, byAttempt, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hj, add_zero,
      List.getElem?_map, List.getElem?_eq_getElem hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp [hi1]
  · intro it v en hv
    simp only [batch.images_of_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
end Refine.MoulinMajorityFull.Batch
