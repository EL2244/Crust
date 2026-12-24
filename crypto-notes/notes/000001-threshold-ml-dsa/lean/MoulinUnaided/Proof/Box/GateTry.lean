import MoulinUnaided.Proof.Box.GateAlg
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common

section
variable {S : Type} [AddCommGroup S] [Module Fp S] {n : ℕ}
theorem intts_sub (a b : Vec n S) : intts (a - b) = intts a - intts b := by
  funext c
  simp only [intts, intt, poly, Pi.sub_apply, smul_sub, sum_sub_distrib]
end
theorem intts_ntts (hI : Inverts) {n : ℕ} (v : Vec n Fp) : intts (ntts v) = v := by
  funext c
  have e : poly (ntts v) c.divNat = ntt (poly v c.divNat) := funext fun k => by simp only [poly, ntts, div_pair, mod_pair]
  rw [intts, e, (hI Fp _).1, poly, pair_div]
theorem nonce_sub (a b : TestMask → Fp) : nonce (a - b) = nonce a - nonce b := Prod.ext
  (intts_sub (fun i => a (.inl (.inl i))) fun i => b (.inl (.inl i))) (intts_sub (fun i => a (.inl (.inr i))) fun i => b (.inl (.inr i)))
theorem nonce_elim (a : Vec 5 Fp) (b : Vec 6 Fp) (c : Fin 256 ⊕ Fin 128 ⊕ Unit → Fp) :
    nonce (Sum.elim (Sum.elim a b) c) = (intts a, intts b) := rfl
theorem nonce_gateOn (hI : Inverts) (r : Proof.Row) (m : KeyVec Fp) (x : Pair) (gn : ℕ) (gr : Fp) :
    nonce (gateOn r m x gn gr) = modP x := by
  rw [gateOn, tested, nonce_elim, intts_ntts hI, intts_ntts hI]
def offset (y : Attempt Fp) : Both Fp := nonce (y.test.tie - y.test.mask)
def maskW (y : Attempt Fp) (p : Fin 768 → Fp) : Fin 256 → Fin 3 → Fp := fun g => unflat p g - (y.digit g).mask + (y.digit g).tie
theorem flat_unflat (p : Fin 768 → Fp) : flat (unflat p) = p := funext fun i => congrArg p (pair_div (m := 256) (n := 3) i)
theorem unflat_flat (x : Fin 256 → Fin 3 → Fp) : unflat (flat x) = x := (rowed 256 3 Fp).right_inv x
variable (y : Attempt Fp) (A : Mat) (u : Fin 256 → Fin 3 → Fp)
theorem third_plus (hI : Inverts) (r : Proof.Row) (m : KeyVec Fp) (x : Pair) (gn : ℕ) (gr : Fp) (d : Pair) (k : Keys) :
    let e := residue r (modP x - offset y) d
    (y.plus r m x gn gr (maskW y (pack (enc' 14 (Common.image A (d + e)))) - u) k).third r A d = ⟨flat u, e, modq (d + e).1⟩ := by
  intro e
  have h : nonce (y.plus r m x gn gr (maskW y (pack (enc' 14 (Common.image A (d + e)))) - u) k).test.mask = modP x - offset y := by
    rw [← nonce_gateOn hI r m x gn gr, offset, ← nonce_sub]
    exact congrArg nonce ((add_comm _ _).trans (sub_add _ _ _))
  rw [Attempt.third, h]
  refine congrArg (Third.mk · e _) ?_
  generalize pack (enc' 14 (Common.image A (d + e))) = p
  nth_rw 1 [← flat_unflat p]
  funext i
  simp only [flat, Attempt.plus, Row.plus, Row.put, maskW, Pi.add_apply, Pi.sub_apply]
  ring
theorem digit_put (x : Row (Fin 3) Fp) (p v : Fin 3 → Fp) (α : F) :
    Row.put { x with mask := -v } p (p + (x.tie - v - x.mask) - x.tie) α = x.plus (p - x.mask + x.tie - v) α := by
  refine row_ext rfl (funext fun a => ?_) rfl (funext₂ fun l a => ?_)
  all_goals
    simp only [Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
theorem unflat_add (p p' : Fin 768 → Fp) (g : Fin 256) : unflat (p + p') g = unflat p g + unflat p' g := rfl
theorem ready_plus (K : Known) (n : Noise) (i : Tn) (t : TestMask → Fp)
    (hn : K.note i = ⟨flat fun g => (y.digit g).tie - u g - (y.digit g).mask, t, 0, 0, 0⟩) :
    K.ready n A i ⟨{ y with digit := fun g => { y.digit g with mask := -u g } }, 0⟩ =
      ⟨y.plus K.row K.masks.v (K.τ i).x (K.τ i).gn (K.τ i).gr (maskW y (K.packed A i) - u) (n.try i).1, modq (K.τ i).y.1⟩ := by
  unfold Known.ready Attempt.plus
  dsimp only
  generalize K.packed A i = p
  rw [zero_add, hn]
  refine congrArg (fun v => Ready.mk (Attempt.mk _ _ v _) _) (funext fun g => ?_)
  dsimp only
  rw [unflat_add, unflat_flat]
  exact digit_put (y.digit g) (unflat p g) (u g) _
end MoulinUnaided.Box.Gate
