import RangeKeys.Proof.Top
/-! # The hops of the first game, with no term for the number of lots -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
section
variable (h2 : Reshares) (h3 : Seals) (h4 : Reads) (h5 : Guards) (h6 : Guesses) (h7 : Counts)
include h2 h3 h4 h5 h6 h7
theorem core_near_few (G : Setting) (E w) (hG : G.Fit E w) (𝒜 : RangeKeys.Adversary G) (n m) (v : Rules) (hA : RangeKeys.Asks 𝒜 n m)
    (hv : v.Bounds RangeKeys.Move.isHash 𝒜) : let c := G.extra w n m
    √((realGame G).chance 𝒜) ≤ √(∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ) + v.collide 2 c (1 / 2 ^ 512)
      + v.factor 1 c (2 ^ 512) + v.hideE 1 c (1 / q ^ 17)) + v.hideX 1 c (1 / q ^ 17) := by
  intro c
  obtain ⟨⟨p1, o1⟩, ⟨p2, o2⟩, -⟩ := h7 G E w hG 𝒜 n m hA
  have b1 := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ p1).1 (frame_nonempty G ()) 𝒜 v.toGains c o1 hv.1
  have b2 := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ p2).1 (frame_nonempty G fun _ => none) 𝒜 v.toGains c o2 hv.1
  have k := Hop.keysApart Op (Label G) (Label G) (fun _ => Dig × Cover G) Eq (sealLaw G) ((naming E).run 𝒜) (v.toGains.under (max · 1) c)
    (fun _ _ _ a b => a.trans b.symm) (by convert b1 using 2 with x; cases x <;> rfl)
  have f := Hop.factors (Label G × Op) (Label G) Dig (fun _ => Cover G) Prod.fst ((reading E).run 𝒜) _ (2 ^ 512) false
    (by positivity) card_dig.ge b2
  have a2 := h2 G E w hG 𝒜
  have a3 := h3 G E w hG 𝒜
  have a4 := h4 G E w hG 𝒜
  have a5 := h5 G E w hG 𝒜 n m v.toGains hA hv.1
  have a6 := h6 G E w hG 𝒜
  simp only [Near, Gains.under, card_op, Nat.cast_one, max_self, one_mul, zero_add, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Bool.not_false] at k f
  refine (Real.sqrt_le_sqrt a2).trans (k.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  linarith
end
end RangeKeys
