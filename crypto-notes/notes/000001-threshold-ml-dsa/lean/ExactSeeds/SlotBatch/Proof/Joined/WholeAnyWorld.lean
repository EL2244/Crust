import SeedEngine.Setup.Main
/-! # From a KEM to each world that is near to the engine on uniform values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Common SeedEngine SeedEngine.Setup SeedEngine.Setup.Setting SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Feed
open SeedEngine.Setting (Call real bound streamed partly unkeyed hiddenKeys)

/-- The claim `Setup.Whole`, with any world in place of the functionality and simulator of the engine. -/
theorem whole_near {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setup.Setting} (ok : P.Ok) (T : Serves E K P) (X : E.Profile)
    (F : P.Dg → K.Fn) {C : Finset E.Sets} {M k link apart δ} (h : Premises K X C M k link apart δ) (V : Env E.Call (Call.Ans E)) {N}
    (near : ∀ B : Prog E.Call (Call.Ans E) Prop, N.Bound B → statDist ((real X).law B) (V.law B) ≤ bound X N k link) (W : P.Wiring)
    (A : Joint K P (Wire W) Wire.Ans Prop) {m q} (hN : Counted A N m) (hq : A.Calls (Sum.elim Wire.isHash fun _ => false) q) :
    wired (above T X F A) ≤ (streamed C (Classical.arbitrary _) V (beneath T F Wire.opens (wiredSimulator W) C A) True).toReal +
      wiredBound (above T X F A) q + price T X F Wire.opens (wiredSimulator W) C N m k link apart δ A := by
  have kem := Setup.fromKem P ok W _ q (above_hash T X F hq)
  rw [wiredIdeal] at kem
  have a := Keyed.eachKey _ _ _ _ _ (fun z : P.Dg × K.Label => K.Ans z.2) E.oracle (fun k z => F z.1 k z.2) (fun z => K.keyOf z.2) ∅
    (hiddenSets C) (revealed T X F Wire.opens (wiredSimulator W) C A) (empty_subset _)
  have b := (abs_apply_sub_le _ _ True).trans (Keyed.Proof.drawn_near (Keyed.Proof.shaped_of_ok h.profile) h.reads
    (Classical.arbitrary _) h.plus near (keeps_beneath T F Wire.opens (wiredSimulator W) C hN.1) (Gated.beneath_mark _ _ _ _ _ hN.2))
  have d := (Keyed.toStreams E X K (Classical.arbitrary _) C (beneath T F Wire.opens (wiredSimulator W) C A)).2 _ (Subset.refl _)
  rw [SeedEngine.Setting.terms, sum_eq_zero fun x hx => by simp at hx, ← mixed_partly] at d
  rw [Env.Pr, Env.Pr, ← above_mixed T X F Wire.opens (wiredSimulator W) h.within] at a
  have c : setTerms T X F Wire.opens (wiredSimulator W) C A = _ := (sum_congr (by ext; simp) fun _ _ => rfl).trans a.symm
  rw [Env.Pr] at kem
  rw [price]
  linarith [(abs_le.1 b).2, le_abs_self (setTerms T X F Wire.opens (wiredSimulator W) C A)]
end ExactSeeds.SlotBatch.Joined.Proof.Whole
