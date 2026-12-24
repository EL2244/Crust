import Faest.Proof.SepFinal
import Faest.Proof.SepNum
import Faest.Proof.SepPinsB
/-! The separation for bounds of any form, and the need for the oracle. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx

theorem separationAny_of (h1 : BrkAttack) (h2 : BrkHarmless) : SeparationAny := by
  refine forBrk_two h1 h2 fun _ C a _ _ _ h1 h2 hT hF det qs a3 hq hq' R Φ η T c5 hR A hA hB m₀ m₁ z0 z1 k0 k1 => ?_
  obtain ⟨p1, p2, p3, p4⟩ := h2 T η c5
  have win := ((h1 hT hF det qs hq').2 A hA).2 a3 hq
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR _ (C.brkLaw a) A hB
  have ze : 0 ≤ C.epsBrk a T := div_pow_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) _
  have := r5 _ _ _ _ (prpBrk_nonneg C a T) (Rat.add_nonneg z0 ze)
    (Rat.add_nonneg z1 (Rat.mul_nonneg (a := 2 + η) (by grind) ze))
    (Rat.add_nonneg (inj_nonneg C _) ze) (fun B hB => (p1 B).1 (r1 B hB))
    (fun I hI => Rat.le_trans (p2 I (r2 I hI)) (Rat.add_le_add_right.2 (k0 I hI)))
    (fun B hB => Rat.le_trans (p3 _ B (r3 B hB)) (Rat.add_le_add_right.2 (k1 B hB)))
    fun em J hJ => p4 em J (r4 J hJ)
  grind

theorem separationOracle_of (h1 : BrkBreaksHiding) (h2 : BrkHarmless) (hN : ∀ C, Good C → ∀ a, Figure C a) :
    SeparationOracle := forBrk_two h1 h2 fun _ C a hg _ _ h1 h2 qs h20 hq h64 => by
  refine ⟨fun T η B hη hB => Rat.le_trans (((h2 T η hη).1 B).1 hB) ?_, ?_⟩
  · refine div_le_div_right' (Rat.pow_nonneg (by decide)) ?_
    have : ((min T (2 ^ (C.P.lam - a)) : Nat) : Rat) ≤ T := Rat.natCast_le_natCast.2 (Nat.min_le_left _ _)
    grind
  obtain ⟨-, B, ⟨-, u, c, w, ro⟩, real, ideal⟩ := h1 qs h64
  refine ⟨B, ⟨u, c, w⟩, ro, fun η hη => ?_⟩
  have fig := hN C hg a qs h64 h20 hq
  have i0 : 0 ≤ (C.brkLaw a).mean fun E x => probROM ((B.inWorld E x).lift C.treeIdeal) :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => by
      show 0 ≤ probROM _
      rw [probROM_eq]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  have i1 := Rat.mul_le_mul_of_nonneg_right hη i0
  have k : (0.62 : Rat) + 2 * (1 / 2 ^ 50) ≤ 0.63 := by decide +kernel
  simp only [Law.tree] at real ideal ⊢
  grind

theorem simulatorLocal_of (h : BrkSimulated) : SimulatorLocal := forBrk_two h h fun _ C a _ _ _ h _ => by
  refine ⟨fun S s q t => ⟨_, rfl, fun r hr => ?_⟩, fun α R T hR => ⟨_, (h _ _ Unit R T hR).1, rfl⟩⟩
  simp only [brk] at hr
  split at hr
  · split at hr
    · have := List.find?_some (Option.some.inj hr)
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at this
      obtain ⟨⟨-, y, hy⟩, -⟩ := this
      obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hy
      exact List.mem_map.2 ⟨(_, y), e ▸ List.mem_append_right _ (.head _), rfl⟩
    · cases hr
  · cases hr

variable {C : Ctx} {S : Sig} {α : Type}

def narrow : (q : ((S.plus Sig.empty).cipher C.P.lam 128).Q) → C.Adv S (((S.plus Sig.empty).cipher C.P.lam 128).R q)
  | .inl (.inl q) => ask (S := S.cipher C.P.lam 128) (.inl q)
  | .inl (.inr e) => nomatch e
  | .inr c => ask (S := S.cipher C.P.lam 128) (.inr c)

theorem narrow_given (B : C.RAdv Sig.empty S α) (E x) : B.inWorld E x = Prog.given (B.lift narrow) E := by
  induction B with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih =>
    match q with
    | .inl (.inl q) => exact congrArg (Prog.query q) (funext ih)
    | .inl (.inr e) => exact nomatch e
    | .inr c => exact ih _

theorem narrow_asks {B : C.RAdv Sig.empty S α} {P m} (h : B.Asks (Sum.elim P fun _ => false) m) :
    Prog.Asks (B.lift narrow) P m := by
  refine AtMost.lift (S := (S.plus Sig.empty).cipher C.P.lam 128) (fun q => ?_) h
  rcases q with (q | e) | c
  · exact atMost_ask (S := S.cipher C.P.lam 128) (.inl q)
  · exact nomatch e
  · exact atMost_ask (S := S.cipher C.P.lam 128) (.inr c)

theorem narrow_calls {B : C.RAdv Sig.empty S α} {m} (h : B.Uses m) : Prog.Calls (B.lift narrow) m := by
  refine AtMost.lift (S := (S.plus Sig.empty).cipher C.P.lam 128) (fun q => ?_) h
  rcases q with (q | e) | c
  · exact atMost_ask (S := S.cipher C.P.lam 128) (.inl q)
  · exact nomatch e
  · exact atMost_ask (S := S.cipher C.P.lam 128) (.inr c)

theorem oracleNeeded : OracleNeeded := fun s T b D B ⟨u, c, w⟩ => by
  have h : ∀ s : ParamSet, let C := faest s (Levels.T0 _) false
      let qs := C.sepSigs s.sepBits
      let γ := gammaHidden C.bStar C.muBlocks qs
      2 ≤ C.P.lam ∧ qs * C.bStar * C.muBlocks < 2 ^ 128 ∧ γ ≤ 1 + 1 / 2 ^ 10 ∧
        γ * C.epsHidden C.P.lam C.nu C.bStar qs (2 ^ (C.P.lam - s.sepBits) + C.P.tau * qs) + C.deltaK C.P.lam ≤
          3 / 2 ^ s.sepBits := fun s => by cases s <;> decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h s
  have key := idealTree s T b _ _ _ _ (narrow_calls u) (narrow_asks c) (narrow_asks w) h1 h2
  rw [((relativeAssumptions s T b).1 _ D _).2.2.1 B _ (narrow_given B)]
  have i0 : 0 ≤ (faest s T b).icmProb (B.lift narrow) fun _ => (faest s T b).treeIdeal :=
    expect_nonneg _ fun _ => by
      show 0 ≤ probROM _
      rw [probROM_eq]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  have i1 := Rat.mul_le_mul_of_nonneg_right h3 i0
  have i2 : (0 : Rat) ≤ 3 / 2 ^ s.sepBits := div_pow_nonneg (by decide) _
  rw [Rat.mul_add, Rat.add_assoc] at key
  have i3 := Rat.le_trans key (Rat.le_trans (Rat.add_le_add_right.2 i1) (Rat.add_le_add_left.2 h4))
  grind

theorem hybridTreeNumbers : HybridTreeNumbers := fun s T b => by
  have h : ∀ s : ParamSet, let C := faest s (Levels.T0 _) false
      let a := s.sepBits - 1
      let qs := C.sepSigs a
      let ρ := C.renyi qs ^ C.nh
      ρ - 1 ≤ 1 ∧ ρ * (C.nh * (C.P.tau * qs) : Nat) * C.prpBrk a (2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * qs * C.W) ≤
        2 ^ 11 * 0.62 := fun s => by cases s <;> decide +kernel
  exact h s

theorem linkedGames : LinkedGames := fun s T b X f η => by
  generalize faest s T b = C at f
  refine ⟨fun det A A' h => ?_, fun B B' h => ⟨?_, ?_⟩, fun I I' h => ?_, fun Y B B' h => ?_, fun B B' h => ?_,
    fun J J' h => ?_⟩
  all_goals simp only [Law.euf, advIdeal, Bool.false_eq_true, ite_false, Law.prpReal, Law.prpIdeal, Law.ow, Law.prg, Law.tree, Law.inj, Law.mean, expect_pure, h, icm,
    expect_const, advPRG, icmProb]

theorem othersValues : OthersValues := forBrk_of fun _ C a _ _ _ η T => by
  refine ⟨?_, ?_, fun h => ?_⟩ <;> simp only [others, Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero, ite_self]
  rw [ite_eq_left h]

end Faest.Sep
