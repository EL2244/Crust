import Faest.Proof.SepPins
import Faest.Proof.IdealGuess
/-! Further checks of the relative games, the attack and the simulator. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal

section Blind
variable (C : Ctx) (owf ext) (cons : {Z : Type} → Alg (GF C.P.lam) Z → PK C.P → Vector Z C.P.ell → List Z)

theorem learn_blind {S : Sig} (k xs t) :
    Ctx.learn { C with owf := owf, ext := ext, cons := cons } (S := S) k xs t = C.learn k xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp only [learn, ih]

theorem grind_blind (ch2 a n ctr) : Ctx.grind { C with owf := owf } ch2 a n ctr = C.grind ch2 a n ctr := by
  induction n generalizing ctr with
  | zero => rfl
  | succ n ih => simp only [grind, ih]; rfl

theorem sign_blind (k pk msg rho) : Ctx.sign { C with owf := owf } k pk msg rho = C.sign k pk msg rho := by
  simp only [sign, bind_eq, pure_eq, grind_blind]
  generalize 2 ^ 32 = n
  iterate 8 refine Sane.bind_congr' rfl fun _ => ?_
  refine Sane.bind_congr' rfl fun g => ?_
  match g with
  | none => rfl
  | some (_, _) => rfl

end Blind

namespace Silent
variable {C : Ctx} {a : Nat} {S S' : Sig} {α β : Type}

theorem skip {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

theorem recover_zero (qs pk) : All (· = 0) ((C.recover a qs pk).answer fun _ => none) := by
  simp only [recover, answer, bind_eq, pure_eq, lift_bind, lift_pure, lift_mapList]
  refine skip fun s => skip fun σs => (all_mapList (P := (· = [])) fun bj _ => ?_).bind fun hits h => ?_
  · refine skip fun mu => skip fun iv => skip fun uh => All.bind (all_mapList (P := (· = none)) ?_) fun rs h => ?_
    · exact fun i _ => rfl
    refine List.filterMap_eq_nil_iff.2 fun ri hr => ?_
    rw [h.2 ri.1 (List.fst_mem_of_mem_zipIdx hr)]; rfl
  · rw [all_pure, List.flatten_eq_nil_iff.2 h.2]; rfl

end Silent

theorem blindToF : BlindToF := fun s T b o e c a _ _ => by
  generalize ({ faest s T b with owf := o, ext := e, cons := c } : Ctx) = C
  intro owf ext cons
  refine ⟨fun qs pk => ⟨rfl, ?_, (Silent.recover_zero qs pk).always⟩, fun S α R => ?_⟩
  · simp only [attack, sign_blind]; rfl
  · have : Ctx.simBrk { C with owf := owf, ext := ext, cons := cons } (S := S) a = C.simBrk a := by
      funext s q t
      rcases q with (q | q) | c
      · rfl
      · rfl
      · simp only [simBrk, learn_blind]; rfl
    simp only [unbrk, this]

variable {C : Ctx} {X : Sig}

/-- Does the key 0 agree with the challenge on the block 0? -/
def guess : C.RAdv X PrpSig Bool :=
  .query (.inl (.inl 0)) fun y => .query (.inr ⟨true, 0, 0⟩) fun z => .pure (decide (y ∈ [z]))

theorem guess_gain (D : C.Law X) : 1 / 2 ^ C.P.lam * (1 - 1 / 2 ^ 128) ≤ D.prpReal guess - D.prpIdeal guess := by
  have e (E : C.Ciph) (x) : (guess (X := X)).inWorld E x = .query (S := PrpSig) 0 fun y => .pure (decide (y ∈ [E.enc 0 0])) := rfl
  have r (E : C.Ciph) : (C.withE E).prpReal (.query (S := PrpSig) 0 fun y => .pure (decide (y ∈ [E.enc 0 0]))) =
      avg fun k => ind (E.enc k 0 ∈ [0].map (E.enc · 0)) := by
    simp only [Ctx.prpReal, prob_eq, expect_bind, expect_bits]
    exact avg_congr fun k => ind_congr decide_eq_true_iff
  have i (E : C.Ciph) : prpIdeal (.query (S := PrpSig) 0 fun y => .pure (decide (y ∈ [E.enc 0 0]))) =
      avg fun y => ind (y ∈ [0].map (E.enc · 0)) := by
    simp only [prpIdeal, prob_eq, expect_bind, simulate_query, simulate_pure, expect_pure, decide_eq_true_eq]
    rw [expect_lazyPerm_fresh (t := []) rfl List.nodup_nil (Nat.two_pow_pos _), ← Guess.lsum_unused]
    simp only [List.map_nil, List.length_nil]
    congr 1; decide +kernel
  simp only [Law.prpReal, Law.prpIdeal, e, r, i, mean_const]
  simpa using Guess.gain (n := 128) 0 (l := [(0 : C.Key)]) (by simp)

theorem euf_le_one (D : C.Law X) (det A) : D.euf det A ≤ 1 :=
  expect_le _ fun _ => expect_le _ fun _ => by
    show probROM _ ≤ 1
    rw [probROM_eq]; exact wp_le _ _ fun _ => ind_le_one _

theorem relativeAssumptions : RelativeAssumptions := fun s T b => by
  have hP : ParamsOK (faest s T b).P := s.paramsOK
  generalize faest s T b = C at hP
  have nn (Y r B) : 0 ≤ C.prgProb Y r B := by rw [prgProb, prob_eq]; exact expect_nonneg _ fun _ => ind_nonneg _
  refine ⟨fun X D η => ⟨fun I I' h => ?_, fun Y B B' h => ?_, fun B B' h => ?_, fun J J' h => ?_⟩, fun Y => ⟨?_, fun x y => ?_,
    fun η B => ⟨by unfold advPRG; grind, fun h => ?_⟩⟩⟩
  · simp only [Law.ow, h, Law.mean, icm, expect_const]
  · simp only [Law.prg, h, Law.mean, icm, expect_const, advPRG]
  · simp only [Law.tree, h, mean_const, icmProb]
  · simp only [Law.inj, h, mean_const]
  · rw [prgProb, ite_eq_left rfl, prob_eq, expect_bind, ← expect_const (C.keyGen (S := Sig.empty)) 1]
    exact expect_congr_on keyGen_valid fun kp h => ind_true (List.any_eq_true.2 ⟨kp.1, mem_allBits _, h⟩)
  · simp only [prgProb, Bool.false_eq_true, ite_false, prob_eq, expect_bind, expect_bits, expect_pure, Bool.and_eq_true,
      beq_iff_eq]
    have e (u v) : ind (u = x ∧ v = y) = ind (u = x) * ind (v = y) := by
      by_cases h : u = x <;> by_cases h' : v = y <;> simp [ind, h, h']
    simp only [e, expect_mul_left, avg_mul_right, avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl
  · have := nn Y true B
    have := Rat.mul_nonneg (show 0 ≤ 1 + η by grind) (nn Y false B)
    unfold advPRG; grind

end Faest.Sep
