import NistP.GoSmall.Words.ElementsChecked
import NistP.GoSmall.Words.Elements
import NistP.GoSmall.Words.Sides
/-! # The functions on elements of p521.go and p384.go -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Elements
open Isa NistP.Arith
set_option exponentiation.threshold 600
variable {arm : Bool}

abbrev F521 := ZMod params521.p
abbrev F384 := ZMod params384.p

/-- STATUS: `element521.mul` multiplies; the result may lie on the operands. -/
theorem mul521_acts : Acts (textOn arm) job.mul521.sum (two 9 fun a b r => Weight 7 a → Weight 7 b →
    Weight 1 r ∧ (val 58 r : F521) = val 58 a * val 58 b) := by
  refine Acts.of checkedOn job.mul521.mem fun F hF x a b e la lb ha hb => ?_
  rw [hF _ code.mul521 rfl, e]
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine la
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine lb
  by_stage mul521 nine F521

/-- STATUS: `element521.sqr` squares; the result may lie on the operand. -/
theorem sqr521_acts : Acts (textOn arm) job.sqr521.sum fun a r => Weight 7 a →
    Weight 1 r ∧ (val 58 r : F521) = val 58 a ^ 2 := by
  refine Acts.of checkedOn job.sqr521.mem fun F hF a ha => ?_
  rw [hF _ code.sqr521 rfl]
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage sqr521 nine F521

/-- STATUS: `element521.sub` subtracts; the result may lie on the operands. -/
theorem sub521_acts : Acts (textOn arm) job.sub521.sum (two 9 fun a b r => Weight 7 a → Weight 7 b →
    Weight 1 r ∧ (val 58 r : F521) = val 58 a - val 58 b) := by
  refine Acts.of checkedOn job.sub521.mem fun F hF x a b e la lb ha hb => ?_
  rw [hF _ code.sub521 rfl, e]
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine la
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine lb
  by_stage sub521 nine F521

theorem canonical521_eval (F : Calls) {a : List W} (ha : Weight 7 a) :
    (Tight (code.canonical521.eval F a) ∧ val 58 (code.canonical521.eval F a) < params521.p) ∧ (val 58 (code.canonical521.eval F a) : F521) = val 58 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage canonical521 nine F521

/-- STATUS: `element521.words` gives the residue below p. -/
theorem words521_acts : Acts (textOn arm) job.words521.sum fun a r => Weight 7 a →
    Below 9 params521.p r ∧ (val 64 r : F521) = val 58 a := by
  refine Acts.of checkedOn job.words521.mem fun F hF a ha => ?_
  rw [hF _ code.words521 rfl]
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage words521 nine F521

/-- STATUS: `element521.setWords` cuts a number below 2^521 into limbs. -/
theorem setWords521_acts : Acts (textOn arm) job.setWords521.sum fun a r => Below 9 (2 ^ 521) a →
    Tight r ∧ (val 58 r : F521) = val 64 a := by
  refine Acts.of checkedOn job.setWords521.mem fun F hF a ha => ?_
  rw [hF _ code.setWords521 rfl]
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage setWords521 nine F521

/-- STATUS: `element384.mul` multiplies; the result may lie on the operands. -/
theorem mul384_acts : Acts (textOn arm) job.mul384.sum (two 6 fun a b r => Below 6 params384.p a → Below 6 params384.p b →
    Below 6 params384.p r ∧ (val 64 r : F384) = val 64 a * val 64 b) := by
  refine Acts.of checkedOn job.mul384.mem fun F hF x a b e la lb ha hb => ?_
  rw [hF _ code.mul384 rfl, e]
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six la
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six lb
  by_stage mul384 six F384

/-- STATUS: `element384.add` adds; the result may lie on the operands. -/
theorem add384_acts : Acts (textOn arm) job.add384.sum (two 6 fun a b r => Below 6 params384.p a → Below 6 params384.p b →
    Below 6 params384.p r ∧ (val 64 r : F384) = val 64 a + val 64 b) := by
  refine Acts.of checkedOn job.add384.mem fun F hF x a b e la lb ha hb => ?_
  rw [hF _ code.add384 rfl, e]
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six la
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six lb
  by_stage add384 six F384

/-- STATUS: `element384.sub` subtracts; the result may lie on the operands. -/
theorem sub384_acts : Acts (textOn arm) job.sub384.sum (two 6 fun a b r => Below 6 params384.p a → Below 6 params384.p b →
    Below 6 params384.p r ∧ (val 64 r : F384) = val 64 a - val 64 b) := by
  refine Acts.of checkedOn job.sub384.mem fun F hF x a b e la lb ha hb => ?_
  rw [hF _ code.sub384 rfl, e]
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six la
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six lb
  by_stage sub384 six F384

def Negates521 (x r : List W) : Prop := ∀ a (s : Bool), x = a ++ [if s then -1 else 0] → Tight a →
  Tight r ∧ (val 58 r : F521) = (1 - 2 * s.toNat) * val 58 a

theorem negate521_eval (F : Calls) (x : List W) : Negates521 x (code.negate521.eval F x) := by
  rintro a s rfl ha
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  have := s.toNat_le
  by_stage negate521 nine F521

/-- STATUS: `element521.negate` negates under a mask, in place. -/
theorem negate521_acts : Acts (textOn arm) job.negate521.sum Negates521 :=
  Acts.of checkedOn job.negate521.mem fun F hF x => by rw [hF _ code.negate521 rfl]; exact negate521_eval F x

def Negates384 (x r : List W) : Prop := ∀ a (s : Bool), x = a ++ [if s then -1 else 0] → Below 6 params384.p a →
  Below 6 params384.p r ∧ (val 64 r : F384) = (1 - 2 * s.toNat) * val 64 a

theorem negate384_eval (F : Calls) (x : List W) : Negates384 x (code.negate384.eval F x) := by
  rintro a s rfl ha
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1
  have := s.toNat_le
  by_stage negate384 six F384

/-- STATUS: `element384.negate` negates under a mask, in place. -/
theorem negate384_acts : Acts (textOn arm) job.negate384.sum Negates384 :=
  Acts.of checkedOn job.negate384.mem fun F hF x => by rw [hF _ code.negate384 rfl]; exact negate384_eval F x

def Adds : List W → List W → Prop := two 9 fun a b r => ∀ i j, i + j ≤ 63 → Weight i a → Weight j b →
  Weight (i + j) r ∧ val 58 r = val 58 a + val 58 b

theorem add521_eval (F : Calls) (x : List W) : Adds x (code.add521.eval F x) := by
  intro a b e la lb i j hij ha hb
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩ := nine la
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, rfl⟩ := nine lb
  have s : ∀ a b : W, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := fun a b h => by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  rw [e, show code.add521.eval F _ = [a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7, a8 + b8] by kernel_rfl]
  sides val val at ha hb ⊢
  rw [s a0 b0 (by omega), s a1 b1 (by omega), s a2 b2 (by omega), s a3 b3 (by omega), s a4 b4 (by omega), s a5 b5 (by omega), s a6 b6 (by omega), s a7 b7 (by omega), s a8 b8 (by omega)]
  omega

/-- STATUS: `element521.add` adds limb by limb. -/
theorem add521_acts : Acts (textOn arm) job.add521.sum Adds := 
  Acts.of checkedOn job.add521.mem fun F hF x => by rw [hF _ code.add521 rfl]; exact add521_eval F x

/-- STATUS: `element521.add` adds limb by limb, with the result on the first operand. -/
theorem add521_0__acts : Acts (textOn arm) job.add521_0_.sum Adds := 
  Acts.of checkedOn job.add521_0_.mem fun F hF x => by rw [hF _ code.add521 rfl]; exact add521_eval F x

/-- STATUS: `element521.add` adds limb by limb, with the result on the second operand. -/
theorem add521__0_acts : Acts (textOn arm) job.add521__0.sum Adds := 
  Acts.of checkedOn job.add521__0.mem fun F hF x => by rw [hF _ code.add521 rfl]; exact add521_eval F x

/-- STATUS: `element521.add` adds limb by limb, with the result on both operands. -/
theorem add521_00_acts : Acts (textOn arm) job.add521_00.sum Adds := 
  Acts.of checkedOn job.add521_00.mem fun F hF x => by rw [hF _ code.add521 rfl]; exact add521_eval F x

/-- The code asks a pointer neither for the room behind it nor for its address, and calls only `g`. -/
def blind (g : List String) : Edge.Code → Bool
  | .span _ | .toInt _ | .toPtr _ | .apart .. => false
  | .fn f => g.contains f
  | .set _ a | .cast _ _ a | .load _ a | .probe _ a | .alloca a | .ret a => blind g a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .scope _ a _ b | .seq a b | .loop a b | .call a b | .arg a b => blind g a && blind g b
  | .copy _ a b c | .fill a b c | .ite a b c => blind g a && blind g b && blind g c
  | _ => true

/-- STATUS: neither the text of `put`, which gets longer slices than those below, nor that of what it calls looks at the length of a slice. -/
theorem put_blind : ∃ g : List String, "element384.put" ∈ g ∧ "element521.put" ∈ g ∧ ∀ f ∈ g, ((textOn arm).funcs.lookup f).any (blind g ·.body) :=
  ⟨["element384.put", "element521.put", "element521.canonical", "element521.ripple"], by simp, by simp, by
    cases arm; exacts [textOn_false.trans text_eq ▸ by decide +kernel, textOn_true.trans textArm_eq ▸ by decide +kernel]⟩

/-- STATUS: `element521.put` writes the limbs of the residue below p, one after another. -/
theorem put521_1_acts : Acts (textOn arm) job.put521_1.sum fun x r => ∀ a t, x = a ++ t → t.length = 9 → Weight 7 a →
    ∃ c, (Tight c ∧ val 58 c < params521.p) ∧ (val 58 c : F521) = val 58 a ∧ r = spread 1 c t := by
  refine Acts.of checkedOn job.put521_1.mem fun F hF x a t e ht ha => ⟨_, (canonical521_eval F ha).1, (canonical521_eval F ha).2, ?_⟩
  rw [hF _ (putFn code.canonical521.id 9 1 9) (by decide +kernel), e, putFn_eval F _ ha.1 ht (by omega), Option.elim, hF _ code.canonical521 rfl]

/-- STATUS: `element384.put` writes the words, one after another. -/
theorem put384_1_acts : Acts (textOn arm) job.put384_1.sum fun x r => ∀ a t, x = a ++ t → t.length = 6 → a.length = 6 → r = spread 1 a t := by
  refine Acts.of checkedOn job.put384_1.mem fun F hF x a t e ht ha => ?_
  rw [hF _ (putFn none 6 1 6) (by decide +kernel), e, putFn_eval F _ ha ht (by omega), Option.elim]

/-- STATUS: `element521.put` writes the limbs of the residue below p, 4 words apart. -/
theorem put521_4_acts : Acts (textOn arm) job.put521_4.sum fun x r => ∀ a t, x = a ++ t → t.length = 33 → Weight 7 a →
    ∃ c, (Tight c ∧ val 58 c < params521.p) ∧ (val 58 c : F521) = val 58 a ∧ r = spread 4 c t := by
  refine Acts.of checkedOn job.put521_4.mem fun F hF x a t e ht ha => ⟨_, (canonical521_eval F ha).1, (canonical521_eval F ha).2, ?_⟩
  rw [hF _ (putFn code.canonical521.id 9 4 33) (by decide +kernel), e, putFn_eval F _ ha.1 ht (by omega), Option.elim, hF _ code.canonical521 rfl]

/-- STATUS: `element384.put` writes the words, 4 words apart. -/
theorem put384_4_acts : Acts (textOn arm) job.put384_4.sum fun x r => ∀ a t, x = a ++ t → t.length = 21 → a.length = 6 → r = spread 4 a t := by
  refine Acts.of checkedOn job.put384_4.mem fun F hF x a t e ht ha => ?_
  rw [hF _ (putFn none 6 4 21) (by decide +kernel), e, putFn_eval F _ ha ht (by omega), Option.elim]

/-- STATUS: `element384.setWords` takes the six low words. -/
theorem setWords384_acts : Acts (textOn arm) job.setWords384.sum fun a r => a.length = 9 → r = a.take 6 := by
  refine Acts.of checkedOn job.setWords384.mem fun F hF a ha => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha
  rw [hF _ code.setWords384 rfl]; kernel_rfl

/-- STATUS: `element384.words` appends three zeros. -/
theorem words384_acts : Acts (textOn arm) job.words384.sum fun a r => a.length = 6 → r = a ++ [0, 0, 0] := by
  refine Acts.of checkedOn job.words384.mem fun F hF a ha => ?_
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha
  rw [hF _ code.words384 rfl]; kernel_rfl

end NistP.GoSmall.Words.Elements
