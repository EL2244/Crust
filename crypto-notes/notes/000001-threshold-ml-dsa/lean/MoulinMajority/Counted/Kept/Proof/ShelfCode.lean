import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Proof.Forgery.AnsShelfLay
open Cost
noncomputable section
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 8000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept.Gen
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open MoulinMajority.Counted.Programs.Ans (both' tailC)
open MoulinMajority.Counted.Forgery.Ans (joinC held)

abbrev carry : Code := .comp .fst .snd
abbrev block : Code := .comp .snd .fst
abbrev headOf (c : Code) : Code := ap .eq (ap .low c (.num 24)) (.num 514)
abbrev nameOf (c : Code) : Code := ap .low (ap .shr c (.num 24)) (.num 512)
abbrev first : Code := .pair (.pair (.pair (ap .low (ap .add (nameOf block) (.num (2 ^ 512))) (.num 513)) (headOf block)) (ap .shr block (.num 536)))
  (.pair block (.num 0))
abbrev later : Code := .pair (.pair (.comp .fst carry) (ap .shr block (.num 536)))
  (.pair block (.pair (ap .add (.comp .snd carry) (ap .shl (ap .low block (.num 536)) (.num 552))) (.num 0)))
abbrev step : Code := .ite carry later first

abbrev sizes : Code := .comp .snd (.comp .fst .fst)
abbrev tops : Code := .comp .snd (.comp .snd .fst)
abbrev names : Code := .comp .fst (.comp .snd .snd)
abbrev topZ : Code := .comp .snd tops
abbrev past536 : Code := ap .sub (.comp .snd sizes) (.num 536)
abbrev long : Code := .pair sizes (.pair tops (.pair (.comp .fst carry) (.pair (ap .add (.comp .snd carry) (ap .shl topZ (.num 552))) names)))
abbrev brief : Code := .pair sizes (.pair tops (.pair
  (.pair (ap .low (ap .add (ap .add (nameOf topZ) (.ite past536 (.num (2 ^ 512)) (.num 0))) (ap .sub (headOf topZ) (headOf topZ))) (.num 513)) (headOf topZ))
  (.pair (.ite past536 (ap .shr topZ (.num 536)) (.num 1)) names)))
abbrev sY : Code := .comp .fst .fst
abbrev sZ : Code := .comp .snd .fst
abbrev tY : Code := .comp .fst (.comp .fst .snd)
abbrev tZ : Code := .comp .snd (.comp .fst .snd)
abbrev key : Code := .comp .fst (.comp .fst (.comp .snd .snd))
abbrev head : Code := .comp .snd (.comp .fst (.comp .snd .snd))
abbrev short : Code := .comp .fst (.comp .snd (.comp .snd .snd))
abbrev table : Code := .comp .snd (.comp .snd (.comp .snd .snd))
abbrev audit : Code := both' (ap .eq sY (.num 129)) (ap .eq tY (.num 495020043142867338694195878546262814573))
def tie : Code := both' (ap .eq sY (.num 113)) (both' (ap .eq sZ (.num 1121)) (both' (ap .eq tY (.num 7249175142880567716409634230464365))
  (both' head (.comp tailC (.pair (ap .low short (.num 584)) (.num Moulin.P))))))
abbrev named : Code := .pair .id (ap .get table key)
abbrev flags : Code := .pair .fst (.pair (both' .snd (.comp (ap .sub head audit) .fst)) (.pair (ap .sub .snd (.num 1)) (.comp tie .fst)))
abbrev hit : Code := .comp .fst .snd
abbrev seat : Code := .comp .fst (.comp .snd .snd)
abbrev tied : Code := .comp .snd (.comp .snd .snd)
abbrev high : Code := .pair .id (.pair (.ite hit (.num 8) (.num 4)) (.pair (both' hit seat)
  (.pair (.comp tY .fst) (.ite hit (.comp short .fst) (.comp tZ .fst)))))
abbrev keys : Code := .pair
  (.pair (.pair (.comp (ap .sub hit tied) .fst) (.pair (.ite (.comp tied .fst)
      (.pair (.num 2) (.pair (.num 0) (.comp (.comp .fst .snd) (.comp .fst .fst)))) .snd) (.num 10240)))
    (.pair (.comp hit .fst) (.pair .snd (.num 268425216))))
  (.pair (.num 1) (.comp (.pair seat (.pair (.comp tY .fst) (.comp short .fst))) .fst))
abbrev mid : Code := .comp keys (.comp high (.comp flags named))
abbrev far : Code := ap .add (ap .sub sY (.num 193)) (ap .sub sZ (.num 25337))
abbrev onLane (k : Code) : Code := .comp (.keep 18) (.comp k .fst)
abbrev lowL : Code := .ite (held (.comp .fst .fst)) (ap .low (ap .shr .snd (.num 1)) (.num 10240)) (onLane .fst)
abbrev highL : Code := .ite (held (.comp .fst .snd)) (ap .shr .snd (.num 10241)) (onLane .snd)
abbrev readL : Code := .comp (joinC lowL highL) (.pair .fst (.comp (.keep 17) .snd))
abbrev twoL : Code := joinC (onLane .fst) (onLane .snd)
abbrev ending : Code := .ite .fst (.comp twoL .snd) (.comp readL .snd)
abbrev fin : Code := .comp (.comp ending (.pair far mid)) (.ite carry long brief)
instance : Sized tie 760 := ⟨by unfold tie; exact Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Kept.Gen
namespace MoulinMajority.Counted.Kept
def chainS : Chain := ⟨⟨Gen.step, Gen.fin, 0, 2⟩, .comp .fst .snd⟩
theorem size_chainS : chainS.size ≤ 4096 := by
  have a : Gen.step.size ≤ 1024 := Sized.out.trans (by decide +kernel)
  have b : Gen.fin.size ≤ 3000 := Sized.out.trans (by decide +kernel)
  change Gen.step.size + Gen.fin.size + 3 ≤ _; omega
end MoulinMajority.Counted.Kept
