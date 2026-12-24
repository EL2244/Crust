import Gen.Verus

/-! Two functions of Verus's sequences that the contracts of the routines do not use. -/

namespace FrodoAsm.Verus

variable {α : Type}

def Seq.empty : Seq α := []

def Seq.push (s : Seq α) (a : α) : Seq α := s ++ [a]

end FrodoAsm.Verus
