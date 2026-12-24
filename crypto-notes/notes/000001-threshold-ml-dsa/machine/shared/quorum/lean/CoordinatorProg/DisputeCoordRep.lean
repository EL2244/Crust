import CoordinatorProg.DisputeCoordCode
import Coordinator.CIface
import MoulinProg.Hear
/-! The store of the coordinator in a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical

/-- The parts that never change. -/
structure CFix (c : Case) (a : Vec) : Prop where
  size : a.size = 2 ^ 20
  bnd : Bnd a 256
  ok : c.N ≤ 128 ∧ c.f < 128 ∧ c.i < c.N ∧ DisputeCoord.aim c c.i < c.N
  par : rd a 0 = 1 ∧ rd a 2 = c.f ∧ rd a 3 = c.N ∧ rd a 4 = c.i ∧ rd a 5 = DisputeCoord.aim c c.i ∧ rd a 7 = c.tk.length ∧ rd a 513 = 0 ∧ rd a 515 = 0
  name : Has a 16384 (13 :: bytesOf c.name)
  row : c.st = none → rd a 6 = 0 ∧ word a 8 = 0 ∧ c.tk = []
  st : ∀ st, c.st = some st → (ClaimOk st ∧ Small st.ty ∧ st.Form ∧ st.j.val ≠ c.i) ∧ rd a 6 = st.tau.length ∧ word a 8 = (encClaim st).length ∧
    Has a 16451 (encClaim st) ∧ c.tk.length ≤ 32
/-- What holds of each state. -/
structure COk (c : Case) (D : DisputeCoord) : Prop where
  calls : ∀ l, D.opn l = true ∨ D.out l = true →
    (D.step = 1 ∧ l = c.i) ∨ (D.step = 2 ∧ l < c.N ∧ l ≠ c.i) ∨ (D.step = 3 ∧ c.st ≠ none ∧ l = DisputeCoord.aim c c.i)
  notes : (D.step = 2 ∨ D.step = 3 → D.notes ≠ none) ∧ ∀ b, D.notes = some b → b.length = 32 * (c.N - 1)
  late : D.step ≠ 4 → ∀ l, D.late l = false
  lens : D.step ≤ 4 ∧ D.key.length = 64 ∧ ∀ l, (D.pass l).length = 32
structure CRep (c : Case) (D : DisputeCoord) (a : Vec) : Prop where
  fix : CFix c a
  ok : COk c D
  top : rd a 1 = D.step ∧ rd a 512 = D.notes.isSome.toNat ∧ rd a 514 = (decide (D.step = 4)).toNat
  marks : ∀ l, l < 128 → rd a (256 + l) = (D.opn l).toNat ∧ rd a (516 + l) = (D.named l).toNat ∧ rd a (644 + l) = (D.late l).toNat ∧
    rd a (772 + l) = (D.out l).toNat ∧ rd a (900 + l) = D.said l
  dg : Has a 128 (bytesOf D.dg)
  key : Has a 192 D.key
  notes : ∀ b, D.notes = some b → Has a 2048 b
  pass : ∀ l, l < 128 → Has a (8192 + 32 * l) (D.pass l)
  tk : D.step ≤ 1 → Has a (16451 + word a 8) c.tk
def RepC : Option (Case × DisputeCoord) → Store → Prop
  | none, z => z.1.length = 2 ^ 20 ∧ IsBytes z.1 ∧ z.1.headD 0 = 0
  | some x, z => CRep x.1 x.2 z.1.toArray
theorem did_of {s s' : Store} {r : Bytes} {Q : Store → Prop} (rv : List (List Nat)) (h : Q s') :
    Out.Did s (rv.map .reveal ++ [.commit s', .reply r []]) r Q := by
  obtain ⟨a1, -, a3, a4, a5⟩ := trace_facts (s' := s') rv r []
  exact ⟨a1, a4, a3, a5.symm ▸ h⟩
end Threshold.JPf
