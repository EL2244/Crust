import Faest.Spec.QIdealCipher
/-!
# Quantum unforgeability with an ideal cipher in the PRG

As in `IdealForgery.lean`, the PRG calls the ideal cipher. The one-way function remains AES or Rijndael and is independent of that
cipher. Work on it is not counted, so the advantages of the reductions against A1 stay as hypotheses, at the heuristic value of
the rows. That value is the main term in the first three rows (`a1_leads` in `Test/QFigures.lean`). A2, A3, A4 and A5 take their
proved values, with the cipher calls of the reductions counted. The tree is handled through A2, level by level.
-/
namespace Faest
namespace Ctx

structure QIForger (C : Ctx) where
  d : Nat
  run : PK C.P → C.QAdv C.WSig d (Bits × Bits)

variable {C : Ctx} (A : C.QIForger)

def QIForger.given (E : C.Ciph) : (C.withE E).QForger := ⟨A.d, fun pk => (A.run pk).given E⟩

/-- At most `qBudget q qs` queries to the hashes, `qs` signing queries, `q` cipher calls in superposition and `q² + (qs + 1) W`
classical ones. -/
def QIForger.Bounded (q qs : Nat) : Prop := ∀ pk,
  (∀ t, (A.run pk).AtMost (S := C.WSig.qcipher _ _ _) (fun | .ask x => WQ.isRO t x | _ => false) (·.tag = t) (qBudget q qs t)) ∧
  (A.run pk).Asks WQ.isSign qs ∧ (A.run pk).Calls q (q * q + C.work 0 qs)

def QIForger.avg (adv : (D : Ctx) → D.QForger → Rat) : Rat := icm fun E => adv (C.withE E) (A.given E)

/-- The advantage against A1 of the reduction for the family `F` and the test `fin`: the average of the advantages for each cipher. -/
def QIForger.prg {α : Type} (η : Rat) (F : (D : Ctx) → (B : D.QForger) → D.QFam B.d α) (fin : (D : Ctx) → D.Final α) : Rat :=
  A.avg fun D B => D.advQPrg η (D.qPrgAdv (F D B) (fin D))

end Ctx

/-- The rows of `QConcrete` that do not use single-key PRP security. -/
def QIdealRows (fin : (D : Ctx) → D.Final (Bits × Bits)) (adv : (D : Ctx) → D.QForger → Rat)
    (advDet : (D : Ctx) → D.Key → D.QForger → Rat) (advSecret : (D : Ctx) → D.QForger → Rat) : Prop :=
  ∀ r ∈ qRows, r.prp = false → ForSets fun _ C => C.TablesOK → ∀ e, r.logQ C.P.lam = some e →
    ∀ A : C.QIForger, A.Bounded (2 ^ e) (2 ^ r.lqs) →
    let a := r.adv r.lf C.P.lam (2 ^ e)
    match r.game with
    | .rand => A.prg r.eta Ctx.famRand fin ≤ a → A.prg r.eta (fun D B => D.famPick B (2 ^ e)) Ctx.finBit ≤ a →
        A.avg adv ≤ r.target C.P.lam
    | .det => A.prg r.eta Ctx.famPunct fin ≤ a → A.prg r.eta Ctx.famFind Ctx.finBit ≤ a →
        ∀ ρ : Bits, A.avg (fun D => advDet D (ofBits _ ρ)) ≤ r.target C.P.lam
    | .once => ((∀ E, (C.withE E).QRepeats (A.given E) 1) → A.prg r.eta Ctx.famRand fin ≤ a → A.avg adv ≤ r.target C.P.lam) ∧
        (A.prg r.eta Ctx.famFixed fin ≤ a → A.avg advSecret ≤ r.target C.P.lam)

def QLevelsIdeal : Prop :=
  QIdealRows Ctx.finEuf Ctx.advQEUF Ctx.advQEUFDet Ctx.advQEUFSecret ∧
  QIdealRows Ctx.finSuf Ctx.advQSUF Ctx.advQSUFDet Ctx.advQSUFSecret

/-- A forger that finds a key wins all games with `2^32` queries, and an idle forger meets the hypotheses. -/
def QLevelsIdealSane : Prop := ForSets fun _ C => C.TablesOK →
  (∃ A : C.QIForger, A.Bounded (2 ^ 32) 0 ∧ ∀ adv ∈ [Ctx.advQEUF, (Ctx.advQEUFDet · 0), Ctx.advQEUFSecret,
    Ctx.advQSUF, (Ctx.advQSUFDet · 0), Ctx.advQSUFSecret], 1 - (1 - C.pAdm) ^ 2 ^ 32 ≤ A.avg adv) ∧
  ∃ A : C.QIForger, A.Bounded 0 0 ∧ ∀ η ≥ 0,
    (∀ F ∈ [Ctx.famRand, Ctx.famPunct, Ctx.famFixed], ∀ fin ∈ [Ctx.finEuf, Ctx.finSuf], A.prg η F fin = 0) ∧
    ∀ n, ∀ F ∈ [fun D B => D.famPick B n, Ctx.famFind], A.prg η F Ctx.finBit = 0

end Faest
