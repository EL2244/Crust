import Potluck.Spec.Statement
import Faest.Spec.Levels
/-!
# Classical security levels of FAEST′ (`tab:rom` of the paper)

The header of `Faest/Spec/Levels.lean` says how to read the hypotheses. The proofs are in `Potluck/Levels.lean` and
`Potluck/LevelsIdle.lean`.
-/
namespace Faest
namespace Ctx
variable (C : Ctx)

/-- All reductions for `A`, which makes `t` cipher calls and gets `n` signatures and presignatures, obey `V`. -/
def PreGeneric (V : Values) (m : Hiding) (strong : Bool) (A : C.PreForger) (t n : Nat) : Prop :=
  C.HidingLe V m t (Single.treeAdv C strong A) ∧
  C.OwLe V (C.work t n) (Single.tested C strong A) (Single.inverter C strong A) ∧
  C.BindingLe V strong t n (Single.injAdv C strong A) (Single.sprAdv C A)

/-- The values of `app:generic`, which has none for `mu`. -/
def generic : Values :=
  let N : Rat := 2 ^ C.P.lam
  { C.ideal with
    ow p := 7 / 3 * p / N
    inj p := (p + C.P.L) / N
    tree t n := (4.02 * C.work t n + n + 1) / N
    spr p _ := p / N }

/-- Hash and cipher calls, with `2^10` hash calls and `W` cipher calls for each signature and for the verification. -/
def total (Q t n : Nat) : Nat := Q + t + (n + 1) * (2 ^ 10 + C.W)

/-- The same calls, with the weight `c` for a hash call and 10 for a cipher call, in units of `2^-λ`. -/
def weighted (c : Rat) (Q t n : Nat) : Rat := (c * (Q + 2 ^ 10 * (n + 1) : Nat) + 10 * C.work t n) / 2 ^ C.P.lam

end Ctx

/-- With the values of `Concrete`, FAEST′ has the levels of v3. -/
def PreConcrete : Prop := ForAllPre fun s C strong A q qs qp _ => ∀ Q, (∀ t, q t ≤ Q) →
  s.Levels (fun m => C.PreGeneric C.ideal m strong A Q (qs + qp)) Q (qs + qp) (probROM (C.preGame strong A))

/-- With the values of `app:generic`, the bound is linear in the total number of calls. `Q` and `t` are fixed in advance, so a
forger that divides its calls between hashes and cipher as it runs has both at their full number. -/
def PreLinear : Prop := ForAllPre fun _ C strong A q qs qp _ => ∀ Q t, (∀ tag, q tag ≤ Q) →
  let n := qs + qp
  let c : Rat := if C.P.em then 28 else 44
  n ≤ 2 ^ 64 →
  (C.PreGeneric C.generic .tree strong A t n →
    probROM (C.preGame strong A) ≤ C.weighted c Q t n ∧ C.weighted c Q t n ≤ c * C.total Q t n / 2 ^ C.P.lam) ∧
  (C.PreGeneric C.generic .prp strong A t n →
    probROM (C.preGame strong A) ≤ (1 + 1 / 2 ^ 40) * (c + (C.nh * C.P.tau * n : Nat)) * C.total Q t n / 2 ^ C.P.lam)

/-- The same for the threshold protocol with an ideal box. The last part has the numbers of the example after `thm:e2e`:
`30.01 / 2^48` is `2^-43.09`, for `2^80` calls divided in advance, and `40.01 / 2^48` is below `2^-42.67`, for calls divided in any way. -/
def ThresholdLinear : Prop := ForAllGroups fun G A q => ∀ (strong : Bool) (Q t : Nat),
  let n := q.sign + q.presign
  let r := q.round1 + q.round2
  let c : Rat := if G.C.P.em then 30 else 46
  G.C.TablesOK → n ≤ 2 ^ 64 → (∀ tag, q.hash tag ≤ Q) → q.prf ≤ Q →
  G.C.PreGeneric G.C.generic .tree strong (G.reduction A) t n →
    probROM (G.game strong A) ≤ G.C.weighted c (Q + r) t n ∧
    G.C.weighted c (Q + r) t n ≤ c * G.C.total (Q + r) t n / 2 ^ G.C.P.lam ∧
    (G.C.P.em = true → G.C.P.lam = 128 → n ≤ 2 ^ 32 → r ≤ 2 ^ 64 →
      (Q + t ≤ 2 ^ 80 → probROM (G.game strong A) ≤ 30.01 / 2 ^ 48) ∧
      (Q ≤ 2 ^ 80 → t ≤ 2 ^ 80 → probROM (G.game strong A) ≤ 40.01 / 2 ^ 48))

/-- As `ConcreteHypotheses`. -/
def PreHypotheses : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    ∀ V ∈ [C.ideal, C.generic],
      (∃ A, C.PreBounded A (fun _ => 0) 0 0 ∧ ∀ m strong t n, C.PreGeneric V m strong A t n) ∧
      ∀ n t f records, let G : Group := ⟨C, n, t, f, records⟩
        ∃ A, G.Bounded A ⟨fun _ => 0, 0, 0, 0, 0, 0⟩ ∧ ∀ m strong t n, C.PreGeneric V m strong (G.reduction A) t n

end Faest
