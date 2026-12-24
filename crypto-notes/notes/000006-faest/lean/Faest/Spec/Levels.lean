import Faest.Spec.Statement
/-!
# Classical security levels (`tab:ours` of the paper)

The bounds of `Statement.lean`, evaluated under numerical hypotheses. Each hypothesis says that one reduction has at most the
advantage that a program with its resources has against an ideal cipher (`sec:icm`). The values are proved on average over an
ideal cipher (`IdealCipher.lean`, `ReductionsIdeal`), and they are not facts about AES. Calls to the assumption oracles and
tested keys are counted on the programs. Cipher calls are not counted here: the forger is charged `t`, and each simulated
signature and the verification `W`. `IdealForgery.lean` counts them. The proofs are in `Faest/Proof/Levels.lean` and
`LevelsIdle.lean`.
-/
namespace Faest

/-- What hides the seed tree: A2*, A2 or single-key PRP security. -/
inductive Hiding where
  | tree | mu | prp

def Hiding.eta : Hiding → Rat
  | .prp => 0
  | _ => 1 / 2 ^ 10

/-- Values for the advantages, as functions of cipher calls. `ow` counts tested keys as calls. `tree` takes the forger's own
calls and the number of trees, `spr` all calls and the number of trees. -/
structure Values where
  (ow mu prp inj : Nat → Rat)
  (tree spr : Nat → Nat → Rat)

namespace Ctx
variable (C : Ctx)

/-- AES blocks in one tree, with the strings of its leaves and the mask bits. -/
def W : Nat :=
  (C.P.L - 1) * nblk (2 * C.P.lam) + C.P.L * (nblk ((if C.P.em then 2 else 4) * C.P.lam) + nblk C.P.lhat) + nblk (10 * C.P.w)

/-- Cipher calls of a reduction that simulates `n` signatures. -/
def work (t n : Nat) : Nat := t + (n + 1) * C.W

/-- The ideal-cipher bounds `thm:ow-icm`, `thm:mu-icm`, `thm:inj-icm`, `thm:tree-icm` and `thm:spr-icm`, for up to `2^64` trees,
and that of `IdealPRP`. -/
def ideal : Values :=
  let N : Rat := 2 ^ C.P.lam
  let K : Rat := 3 / 4 * N
  let b := nblk (2 * C.P.lam)
  { ow p :=
      if !C.P.em then p / K + p / (if C.P.lam = 128 then 2 ^ 128 else 2 ^ 128 * (2 ^ 128 - 1) : Nat)
      else if 2 * p < K then min (5 * p / (3 * (N - p))) (p / (K - 2 * p)) + p / (N - p) else 1
    mu p := (2.0001 * p + 2 ^ 30 + 1) / N
    prp p := p / N
    inj p := 1.01 * (b * p * p / (2 * N * N) + C.P.L / N)
    tree t n := (1 + 1 / 2 ^ 45) * (2.0001 * (t + C.W : Nat) + n * ((if C.P.em then 1 else 2) * C.P.L + 1 : Nat) + 1) / N
    spr p n := (1 + (p + (2 * C.P.L * n + 1) * b : Nat) / 2 ^ 36) / N }

variable (V : Values) (m : Hiding) (strong : Bool)

/-- The tree distinguisher `B`, or each hybrid built from it, obeys `V` for any number `n` of calls that it keeps to. -/
def HidingLe (t : Nat) (B : Prog C.TreeSig Bool) : Prop := ∀ n ≤ 2 ^ 64,
  match m with
  | .tree => B.AtMost C.isTree n → B.AtMost C.isWideTree 0 → C.advTree m.eta B ≤ V.tree t n
  | .mu => ∀ l < C.nh, C.MuBounded (C.muAdv B l) n C.muBlocks → C.advMU m.eta (C.muAdv B l) ≤ V.mu (C.work t n)
  | .prp => ∀ l < C.nh, C.MuBounded (C.muAdv B l) n C.muBlocks →
      ∀ J, C.advPRP m.eta (C.prpAdv (C.muAdv B l) J) ≤ V.prp (C.work t n)

/-- The inverter `I`, with `p` cipher calls, obeys `V` for any bound `k` on the number of keys that it tests. -/
def OwLe {S : Sig} (p : Nat) (tested : PK C.P → Prog S (List C.Key)) (I : PK C.P → Prog Sig.empty C.Key) : Prop :=
  ∀ k, (∀ pk, (tested pk).Always (·.length ≤ k)) → C.advOW I ≤ V.ow (p + k)

/-- A3 for FAEST-EM, and A4 for strong unforgeability. -/
def BindingLe (t n : Nat) (B : Prog C.O (BitVec 128 × C.Mu × List (Nat × C.Com)))
    (D : Prog C.SprSig (SprCall C × (Nat × Nat) × C.Key)) : Prop :=
  (C.P.em = true → C.advInj B ≤ V.inj (C.work t n)) ∧
  (strong = true → ∀ j ≤ 2 ^ 64, D.AtMost C.isSprNew j → C.advSPR D ≤ V.spr (C.work t j) j)

/-- All reductions for the forger `A`, which makes `t` cipher calls and `qs` signing queries, obey `V`. -/
def Generic (A : C.Forger) (t qs : Nat) : Prop :=
  if strong then
    C.HidingLe V m t (C.sufTreeAdv A) ∧ C.OwLe V (C.work t qs) (C.sufTestedCapped A) (C.sufInverterCapped A) ∧
      C.BindingLe V true t qs (C.sufInjAdv A) (C.sprAdv A)
  else
    C.HidingLe V m t (C.treeAdv A) ∧ C.OwLe V (C.work t qs) (C.testedCapped A) (C.inverterCapped A) ∧
      C.BindingLe V false t qs (C.injAdv A) (C.sprAdv A)

end Ctx

/-- The columns: the assumption, and `log₂` of the number of signatures. -/
def columns : List (Hiding × Nat) := [(.tree, 64), (.mu, 64), (.prp, 0), (.prp, 32), (.prp, 64)]

/-- For each column, `100 log₂ Q` up to which the bound is at most 1/2, and at most 0.99. The last column is void at `λ = 128`. -/
def ParamSet.levels : ParamSet → List (Nat × Nat)
  | .f128s => [(12180, 12278), (12087, 12186), (11920, 12019), (8745, 8843)]
  | .f128f => [(12169, 12267), (12094, 12193), (11889, 11987), (8710, 8809)]
  | .f192s => [(18653, 18751), (18516, 18615), (18273, 18371), (15083, 15181), (11883, 11981)]
  | .f192f => [(18653, 18751), (18533, 18631), (18243, 18341), (15050, 15149), (11850, 11949)]
  | .f256s => [(25004, 25102), (24895, 24993), (24626, 24725), (21437, 21535), (18237, 18335)]
  | .f256f => [(25004, 25102), (24909, 25007), (24596, 24695), (21404, 21503), (18204, 18303)]
  | .em128s => [(12177, 12263), (12096, 12188), (11931, 12029), (8754, 8852)]
  | .em128f => [(12177, 12263), (12110, 12201), (11902, 12001), (8721, 8819)]
  | .em192s => [(18577, 18663), (18492, 18584), (18276, 18374), (15091, 15189), (11891, 11989)]
  | .em192f => [(18577, 18663), (18505, 18596), (18243, 18341), (15054, 15153), (11854, 11953)]
  | .em256s => [(24977, 25063), (24892, 24984), (24634, 24732), (21445, 21543), (18245, 18343)]
  | .em256f => [(24977, 25063), (24905, 24996), (24605, 24704), (21414, 21513), (18214, 18313)]

/-- The bound at `Q = 2^64` is at most `2^-a` from A2* and `2^-b` from A2. -/
def ParamSet.floor (s : ParamSet) : Nat × Nat :=
  if s.params.lam = 128 then (44, 40) else if s.params.lam = 192 then (107, 102) else (169, 165)

/-- The levels hold for a forger with advantage `adv`, `n` signatures, and `Q` calls to each hash and to the cipher. -/
def ParamSet.Levels (s : ParamSet) (generic : Hiding → Prop) (Q n : Nat) (adv : Rat) : Prop :=
  (∀ c ∈ columns.zip s.levels, n ≤ 2 ^ c.1.2 → generic c.1.1 →
    (Q ^ 100 ≤ 2 ^ c.2.1 → adv ≤ 1 / 2) ∧ (Q ^ 100 ≤ 2 ^ c.2.2 → adv ≤ 99 / 100)) ∧
  (Q ≤ 2 ^ 64 → n ≤ 2 ^ 64 → (generic .tree → adv ≤ 1 / 2 ^ s.floor.1) ∧ (generic .mu → adv ≤ 1 / 2 ^ s.floor.2))

/-- Existential unforgeability, and strong unforgeability from A2* or A2. -/
def Concrete : Prop := ForAll fun s C det A q qs _ => ∀ Q, (∀ t, q t ≤ Q) →
  s.Levels (fun m => C.Generic C.ideal m false (C.adapt det A) Q qs) Q qs (C.advEUFWire det A) ∧
  s.Levels (fun m => m ≠ .prp ∧ C.Generic C.ideal m true (C.adapt det A) Q qs) Q qs (C.advSUFWire det A)

/-- The hypotheses hold together for some forger. -/
def ConcreteHypotheses : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    ∃ A, C.WBounded A (fun _ => 0) 0 ∧ ∀ m strong det t qs, C.Generic C.ideal m strong (C.adapt det A) t qs

end Faest
