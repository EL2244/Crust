import Common.Hardness
/-! # A hash that spares the stock signer and breaks signers of another distribution

Let a public test `T` pass on the signatures of some design and almost never on those of the stock signer. We change a hash
function at contrived points: a message that holds a key with a valid signature that passes `T` gets `μ = 0`, and at
`μ = 0` the commitment hash is constant. One signature of the design then gives a forgery. The stock signer stays as secure
as before, since such a message needs a signature that it did not give. The claim asks only that items have long codes. The changed
hash and the reduction run fast if the code is one to one with a fast decoder and `T` is fast. That an honest run of a
design meets no changed point is left to the design. -/
noncomputable section
namespace Common.KeyOnly.Contrived
open Classical
/-- A seed with `t₁`, a message and a signature. -/
abbrev Item := (Rho × Vec 6 (Fin 1024)) × Bytes × Sig
variable (H : Bytes → Out) (expandA : Rho → Mat) (enc : Item → Bytes) (T : PK → Bytes → Sig → Prop)
def Item.pk (y : Item) : PK := ⟨y.1.1, expandA y.1.1, y.1.2⟩
/-- The stock verifier accepts under the function `f`. -/
def Accepts (f : Bytes → Out) (k : PK) (m : Bytes) (s : Sig) : Prop :=
  Env.closed.Pr (accepts (fun x => pure (f x)) 55 k m s) = 1
def tr (k : PK) : Bytes := take 64 (H k.encode)
def zeros : Bytes := List.replicate 64 0
/-- The string `x` is `tr ‖ M'` for a message that holds the item `y`, whose signature is valid and passes the test. -/
def Holds (x : Bytes) (y : Item) : Prop := x = tr H (y.pk expandA) ++ enc y ∧
  Accepts H (y.pk expandA) y.2.1 y.2.2 ∧ T (y.pk expandA) y.2.1 y.2.2
/-- The changed hash. A point `μ ‖ w₁` has 64 + 768 bytes. -/
def twist (x : Bytes) : Out :=
  if (∃ y, Holds H expandA enc T x y) ∨ x.length = 832 ∧ x.take 64 = zeros then fun _ => 0 else H x
abbrev Asker := Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Sig)
/-- Passes requests on until one holds an item, and keeps that message. -/
def watch (t : Bytes) : (x : Empty ⊕ Bytes) → Option Bytes → Asker (Two (fun _ => Unit) (fun _ => Option Sig) x × Option Bytes)
  | .inl e, _ => e.elim
  | .inr m, st => if st.isSome ∨ ∃ y, Holds H expandA enc T (t ++ m) y then pure (none, st <|> some m)
    else (·, st) <$> call (R := Two (fun _ => Unit) fun _ => Option Sig) (.inr m)
/-- The pair inside the first such message, or else the forger's output. -/
def pick (t : Bytes) (r : (Bytes × Sig) × Option Bytes) : Bytes × Sig :=
  if h : ∃ y, Holds H expandA enc T (t ++ r.2.getD r.1.1) y then h.choose.2 else r.1
/-- The forger against the stock signer under `H`. -/
def spot (A : (Rho × Mat) × Vec 6 Fq → Asker (Bytes × Sig)) (k : (Rho × Mat) × Vec 6 Fq) : Asker (Bytes × Sig) :=
  let t := tr H (.of k.1 k.2); pick H expandA enc T t <$> (A k).serve (watch H expandA enc T t) none
/-- The chance, in that forger's game, of one of four events: `tr` is zero, some `μ` is zero, a second key has the same
`tr`, or an answer of the signer passes the test. -/
def slips (χ : PMF Pair) (L : ℕ) (A : (Rho × Mat) × Vec 6 Fq → Asker (Bytes × Sig)) : ℝ :=
  let Γ := (World.plain H expandA).mldsa true χ L 55
  Env.closed.Pr do
    let k ← Γ.keygen; let pk := PK.of k.1.1 k.1.2; let t := tr H pk
    let (r, log) ← ((A k.1).serve (watch H expandA enc T t) none).serve (Γ.oracle k.2) []
    pure (t = zeros ∨ (∃ m ∈ r.1.1 :: log.map Prod.fst, take 64 (H (t ++ m)) = zeros) ∨
      (∃ y, Holds H expandA enc T (t ++ r.2.getD r.1.1) y ∧ y.pk expandA ≠ pk) ∨ ∃ m s, (m, some s) ∈ log ∧ T pk m s)
/-- Under the changed hash: a signature on an ordinary message is valid under `H`, one that passes the test gives a valid
signature on the message that holds it, and strong forgery against the stock signer is no easier. -/
def Separates : Prop := ∀ H expandA enc T, (∀ y, 1952 < (enc y).length) → let H' := twist H expandA enc T
  (∀ k m s, (¬ ∃ y, Holds H expandA enc T (tr H k ++ m) y) → tr H k ≠ zeros → take 64 (H (tr H k ++ m)) ≠ zeros →
    Accepts H' k m s → Accepts H k m s) ∧
  (∀ y : Item, Accepts H (y.pk expandA) y.2.1 y.2.2 → T (y.pk expandA) y.2.1 y.2.2 →
    Accepts H' (y.pk expandA) (enc y) ⟨List.replicate 48 0, 0, fun _ => false⟩) ∧
  ∀ χ L A, ((World.plain H' expandA).mldsa true χ L 55).suf .closed A ≤
    ((World.plain H expandA).mldsa true χ L 55).suf .closed (spot H expandA enc T A) + slips H expandA enc T χ L A
end Common.KeyOnly.Contrived
