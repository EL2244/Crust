import Aggregate.Circuit.Statement.Fidelity.OuterMeaning
import Aggregate.Circuit.Statement.Fidelity.Values
import Aggregate.Unregistered.Statement.Fidelity.OuterDefs
/-! # The outer circuit for unregistered keys: statements

This module states what the rows of the outer circuit force in the form for unregistered keys (section 6 of specs/unregistered-keys.md). The rows are those that
the program `outerRows` records. The inner verifier and the fold are
parameters: any programs that only add rows. The predicates `Φ` and `Ψ` say what their rows force on the linear forms
that the circuit passes to them. -/

namespace Aggregate.Iop.Fidelity.Any

variable {K R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K) {α β : Type}

/-- The element of `R` whose four limbs are statement words `i` to `i + 3`, lowest limb first, under the assignment `σ`. -/
def stated (i : ℕ) : R := ev σ (Transcript.joined X.O ((List.range 4).map fun l => var X.O (stmt (i + l))))

/-- The ties of inner proof `c`, whose 23 statement words start at `o = D.payload + 23 * c`: the forms `l.hashed` hold
`D.pre` and then some commitment of `D.coms` words, and these words hash to statement words 9 to 15 under the salt
`ts` and the domain `0x1d`. The forms `l.count`, `l.digest` and `l.own` hold the count of used slots (word o), the
digest of the list (words o + 1 to o + 7) and the list's salt (words o + 8 to o + 14), and `Φ c` holds on these forms,
the commitment's forms and the verifier's output `l.left`. Entry 0 of `l.left.row` equals the point stated from word o
+ 15 on, and `l.left.value` equals the value stated from word o + 19 on. -/
def Inner9Ok (ts : List ℕ) (D : Dims) (Φ : ℕ → (own digest com : List (Lc R)) → Lc R → Left R β → Prop) (c : ℕ)
    (l : InnerRows R β) : Prop :=
  let o := D.payload + 23 * c
  ∃ com : List K, com.length = D.coms ∧ Hold σ l.hashed (D.pre.map X.wd ++ com) ∧ Hold σ [l.count] [σ (stmt o)] ∧
    Hold σ l.digest (said σ (o + 1) 7) ∧ Hold σ l.own (said σ (o + 8) 7) ∧
    Φ c l.own l.digest (l.hashed.drop D.pre.length) l.count l.left ∧
    (∀ i < 7, hashK X (fun i => X.wd (ts.getD i 0)) 0x1d (D.pre.map X.wd ++ com) i = σ (stmt (9 + i))) ∧
    ev σ (l.left.row.getD 0 []) = stated X σ (o + 15) ∧ ev σ l.left.value = stated X σ (o + 19)

/-- The claim ranges over all models `X`, assignments `σ`, salts `ts`, dimensions `D`, inner verifiers `verify` and folds
`fold`. It assumes that each run of `verify` meets `Spec` for `Φ`, that each run of `fold` meets `Spec` for `Ψ`, and
that `σ` satisfies the rows that `outerRows` records from the empty state. Then statement word 1 is 65535, the run
returns `D.k` records of inner proofs, and record `c` satisfies `Inner9Ok` at `c`. Also, some form `level` holds
65535, some forms `key` hold statement words 2 to 8 (the system's key), and `Ψ` holds on `level`, `key`, the claims
`foldClaims r.1` and the fold's output `r.2`. -/
def Outer9Stmt : Prop :=
  ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K) (α β : Type) (ts : List ℕ)
    (D : Dims) (verify : ℕ → (own digest com : List (Lc R)) → Lc R → M R (Left R β))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α)
    (Φ : ℕ → (own digest com : List (Lc R)) → Lc R → Left R β → Prop)
    (Ψ : Lc R → List (Lc R) → List (Claim R) → α → Prop),
    (∀ j own dg cm s, Spec X σ (verify j own dg cm s) (Φ j own dg cm s)) →
    (∀ level key claims, Spec X σ (fold level key claims) (Ψ level key claims)) →
    Good X σ (outerRows X.O ts D verify fold {}).2 →
    let r := (outerRows X.O ts D verify fold {}).1
    σ (stmt 1) = X.wd 65535 ∧ r.1.length = D.k ∧ (∀ c l, r.1[c]? = some l → Inner9Ok X σ ts D Φ c l) ∧
    ∃ level key, Hold σ [level] [X.wd 65535] ∧ Hold σ key (said σ 2 7) ∧ Ψ level key (foldClaims r.1) r.2

end Aggregate.Iop.Fidelity.Any
