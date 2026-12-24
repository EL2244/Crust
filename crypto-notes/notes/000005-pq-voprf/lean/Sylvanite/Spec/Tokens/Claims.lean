import Sylvanite.Spec.Final.QClaimsSearch
import Sylvanite.Spec.Tokens.ForgeOwn
import Sylvanite.Spec.Tokens.Hide
import Sylvanite.Spec.Tokens.Ideal
import Sylvanite.Spec.Tokens.Whole
import Sylvanite.Spec.Final.Spent
import Sylvanite.Spec.Math.Tokens.MacQrom
/-!
The form of the claims on tokens. As in Spec/Final/Claims.lean, `Γ` gives the winning probabilities,
of the specification or of the code of the OPRF, and `T` bounds the hash calls of the adversary and of the honest
parties. Issuer, origin, store and client are always the Rust of code/tokens.
-/
open ENNReal
namespace Sylvanite.Tok
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}

/-- The type `k` is that of the scheme, so that its keys can be listed and its responses are delivered. -/
structure Matches (k : Kind) (S : Scheme Q R Leak) : Prop where
  kind : k ∈ kinds
  outputs : k.outputs = S.nOut
  entry : ∀ sk nb na, nb < na → na < 2 ^ 64 → Entry.WF ⟨k.value, S.ref sk, nb, na⟩
  response : ∀ H sk t r l y, (l, some y) ∈ ((S.blindEval sk t r).eval H).support → y.length = k.response

/-! ### Servers -/

/-- The calls of the OPRF servers that a query may cause. -/
def FQ.calls : FQ → List Srv
  | .srv q => [q]
  | .issue .. => List.replicate 16 (.eval 0 [] [])
  | .redeem .. => [.check 0 [] [] []]
  | .restart .. => []

section
variable (S : Scheme Q R Leak) (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (A : M.Adv NQ (NQ.Ans Leak) Unit)

open Classical in
/-- The forging game, won if the ledger ends with `E`. The adversary names the origin's hash function.
Spec/Tokens/Shipped.lean covers the origin that hashes as the OPRF does. -/
noncomputable def won (E : Ledger → Prop) : M.Adv Srv (Srv.Ans Leak) Bool :=
  (fun o => decide (E o.2)) <$> wrap (namedServers S k home) A {}

noncomputable abbrev forged := won S k home A fun s => s.panicked ∨ s.Over k
noncomputable abbrev twice := won S k home A Ledger.Twice
/-- The collider finds a collision of SHA-256. -/
noncomputable def collides : M.Adv Srv (Srv.Ans Leak) Bool :=
  (fun x => decide (x.1 ≠ x.2 ∧ sha256 x.1 = sha256 x.2)) <$> namedCollider S k home A
end

/-- A token is accepted twice only by a collision of SHA-256 between challenges, or after the end of its key was
moved later, which SPEC 11 forbids. -/
def SpentOnce (Γ : Play M Leak) (S : Scheme Q R Leak) (k : Kind) : Prop :=
  ∀ home A, Γ.servers (twice S k home A) ≤ Γ.servers (collides S k home A)

/-- In any model, the forger wins the one-more game whenever the ledger is overdrawn, with the calls counted for `A`. -/
def ForgesOprf (Γ : Play M Leak) (S : Scheme Q R Leak) (k : Kind) : Prop :=
  ∀ home A, Γ.servers (forged S k home A) ≤ Γ.servers (S.omu (namedForger S k home A)) ∧
    ∀ n, Spent A (·.2.calls) (fun _ => []) n → Spent (namedForger S k home A) ([·]) (fun _ => []) n

section
variable {Z : Suite} [Nonempty (Fin Z.P.m)] (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (k : Kind) (x : Numbers)

/-- Classical model: with all queries, and without honest sessions or tokens given away. -/
def Unforgeable (Γ : Play Rom Leak) (C : Z.Setup) (red : Reductions Z Leak) : Prop :=
  ∀ home A n T, Within A (·.2.calls) (fun _ => []) n → 0 < n.key →
    (n.work + 6 * n.hash ≤ T →
      let F := red.prf n.key (S.omu (namedForger S k home A))
      Γ.servers (forged S k home A) ≤ x.server (against C F) n.key T + x.client n.session T ∧
        Uses C F T n.eval n.hash) ∧
    (n.value = 0 → n.session = 0 → n.close = 0 → n.work ≤ T →
      let F := red.omu n.key (namedForger S k home A)
      Γ.servers (forged S k home A) ≤ x.server (against C F) n.key T ∧ Uses C F T n.eval n.check)
end

/-! ### Clients -/

def UQ.steps : UQ → ℕ | .step .. => 1 | _ => 0
def UQ.shows : UQ → ℕ | .reveal _ => 1 | .pair .. => 2 | _ => 0
def HQ.steps : HQ → ℕ | .step .. => 1 | _ => 0

/-- The calls of an adversary that makes `h` hash calls and `m` steps and is shown `t` tokens. Every step is
counted as a load, a session and a Finalize. -/
def stepCount (h m t : ℕ) : Count := ⟨h + 2 ^ 31 * t, 0, 0, 0, 0, 0, 0, 0, m, m, m⟩

noncomputable def veiled (k : Kind) (b : Bool) (A : M.Adv HQ (HQ.Ans Leak) Bool) : Env M Leak Bool :=
  Prod.fst <$> wrap (tokenClients k ⊤ false) (Prod.fst <$> wrap (side b) A []) {}

/-- The gated games: `Γ.clients r` refuses keys that no client has validated and stops after `r` errors, which the
code does not; `Ungated` removes this. `ε n T` is the cost of simulating the sessions, and `δ r T` the gain from
`r` rejected responses. -/
structure Unlinkable (Γ : Play M Leak) (S : Scheme Q R Leak) (k : Kind) (w : ℕ) (ε : Count → ℕ → ℝ≥0∞)
    (δ : ℕ → ℕ → ℝ≥0∞) : Prop where
  ideal : ∀ (r : ℕ) b A h m t T, Model.Hashes A h → Calls A UQ.steps m → Calls A UQ.shows t → m ≤ 2 ^ num(digestBits) →
    (stepCount h m t).work + w * m + r ≤ T →
    gap (Γ.clients r (realTokens k r b A)) (S.withClients r (idealTokens S k r A) true) ≤
      δ r T + 3 * ε (stepCount h m t) T
  pair : ∀ (r : ℕ) A h m t T, Model.Hashes A h → Calls A UQ.steps m → Calls A UQ.shows t →
    (stepCount h m t).work + w * m + r ≤ T →
    gap (Γ.clients r (realTokens k r false A)) (Γ.clients r (realTokens k r true A)) ≤
      2 * (δ r T + 3 * ε (stepCount h m t) T)
  hide : ∀ A h m T, Model.Hashes A h → Calls A HQ.steps m → (stepCount h m 0).work + w * m ≤ T →
    gap (Γ.clients ⊤ (veiled k false A)) (Γ.clients ⊤ (veiled k true A)) ≤ 2 * ε (stepCount h m 0) T

/-- The probability of `true` against the clients that refuse nothing on the code's behalf. -/
noncomputable def freePlay (S : Scheme Q R Leak) (M : Model Q R) (E : Env M Leak Bool) : ℝ≥0∞ :=
  M.run (Prod.fst <$> serve (Whole.free S) E {}) true

/-- The games of Spec/Tokens/Whole.lean, played by `Φ`, for any MAC that makes at most one hash call. `r` is the
number of stores times the largest daily limit on failures times the number of days. The bounds say nothing once
`δ r T` reaches 1/2. -/
structure Ungated (Φ : Env M Leak Bool → ℝ≥0∞) (S : Scheme Q R Leak) (k : Kind) (w : ℕ) (ε : Count → ℕ → ℝ≥0∞)
    (δ : ℕ → ℕ → ℝ≥0∞) : Prop where
  tokens : ∀ mac, (∀ key x, (mac key x).QBound 1) → ∀ ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l : Gate.Limits)
    A h m t T, l.skew ≤ 3600 → Model.Hashes A h → Calls A UQ.steps m → Calls A UQ.shows t →
    let r := l.stores * l.failures * l.windows
    let B := Whole.armed mac own l A
    let core := δ r T + 3 * ε (stepCount (h + m) m t) T
    let tags := fun b => ∑ j, macAdv mac (Whole.forger S mac own l k b j A)
    (stepCount (h + m) m t).work + w * m + r ≤ T →
    (∀ b, m ≤ 2 ^ num(digestBits) → gap (Φ (realTokens k ⊤ b B)) (S.withClients r (idealTokens S k r B) true) ≤ core + tags b) ∧
      gap (Φ (realTokens k ⊤ false B)) (Φ (realTokens k ⊤ true B)) ≤ 2 * core + (tags false + tags true)
  hide : ∀ mac, (∀ key x, (mac key x).QBound 1) → ∀ ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l : Gate.Limits)
    (A : M.Adv HQ (HQ.Ans Leak) Bool) h m T, Model.Hashes A h → Calls A HQ.steps m →
    let B := fun b => Prod.fst <$> wrap (side b) A []
    (stepCount (h + m) m 0).work + w * m ≤ T →
    gap (Φ (realTokens k ⊤ false (Whole.armed mac own l (B false))))
      (Φ (realTokens k ⊤ false (Whole.armed mac own l (B true)))) ≤
      2 * ε (stepCount (h + m) m 0) T + ∑ b, ∑ j, macAdv mac (Whole.forger S mac own l k false j (B b))

/-- Each term for the MAC is at most `μ`. -/
def MacTerms (S : Scheme Q R Leak) (M : Model Q R) (k : Kind) (mac : Bytes → Bytes → Comp Q R Bytes)
    (μ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι) l b j (A : M.Adv UQ (UQ.Ans Leak) Bool) h m, Model.Hashes A h →
    Calls A UQ.steps m → macAdv mac (Whole.forger S mac own l k b j A) ≤ μ (h + m) m

/-! ### The claims for a suite -/

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) [Nonempty (Fin (C.suite N).P.m)]
  (f : ℕ → Leak) (k : Kind) (x : Numbers)

structure Classical (Γ : Play Rom Leak) (Φ : Env Rom Leak Bool → ℝ≥0∞) : Prop where
  fits : Matches k (D.spec.mapLeak f)
  calls : ForgesOprf Γ (D.spec.mapLeak f) k
  forge : Unforgeable (Z := C.suite N) (D.spec.mapLeak f) k x Γ (D.setup fun _ _ => pure (Data.emptyTag, []))
    (D.red.own.seeing f)
  once : SpentOnce Γ (D.spec.mapLeak f) k
  link : Unlinkable Γ (D.spec.mapLeak f) k (2 ^ 14) (fun n => x.client n.start) fun r _ => r / 2 ^ x.e
  whole : Ungated Φ (D.spec.mapLeak f) k (2 ^ 14) (fun n => x.client n.start) fun r _ => r / 2 ^ x.e
  mac : MacTerms (D.spec.mapLeak f) Rom k MacRom.roMac fun h m => h / 2 ^ 256 + m / 2 ^ num(digestBits)

structure Quantal {X : Quantum.Reg Bytes} (Γ : Play (Qrom X) Leak) (Φ : Env (Qrom X) Leak Bool → ℝ≥0∞)
    (w : ℕ) : Prop where
  calls : ForgesOprf Γ (D.spec.mapLeak f) k
  once : SpentOnce Γ (D.spec.mapLeak f) k
  link : Unlinkable Γ (D.spec.mapLeak f) k (2 ^ 14) (fun n => x.qsessions n.start (n.light w)) fun r _ => x.qtries r
  whole : Ungated Φ (D.spec.mapLeak f) k (2 ^ 14) (fun n => x.qsessions n.start (n.light w)) fun r _ => x.qtries r
  mac : MacTerms (D.spec.mapLeak f) (Qrom X) k MacRom.roMac fun h m => MacRom.qErr h m + m / 2 ^ num(digestBits)
end

end Sylvanite.Tok
