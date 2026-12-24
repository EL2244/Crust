import Sylvanite.Spec.Tokens.Claims
import Sylvanite.Spec.Tokens.Hosted
import Sylvanite.Spec.Tokens.Served
import Sylvanite.Spec.Code.Final.ApiCalls
import Sylvanite.Spec.Code.SchemeDefs
import Sylvanite.Spec.Math.Final.TransferFamily
/-!
The closed bounds for the code: engine.rs and serve.rs on api.rs, over the scheme `Plain`, with one hash function for the
OPRF, the MAC and the origin, averaged over that function. Servers and token clients reach the scheme through the untranslated `Dispatch`
(code/sylvanite/src/scheme.rs). `Ships` bounds real against ideal tokens, the challenge `pair`, the hidden origin_info,
double spending and forging. `QShips` has the same parts in the QROM but for forging, which is `QListsShip`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok.Served
open Final Sylvanite.Tok.Engine Sylvanite.Tok.Served Code Sylvanite.Bridge

variable {𝒪 : List Byte → Block} [Hashing 𝒪]

/-- The key itself, and its evaluation key exported and loaded. -/
noncomputable def holdPlain (id : U8) (twice : Bool) (S : Scheme Bytes (RB Bytes Block) ℕ) :
    Holding ((apiCalls id twice).scheme S) api.Server api.Evaluator :=
  ⟨fun k => k, fun k => (value (evaluator id k)).bind okOf⟩

end Served
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served Final Final.Model Final.Scheme Code Served

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8) (k : Kind) (x : Numbers)
  {M : Model Bytes (Bridge.RB Bytes Block)} (X : M.Slices)

/-- Ideal tokens and the challenge `pair` for the client code; `r` is as in `Ungated`. `A` makes `n` hash calls and `m` steps, and is shown `t`
tokens; `ι` names the MAC keys. -/
def ClientsShip (ε : Count → ℕ → ℝ≥0∞) (δ μ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (h : ∀ O, Hashing O) ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l : Gate.Limits) slack
    (A : M.Adv Timed (Timed.Ans (Option Bool)) Bool) n m t T, 3000 + 2 * slack ≤ l.skew → l.skew ≤ 3600 →
    Model.Hashes A n → Calls A (·.1.steps) m → Calls A (·.1.shows) t →
    let r := l.stores * l.failures * l.windows
    let n' := n + 2 ^ 30 * m + m
    let game := fun b => mean fun O => letI := h O; hosted (M := X.slice O) l slack Impl.Scheme.plain id own k b A true
    (stepCount n' m t).work + 2 ^ 14 * m + r ≤ T →
    let bound := δ r T + 3 * ε (stepCount n' m t) T + Fintype.card ι * μ n' m
    let S := D.spec.mapLeak noAttempt
    let B := Whole.armed MacRom.roMac own l (fronted slack id MacRom.roMac D.lazySpec.shorten k A)
    (∀ b, m ≤ 2 ^ num(digestBits) → gap (game b) (S.withClients r (idealTokens S k r B) true) ≤ bound) ∧
      gap (game false) (game true) ≤ 2 * bound

/-- Issuance by the client code hides the origin_info of the cells. -/
def HidesShip (ε : Count → ℕ → ℝ≥0∞) (μ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (h : ∀ O, Hashing O) ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l : Gate.Limits) slack
    (A : M.Adv TimedH (TimedH.Ans (Option Bool)) Bool) n m T, 3000 + 2 * slack ≤ l.skew →
    Model.Hashes A n → Calls A (·.1.steps) m →
    let n' := n + 2 ^ 30 * m + m
    let game := fun b => mean fun O => letI := h O
      hosted (M := X.slice O) l slack Impl.Scheme.plain id own k false
        (Prod.fst <$> wrap (M := M) (timedSide b) A [] : M.Adv Timed _ Bool) true
    (stepCount n' m 0).work + 2 ^ 14 * m ≤ T →
    gap (game false) (game true) ≤ 2 * (ε (stepCount n' m 0) T + Fintype.card ι * μ n' m)

/-- `bound home B n z` holds of the adversary `B` in the game of Spec/Tokens/Claims.lean, its calls `n` (two more
hashes for each redemption) and the probability `z W` that the Rust servers end in `W`. Keys that are not the
game's are tables of the adversary. -/
def ServersShip (bound : (ℕ × Bytes × Bytes → ℕ) → M.Adv NQ (NQ.Ans (Option Bool)) Unit → Count →
    ((Tok.Ledger → Prop) → ℝ≥0∞) → Prop) : Prop :=
  ∀ twice (h : ∀ O, Hashing O) home (n : Count),
    let n' := { n with hash := n.hash + 2 * n.check }
    ∀ A : M.Adv (SQ (api.Server ⊕ Served.Table) (api.Evaluator ⊕ Bool)) (SQ.Ans (Option Bool)) Unit,
      Within A (·.shape.calls) (fun _ => []) n → bound home (naming (relayed k .tables A)) n' fun W => mean fun O =>
        letI := h O
        Pr (Served.ledger (M := X.slice O) (withTables Impl.Scheme.plain) (holdPlain id twice D.spec).left k .tables home A) W

variable [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)]

structure Ships : Prop where
  clients : ClientsShip D id k .rom (fun n => x.client n.start) (fun r _ => r / 2 ^ x.e)
    fun h m => h / 2 ^ 256 + m / 2 ^ num(digestBits)
  hide : HidesShip id k .rom (fun n => x.client n.start) fun h m => h / 2 ^ 256 + m / 2 ^ num(digestBits)
  servers : ServersShip D id k .rom fun home B n z =>
    let S := D.spec.mapLeak noAttempt
    z Ledger.Twice ≤ S.real (collides S k home B) true ∧ ∀ T, 0 < n.key → n.work + 6 * n.hash ≤ T →
      let Z := D.setup fun _ _ => pure (Data.emptyTag, [])
      let G := (D.red.own.seeing noAttempt).prf n.key (S.omu (namedForger S k home B))
      z (fun s => s.panicked ∨ s.Over k) ≤ x.server (against Z G) n.key T + x.client n.session T ∧
        Uses Z G T n.eval n.hash

structure QShips (Y : Quantum.Reg Bytes) (w : ℕ) : Prop where
  clients : ClientsShip (M := Qrom Y) D id k (Slices.rom.extend ..) (fun n => x.qsessions n.start (n.light w))
    (fun r _ => x.qtries r) fun h m => MacRom.qErr h m + m / 2 ^ num(digestBits)
  hide : HidesShip (M := Qrom Y) id k (Slices.rom.extend ..) (fun n => x.qsessions n.start (n.light w))
    fun h m => MacRom.qErr h m + m / 2 ^ num(digestBits)
  servers : ServersShip (M := Qrom Y) D id k (Slices.rom.extend ..) fun home B _ z =>
    let S := D.spec.mapLeak noAttempt
    z Ledger.Twice ≤ S.real (collides S k home B) true

end Sylvanite.Impl.Tok
