import Sylvanite.Spec.Ind.ShippedExchange
import Sylvanite.Spec.Code.Final.Suites
import Sylvanite.Spec.Math.Final.TransferVia
import Sylvanite.Spec.Code.Tokens.Unlink
import Sylvanite.Spec.Tokens.Shipped
import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-!
The claims for code/bridge/src/holder.rs on api.rs, averaged over the hash function. Traces of the calls are not shown.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_core sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final Final.Model Final.Scheme Impl Impl.Code Impl.Tok

variable {Q : Type} {R : Q → Type} {M : Model Q R}
abbrev Adv (M : Model Q R) := M.Adv Wire Wire.Ans

/-- The calls of the OPRF that a query may cause. -/
def calls : Wire → List (Cli Unit)
  | .step _ (.on _ (.Validate _) _) | .step _ (.on _ (.Load _) _) | .ask (.vouch ..) => [.load (.short [] [])]
  | .step _ (.on _ (.Blind ..) _) => [.start 0 [] ()]
  | .step _ (.on _ (.Finalize ..) _) => [.finish 0 []]
  | _ => []

/-- Counts the steps of clients from number `u` on, and readings of the clock outside the `W` periods from `w`. -/
def outside (len u w W : ℕ) : Wire → ℕ
  | .step n i => if u ≤ n then 1 else match i with
    | .clock t => if w ≤ t.val / len ∧ t.val / len < w + W then 0 else 1
    | _ => 0
  | _ => 0

/-- Hash functions `ω`, their mean, and the model of each. -/
structure Hashed (M : Model Q R) where
  (Ω σ : Type)
  mean : (Ω → ℝ≥0∞) → ℝ≥0∞
  init : PMF σ
  step : Ω → ∀ q : M.E ⊕ Q, σ → PMF (SumR M.RE R q × σ)

variable (Z : Hashed M) {T K St Sk E : Type} (I : Z.Ω → scheme.Scheme T K St Sk E) (code : U8)

/-- The probability that `A` outputs `true` against the code; `I ω` hashes with `ω`. -/
noncomputable def game (g : Config) (shows : Bool) (A : Adv M Bool) : ℝ≥0∞ := Z.mean fun ω =>
  (M.re Z.init (Z.step ω)).run (Prod.fst <$> Model.serve (M := M.re Z.init (Z.step ω)) (real (I ω) g shows) A (fun _ => {}, {})) true

variable {Leak : Type} {S : Scheme Q R Leak} (X : S.ClientSim) (short : Bytes → Comp Q R (Option Bytes))
  (ideal : Bool → M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞) (ok : Adv M Bool → Count → ℕ → Prop)
  (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞) (slack : ℕ → ℝ≥0∞) (verifiable : Prop) (tries : ℕ → ℝ≥0∞)

/-- All clients have one scheme and one configuration, with a limit of at most 1024, a burst of at most the limit and a
positive period; a record shared with other schemes or settings is not covered. The game keeps no count of errors. If
outputs are shown, the suite is verifiable, the adversary drives `u` clients through `W` periods after that of a new
record, and all errors that the limits allow are charged. The parameters are those of `Blinding`; short forms cost
`2 ^ 30` hash calls each. The code realises the ideal client, the ideal client is `Private`, and an object with its jobs can
be exchanged between two clients. -/
def Hides : Prop := ∀ g : Config, g.code = code → g.limit.val ≤ 1024 → g.burst ≤ g.limit → 0 < g.period.val →
  ∃ sh, scheme.shape code = .ok (some sh) ∧ ∀ (shows : Bool), (shows → verifiable) → ∀ u w W,
  let errors := if shows then g.limit.val * u * (W + 1) else 0
  let more (n : Count) : Count := { n with hash := n.hash + 2 ^ 30 * n.load }
  let fit A (x : Count × ℕ × ℕ) := ok A x.1 x.2.1 ∧ work (more x.1) + errors ≤ x.2.2 ∧
    (shows → Calls A (outside g.period.val u w W) 0)
  let bound (x : Count × ℕ × ℕ) := (if shows then tries errors else 0) + ε x.1.start (more x.1) x.2.2 +
    ε 0 (more x.1) x.2.2 + slack (2 * x.2.1)
  let real := game Z I g shows
  (∀ A x, fit A x → gap (real A) (ideal shows (Ideal.play shows X.one (keeper g sh short) g A)) ≤ bound x) ∧
  Private g M X.Dev Leak ∧
  ∀ A x, (∀ b, fit (exchanged g b A) x) → gap (real (exchanged g false A)) (real (exchanged g true A)) ≤ 2 * bound x

section
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8) (v : Prop) (x : Numbers)
  {M : Model Bytes (Sylvanite.Bridge.RB Bytes Block)}

/-- With the hash layer `h ω`. -/
def Ships (Z : Hashed M) {f : Z.Ω → Bytes → Block} (h : ∀ ω, Hashing (f ω))
    (ideal : Bool → M.Adv (Core (D.sim.mapLeak noAttempt).Dev) (Core.Ans (Option Bool)) Bool → ℝ≥0∞) (ok : Adv M Bool → Count → ℕ → Prop)
    (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞) (slack tries : ℕ → ℝ≥0∞) : Prop :=
  Hides Z (fun ω => letI := h ω; Impl.Scheme.plain) id (D.sim.mapLeak noAttempt) D.lazySpec.shorten ideal ok work ε slack v tries

noncomputable abbrev sliced {Q R} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Model Q R} (Y : M.Slices) : Hashed M :=
  ⟨_, _, mean, Y.init, Y.step⟩
def ShipsRom : Prop := ∀ h : ∀ O, Hashing O, Ships D id v (sliced .rom) h (fun e B => withCore _ e ⊤ B true)
  (fun A n _ => Within A (fun _ => []) calls n) Count.work (fun q _ T => x.client q T) (fun _ => 0) (· / 2 ^ x.e)

def ShipsQrom (w : ℕ) (Y : Quantum.Reg Bytes) : Prop := ∀ h : ∀ O, Hashing O,
  Ships (M := Qrom Y) D id v (sliced (Slices.rom.extend ..)) h (fun e B => withCore _ e ⊤ B true)
    (fun A n _ => Within A (fun _ => []) calls n) Count.work (fun q n T => x.qsessions q (n.light w) T) (fun _ => 0) x.qtries

end

end Sylvanite.Ind.Shipped
