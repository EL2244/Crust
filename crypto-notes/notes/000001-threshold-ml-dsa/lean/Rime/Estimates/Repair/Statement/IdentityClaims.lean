import Rime.Estimates.Repair.Model.Hedged
import Rime.Estimates.Repair.Statement.Bytes
import Rime.Estimates.Repair.Statement.IdentityTerms
import Rime.Estimates.Repair.Statement.Runs
import Rime.Proof.IdentityClaims
/-! # Keys from seeds and repair: the claims with hedged identity keys

The claims hold at all rows, for all caps on repair and on both routes through key generation, for Hedged adversaries
alone. The identity scheme makes no call of the game's hashes, a returned identity signature verifies, and contexts
have fewer than 256 bytes. The released win read on the challenge hash is covered on typed points alone. -/
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Still.Identity
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Moves
open Rime.Identity (hedged strip)
open Rime.Model.Identity (Rarely)
open Rime.Estimates.Bound (Solver Asks Flat HardBox)
variable [M : Caps]
/-- Each term with named rnd is at most the price at the hedged advantage of its forger. -/
def Hops : Prop := ∀ G (T : Signer G) U dl w (A : Attacker T) (v : Gains) N δ d, Keygen.Fit T U dl w → v.Bounds Call.isOra A →
  Sends Call.isOra A N → Hedged A → Rarely G.W.identity δ → ∀ i,
  euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ price G w v N δ (hedged G.W.identity (forger T i d A)) ∧
  euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run ((moves 0 T).run ((Whole.toRec T).run A)))) ≤
    price G w v N δ (hedged G.W.identity (forgerHeads T i d A))
/-- An adversary on both hashes that is Hedged stays so behind the layers to typed points. -/
def Faced : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) (A : Wide.Both C), HedgedBoth A →
  Hedged ((Wide.toMat T).run ((Wide.toWide C).run A))
section
variable (p : Wide.Route)
/-- A claim on the Hedged adversaries and gains that meet P, on typed points and on both hashes. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachFlags fun ρ W U dl x => ∀ δ d (v : Gains) N, Rarely W.identity δ →
    (∀ A, P Call.isOra A v → Sends Call.isOra A N → Hedged A →
      (∀ c, (Plain.game _ c).chance A ≤ onTyped δ d U dl x c p.toRoute A v N) ∧ (Plain.recorded _ Recorded.Released).chance A ≤
        onTyped δ d U dl x .released p.toRoute A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))) ∧
    ∀ wire A, Whole.Wired wire "rime/flags-65/" → P (Wide.Ask.isOra Whole.Ask.isOra) A v →
      Sends (Wide.Ask.isOra Whole.Ask.isOra) A N → HedgedBoth A →
      ∀ c, (Plain.both (Whole.codeFlags wire) c).chance A ≤ onBoth δ d U dl x c p A v N
/-- The bound at any gains that bound the adversary. -/
def Bound : Prop := Each p fun o A v => Pos v ∧ v.Bounds o A
/-- The bound for classical adversaries with q hash calls. -/
def Counted : Prop := Each p fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bound for quantum adversaries with q quantum calls in d layers and h classical calls. -/
def Quantum : Prop := Each p fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
end

section
variable (p : Bound.Route) {ρ : Row} {W : World ρ.n} (U : PieceSet (Masked.setting ρ W)) (dl : Fin ρ.n) (c : Win)
/-- The hedged advantages are at most ε / 2, those in ML-KEM-1024 and F and the terms slip at most ε, and those in lattice
problems at most δ, with SelfTargetMSIS at the end or, in its place, the sum of the advantages on one way e to key-only forgery. -/
def Hard (d : W.identity.Sig) (A : Attacker (Masked.signer ρ W)) (ε δ : ℝ) : Prop := let T := Masked.signer ρ W
  let E (r : ℕ) := (Rest.Core.Many.toIdeal U).run ((Rest.Share.toSums U).run ((Shown.toShown U).run ((p.S.toDealt T U dl r).run A)))
  (∀ i, hedged W.identity (forger T i d A) ≤ ε / 2) ∧
  (∀ i j, let B := (p.S.toLasting T c).run A
    cca W.kem ((toLast W.kem _ _ M.keys M.perKey i j).run B) ≤ ε ∧ slip W.kem ((toSlip W.kem _ _ M.keys M.perKey i j).run B) ≤ ε) ∧
  (∀ r < W.qG, let B := (upper U dl T r).run A
    (∀ j (i : Fin W.qRun), cca W.kem ((toPair W.kem (ρ.n ^ 2) j i).run ((p.S.toKem T c U dl).run B)) ≤ ε) ∧
    (∀ i, prf W.prf ((toKey W.prf i).run ((p.S.toPrf T c U dl).run B) ()) ≤ ε) ∧
    (c = .strong → Strong.msis ((Sess.toMsis T U).run ((p.S.toDealt T U dl r).run A)) ≤ δ)) ∧
  ((∀ r < W.qG, HardBox (Rest.Core.Many.frame ρ W 512) (c = .weak) (E r) δ) ∨
    ∃ e, ∀ r < W.qG, End.EndBox e (Rest.Core.Many.frame ρ W 512) (c = .weak) (E r) δ)
end
/-- The quantum number (17 + 22 g) δ for g runs of the party h, on typed points, if the lattice advantages under the key, as Hard counts them, are at most δ ≥
2^-73, each hedged forger gains at most δ /
2^30, the other solvers at most δ / 2^29, and the signer of identity keys gives up with a chance of at most δ / 2^126.
At δ = 2^-73 the last three are 2^-103, 2^-102 and 2^-199. The last is small since each move may ask for a signature. The
limits of Statement.Runs hold. -/
def Sized (p : Bound.Route) : Prop := ∀ (δ : ℝ) (g : ℕ), 1 / 2 ^ 73 ≤ δ → 1 ≤ g →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (U : PieceSet (Masked.setting ρ W)) dl (A : Foe _) q d h N s,
  Bound.Fit U dl → Runs.Capped W g → Bound.Moved → Keeps A q d h N → Hedged A.shadow → Rarely W.identity (δ / 2 ^ 126) →
  ∀ c, Hard p U dl c s A.shadow (δ / 2 ^ 29) δ → Runs.Under c A.shadow ((17 + 22 * g) * δ)

/-- The forgers as quantum programs, on typed points and with SHAKE128 under ExpandA. Each asks for at most N + 6
signatures at N moves, and its side cells are uniform. Below of Rime/Estimates/Statement.lean says this of the streams
under SHAKE128. -/
def Rows : Prop := EachFlags fun ρ W _ _ _ => ∀ i d,
  let T := Masked.signer ρ W; let n := work (Masked.setting ρ W) (Rest.Share.work ρ)
  let E := (toSigner W.identity i).comp (strip W.identity d); let D := Wide.toMat T
  let F := ((toStill T).comp (toRedraw false T)).comp E
  let H := (Whole.toRec T).comp (((moves 0 T).comp (toRedraw true T)).comp E)
  Solver F Call.isOra (fun _ => false) (forger T i d) (fun _ => ((), (), ())) (fun _ => True) 1 n False ∧
  Solver H Call.isOra (fun _ => false) (forgerHeads T i d) (fun _ => ((), (), (), ())) (fun _ => True) 1 (2 * n) False ∧
  Solver (D.comp F) Wide.mark (fun _ => false) (fun A => forger T i d (D.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 2
    (2 * n + 1) False ∧
  Solver (D.comp H) Wide.mark (fun _ => false) (fun A => forgerHeads T i d (D.run A)) (fun _ => ((), (), (), (), ()))
    (fun _ => True) 2 (4 * n + 1) False ∧
  Asks (forger T i d) Call.isOra (· + 6) ∧ Asks (forgerHeads T i d) Call.isOra (· + 6) ∧ Flat F.ν ∧ Flat H.ν
/-- The three bounds and the number, on one route. -/
def Through (p : Wide.Route) : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Sized p.toRoute
/-- The step, the bounds on both routes, and the rows. -/
def Claims : Prop := Hops ∧ Faced ∧ Through Wide.tested ∧ Through Wide.digested ∧ Rows
end Rime.Estimates.Repair.Identity
