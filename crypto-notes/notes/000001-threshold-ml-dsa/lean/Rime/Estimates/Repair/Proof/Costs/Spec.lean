import Rime.Estimates.Proof.Costs.Spec
import Rime.Estimates.Repair.Proof.Statement
/-! # Suites 7 and 11: the own calls of the lattice solvers, by kinds of moves -/
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
variable {I Q α I' Q' α' : Type} {R' : Q' → Type}
export Rime.Estimates.Costs (Billed Bills)
variable {G : Setting} {T : Signer G}
/-- The price of a step of key generation. -/
def keyed (G : Setting) : ℕ := (7 * G.width ^ 2 + 94 * G.width + 39) * (8 * G.width + 80)
def loadPrice (G : Setting) (k : ℕ) : ℕ := (72 * G.width + 30) * k
def takePrice (G : Setting) (k : ℕ) : ℕ := (G.n + 72) * (G.width + 1) * k
def workPrice (G : Setting) (k : ℕ) : ℕ := (G.width + 8) * k
/-- The price of a move: 0 if the layer answers it with no call, and otherwise by its kind. -/
def price (k : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (x : Call T) (s : Moves.Over G × Still.Keygen.Up T) : ℕ :=
  if ∃ y, (upper C' ld T r).host x s = pure y then 0 else match x with
    | .request n _ y => if ∃ a z, s.1.signers[n]? = some a ∧ s.2.signers[a.1]? = some (.inl z) then cost y else 0
    | .away .. | .publish .. | .give .. | .other .. | .bare .. => workPrice G k
    | .recover .. | .reload .. => loadPrice G k
    | .take .. => takePrice G k
    | _ => keyed G
/-- The moves of A cost at most n in all. -/
def Costs (k : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (A : Attacker T) (n : ℕ) : Prop :=
  Bills (upper C' ld T r) Call.isOra (price k C' ld r cost) A n
def Call.isRequest : Call T → Bool | .request .. => true | _ => false
variable (p : Route)
def Kinds : Prop := ∀ G (T : Signer G) C' ld r cost (w a b : ℕ) (A : Attacker T), (∀ y, cost y ≤ w) →
  (∀ i, Law.Calls (fun x => !x.isOra && !Call.isRequest x) (A i) a) → (∀ i, Law.Calls Call.isRequest (A i) b) →
  Costs (p.width G) C' ld r cost A (a * keyed G + b * w)
/-- A solver's own calls are at most own n for an adversary whose moves cost n, classically and around a quantum
adversary. -/
def Spent (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ)
    (L : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) I' R' α') (o' : Q' → Bool) (own : ℕ → ℕ) : Prop :=
  let m := Sum.elim o' fun _ : L.Z => true
  (∀ A n, Costs (p.width G) C' ld r cost A n → L.Own Call.isOra m A (own n)) ∧
  ∀ (D : Type) (data : L.σ → D) ans c fits i (A : Foe T) q d h n, L.Reads Call.isOra o' data ans c → A.Caps Call.isOra 1 q d h →
    Costs (p.width G) C' ld r cost A.shadow n → ((A.wrap (L.wrap fits ans data i)).tree ()).Live m A.start (own n + c 1 * h)
/-- The own calls of a lattice solver. -/
def total (G : Setting) (k v l : ℕ) (n : ℕ) : ℕ := k * (n + 2 * keyed G) + G.W.qOff + v * G.W.qC + l
export Rime.Estimates.Costs (costFlags)
def StepsFlags : Prop := ∀ (ρ : Row) (W : World ρ.n) g a room (x : Masked.Req ρ W) l,
  Law.Calls (fun _ => true) (Masked.step g a room x l) (costFlags x)
def OwnFlags : Prop := EachFlags fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let T := Masked.signer ρ W; let v := 3 * Rest.Share.work ρ + 16; let D := p.S.toDealt T C' ld r
  let X := Shown.toShown C'; let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'
  let F := Rest.Core.Many.frame ρ W x.tries; let l := (x.tries + 1) * F.na
  (∀ weak, Spent p C' ld r costFlags (D.comp (X.comp (L.comp (J.comp (Rest.Core.toGrid F (.claim weak)))))) (fun _ => false)
    (total G 2 v (9 * l + 18))) ∧
  Spent p C' ld r costFlags (D.comp (X.comp (L.comp (J.comp (Rest.Core.toSis F))))) (fun _ => true) (total G 2 v (16 * l + 18)) ∧
  Spent p C' ld r costFlags (D.comp (Sess.toMsis T C')) (fun _ => true) (total G 1 (26 * ρ.K + 6 * ρ.n + 22) (ρ.n * (ρ.n + 1)))
def Ranged (ρ : Row) : Prop := ρ.n ≤ 10 ∧ ρ.K ≤ 1000 ∧ ρ.n + ρ.n.choose (ρ.t - 1) ≤ 220
/-- At 2^92 offers, 2^68 commitments, 2^64 sessions and the cost of 2^60 steps of key generation, each lattice solver
makes at most 3 · 2^91 calls of its own. -/
def Sizes : Prop := (∀ ρ ∈ rows, Ranged ρ) ∧
  ∀ ρ, Ranged ρ → ∀ W : World ρ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 → let G := Masked.setting ρ W
    total G 2 (3 * Rest.Share.work ρ + 16) (16 * (513 * (W.qS * ρ.K)) + 18) (2 ^ 60 * keyed G) ≤ 3 * 2 ^ 91 ∧
    total G 1 (26 * ρ.K + 6 * ρ.n + 22) (ρ.n * (ρ.n + 1)) (2 ^ 60 * keyed G) ≤ 3 * 2 ^ 91
def Needed : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (i : Fin ρ.n) l,
  (0 < W.qOff → ∃ s, ¬ Law.Calls (Sum.elim Rest.Sums.Call.isOra fun _ => true)
    ((Rest.Share.toSums C').host (.request i l true .offer) s) 0) ∧
  (Nonempty (SignerSet (Masked.setting ρ W)) → ∀ (k : Fin ρ.K) u, ∃ s, ¬ Law.Calls (Sum.elim Rest.Dealt.Call.isOra fun _ => true)
    ((Shown.toShown C').host (.request i l true (.answer u (· = k))) s) 0) ∧
  ∀ gid sid vs, (∃ s, ¬ Law.Calls (Sum.elim Rest.Dealt.Call.isOra fun _ => true) ((Shown.toShown C').host (.name gid sid vs) s) 0) ∧
    ∃ s, ¬ Law.Calls (fun _ => true) ((Sess.toMsis (Masked.signer ρ W) C').host (.name gid sid vs) s) 0
def Through : Prop := Kinds p ∧ StepsFlags ∧ OwnFlags p ∧ Sizes ∧ Needed
def Claims : Prop := Through Bound.tested
end Rime.Estimates.Repair.Costs
