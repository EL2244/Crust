import Rime.Model.FewerAttempts
import Rime.Proof.Bound.Statement.Rows
import Rime.Proof.KeyGeneration.Spec
import Rime.Proof.Recorded.Spec
/-! # The bound on forgery in the inner game

The inner game is Rime.game of Rime.Model.Protocol, with the masked and the open signer. Bound holds for each program
that sends at most N messages and gains no more than v from its oracle calls (Common.Gains), where Pos asks that gains
are not negative. Counted puts in the gains of a classical program with q calls. Quantum puts in those of a quantum
adversary with q quantum calls in d layers and h classical calls, whose own chance is that of its shadow, and Host
says that the game answers a call by one call of a random oracle at the same point. The right sides are sums of
advantages of named programs (the problems of Rime.Proof.Problems: MLWE at the law of a piece, the identity scheme,
the key encapsulation and F) and of terms in the gains. At the end of the chain a term is the smaller of
SelfTargetMSIS and key-only forgery under a uniform key (Rime.Proof.EndProblems) with a term in the gains; the strong
form adds MSIS. In the term for identity keys the caller names rnd, and a message counts as signed only if the signer
returned a signature, which asks more than EUF-CMA of the hedged signer. The solver of IND-CCA decapsulates up to 2 (N
- 1) times, where N counts parties and not messages (Costs.Asked, which is no clause here). The corrupt set, the party h and the set C' are fixed first, and
  each run of h adds one term to the sum.
Sides counts the calls of each problem's own oracle by the messages. The ideal box caps neither h, D nor M of an
attempt; Names says which attempts the layers into it name. -/
open Common.Hop Rime.Recorded
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Common Rime.Keygen
def EachOpen (P : ∀ (ℓ : Line) (W : World ℓ.n), PieceSet (Open.setting ℓ W) → Fin ℓ.n → Choice → Prop) : Prop :=
  ∀ ℓ ∈ lines, ∀ W C' ld x, Fit C' ld → x.Ok → P ℓ W C' ld x
def EachMasked (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Masked.setting ρ W) → Fin ρ.n → Choice → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ W C' ld x, Fit C' ld → x.Ok → P ρ W C' ld x
def UnderOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (x : Choice)
    (A : Attacker (Open.signer ℓ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsOpen solvers C' x c ld A v N) ∧ (Recorded.game _ Opened).chance A ≤ termsOpen solvers C' x .released ld A v N
def UnderMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice)
    (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsMasked solvers C' x c ld A v N) ∧ (Recorded.game _ Released).chance A ≤
    termsMasked solvers C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
def Bound : Prop :=
  (EachOpen fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → UnderOpen C' ld x A v N) ∧
  EachMasked fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → UnderMasked C' ld x A v N
def Counted : Prop :=
  (EachOpen fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
    UnderOpen C' ld x A (Gains.counted q) N) ∧
  EachMasked fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
    UnderMasked C' ld x A (Gains.counted q) N
abbrev Foe {G : Setting} (T : Signer G) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Call T) Call.Reply (Forgery G)
def Quantum : Prop :=
  (EachOpen fun _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h → Sends Call.isOra A.shadow N →
    UnderOpen C' ld x A.shadow (Gains.quantum q d h) N) ∧
  EachMasked fun _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h → Sends Call.isOra A.shadow N →
    UnderMasked C' ld x A.shadow (Gains.quantum q d h) N
def Host : Prop := ∀ (G : Setting) (T : Signer G) c E z s,
  (game T c).host (.ora z) s = .ask (.inr z) (fun r => .ret (r, s)) ∧ (Recorded.game T E).host = (game T c).host
def Rows : Prop :=
  (EachOpen fun ℓ W C' ld x => ∀ r, RowsKey (Open.signer ℓ W) (Sess.work ℓ) C' ld r ∧ RowsOpen C' ld x r) ∧
  EachMasked fun ρ W C' ld x => ∀ r, RowsKey (Masked.signer ρ W) (Share.work ρ) C' ld r ∧ RowsMasked C' ld x r
def Odd {t : Rounding} (ok : Core.Try t → Prop) : Core.Call t ⊕ Empty → Bool
  | .inl (.draw a) => !decide (ok a)
  | _ => false
def Names : Prop :=
  (∀ (ℓ : Line) (W : World ℓ.n) mark x s, Law.Calls (Odd fun a => a.h = 1 ∧ a.D = 1 ∧ ∃ j, a.M = Core.placeM (ℓ.place j))
      ((Core.Single.toIdeal ℓ W mark).host x s) 0) ∧
  ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) x s,
    Law.Calls (Odd fun a => a.h ≤ min ρ.t (ρ.n - #W.C) ∧ a.D = ρ.L ∧ a.M = Core.rowM ρ) ((Core.Many.toIdeal C').host x s) 0
def Sides : Prop :=
  (EachOpen fun ℓ W C' ld _ => ∀ r, AsksKey (Open.signer ℓ W) (Sess.work ℓ) C' ld r ∧ AsksOpen C' ld r ∧
    FlatKey (Open.signer ℓ W) C' ld r ∧ Flat (Sess.toTries C').ν ∧ Flat (Sess.toForge C').ν ∧
    (∀ weak, Flat (Sess.toStreams ℓ W weak).ν) ∧ Flat (Core.Single.toIdeal ℓ W mark).ν) ∧
  EachMasked fun ρ W C' ld _ => ∀ r, AsksKey (Masked.signer ρ W) (Share.work ρ) C' ld r ∧ FlatKey (Masked.signer ρ W) C' ld r ∧
    Flat (Share.toSums C').ν ∧ Flat (Core.Many.toIdeal C').ν
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Host ∧ Rows ∧ Names ∧ Sides
end Rime.Bound
