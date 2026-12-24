import Pingo.Engine.Statement.Game
import Common.Tools.Mean

/-! # Pingo's engine: the lemmas on one pool

Lemmas C2 to C5 in the forms that speak of one pool and one view. The file proofs/pingo-coin.md reads them in a middle game over many pools, and
the proof of Theorem C holds these adaptive forms. Here the hidden streams are uniform, and the view, the known streams and
all values that a claim does not draw are fixed and arbitrary. Lemma C4 (b) is stated round by round and for every program
with counted calls of the chain. Lemma C1 is in `Statement.Coin`. Lemma C2 (a), and Lemma C3 (a) for the levels and Open, have
no claim of their own and are steps in the proofs of Theorem C and of `Shows`. -/
noncomputable section
namespace Pingo.Engine
open Common Finset Function Classical
open scoped ENNReal

namespace Setting
variable {G : Setting}

/-- Each reply is zero outside the positions of its round, as a signer keeps it. -/
def Kept (L : G.Lay) (v : G.Seen) : Prop := ∀ r, 1 ≤ r → r ≤ v.length → keep L r (reply v r) = reply v r

/-- No coin of a level is a node, as a signer tests. -/
def Clear (L : G.Lay) (v : G.Seen) : Prop := ∀ r ≤ v.length, IsLevel L r → ¬ IsNode G.node (coins v r G.first)

/-- If the view holds the replies to the whole circuit and is false, its error is not zero. -/
def Caught (L : G.Lay) (v : G.Seen) (I : G.Inputs) : Prop := G.circ.depth ≤ v.length → ¬ IsTrue L v I → error L v I ≠ 0

/-- The value of the blind `λ_w`. -/
def blindValue (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) : G.F := value fun U => t.blind v.now (group L U) w

variable (G) in
/-- The pieces of the fair bits under one name. -/
abbrev Fairs := G.Group → G.Att → G.circ.Fair → Bit

/-- The pieces of the fair bits in a table. -/
def Table.fair (t : G.Table) (pid : G.Dg) : G.Fairs := fun A => (t.draw pid A).fair

/-- The coins that pieces of the fair bits define. -/
def coinsOf (L : G.Lay) (x : G.Fairs) : G.Att → ℤ := fun a => G.circ.coin fun i => value fun U => x (group L U) a i

/-- The table `t` with its blinds and pads taken from `u`. -/
def Table.links (t u : G.Table) : G.Table := { t with blind := u.blind, pad := u.pad, verdict := u.verdict }

/-- The view that a list of strings gives from the view `v` on, by the steps of a signer. -/
def walk (L : G.Lay) : List G.Str → G.View → Prog G.Hash (Hash.Ans G) (Option G.View)
  | [], v => pure (some v)
  | e :: es, v => do
    match ← advance call L v e with
    | none => pure none
    | some v' => walk L es v'

/-- The program names a pool and replies. It wins if they lead a signer up to Verdict on a false view with `Δ = 0`. -/
def cheats (t : G.Table) (A : Prog G.Hash (Hash.Ans G) (G.Name × List G.Str)) : Prog G.Hash (Hash.Ans G) Prop := do
  let y ← A
  match G.parse y.1 with
  | none => pure False
  | some (L, _) => do
    let pid : G.Dg ← call (Hash.name y.1)
    let o ← walk L y.2 ⟨pid, []⟩
    pure (∃ v, o = some v ∧ v.len = last L ∧ ¬ IsTrue L v.seen (values L t pid) ∧ delta L v.seen (values L t pid) = 0)

end Setting
open Setting

/-- **Points in a subfield.** If a field `K` of characteristic 2 lies in `F`, places in `K` give places in `F` with the same points
and weights, each map `bit` on `K` extends to `F`, and the forms of a circuit commute with the embedding. -/
def Subfield : Prop := ∀ (K F : Type) [Field K] [Field F] [CharP K 2] [CharP F 2] (emb : K →+* F) (T f : ℕ) (π : Places T K)
  (bit : K →+ Bit), ∃ (π' : Places T F) (bit' : F →+ Bit), (∀ j, π'.x j = emb (π.x j)) ∧ (∀ y, bit' (emb y) = bit y) ∧
    (∀ j, π'.weight j = emb (π.weight j)) ∧
    (∀ (p : Sets T f → K) j, π'.point (fun U => emb (p U)) j = emb (π.point p j)) ∧
    ∀ (T' : ℕ) (C : Circuit T') (x : In C.Fair T' → K) (μ : C.P → K) (e : C.P → Bit) (p : C.P),
      C.opened (fun i => emb (x i)) (fun q => emb (μ q)) e p = emb (C.opened x μ e p)

/-- **Sums** (section 5, Lemma C2 (b) and (c), Lemma C5 (a)). The terms of all signers sum to the true reply, and those of
Verdict to `λ_w Δ`. The honest messages sum to `τ + κ` and to `λ_w Δ + κ^w`. The sums `κ` and `κ^w` read known streams only. -/
def Sums : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (t : G.Table),
  ∑ j, termOf L v t j = truth L (v.len + 1) v.seen (values L t v.pid) ∧
  ∑ j with Honest L j, message L v t j = truth L (v.len + 1) v.seen (values L t v.pid) + kappa L v t ∧
  (∀ w, ∑ j, blinded L v t w j = blindValue L v t w * delta L v.seen (values L t v.pid)) ∧
  (∀ w, ∑ j with Honest L j, toward L v t w j =
    blindValue L v t w * delta L v.seen (values L t v.pid) + kappaTo L v t w) ∧
  ∀ hid : G.Table, kappa L v (hid.mix t) = kappa L v t ∧ ∀ w, kappaTo L v (hid.mix t) w = kappaTo L v t w

/-- **Pads** (Lemma C2 (b) and (c), and the first case of Lemma C5 (b)). Fix all streams of set seeds and an honest signer `l`.
Over the hidden pads, the messages of the other honest signers are uniform, in a round and in Verdict toward all targets. -/
def Pads : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (hid known : G.Table) (l : Fin G.T), Honest L l →
  (v.len < last L →
    (unif G.Table).map (fun u (j : {j // Honest L j ∧ j ≠ l}) =>
        message L v (Table.mix { hid with pad := u.pad } known) j) =
      (unif ({j // Honest L j ∧ j ≠ l} → G.Msg)).map fun m j => keep L (v.len + 1) (m j)) ∧
  (unif G.Table).map (fun u (j : {j // Honest L j ∧ j ≠ l}) w =>
      toward L v (Table.mix { hid with verdict := u.verdict } known) w j) =
    unif ({j // Honest L j ∧ j ≠ l} → Fin G.T → G.F)

/-- **What the sums show** (Lemma C3 (b), for a fixed view). Fix replies before a round `r` up to Open, true or false, with no
coin a node. Over the hidden streams, the true replies of the rounds up to `r` are uniform, and independent of all pieces of
the fair bits. -/
def Shows : Prop := ∀ G : Setting, G.Ok → G.circ.Good → ∀ (L : G.Lay) (v : G.Seen) (pid : G.Dg) (known : G.Table),
  v.length < last L → Clear L v →
    (unif G.Table).map (fun hid => (hid.fair pid,
        fun r : Fin (v.length + 1) => truth L (r + 1) v (values L (hid.mix known) pid))) =
      (unif G.Fairs).bind fun x =>
        (unif (Fin (v.length + 1) → G.Msg)).map fun m => (x, fun r : Fin (v.length + 1) => keep L (r + 1) (m r))

/-- **What a true run shows of the bits and the coins** (Lemma C3 (c)). Take replies up to Open with no coin a node. Given that
they are true, the bits `b_U` and the pieces of the fair bits under the name are uniform subject to one condition: the masked
coins that they define are those that the replies show. -/
def Posterior : Prop := ∀ G : Setting, G.Ok → G.circ.Good → ∀ (L : G.Lay) (v : G.Seen) (pid : G.Dg) (known : G.Table),
  v.length = last L → Kept L v → Clear L v →
    (given (unif G.Table) fun hid => IsTrue L v (values L (hid.mix known) pid)).map
        (fun hid => (hid.bits pid, hid.fair pid)) =
      given (unif ((G.Group → G.Bits) × G.Fairs)) fun y =>
        Pool.masked ⟨L, coinsOf L (pick y.2 (known.fair pid)), ∅, none⟩ (pick y.1 (known.bits pid)) = shownCoins v

/-- **A true view has error zero at each stage** (Lemma C4 (a)). -/
def Complete : Prop := ∀ G : Setting, G.Ok → G.circ.Reads → ∀ (L : G.Lay) (v : G.Seen) (t : G.Table) (pid : G.Dg),
  G.circ.depth ≤ v.length → v.length ≤ last L → IsTrue L v (values L t pid) → error L v (values L t pid) = 0

/-- **The check, round by round** (Lemma C4 (b)). Whatever the next reply, its coins leave a false view with error zero with
chance at most `14 / |F|`, unless the view before was already such a view. -/
def RoundByRound : Prop := ∀ G : Setting, G.Ok → G.circ.Reads → ∀ (L : G.Lay) (v : G.Seen) (I : G.Inputs) (m : G.Msg),
  v.length < last L → Kept L v → Caught L v I →
    mean (unif G.Coins) (fun c => ind (¬ Caught L (v ++ [(keep L (v.length + 1) m, c)]) I)) ≤ 14 / Fintype.card G.F

/-- **The check under the chain** (Lemma C4 (b)). For streams fixed before all calls, a program whose run makes at most `Q`
calls, with those of the signer's steps, wins with chance at most `14 Q / |F|` plus the term for collisions. -/
def FiatShamir : Prop := ∀ G : Setting, G.Ok → G.circ.Reads → ∀ (t : G.Table)
  (A : Prog G.Hash (Hash.Ans G) (G.Name × List G.Str)) (Q : ℕ), (cheats t A).Calls (fun _ => true) Q →
    G.oracle.Pr (cheats t A) ≤ 14 * Q / Fintype.card G.F + Q ^ 2 / Fintype.card G.Dg

/-- **The blind** (Lemma C5 (b) and (c)). If `Δ ≠ 0`, the values of all honest signers toward all targets, those that the targets
keep included, are uniform over the hidden blinds and pads. -/
def Blinds : Prop := ∀ G : Setting, G.Ok → ∀ (L : G.Lay) (v : G.View) (hid known : G.Table),
  delta L v.seen (values L (hid.mix known) v.pid) ≠ 0 →
    (unif G.Table).map (fun u (j : {j // Honest L j}) w => toward L v ((hid.links u).mix known) w j) =
      unif ({j // Honest L j} → Fin G.T → G.F)

end Pingo.Engine
