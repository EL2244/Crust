import Refine.GyreHelpedBatch.Proof.Play.Hashed.Numbers
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryShape
import Refine.GyreHelpedBatch.Proof.Play.Digests
/-! # Each spot is used once: the invariant -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} (D : Lot c) (ω : Table c.p lock) (k : Notes c) (t : Trace c) (T : Tab c) (B : Back c)

/-! ## Coins and echoes -/
/-- The view is a walk of the plan of `n` groups along its own broadcasts. -/
def Walks (c : Scene) (n : ℕ) (W : List (Input c.k)) : Prop := ∃ cf, Leads (g := c.g) (skel c n) cf (W.filterMap broadcast) W
/-- Each link of the digest of the view was seen. -/
def Linked (rid : Bytes) (W : List (Input c.k)) : Prop :=
  ∀ U i, U ++ [i] <+: W → ∀ b ∈ broadcast i, (label "common", [dgOf D rid U, b]) ∈ k.seen.map (·.1)
/-- The input `x` is the point of the coin `tag` of batch `ρ` at the hashed view `V`. -/
def CoinIs (ρ : Rid c.p) (V : List (Input c.k)) (tag : Tag) (x : Inp) : Prop := ∃ rid W f, RidIs D k ρ rid ∧ Walks c ρ.task W ∧ Linked D k rid W ∧
  (skel c ρ.task).run W = .coin tag f ∧ Input.hashed W = V ∧ x = coinPoint D T ρ rid V tag ∧ ((∀ i, tag ≠ .coin i) → (priorCoin T ρ V).isSome)
/-- Batch `ρ`, named `rid`, stands at an echo at the view `V`, with the stage `σ` and the digest `d`. -/
def EchoIs (ρ : Rid c.p) (rid : Bytes) (V : List (Input c.k)) (σ : ℕ) (d : Bytes) : Prop := RidIs D k ρ rid ∧ Walks c ρ.task V ∧ Linked D k rid V ∧
  (∀ U r, U ++ [.coin r] <+: V → ∃ tag f, (skel c ρ.task).run U = .coin tag f ∧ T (.coin (.inl (ρ, Input.hashed U), tag)) = some r) ∧
  ∃ f, (skel c ρ.task).run V = .echo f ∧ σ = stg (g := c.g) V (.echo f) ∧ d = dgOf D rid V
/-- No later notes make `x` the point of a coin. -/
def Never (x : Inp) : Prop := ∀ k' t' T', Stable k k' → Later D.u t t' → ¬ t'.bad → T.Le T' → Numbered D k' t' →
  (∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read) → ∀ ρ V tag, ¬ CoinIs D k' T' ρ V tag x

/-! ## Chains of signing -/
/-- The digest after a message and replies, the newest first, and that each link was read. -/
def linkOf (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Bytes
  | [] => ofFn (D.u (.dig (firstInp n msg)) : Dig)
  | x :: l => ofFn (D.u (.dig (nextInp (linkOf n msg l) x)) : Dig)
def Chained (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Prop
  | [] => Spot.dig (firstInp n msg) ∈ t.read
  | x :: l => Chained n msg l ∧ Spot.dig (nextInp (linkOf D n msg l) x) ∈ t.read
/-- The pad of a round: the model's oracle, the attempt, the message and the replies. -/
def PadIs (x : Oracle c.p lock) (a : Engine.Name c.p) (msg : Bytes) (l : List (List Fq)) : Prop :=
  (x = .pad1 (a, msg) ∧ l = []) ∨ (∃ e, x = .pad2 (a, msg, e) ∧ l = [ofFn e]) ∨
    ∃ e psi psi', x = .pad3 (a, msg, e, psi, psi') ∧ l = [ofFn psi ++ ofFn psi', ofFn e]

/-! ## What each used spot stands for -/
/-- A fresh spot is the place of a value that the model's side holds. -/
def Took : Spot c → Prop
  | .hid r (.val z) =>
    (∃ ρ rid x, RidIs D k ρ rid ∧ r = ρ.run ∧ z = cellInp rid x ∧ (B.C ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome) ∨
    (∃ y ∈ k.labels, ∃ g ∈ y.2.req.groups, ∃ (a : Fin c.M) (j : Fin c.N), r = y.2.rid.run ∧ z = (maskAt zeroKey a j (labelAt D y) g).inp ∧
      (B.T (.stream y.2 g a j)).isSome) ∨
    (∃ x a n S msg l, NameOf D k a n S ∧ Chained D t n msg l ∧ PadIs x a msg l ∧ r = a.1.rid.run ∧ (B.T x).isSome ∧
      ∃ i j : Fin c.N, z = padInp zeroKey i j (linkOf D n msg l)) ∨
    ∃ a n S msg l, ∃ j : Fin c.N, NameOf D k a n S ∧ Chained D t n msg l ∧ r = a.1.rid.run ∧ (B.s.v3 a j).isSome ∧
      z = (label "draw", [zeroKey, linkOf D n msg l, le 4 j])
  | .front x => (∃ ρ V tag, CoinIs D k B.T ρ V tag x ∧ (B.T (.coin (.inl (ρ, V), tag))).isSome) ∨
    ∃ (y : GIn c.p lock) (n S : _), NameOf D k y.1.1 n S ∧ k.attempt y.2.1 y.1.1.1.rid.run n = some y.1.1 ∧
      (∃ l, l = [ofFn y.1.2.2.2.1 ++ ofFn y.1.2.2.2.2, ofFn y.1.2.2.1] ∧
        Chained D t n y.1.2.1 l ∧ x = lockInp (linkOf D n y.1.2.1 l) y.2.1 y.2.2) ∧ (B.T (.g y)).isSome ∧ x ∉ k.asked
  | _ => False
/-- The nonce that the label's input names for holder `i` was given out and is struck. -/
def Struck (input : List Bytes) (i : Fin c.N) (r : Run c.p) : Prop := ∃ (q : GyreHelped.Request) (rid shown : Bytes), q.Fits ∧
  input = [ofFn (dig r), rid, q.bytes, shown] ∧ let s := q.nonces.getD ((q.S (c.setting r 0)).idxOf i) []
  (∃ m, (s, i, r, m) ∈ k.given) ∧ ∀ z ∈ k.signers i r, s ∉ z.live
/-- A hidden spot that was read is a nonce, or a MAC that its author made or that no one can try again. -/
def Used (r : Run c.p) (z : Point) : Prop :=
  (∃ n, ∃ e ∈ k.procs n, Spot.hid r z = nonceSpot e) ∨ (∃ s i m n, (s, i, r, m) ∈ k.given ∧ Spot.hid r z = signerSpot i r m n) ∨
  (∃ ρ rid σ d, ∃ a j : Fin c.M, RidIs D k ρ rid ∧ r = ρ.run ∧ z = .mac (label "echo", [zeroKey, rid, le 4 a, le 4 j, le 4 σ, d]) ∧
    ((∃ V, EchoIs D k T ρ rid V σ d ∧ (a, ρ, V) ∈ k.echoes) ∨
      ∃ e ∈ k.procs (ρ.nonces j), e.j = j ∧ e.y.stage = .failed)) ∨
  ∃ input, ∃ (a : Fin c.M) (i : Fin c.N), Spot.dig (label "label", input) ∈ t.read ∧ input.head? = some (ofFn (dig r)) ∧
    z = macAt zeroKey a i (D.u (.dig (label "label", input))) ∧ ((∃ y, (a, y) ∈ k.spoken ∧ y.1 = input) ∨ Struck k input i r)
/-- **No spot was used twice**, and each used spot has its reason. -/
structure Once : Prop where
  clean : ¬ t.twice
  fresh : ∀ s ∈ t.fresh, Took D k t B s
  read : ∀ r z, Spot.hid r z ∈ t.read → Used D k t B.T r z
  fronts : ∀ x, Spot.front x ∈ t.read → cut x = 0 ∨ x ∈ k.asked
  asked : ∀ x ∈ k.asked, Spot.front x ∈ t.read ∧ Never D k t B.T x
  echoes : ∀ a ρ V, (a, ρ, V) ∈ k.echoes → a ∉ c.Ch
/-- One request keeps it, if no bad event occurs. -/
def OnceStep (D : Lot c) (q : Query c) : Prop := ∀ ω k B t v k' B' t', Mirror D ω k t B → Mirror D ω k' t' B' → Stable k k' → Once D k t B →
  Go D.u false (step ω D.zero q (k, B)) t (v, k', B') t' → ¬ t'.bad → Once D k' t' B'
end Refine.GyreHelpedBatch.Play.Hashed
