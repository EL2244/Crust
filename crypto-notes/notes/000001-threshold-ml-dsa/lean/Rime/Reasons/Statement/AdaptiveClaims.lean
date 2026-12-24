import Rime.Proof.AdaptiveClaims
import Rime.Reasons.Statement.AdaptiveReductions
import Rime.Reasons.Statement.Claims
import Rime.Witness.Stock.Rows
/-! # Rime under adaptive corruption with reasons: the claims

The claims are those of Rime.Proof.AdaptiveClaims for the game with reasons. The reductions play the static game with
reasons, and the right sides are those of Rime.Reasons.Statement.Claims, for both notions for the identity keys. The
count of the reductions' own calls is unchanged. Forgets says that an adversary that reads no reason has its chance in
Rime.Model.AdaptiveGame. Stronger says that an adversary of the static game with reasons wins this game at least as
often once it corrupts its set at the start. Met meets the premises in toy worlds with an adversary that wins with a
chance above 0. There is no strong win and no form with numbers. The views on bytes and on both hashes, the
specification's among them (cutStreams), end at right sides on whole streams. Their quantum solvers are named in
Rime.Reasons.Statement.Streams, in rows that claim no program with one call a slot, for the adversary that Trims of
Rime.Reasons.Statement cuts at the cap on moves. -/
open Rime.Bound Rime.Encoding Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Model.Adaptive (Act Guess guesses pairs maskWhole toFull maskFull)
variable {ρ : Row} {W : World ρ.n}

/-- A face of the oracles with its reduction to the static game with reasons. -/
structure View (ρ : Row) (W : World ρ.n) where
  /-- The adversary's face. -/
  face : Face (signer ρ W)
  /-- The face of the static game, in the world of the guess cs. -/
  low : (cs : Guess ρ) → Face (signer ρ (recast W cs))
  /-- The reduction for the guess cs, a corrupt set with the party whose runs are counted. -/
  reduce : Tests → (cs : Guess ρ) → Player face (Output ρ W) → Reasons.Player (low cs) (Option Why) (Output ρ (recast W cs))
  /-- A cap on the calls that the reduction makes to read one point for honest code. -/
  reads : ℕ
  /-- The right side of the static bound. -/
  side : Notion W.identity → (cs : Guess ρ) → PieceSet (setting ρ (recast W cs)) → Fin ρ.n → Choice → Bool →
    Reasons.Player (low cs) (Option Why) (Output ρ (recast W cs)) → Gains → ℕ → ℝ
/-- One random oracle for each use of the hash. -/
def points (ρ : Row) (W : World ρ.n) : View ρ W where
  face := typed _
  low _ := typed _
  reduce x cs A := guess (Φ := typed _) (fun z => call z) x (move cs A)
  reads := 1
  side m cs := onTyped (W := recast W cs) m
section
variable (w : Wire (setting ρ W))
/-- SHAKE256 on byte strings, with whole streams. -/
def strings : View ρ W where
  face := bytes (code w) true
  low cs := bytes (code (Moves.wire cs w)) true
  reduce x cs A := guess (Φ := bytes (code (Moves.wire cs w)) true) (code (Moves.wire cs w)).text x (carry cs A)
  reads := 1
  side m cs U dl y weak B := onBytes (W := recast W cs) m U dl y weak B
/-- Both hashes on byte strings, with whole streams. -/
def streams : View ρ W where
  face := Shake.full (code w)
  low cs := Shake.full (code (Moves.wire cs w))
  reduce x cs A := guess (Φ := Shake.full (code (Moves.wire cs w))) (Shake.text (code (Moves.wire cs w))) x (carry cs A)
  reads := 30
  side m cs U dl y weak B := onFull (W := recast W cs) m U dl y weak B
/-- SHAKE256 on byte strings, where the adversary sees only the bytes that honest code reads. The reduction needs whole
streams, so the static game and its right side are those of strings. -/
def cutStrings : View ρ W :=
  { strings w with face := bytes (code w) false, reduce := fun x cs A => (strings w).reduce x cs (wholeOf (code w) A) }
/-- Both hashes as in Rime.Statement. The reduction needs whole streams, so the static game and its right side are those
of streams. -/
def cutStreams : View ρ W :=
  { streams w with face := both (code w), reduce := fun x cs A => (streams w).reduce x cs (fullOf (code w) A) }
end
/-- A claim on each of the five views. -/
def Views (P : View ρ W → Prop) : Prop :=
  P (points ρ W) ∧ ∀ w, Wired w → P (strings w) ∧ P (cutStrings w) ∧ P (streams w) ∧ P (cutStreams w)
/-- The static win of the reduction for the guess cs, in the game with reasons. -/
def View.static (V : View ρ W) (x : Tests) (k : Model.Counts) (least : Prop) (weak : Bool) (cs : Guess ρ)
    (A : Player V.face (Output ρ W)) : ℝ := Reasons.chance (reasons (recast W cs)) x (V.low cs) k least weak (V.reduce x cs A)
/-- A cap on the reduction's own calls for N moves of the adversary, corruptions among them. -/
def View.own (V : View ρ W) (N : ℕ) : ℕ := V.reads * Keygen.calls (setting ρ W) (Share.work ρ) N

/-- The adaptive win is at most the sum of the static wins of the reductions over the guesses of the corrupt set, with no
other loss. For the weak win c is at most the number of parties. -/
def Guessed : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x c k least weak A, (weak = true → c ≤ ρ.n) →
  chance V.face x c k least weak A ≤ ∑ C ∈ guesses ρ.n c weak, V.static x k least weak (C, W.h) A
/-- The same at c = T, as a factor on the largest static win: the number of sets of T - 1 parties for the weak win, and
the number of sets of fewer than T parties for the released win. -/
def Factor : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x k least A,
  (ρ.t ≤ ρ.n → chance V.face x ρ.t k least true A ≤
    ρ.n.choose (ρ.t - 1) * ⨆ C : {C : Finset (Fin ρ.n) // #C = ρ.t - 1}, V.static x k least true (C, W.h) A) ∧
  chance V.face x ρ.t k least false A ≤
    (∑ f ∈ range ρ.t, ρ.n.choose f : ℕ) * ⨆ C : {C : Finset (Fin ρ.n) // #C < ρ.t}, V.static x k least false (C, W.h) A
/-- The sum over the pairs of a guessed set and a party outside it, whose runs the static game counts. The party is
guessed if least holds, and is h otherwise. For the weak win c is at most the number of parties. -/
def Parties : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x c k least weak A, (weak = true → c ≤ ρ.n) →
  chance V.face x c k least weak A ≤ ∑ cs ∈ pairs W c least weak, V.static x k False weak cs A
/-- The reduction keeps the count N of moves and adds at most own calls, for counted calls and for gains. -/
def Costs : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x cs A N, Sends Sum.isLeft A N →
  Sends Sum.isLeft (V.reduce x cs A) N ∧
  (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (V.reduce x cs A i) (q + V.own N)) ∧
  ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (V.own N)).Bounds Sum.isLeft (V.reduce x cs A)

/-- The bounds for the adversaries and gains that meet P: a sum of static right sides over these pairs at c = T, at gains
that count the reduction's calls too. -/
def Each (P : Premise) : Prop :=
  ∀ ρ ∈ allowed, ∀ W : World ρ.n, Views fun V : View ρ W => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) least weak (y : Choice)
    (v : Gains) N A (U : ∀ cs, PieceSet (setting ρ (recast W cs))) (dl : Guess ρ → Fin ρ.n), m.Ok → y.Ok → x.Ok ρ → k.Under W →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (U cs) (dl cs)) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    chance V.face x ρ.t k least weak A ≤
      ∑ cs ∈ pairs W ρ.t least weak, V.side m cs (U cs) (dl cs) y weak (V.reduce x cs A) (v.under id (V.own N)) N
/-- The adversary that stops with the output d in place of an oracle call past the qH-th. -/
def capped {Φ : Face (signer ρ W)} (k : Model.Counts) (d : Output ρ W) (A : Player Φ (Output ρ W)) : Player Φ (Output ρ W) :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
/-- The win with the count qH of the adversary's oracle calls. -/
def Printed : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Views fun V : View ρ W => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) least weak
    (y : Choice) N A d (U : ∀ cs, PieceSet (setting ρ (recast W cs))) (dl : Guess ρ → Fin ρ.n), m.Ok → y.Ok → x.Ok ρ → k.Under W →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (U cs) (dl cs)) → Sends Sum.isLeft A N →
    printed V.face x ρ.t k least weak A ≤ ∑ cs ∈ pairs W ρ.t least weak,
      V.side m cs (U cs) (dl cs) y weak (V.reduce x cs (capped k d A)) ((Gains.counted k.qH).under id (V.own N)) N

/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x c k least weak o,
  ∃ (z : V.face.Z) (m : V.face.V z → V.face.Rep o),
    ∀ s, (game V.face x c k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
/-- A quantum adversary of this game. Under Caps it calls the oracles in superposition, and its moves, corruptions and
their replies are classical. -/
abbrev QuantumAdversary (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Adaptive.Act ρ W) (Replies Φ) (Output ρ W)
/-- The form of Rime.Model.Adaptive.Lifted, for the reduction with reasons: pre, then F's tree under a host that is
pointwise on oracle calls, with F's registers, first vector, acts, slots and layers, and at most own N more classical
calls for N moves. This cap holds on all branches if the cap on moves does, and on the branches that can happen if the
cap on moves holds on these. -/
def Lifted (V : View ρ W) (e : ∀ cs, V.face.O → (V.low cs).O) (back : ∀ cs z, (V.low cs).Rep (e cs z) → V.face.Rep z) : Prop :=
  ∀ x cs, ∃ (σ : Type) (pre : Keys ρ (recast W cs) → Below (V.low cs) (Keys ρ W × σ))
    (host : (y : V.face.O ⊕ Adaptive.Act ρ W) → σ → Below (V.low cs) (Replies V.face y × σ))
    (fin : Output ρ W → σ → Below (V.low cs) (Output ρ (recast W cs))),
  (∀ A vk, V.reduce x cs A vk = pre vk >>= fun z => (A z.1).serve host z.2 >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : QuantumAdversary V.face) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : Reasons.QuantumAdversary (V.low cs) (Option Why) :=
      ⟨F.S, F.start, fun vk => _root_.Quantum.after (pre vk) fun z => Hosted.tree host fin (F.tree z.1) z.2⟩
    F'.shadow = V.reduce x cs F.shadow ∧ F'.Meets (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 ∧
    (∀ N, Sends Sum.isLeft F.shadow N → ∀ i, (F'.tree i).Live Sum.isLeft F.start (h + V.own N)) ∧
    ∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N →
      Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ F'.Caps Sum.isLeft 1 q d (h + V.own N) ∧
      ∀ enc enc', (∀ z r, enc' (.inl (e cs z)) r = enc (.inl z) (back cs z r)) →
        F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + V.own N)
/-- The reduction of each of the five views lifts to quantum adversaries. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n),
  Lifted (points ρ W) (fun cs => Moves.mvOra cs) (fun cs => Moves.backOra cs) ∧ ∀ w : Wire (setting ρ W),
    Lifted (strings w) (fun _ z => z) (fun _ _ r => r) ∧ Lifted (cutStrings w) (fun _ z => z) (fun _ => maskWhole (code w)) ∧
    Lifted (streams w) (fun _ z => z) (fun _ _ r => r) ∧ Lifted (cutStreams w) (fun _ => toFull) (fun _ => maskFull (code w))

/-- On a steady face, an adversary that reads no reason has its chance in Rime.Model.AdaptiveGame. -/
def Forgets : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) x c k least weak A, Φ.Steady →
  chance Φ x c k least weak (forget A) = Model.Adaptive.chance Φ x c k least weak A ∧
  printed Φ x c k least weak (forget A) = Model.Adaptive.printed Φ x c k least weak A
/-- On a steady face, an adversary of the static game with reasons wins this game at least as often under seize, if its
corrupt set has fewer than c parties. -/
def Stronger : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) x c k least weak B, Φ.Steady → #W.C < c →
  Reasons.chance (reasons W) x Φ k least weak B ≤ chance Φ x c k least weak (seize B)
/-- For each row, set C of fewer than T parties and party h outside it, some world meets the premises together with a
quantum adversary that wins with a chance above 0, for the hedged notion at δ = 0. The proof takes toy primitives. No
clause asks that the adversary corrupt a party, read a reason or call an oracle. -/
def Met : Prop := (∃ y : Choice, y.Ok) ∧ ∀ ρ ∈ liveRows, (∃ x : Tests, x.Ok ρ) ∧
  ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ (W : World ρ.n) (k : Model.Counts), W.C = C ∧ W.h = h ∧ k.Under W ∧
    (∃ d, (Notion.hedged 0 d : Notion W.identity).Ok) ∧ (∃ w : Wire (setting ρ W), Wired w) ∧
    (∀ least weak, ∃ (U : ∀ cs, PieceSet (setting ρ (recast W cs))) (dl : Guess ρ → Fin ρ.n),
      ∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (U cs) (dl cs)) ∧
    Readers fun (Φ : Face (signer ρ W)) _ _ => ∀ x least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
      Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < chance Φ x ρ.t k least weak F.shadow ∧ 0 < printed Φ x ρ.t k least weak F.shadow
/-- All claims of this file. -/
def Claims : Prop := Guessed ∧ Factor ∧ Parties ∧ Costs ∧ Three Each ∧ Printed ∧ Host ∧ Lifts ∧ Forgets ∧ Stronger ∧ Met
end Rime.Reasons.Adaptive
