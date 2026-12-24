import Stateless.Steps.Proof.Realizes.Lock.State
/-! # Two runs in step: what a reply leaves behind

A *record* keeps one reply of steps 1 to 5 that an honest party gave at a view, in both games. `Base` and `Own` say what one game's half
of a record means: its views, streams and messages are those that the tables fix, and its shares, proofs and checks are the honest ones. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64 FinalPair encodeTag)
open Nunatak.Engine.Check.Field (pair₁ pair₂)
open Stateless.Sessions (Index Item Poly Tag Pieces Book label itemTags)

variable {P : Setup}
/-- The plain messages of a session, by round, sender and receiver. -/
abbrev Msgs (P : Setup) := ℕ → Place → Place → Body P
/-- What differs between the two games: the pieces, the rounding that goes on, the host of the second kind of operations, the
dealer's tags, and the reply at step 5 when it is given. -/
structure Game (P : Setup) (Memo τ : Type) where
  (F : Pieces) (settle : Memo → Rounded → Rounded) (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ))
  (tagsOf : Dig → Party → Party → Item → Poly → Tag) (um : Sess → Bytes → Place → B64 → Tops → P.F.E → Tops × P.F.E × Memo)
/-- One game's half of a record: the party's state before the delivery, the plain messages that it took, its reply, its state after,
and all plain messages on its links so far. -/
structure Half (P : Setup) (Memo : Type) where
  (prev : Run P Memo) (inbox : Place → Option (Payload P)) (said : Said P) (z : Run P Memo) (msg : Msgs P)
/-- The body of a message of steps 1 to 5. -/
def bodyOf : Option (Payload P) → Body P | some (.sealed b) => b | _ => 0
/-- The messages after reply `n` of place `y`, with those that it took and sent. -/
def extend (s : Sess) (old : Msgs P) (n : ℕ) (y : Place) (inbox out : Place → Option (Payload P)) : Msgs P := fun m x x' =>
  if m = n ∧ x = y then shape s n y x' (bodyOf (out x')) else if m + 1 = n ∧ x' = y then bodyOf (inbox x) else old m x x'
/-- The dealt halves of round `m`. -/
def dealtAt (s : Sess) (m : ℕ) (h : Fin 64 → Fin 1536 → List Nunatak.Adder.Bit) : Planes :=
  fun k i w => if s.Uses k i ∧ s.C.dealtIn m w then (h k i).getD w 0 else 0
/-- The slot `h` is the hash of the message `o`. -/
def SlotIs (T : Table P) (o : Option (Wire P)) (h : Option B64) : Prop :=
  match o with | some w => ∃ v, T (.pub (.slot w)) = some v ∧ h = some v | none => h = none

namespace Fix
variable (X : Fix P)
/-- What the game of sessions shows at step 5. -/
def shown (s : Sess) (mu : Bytes) : Shown := match s.kind with
  | .nonces => (fun i k => if hk : (k : ℕ) < 5 * 256 then
      if (s.S.items i.1).isSome then ((X.values mu).g i.1 ⟨k, hk⟩).val else 0 else 0, 0)
  | .attempts => (fun i k => if s.S.Lists i then ((X.values mu).w1 i k).val else 0, fun i => if s.S.Lists i then
      if X.J = s.S.E₁ then itemTags (X.κ' X.J s.S.E₂) (label mu) i (X.xi (label mu) s.S.E₂ i)
      else if X.J = s.S.E₂ then itemTags (X.κ' X.J s.S.E₁) (label mu) i (X.xi (label mu) s.S.E₁ i) else 0 else 0)
/-- The real game. -/
def one : Game P Unit Unit := ⟨X.F, fun _ o => o, X.realHost, fun l p W i => X.real (.tags l p W i), fun _ _ _ _ η t => (η, t, ())⟩
/-- The simulator's game. -/
def two : Game P Shown Book := ⟨blank X.J X.n, fun m _ => m.1, X.simHost, fun l p W i => if p = X.J then X.gave l W i else 0,
  fun s mu y V η t => if s.party (across y) = X.J then
    let η' := η + shiftTo X.A X.J X.n ⟨y, s, label mu, X.g (label mu), 0⟩ (X.shown s mu).1
    (η', P.mac (X.held (.etaKey (s.party y) V)) η', X.shown s mu) else (η, t, X.shown s mu)⟩
/-- `J` holds the key of the link between two places. -/
def Holds (s : Sess) (x y : Place) : Prop := (KeyName.pair s(s.party x, s.party y)).HeldBy X.J
/-- The stream of seed `j` at each view. -/
def strm (S : B64 → Option Planes) (j : Party) (views : ℕ → B64) (m : ℕ) : Planes :=
  if j = X.J then (S (views m)).getD 0 else X.held (.adder j (views m))
/-- The streams of seed `j` up to round `n` are drawn. -/
def Drawn (S : B64 → Option Planes) (j : Party) (views : ℕ → B64) (n : ℕ) : Prop := j = X.J → ∀ m ≤ n, S (views m) ≠ none
/-- The halves of the evaluator in place `x` as the dealer's steps give them, on the streams up to round `n`. -/
def canon (F : Pieces) (S : B64 → Option Planes) (s : Sess) (l : Dig) (views : ℕ → B64) (n : ℕ) (x : Place) :=
  if x = 1 then half₁ F X.A s l (upTo n (X.strm S s.S.E₂ views))
  else dealt₂ F X.A s l (upTo n (X.strm S s.S.E₂ views)) (upTo n (X.strm S s.S.E₁ views))
/-- The number `r`, on the true roundings. -/
def r (F : Pieces) (s : Sess) (l : Dig) := publicPart X.A s l F (X.g l)
/-- The link from `x` to `y` carried `b` in round `m`. -/
def Car (σ : St P) (s : Sess) (views : ℕ → B64) (slots : ℕ → Slots) (m : ℕ) (x y : Place) (b : Body P) : Prop :=
  if X.Holds s x y then Wired X.held σ.T s views slots m x y b
  else ∃ b₀, σ.kept.chan (s.party x, s.party y, views m) = some b₀ ∧ b = shape s m x y b₀
/-- The message `w` from `y` to `x` in round `n` encrypts `b`. -/
def Sent (σ : St P) (s : Sess) (V : B64) (n : ℕ) (y x : Place) (b : Body P) (w : Option (Wire P)) : Prop :=
  ∃ c t, w = some (.sealed c, t) ∧ if X.Holds s y x then c = shape s n y x (b + X.held (.pad (s.party y) (s.party x) V))
    else σ.kept.chan (s.party y, s.party x, V) = some b ∧ ∃ u, σ.T (.u (s.party y) (s.party x) V) = some u ∧ c = shape s n y x u
/-- The levels of an honest proof are 0 past their counts, and the proof is kept, unless `J` holds both of its keys. -/
def Proved (σ : St P) (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) (ms : Levels P) (c : Coins P) : Prop :=
  (∀ (j : Fin 5) (p : Fin 128), Nunatak.Engine.Check.count T₁.1.sum j ≤ p → ms j p = 0) ∧ (∀ j x, c.2 j ≠ P.F.nd x) ∧
  (¬ (k₁.HeldBy X.J ∧ k₂.HeldBy X.J) → ∃ pair, σ.kept.prf VP = some ⟨k₁, k₂, V₀, T₁, T₂, ms, c, pair⟩)
/-- `VP` is the view of an evaluator's proof on the shares `sh`. -/
def Viewed (σ : St P) (y : Place) (V V₀ : B64) (k : KeyName) (sh : Planes) (VP : B64) : Prop :=
  if k.HeldBy X.J then σ.T (.pub (.prover y V (some (X.held (.salt k V₀), sh)))) = some VP
  else σ.T (.vp y V) = some VP ∧ σ.log.names (.inl (y, V)) = some (k, V₀) ∧ σ.kept.prov (y, V) = some sh
/-- The pair of a first verifier under a key that `J` holds. -/
def Firsted (T : Table P) (k : KeyName) (VP : B64) (c : Coins P) (T₁ : Side) (p : FinalPair P.F) : Prop :=
  ∃ w, T (.pub (.weights VP c.1)) = some w ∧ p = pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 (weightSeq w) (X.held (.proofOne k VP)) c.2
/-- The pair and the coins of a second verifier under a key that `J` holds. -/
def Seconded (T : Table P) (k : KeyName) (V₀ VP : B64) (ms : Levels P) (T₂ : Side) (p : FinalPair P.F) (c : Coins P) : Prop :=
  ∃ hs w, Chain T (X.held (.salt k V₀)) VP hs w ms c.2 5 ∧ c.1 = hs 0 ∧
    p = pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 (weightSeq w) ms (X.held (.proofTwo k VP)) c.2

variable {Memo τ : Type} (G : Game P Memo τ) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ)
/-- The views and streams of a party after the draws of round `n`. -/
structure Drew (slots : ℕ → Slots) (z : Run P Memo) : Prop where
  hist : Hist σ.T s (label mu) z.views slots n
  stA : y ≠ 2 → X.Drawn σ.2.S s.S.E₂ z.views (min n (s.C.E + 1)) ∧ z.stA = upTo (min n (s.C.E + 1)) (X.strm σ.2.S s.S.E₂ z.views)
  stB : y ≠ 1 → X.Drawn σ.2.S s.S.E₁ z.views (min n (s.C.E + 1)) ∧ z.stB = upTo (min n (s.C.E + 1)) (X.strm σ.2.S s.S.E₁ z.views)
/-- The views, streams and links of a record. -/
structure Base (slots : ℕ → Slots) (h : Half P Memo) : Prop where
  drew : X.Drew σ s mu y n slots h.z
  took : ∀ m < n, ∀ x, s.Due m x y → X.Car σ s h.z.views slots m x y (h.msg m x y)
  gave : ∀ m < n, ∀ x, s.Due m y x → X.Car σ s h.z.views slots m y x (h.msg m y x)
  out : ∀ x, if s.Due n y x then ∃ b, h.said.out x = some (.sealed b) ∧ h.msg n y x = shape s n y x b ∧
      X.Sent σ s (h.z.views n) n y x b (h.z.sent x) else h.said.out x = none ∧ h.z.sent x = none
  quiet : h.said.facts = [] ∧ h.said.sig = fun _ => none
/-- The shares, proofs and checks of a record, on its state `z` and its messages. -/
structure Own (z : Run P Memo) (msg : Msgs P) : Prop where
  got : y = 2 → z.got = ∑ m ∈ range (min n (s.C.E + 1)), (msg m 0 2).1
  theirs : y ≠ 0 → z.theirs = ∑ m ∈ Ico 1 (min n (s.C.E + 2)), (msg m (across y) y).1
  mine : y ≠ 0 → z.mine = ∑ m ∈ Icc 1 (min n (s.C.E + 1)), (msg m y (across y)).1
  shares : y ≠ 0 → ∀ m ∈ Icc 1 (min n (s.C.E + 1)), (msg m y (across y)).1 =
    sharesAt s y m (halfE G.F X.A s (label mu) y z) (X.r G.F s (label mu)) (z.mine + z.theirs)
  dealt : y = 0 → ∀ m ≤ min n s.C.E, (msg m 0 2).1 = dealtAt s m (halfD G.F X.A s (label mu) z 2)
  /-- The dealer's proof, MACs and tags. -/
  proveD : y = 0 → n = s.C.E + 1 → ∃ VD ms c, σ.T (.pub (.prover 0 (z.views n) none)) = some VD ∧
    X.Proved σ (.seed s.S.E₂) (.seed s.S.E₁) (z.views 0) VD (dealerSide s true (halfD G.F X.A s (label mu) z 1))
      (dealerSide s false (halfD G.F X.A s (label mu) z 2)) ms c ∧ ∀ x ≠ 0, ∃ mac,
      msg n 0 x = shape s n 0 x (0, ms, c, 0, 0, mac, fun k p => encodeTag ((if s.kind = .attempts ∧ (k : ℕ) < s.list.length then
        G.tagsOf (label mu) (s.party x) (s.party (across x)) (s.item k) else 0) p)) ∧
      if s.party x = X.J then σ.log.etas (z.views n) = some (topsOf s (halfD G.F X.A s (label mu) z x))
      else mac = P.mac (X.held (.etaKey (s.party x) (z.views n))) (topsOf s (halfD G.F X.A s (label mu) z x))
  /-- An evaluator's proof. -/
  proveE : y ≠ 0 → n = s.C.E + 1 → ∃ sh VP ms c, X.Viewed σ y (z.views n) (z.views 0) (pairKey s) sh VP ∧
    X.Proved σ (.seed (s.party (across y))) (pairKey s) (z.views 0) VP (openerSide₁ s (halfE G.F X.A s (label mu) y z))
      (openerSide₂ s y (X.r G.F s (label mu)) (z.mine + z.theirs) z.mine) ms c ∧
    msg n y (across y) = (sh, ms, 0) ∧ msg n y 0 = (0, 0, c, VP, 0)
  /-- The dealer's verdicts. -/
  verdicts : y = 0 → n = s.C.E + 2 → ∀ x ≠ 0, let b := msg (s.C.E + 1) x 0
    ∃ h p, σ.T (.pub (.verdict b.2.2.2.1 b.2.2.1)) = some h ∧ msg n 0 (across x) = (0, 0, 0, h, p, 0, 0) ∧ (s.party x = X.J →
      X.Firsted σ.T (.seed (s.party (across x))) b.2.2.2.1 b.2.2.1 (openerSide₁ s (halfD G.F X.A s (label mu) z x)) p)
  /-- An evaluator's check of the other's proof. -/
  checkO : y ≠ 0 → s.C.E + 2 ≤ n → let b := msg (s.C.E + 1) (across y) y
    ∃ VP c, σ.T (.pub (.verdict VP c)) = some z.hashO ∧ (s.party (across y) = X.J →
      X.Viewed σ (across y) (z.views (s.C.E + 1)) (z.views 0) (pairKey s) b.1 VP ∧ X.Seconded σ.T (pairKey s) (z.views 0) VP b.2.1
        (openerSide₂ s (across y) (X.r G.F s (label mu)) (z.mine + z.theirs) z.theirs) z.pairO c)
  /-- An evaluator's check of the dealer's proof. -/
  checkD : y ≠ 0 → s.C.E + 2 ≤ n → let d := msg (s.C.E + 1) 0 y
    ∃ VD c, σ.T (.pub (.prover 0 (z.views (s.C.E + 1)) none)) = some VD ∧ σ.T (.pub (.used c)) = some z.hashD ∧ (s.S.D = X.J →
      if y = 1 then X.Firsted σ.T (.seed s.S.E₂) VD c (dealerSide s true (halfE G.F X.A s (label mu) y z)) z.pairD
      else X.Seconded σ.T (.seed s.S.E₁) (z.views 0) VD d.2.1 (dealerSide s false (halfE G.F X.A s (label mu) y z)) z.pairD c)
  told : y ≠ 0 → n = s.C.E + 2 → msg n y (across y) = (0, 0, 0, z.hashD, z.pairD, 0, 0)
  /-- What an honest dealer gave: the MAC on the evaluator's masks, its tags, and the MAC on the masks of `J`. -/
  fromD : y ≠ 0 → s.C.E + 2 ≤ n → s.S.D ≠ X.J → let h := X.canon G.F σ.2.S s (label mu) z.views (s.C.E + 1)
    z.macD = P.mac (X.held (.etaKey (s.party y) (z.views (s.C.E + 1)))) (topsOf s (h y)) ∧
    (s.kind = .attempts → ∀ i ∈ s.list, z.tags i = G.tagsOf (label mu) (s.party y) (s.party (across y)) i) ∧
    (s.party (across y) = X.J → σ.log.etas (z.views (s.C.E + 1)) = some (topsOf s (h (across y))))
  /-- After both verdicts, the halves and the opened values are those of a run that follows the steps. -/
  truth : y ≠ 0 → n = s.C.E + 3 → let h := X.canon G.F σ.2.S s (label mu) z.views (s.C.E + 1)
    ∀ k i, s.Uses k i → halfE G.F X.A s (label mu) y z k i = h y k i ∧ ∀ j < s.C.opens.length,
      (z.mine + z.theirs).at k i j = s.C.opened (h 1 k i) (h 2 k i) (X.r G.F s (label mu) k i) (s.C.E + 1) j
  unmasked : y ≠ 0 → n = s.C.E + 3 →
    let u := G.um s mu y (z.views (s.C.E + 1)) (topsOf s (halfE G.F X.A s (label mu) y z)) z.macD
    z.memo = some u.2.2 ∧ msg n y (across y) = (planesOf u.1, 0, 0, 0, 0, u.2.1, 0)
end Fix
end Stateless.Steps.Ops
