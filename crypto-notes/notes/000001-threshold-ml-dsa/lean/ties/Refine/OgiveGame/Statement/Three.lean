import Refine.OgiveGame.Statement.Keepers
import Common.Hops.Proof.Eval
/-! # Three signers: the game on the text, the reduction and the claims -/
noncomputable section
namespace Refine.Ogive.Play.Three
open Classical Finset Function Common
open Common.Hop (eval)
open Rust (le)
open _root_.Ogive (Ora Hash Key Counts Forgery hashes)
open _root_.Ogive.Three (Seats Named State Tables answer vector game)
abbrev Setup := Play.Setup .three
variable {Y : Setup}
/-- The model's pools in the making, and its moves. -/
abbrev Makings (Y : Setup) := Hash → Option (Ogive.Three.Making Y.Γ)
abbrev Model (Y : Setup) := Ogive.Three.Move Y.Γ

/-! ## The game -/
/-- Deal, Pool and Toss are the model's ideal moves. Keep hands a tossed pool to the keeper of a party. -/
inductive Move (Y : Setup)
  | deal (rest : Y.Party → Pair) | pool (S : Seats Y.Γ) (J J' : ℕ) | toss (pid : Hash) (named : Named Y.Γ) | keep (i : Y.Party) (pid : Hash)
  | send (i : Y.Party) (x : Request)
abbrev Move.Reply : Move Y → Type
  | deal _ => Option (Vec 6 Fq) | pool .. | toss .. => Option Hash | keep .. => Unit | send .. => Option Bytes
abbrev Reply (Y : Setup) : Ora .three Y.Γ ⊕ Move Y → Type := Two Ora.Reply Move.Reply
abbrev Player (Y : Setup) := Rho × Mat → Prog (Ora .three Y.Γ ⊕ Move Y) (Reply Y) Forgery
/-- A new keeper for each party, on the key with the vector t and the pieces s. -/
def keepers (a : Rho × Mat) (t : Vec 6 Fq) (s : Y.Party → Pair) (i : Y.Party) : Keeper :=
  .new (signer (Y.group a t) i fun U => ∑ v ∈ univ.filter fun v : Y.Party => single (v.val + 1) = U, s v)
/-- The pool that the party at place p keeps, with the fields of Making.pool. -/
def pooled (pid toss : Hash) (S : Seats Y.Γ) (p : Fin 3) (J : ℕ) (links : List Link) (shares : List Pair) (common : Bytes) (kits : List Kit) : Pool :=
  ⟨Y.gid, S p + 1, bits pid, seats S, Y.τ.places (seats S), p, bits toss, links, shares, J, 0, common, kits, 0, none, zeros 32⟩
/-- Kit n of the ideal pool, for the led and the held group of place p. -/
def kit (g : Y.Tables) (pid : Hash) (S : Seats Y.Γ) (x : Named Y.Γ) (p : Fin 3) (n : ℕ) : Kit :=
  let mask (e : Fin 3) := (eval g (Ogive.Three.mask pid S x n e)).val
  let piece (e : Fin 3) := wordOf Y.ρ.G fun v => eval g (Ogive.Three.piece pid S x n e) v = 1
  ⟨(mask p, mask (p + 2)), (piece p, piece (p + 2))⟩
/-- Keep, for a tossed pool whose set holds the honest party i. make gives the pool from toss, set, place, counts and named values. -/
def keeping (making : Makings Y) (i : Y.Party) (pid : Hash) (make : Hash → Seats Y.Γ → Fin 3 → ℕ → ℕ → Named Y.Γ → Pool) :
    Option Pool := match making pid with
  | some ⟨S, J, J', some (toss, named)⟩ => if h : i ≠ Y.Γ.u ∧ ∃ p, S p = i then some (make toss S h.2.choose J J' named) else none
  | _ => none
/-- The model's state for its ideal moves, the keepers of the text, and the Lists with a reply. -/
structure Hosted (Y : Setup) where (σ : State Y.Γ) (keepers : Y.Party → Keeper) (log : List (Y.Party × Replied))
variable (K : Calls Y) (g : Y.Tables) (a : Rho × Mat) (x : Option Pair)
/-- The host, for the seed and matrix a and the hidden piece x. -/
def host : (y : Ora .three Y.Γ ⊕ Move Y) → Hosted Y → PMF (Reply Y y × Hosted Y)
  | .inl z, s => .pure (eval g z.answer, s)
  | .inr (.deal rest), s => (fixed g (answer a x (.deal rest) s.σ)).map fun r => let all := update rest Y.u (x.getD 0)
      (r.1, { s with σ := r.2, keepers := if s.σ.dealt then s.keepers else keepers a (vector a.2 all) all })
  | .inr (.pool S J J'), s => (fixed g (answer a x (.pool S J J') s.σ)).map fun r => (r.1, { s with σ := r.2 })
  | .inr (.toss pid named), s => (fixed g (answer a x (.toss pid named) s.σ)).map fun r => (r.1, { s with σ := r.2 })
  | .inr (.keep i pid), s => let k := s.keepers i; let φ := K.φ g 0
      let made := keeping s.σ.making i pid fun toss S p J J' named => pooled pid toss S p J
        [k.s.link φ (S (p + 1) + 1) (bits pid), k.s.link φ (S (p + 2) + 1) (bits pid)]
        [k.s.triple (seats S) (S (p + 2) + 1), k.s.triple (seats S) (S (p + 1) + 1)] (k.s.common φ (bits pid) (seats S))
        (upTo J' (kit g pid S named p))
      .pure ((), made.elim s fun P => { s with keepers := update s.keepers i (k.keep P).1 })
  | .inr (.send i r), s => .pure <| if i = Y.u then (none, s) else
      let y := @Request.run (shake g) (K.φ g) (s.keepers i) r
      (y.1, { s with keepers := update s.keepers i y.2, log := (r.answered y).map (i, ·) ++ s.log })
variable (G : Goal) (A : Player Y)
/-- The chance of a win on the table g. -/
def wins : ENNReal := (do
  let a ← unif (Rho × Mat); let x ← Y.Γ.D.piece
  let r ← lawWith (host K g a x) (A a) ⟨.start, keepers a 0 0, []⟩
  pure (∃ s ∈ r.2.σ.key, Wins G g (.of a (vector a.2 s)) r.2.log r.1) : PMF Prop) True
def chance : ℝ := mean (wins K · G A)

/-! ## The reduction -/
abbrev Under (Y : Setup) := Below Y (Ogive.Three.Move.Reply (Γ := Y.Γ))
def move (m : Model Y) : Under Y m.Reply := send m
def wire (i : Y.Party) : Wire Y (Ogive.Three.Move.Reply (Γ := Y.Γ)) where
  commit pid b c := Option.map (fun r => (r.1, r.2, none)) <$> move (.commit i pid b c)
  «open» pid b c cm sum _ := move (.open i pid b c cm sum)
  take pid b c sd := move (.take i pid b c sd)
  list d r p := do
    let _ ← move (.score i d (.release 0 0))
    Option.map (fun h => bits (h (.ofNat 3 p)) ++ bits (h (.ofNat 3 p + 2))) <$> move (.list i r)
/-- The reply to Score on s places. -/
def scoreBytes (s : ℕ) (y : Counts Y.Γ × Counts Y.Γ × Tables Y.Γ) : Bytes :=
  bitString ((first s y.1).flatMap (lowBits Y.ρ.bits ·.val) ++ (first s y.2.1).flatMap (lowBits Y.ρ.bits ·.val) ++
    (first s id).flatMap fun k : Fin 64 => (upTo Y.ρ.G (y.2.2.1 k ·) ++ [y.2.2.2 k]).flatMap fun w => lowBits (s - k) (wordNat w >>> k.val))
/-- Score, Release and Reclaim, on the notes N of party i. -/
def after (t : Vec 6 Fq) (i : Y.Party) (N : Keeper) : Request → Under Y (Option Bytes × Keeper)
  | .score b => onPass (N.onList b fun N l => do
      let q ← N.pool l.pool
      need (l.last ≠ .released) .refused
      let r ← must .malformed <| anyOf fun r => Asks 0 l.stage.places.length r (b.drop 16) ∧ (r matches .first .. ↔ l.last = .listed)
      pure (N, l, q, r)) fun N (l, q, r) => onReply N (move (.score i (hashOf l.d1) r)) fun y => do
    let coin := if l.last = .listed then b.drop 19 else l.coin; let n := num b 16 1
    let places ← found a.2 t l ((anyOf (joined · = coin)).getD 0) n
    pure (scoreBytes places.length y, { N with
      pools := N.pools.set q { N.pools[q]! with counter := num b 17 2 + places.length }
      lists := N.lists ++ [{ l with last := .tested, coin := coin, done := l.done + n, stage := noted places 0 }] })
  | .release b => onPass (N.onList b fun N l => do
      let q ← N.pool l.pool
      let r ← must .malformed <| anyOf fun r : ℕ × Counts Y.Γ => Asks 1 l.stage.places.length (.release r.1 r.2) (b.drop 16)
      pure (N, l, q, r)) fun N (l, q, n, told) => onReply N (move (.release i (hashOf l.d1) n told)) fun (z, keys) =>
    pure (pack 20 (vals z) ++ (partners .three N.pools[q]!.p).flatMap (bits <| keys <| .ofNat 3 ·),
      { N with lists := N.lists ++ [{ l with last := .released, stage := noted [] l.stage.places[n - 1]! }] })
  | .reclaim b => onPass (N.onList b fun N l => do pure (N, l, ← must .malformed (anyOf fun v : Key => b.drop 16 = bits v)))
      fun N (l, v) => onReply N (move (.reclaim i (hashOf l.d1) v)) fun _ =>
        pure ([], { N with free := N.free ++ l.attempts.drop (l.stage.called + 1) })
  | .flags b | .call b => foreign N b
  | _ => pure (none, N)
/-- Whether Deal was asked, the vector t, the pools in the making and the noted keepers. -/
structure Notes (Y : Setup) where (dealt : Bool) (t : Vec 6 Fq) (making : Makings Y) (keepers : Y.Party → Keeper)
def front : (y : Ora .three Y.Γ ⊕ Move Y) → Notes Y → Under Y (Reply Y y × Notes Y)
  | .inl z, n => (·, n) <$> call (R := Two Ora.Reply Ogive.Three.Move.Reply) (.inl z)
  | .inr (.deal rest), n => (fun r => let t := r.getD 0 + vector a.2 (update rest Y.u 0)
      (r, if n.dealt then n else { n with dealt := true, t := t, keepers := keepers a t 0 })) <$> move (.deal rest)
  | .inr (.pool S J J'), n => (fun r => (r, r.elim n fun pid =>
      { n with making := update n.making pid (n.making pid <|> some ⟨S, J, J', none⟩) })) <$> move (.pool S J J')
  | .inr (.toss pid named), n => (fun r => (r, r.elim n fun toss =>
      { n with making := update n.making pid ((n.making pid).map ({ · with tossed := some (toss, named) })) })) <$> move (.toss pid named)
  | .inr (.keep i pid), n =>
    (keeping n.making i pid fun toss S p J J' _ => pooled pid toss S p J [] [] [] (.replicate J' default)).elim (pure ((), n)) fun P =>
      let y := (n.keepers i).keep P
      if y.2.isOk then (·, { n with keepers := update n.keepers i y.1 }) <$> move (.keep i pid) else pure ((), n)
  | .inr (.send i r), n => if i = Y.u then pure (none, n) else
      (fun y => (y.1, { n with keepers := update n.keepers i y.2 })) <$>
        shared (wire i) (.of a n.t) (n.keepers i) (after a n.t i (n.keepers i)) r
/-- The reduction runs the adversary once, behind the front. -/
def toModel : Ogive.Three.Adversary Y.Γ := fun a =>
  Prod.fst <$> (A a).serve (front a) ⟨false, 0, fun _ => none, keepers a 0 0⟩

/-! ## The claims -/
/-- The adversary makes at most q calls of oracles and M moves. -/
def Counted (q M : ℕ) : Prop := ∀ a, Law.Calls Sum.isLeft (A a) q ∧ Law.Calls Sum.isRight (A a) M
/-- **The text forges no more often than the model behind the front,** for both wins, on each table and in the mean. The front adds at most 2^13 calls of
oracles and one move to a move. -/
def Carried : Prop := ∀ (Y : Setup) (K : Calls Y) (G : Goal) (A : Player Y), Y.Fit →
  (∀ g, Drawn g → wins K g G A ≤ fixed g ((game G.model).play (toModel A)) true) ∧ chance K G A ≤ (game G.model).chance (toModel A) ∧
  ∀ q M, Counted A q M → _root_.Ogive.Counted (toModel A) (q + 2 ^ 13 * M) (2 * M)
open _root_.Ogive.Three in
/-- **The bound of Theorem 1 of proofs/ogive.md in numbers holds for the text,** on typed tables and for both wins. The row is one of the model's lines. Take at most
2^70 attempts, and let the advantages against MLWE and SelfTargetMSIS sum to at most a level x of 2^-204 or more. On Gaussian pieces MLWE is not the instance of
ML-DSA-65. Q is q + 24,576 M + 8,192, the floor is about 2^-125 at 2^70 attempts, and a reduction may make 2^24 calls for an attempt. -/
def Secure : Prop := ∀ (Y : Setup) (K : Calls Y) (G : Goal) (A : Player Y), Y.Fit → Y.Qa ≤ 2 ^ 70 → ∃ r ∈ Ogive.Three.rows, r.ρ = model Y.ρ ∧ r.N = Y.N ∧
  ∀ q M, Counted A q M → ∀ x : ℝ, 1 / 2 ^ 204 ≤ x → let B := Ogive.Three.front (toModel A); let Q := hashes (q + 2 ^ 13 * M) (2 * M)
    (keyTerm B + targetTerm B ≤ x → chance K G A ≤ frontTerm Q + (Y.Qa / 2 ^ 195 + 1 / 2 ^ 218) + 2 ^ (r.lost / 100 : ℝ) * x) ∧
    ∀ a t, Law.Calls (fun _ => true) (Ogive.Core.toKey B a t) (Q + 2 ^ 24 * Y.Qa + 8) ∧
      Law.Calls (fun _ => true) (Ogive.Core.toTarget B a t) (Q + 2 ^ 24 * Y.Qa + 8)
end Refine.Ogive.Play.Three
