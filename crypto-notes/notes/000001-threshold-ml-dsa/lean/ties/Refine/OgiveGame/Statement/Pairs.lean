import Refine.OgiveGame.Statement.Keepers
import Common.Hops.Proof.Eval
/-! # Two pairs: the game on the text, the reduction and the claims -/
noncomputable section
namespace Refine.Ogive.Play.Pairs
open Classical Finset Function Common
open Common.Hop (eval)
open Rust (le)
open _root_.Ogive (Ora Hash Key Salt Seated Forgery H hashes)
open _root_.Ogive.Pairs (Seats Tossed State answer vector block game)
variable {slots : Bool}
abbrev Setup (slots : Bool) := Play.Setup (.pairs slots)
variable {Y : Setup slots}
abbrev Model (Y : Setup slots) := Ogive.Pairs.Move slots Y.Γ

/-! ## The game -/
/-- Deal is the model's ideal move. Toss starts a pool at a party, and Join ends the run with the number h. -/
inductive Move (Y : Setup slots)
  | deal (rest : Pair) | toss (i : Y.Party) (b : Bytes) | join (h : ℕ) (b : Bytes) | send (i : Y.Party) (x : Request)
abbrev Move.Reply : Move Y → Type | deal _ => Option (Vec 6 Fq) | join .. => Unit | toss .. | send .. => Option Bytes
abbrev Reply (Y : Setup slots) : Ora (.pairs slots) Y.Γ ⊕ Move Y → Type := Two Ora.Reply Move.Reply
abbrev Player (Y : Setup slots) := Rho × Mat → Prog (Ora (.pairs slots) Y.Γ ⊕ Move Y) (Reply Y) Forgery
/-- A new keeper for each party, on the key with the vector t and the pieces s of both groups. -/
def keepers (a : Rho × Mat) (t : Vec 6 Fq) (s : Fin 2 → Pair) (i : Y.Party) : Keeper :=
  .new (signer (Y.group a t) i fun _ => s (if i ∈ Y.team then 0 else 1))
/-- The attempts of opened blocks after a request that passes. Open alone adds to them. -/
def opened (k : Keeper) (old : Finset (Hash × ℕ)) : Request → Finset (Hash × ℕ)
  | .open b => old ∪ block (pidIn k (b.take 16)) (num b 16 2) (num b 18 1) | _ => old
/-- The model's state for Deal, the runs of Toss, the attempts under the cap, the keepers of the text, and the Lists with a reply. -/
structure Hosted (Y : Setup slots) where
  (σ : State slots Y.Γ) (runs : List (Option (Y.Party × Making))) (attempts : Finset (Hash × ℕ)) (keepers : Y.Party → Keeper)
  (log : List (Y.Party × Replied))
variable (K : Calls Y) (g : Y.Tables) (a : Rho × Mat) (x : Option Pair)
/-- The host, for the seed and matrix a and the hidden piece x. An Open that would pass the cap is refused. -/
def host : (y : Ora (.pairs slots) Y.Γ ⊕ Move Y) → Hosted Y → PMF (Reply Y y × Hosted Y)
  | .inl z, s => .pure (eval g z.answer, s)
  | .inr (.deal rest), s => (fixed g (answer a x (.deal rest) s.σ)).map fun r =>
      let all := update (fun _ => rest) (Ogive.Pairs.hidden Y.Γ) (x.getD 0)
      (r.1, { s with σ := r.2, keepers := if s.σ.dealt then s.keepers else keepers a (vector a.2 all) all })
  | .inr (.toss i b), s => if i = Y.u ∨ s.σ.key = none then .pure (none, s) else (unif Salt).map fun r =>
      match (s.keepers i).s.toss (K.φ g 0) b (bits r ++ zeros 48) with
      | .ok (m, y) => (some y, { s with runs := s.runs ++ [some (i, m)] })
      | .error _ => (none, s)
  | .inr (.join h b), s => let s' := { s with runs := s.runs.set h none }
      .pure ((), s.runs[h]?.join.elim s' fun (i, m) => match m.join (K.φ g 0) (s.keepers i).s b with
        | .ok (.kept P) => { s' with keepers := update s.keepers i ((s.keepers i).keep P).1 }
        | _ => s')
  | .inr (.send i r), s => .pure <| let next := opened (s.keepers i) s.attempts r
      if i = Y.u ∨ Y.Qa < #next then (none, s) else
        let y := @Request.run (shake g) (K.φ g) (s.keepers i) r
        (y.1, { s with
          keepers := update s.keepers i y.2, attempts := if y.1.isSome then next else s.attempts
          log := (r.answered y).map (i, ·) ++ s.log })
variable (G : Goal) (A : Player Y)
/-- The chance of a win on the table g. -/
def wins : ENNReal := (do
  let a ← unif (Rho × Mat); let x ← Y.Γ.D.piece
  let r ← lawWith (host K g a x) (A a) ⟨.start, [], ∅, keepers a 0 0, []⟩
  pure (∃ s ∈ r.2.σ.key, Wins G g (.of a (vector a.2 s)) r.2.log r.1) : PMF Prop) True
def chance : ℝ := mean (wins K · G A)

/-! ## The reduction -/
abbrev Under (Y : Setup slots) := Below Y (Ogive.Pairs.Move.Reply (slots := slots) (Γ := Y.Γ))
def move (m : Model Y) : Under Y m.Reply := send m
def wire (i : Y.Party) : Wire Y (Ogive.Pairs.Move.Reply (slots := slots) (Γ := Y.Γ)) where
  commit pid b c := Option.map (fun r => (r.1, r.2.1, some r.2.2)) <$> move (.commit i pid b c)
  «open» pid b c cm sum lk := move (.open i pid b c cm sum (lk.getD 0))
  take pid b c sd := move (.take i pid b c sd)
  list d r _ := do
    let _ ← move (.flags i d 0 0 none)
    Option.map (fun h => bits h.1 ++ bits h.2) <$> move (.list i r)
/-- Flags and Call, on the notes N of party i. -/
def after (t : Vec 6 Fq) (i : Y.Party) (N : Keeper) : Request → Under Y (Option Bytes × Keeper)
  | .flags b => onPass (N.onList b fun N l => do
      need N.pools[← N.pool l.pool]!.link.isSome .refused
      let r ← must .malformed <| anyOf fun r : ℕ × ℕ × Option (Fin 2 → Key) => r.1 < 2 ^ 8 ∧ r.2.1 < 2 ^ 8 ∧
        (r.2.2.isSome ↔ l.last = .listed) ∧ b.drop 16 = le 1 r.1 ++ le 1 r.2.1 ++ r.2.2.elim [] joined
      pure (N, l, r)) fun N (l, start, n, coin) => onReply N (move (.flags i (hashOf l.d1) start n coin)) fun (head, out) => do
    let coin := coin.elim l.coin joined
    let places ← found a.2 t l ((anyOf (joined · = coin)).getD 0) n
    pure (head.elim [] (fun h => bits h.1 ++ bits h.2) ++ bodyBytes places.length l.slots out,
      { N with lists := N.lists ++ [{ l with last := .tested, coin := coin, done := l.done + n }] })
  | .call b => onPass (N.onList b fun N l => do
      pure (N, l, ← must .malformed <| anyOf fun r : ℕ × Key => r.1 < 2 ^ 8 ∧ b.drop 16 = le 1 r.1 ++ bits r.2)) fun N (l, n, v) =>
    onReply N (move (.call i (hashOf l.d1) n v)) fun z =>
      pure (z.elim [] (pack 20 <| vals ·), { N with free := N.free ++ l.attempts.drop (n + 1) })
  | .score b | .release b | .reclaim b => foreign N b
  | _ => pure (none, N)
/-- Whether Deal was asked, the vector t, the runs of Toss with their numbers in the model, the count of the model's runs, the attempts under the cap
and the noted keepers. -/
structure Notes (Y : Setup slots) where
  (dealt : Bool) (t : Vec 6 Fq) (runs : List (Option (ℕ × Tossed slots Y.Γ))) (sent : ℕ) (attempts : Finset (Hash × ℕ))
  (keepers : Y.Party → Keeper)
def front : (y : Ora (.pairs slots) Y.Γ ⊕ Move Y) → Notes Y → Under Y (Reply Y y × Notes Y)
  | .inl z, n => (·, n) <$> call (R := Two Ora.Reply Ogive.Pairs.Move.Reply) (.inl z)
  | .inr (.deal rest), n => (fun r => let t := r.getD 0 + image a.2 rest
      (r, if n.dealt then n else { n with dealt := true, t := t, keepers := keepers a t 0 })) <$> move (.deal rest)
  | .inr (.toss i b), n => (anyOf fun y : Seats slots Y.Γ × Fin 4 × ℕ =>
      Seated _ y.1 ∧ y.1 y.2.1 = i ∧ y.2.2 < 2 ^ 16 ∧ b = Y.gid ++ le 2 (seats y.1) ++ le 2 y.2.2).elim (pure (none, n)) fun (S, p, J) =>
    (fun r => r.elim (none, n) fun r => let n' := { n with sent := n.sent + 1 }
      if r = 0 then (none, n') else (some (bits r), { n' with runs := n.runs ++ [some (n.sent, ⟨S, p, J, r⟩)] })) <$> move (.toss i S J)
  | .inr (.join h b), n => let n' := { n with runs := n.runs.set h none }
    (n.runs[h]?.join.bind fun x => (anyOf fun r : Fin 4 → Salt => joined r = b ∧ r x.2.p = x.2.r).map (x, ·)).elim (pure ((), n'))
      fun ((m, x), r) => do
        let pid := bits (← openly (H (.pool x.S x.J r))); let i := x.S x.p
        let y := (n.keepers i).keep
          ⟨Y.gid, i + 1, pid, seats x.S, Y.τ.places (seats x.S), x.p, pid, [], [], x.J, 0, [], [], 0, none, zeros 32⟩
        if y.2.isOk then (·, { n' with keepers := update n.keepers i y.1 }) <$> move (.keep m r) else pure ((), n')
  | .inr (.send i r), n => let next := opened (n.keepers i) n.attempts r
    if i = Y.u ∨ Y.Qa < #next then pure (none, n) else
      (fun y => (y.1, { n with keepers := update n.keepers i y.2, attempts := if y.1.isSome then next else n.attempts })) <$>
        shared (wire i) (.of a n.t) (n.keepers i) (after a n.t i (n.keepers i)) r
/-- The reduction runs the adversary once, behind the front. -/
def toModel : Ogive.Pairs.Adversary slots Y.Γ := fun a =>
  Prod.fst <$> (A a).serve (front a) ⟨false, 0, [], 0, ∅, keepers a 0 0⟩

/-! ## The claims -/
/-- The adversary makes at most q calls of oracles and M moves. -/
def Counted (q M : ℕ) : Prop := ∀ a, Law.Calls Sum.isLeft (A a) q ∧ Law.Calls Sum.isRight (A a) M
/-- **The text forges no more often than the model behind the front,** for both wins, on each table and in the mean. The front adds at most 2^13 calls of
oracles and one move to a move. -/
def Carried : Prop := ∀ slots (Y : Setup slots) (K : Calls Y) (G : Goal) (A : Player Y), Y.Fit →
  (∀ g, Drawn g → wins K g G A ≤ fixed g ((game G.model).play (toModel A)) true) ∧ chance K G A ≤ (game G.model).chance (toModel A) ∧
  ∀ q M, Counted A q M → _root_.Ogive.Counted (toModel A) (q + 2 ^ 13 * M) (2 * M)
open _root_.Ogive.Pairs in
/-- **The bound of Theorem 2 of proofs/ogive.md in numbers holds for the text,** on typed tables and for both wins. The row is one of the model's rows, with its number k.
Take at most 2^64 k attempts, and bounds key and target of 0 or more on the advantages against MLWE and SelfTargetMSIS. On Gaussian pieces MLWE is not the instance of ML-DSA-65.
Q is q + 24,576 M + 8,192, the terms of the front count 2 M moves, and a reduction may make 2^16 calls for an attempt. -/
def Secure : Prop := ∀ slots (Y : Setup slots) (K : Calls Y) (G : Goal) (A : Player Y), Y.Fit → ∃ k, (model Y.ρ, k) ∈ Ogive.Pairs.rows ∧ (Y.Qa ≤ 2 ^ 64 * k →
  ∀ q M, Counted A q M → ∀ key target : ℝ, 0 ≤ key → 0 ≤ target →
    let B := Ogive.Pairs.front (toModel A); let Q := hashes (q + 2 ^ 13 * M) (2 * M)
    (keyTerm B ≤ key → targetTerm B ≤ target →
      chance K G A ≤ frontTerm Q (2 * M) + 1 / 2 ^ 218 + 1.38 * (key ^ (0.9996 : ℝ) + target ^ (0.9996 : ℝ))) ∧
    ∀ a t, Law.Calls (fun _ => true) (Ogive.Core.toKey B a t) (Q + 2 ^ 16 * Y.Qa + 8) ∧
      Law.Calls (fun _ => true) (Ogive.Core.toTarget B a t) (Q + 2 ^ 16 * Y.Qa + 8))
end Refine.Ogive.Play.Pairs
