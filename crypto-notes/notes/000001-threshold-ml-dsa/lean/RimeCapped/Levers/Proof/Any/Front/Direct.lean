import RimeCapped.Levers.Statement.Any.Bound
import Common.Tools.OracleTable
/-! # Any T of N: the game with tags and masks at their own inputs

A tag or a mask is F at a label that the hash gives. As long as no labels collide, it is a random function of the input of the label. The direct game reads
tags and masks at these inputs, and keeps one table for all oracles. -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing} (D : Draws G) {α β : Type}

/-! ## One table for all oracles -/
/-- The inputs that only holders read. -/
inductive Sealed (G : Sharing)
  | own (i : Party G) (label : Dig) | tag (vw : Dig) (i l : Party G)
  | mask (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) (i l : Party G)
abbrev Sealed.Ans : Sealed G → Type | own .. => Dig | tag .. => Tag | mask .. => Masked
def Sealed.law : (c : Sealed G) → PMF c.Ans | own .. | tag .. | mask .. => unif _
abbrev Spot (G : Sharing) := Bytes ⊕ Cell G ⊕ Sealed G
instance (priority := high) spotEq : DecidableEq (Spot G) := fun a b => propDecidable (a = b)
abbrev Val : Spot G → Type := Two (fun _ => Out) (Two (Cell.Ans D) Sealed.Ans)
abbrev cell (c : Cell G) : Spot G := .inr (.inl c)
abbrev sealed (c : Sealed G) : Spot G := .inr (.inr c)
def oracle : (z : Spot G) → PMF (Val D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr c) => c.law
abbrev Table := Tab (Val D)
abbrev Code := Prog (Spot G) (Val D)
abbrev Step := OptionT (Code D)
def Code.hash (y : Bytes) : Code D Out := call (Sum.inl y)
def Code.ask (c : Cell G) : Code D (c.Ans D) := call (R := Val D) (cell c)
def Code.seal (c : Sealed G) : Code D c.Ans := call (R := Val D) (sealed c)
variable {D}
/-- The law of code on the table T. -/
def run (d : Code D α) (T : Table D) : PMF (α × Table D) := lawWith (ro (oracle D)) d T
abbrev Table.hash (T : Table D) (y : Bytes) : Option Out := T (.inl y)
abbrev Table.low (T : Table D) (g : Dig) (l : Party G) (x : Seed) : Option (Dig × Option (LowPads G.ρ)) := T (cell (.low g l x))
abbrev Table.high (T : Table D) (g : Dig) (l : Party G) (x : Seed) : Option (Dig × Option (HighPads G.ρ)) := T (cell (.high g l x))
abbrev Table.order (T : Table D) (vw : Dig) (sds : Fin G.ρ.T → Seed) (j : Fin G.ρ.K) : Option G.ρ.Keys := T (cell (.order vw sds j))
abbrev Table.rank (T : Table D) (vw : Dig) (sds : Fin G.ρ.T → Seed) (j : Fin G.ρ.K) : Option (Fin G.ρ.k) := T (cell (.rank vw sds j))
abbrev Table.file (T : Table D) (g : Dig) (F : Bytes) : Option Dig := T (cell (.file g F))
abbrev Table.view (T : Table D) (g fd : Dig) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) : Option Dig :=
  T (cell (.view g fd S list sums))
/-- The table gives the first view vw for the file F. -/
def Viewed (T : Table D) (g : Dig) (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (vw : Dig) : Prop :=
  ∃ fd, T.file g F = some fd ∧ T.view g fd S list sums = some vw
abbrev Table.view2 (T : Table D) (vw : Dig) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) : Option Dig :=
  T (cell (.view2 vw sds es))
abbrev Table.view3 (T : Table D) (vw : Dig) (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) : Option Dig := T (cell (.view3 vw mu live))
abbrev Table.tag (T : Table D) (vw : Dig) (i l : Party G) : Option Tag := T (sealed (.tag vw i l))
/-- The mask that i and l share. -/
abbrev pairMask (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) (i l : Party G) : Sealed G := .mask vw j ct c (min i l) (max i l)
abbrev Table.mask (T : Table D) (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) (i l : Party G) : Option Masked :=
  T (sealed (pairMask vw j ct c i l))
/-- Writes n values in turn. -/
def puts : (n : ℕ) → (c : Fin n → Spot G) → (∀ j, Val D (c j)) → Table D → Table D
  | 0, _, _, T => T
  | n + 1, c, v, T => puts n (fun j => c j.succ) (fun j => v j.succ) (update T (c 0) (some (v 0)))
def Grows (T T' : Table D) : Prop := ∀ z v, T z = some v → T' z = some v
/-- A value of the result and the table that does not change if a cell is drawn early. -/
def Nice (F : α × Table D → ℝ≥0∞) : Prop := ∀ v T z, T z = none → F (v, T) = mean (oracle D z) fun o => F (v, update T z (some o))
/-- The code d on the table T lies below the law q along post, up to the error e. -/
def Below (post : α × Table D → β → Prop) (e : ℝ≥0∞) (d : Code D α) (T : Table D) (q : PMF β) : Prop :=
  ∀ (F : α × Table D → ℝ≥0∞) (Φ : β → ℝ≥0∞), (∀ r, F r ≤ 1) → Nice F → (∀ r r', post r r' → F r ≤ Φ r') → mean (run d T) F ≤ mean q Φ + e

/-! ## The steps of a holder -/
variable (D) (i : Party G) (A : Mat) (g : Dig)
/-- The tests (C3), (C7) and (C9). -/
def lows (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sds : Fin G.ρ.T → Seed) : Step D (Fin G.ρ.T → LowPads G.ρ) :=
  each _ fun n => do let x ← Code.ask D (.low g (S.at n) (sds n)); test (x.1 = (list n).1); need x.2
def highs' (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sds : Fin G.ρ.T → Seed) : Step D (Fin G.ρ.T → HighPads G.ρ) :=
  each _ fun n => do let x ← Code.ask D (.high g (S.at n) (sds n)); test (x.1 = (list n).2); need x.2
def tagged (S : Signers G) (vw : Dig) (tags : Party G → Tag) : Step D Unit :=
  discard (each _ fun l => if l ∈ S.honest.erase i then do test (tags l = (← Code.seal D (.tag vw l i))) else pure ())
/-- The name of the file, and the first view. -/
def viewOf (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) : Code D Dig :=
  Code.ask D (.file g F) >>= fun fd : Dig => Code.ask D (.view g fd S list sums)
/-- The values c~ and the challenges of all candidates, and what the rank n picks: the input, c~ and c'. -/
def listed (mu : Bytes) (I : G.ρ.Places) (w : Vec 6 ℤ) : Code D (Fin G.ρ.G → Bytes × Challenge) :=
  each _ fun m => challengeOf (Code.hash D) mu (candidate I w m)
def chosen (pk : Public) (mu : Bytes) (I : G.ρ.Places) (w : Vec 6 ℤ) (hs : Fin G.ρ.G → Bytes × Challenge) (n : Fin G.ρ.k) :
    Option (Bytes × Bytes × Challenge) := (pick (fun m => (hs m).2) (G.ρ.rate pk I w fun m => (hs m).2) n).map fun m =>
  (mu ++ w1Encode (candidate I w m), (hs m).1, (hs m).2 - G.ρ.fixed)
namespace Direct
def commit : Step D ((Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) × Committed G.ρ) := do
  let label ← Code.ask D (.token g i (← (sample (unif Seed) : Code D _)))
  let tk : Dig ← Code.seal D (.own i label)
  let y ← need (every (← (each _ fun j => D.nonce A <$> Code.ask D (.draw tk 0 j) : Code D _)))
  let (sd, sd') ← Code.ask D (.seeds tk)
  let (cm, p) ← Code.ask D (.low g i sd); let (cm', p') ← Code.ask D (.high g i sd')
  let p ← need p; let p' ← need p'
  pure ((cm, cm', fun j => index (image A (y j)) + pad (p j) (p' j).1), ⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩)
def «open» (pk : Public) (b : Books G.ρ) (s : Committed G.ρ) (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig)
    (sums : Fin G.ρ.K → G.ρ.Index) : Step D (Opened G) := do
  test ((∃ n, S.at n = i ∧ list n = (s.cm, s.cm')) ∧ b.att + G.ρ.K ≤ G.ρ.Qa ∧ b.Holds G.ρ.ns)
  let fd : Dig ← Code.ask D (.file g F)
  pure ⟨s, b.next, S, list, sums, ← Code.ask D (.view g fd S list sums), pk, F⟩
/-- Refine on one attempt. -/
def finer (s : Opened G) (lows : Fin G.ρ.T → LowPads G.ρ) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (j : Fin G.ρ.K) :
    Step D (G.ρ.Fine × Kept G.ρ) := do
  let e ← need (es j)
  let v ← need (offer (G.ρ.offsets s.pk s.file) (low (s.sums j) - ∑ n, lows n j) (← Code.ask D (.order s.vw sds j)) e)
  let r ← need (D.finer A (s.y j) v.2 (← Code.ask D (.draw s.tk 1 j)))
  pure (steps v.2 r + s.fine j, (⟨v.1, v.2, (s.y j).1, (s.y j).2 + r⟩ : Kept G.ρ))
def refine (s : Opened G) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) :
    Step D ((Fin G.ρ.K → Option G.ρ.Fine) × Refined G) := do
  let lows ← lows D g s.S s.list sds
  let r ← (each _ fun j => (finer D A s lows sds es j).run : Code D _)
  pure (fun j => (r j).map (·.1), ⟨{ s with vw := ← Code.ask D (.view2 s.vw sds es) }, lows, fun j => (r j).map (·.2)⟩)
def reveal (k : PK) (s : Refined G) (msg : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) : Step D ((Party G → Tag) × Revealed G) := do
  test (∀ j, (live j).isSome → (s.kept j).isSome)
  let mu ← (digest (Code.hash D) k msg : Code D _); let vw ← Code.ask D (.view3 s.vw mu live)
  pure (← (each _ fun l => if l ∈ s.S.honest.erase i then Code.seal D (.tag vw i l) else pure 0 : Code D _), ⟨{ s with vw := vw }, mu, live⟩)
/-- Sign on one attempt. -/
def flag (key : Key G) (s : Revealed G) (sds : Fin G.ρ.T → Seed) (pads : Fin G.ρ.T → HighPads G.ρ) (j : Fin G.ρ.K) : Step D (Ready G.ρ × Bytes) := do
  let S' ← need (s.live j); let b ← need (s.kept j)
  let a := position b.o b.I (s.sums j - ∑ n, pad (s.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2)
  let hs ← (each _ fun n => challengeOf (Code.hash D) s.mu (candidate b.I a n) : Code D _); let cs n := (hs n).2
  let n ← need (pick cs (G.ρ.rate s.pk b.I a cs) (← Code.ask D (.rank s.vw sds j))); let c := cs n - G.ρ.fixed
  test (G.ρ.admits b.I c ∧ D.accept (theta b.I c (key.rest i s.S) b.y) (← Code.ask D (.draw s.tk 2 j)))
  pure ((⟨b.I, b.y, s.mu ++ w1Encode (candidate b.I a n), c⟩ : Ready G.ρ), (hs n).1)
def sign (key : Key G) (s : Revealed G) (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) :
    Step D (Fin G.ρ.K → Option (Ready G.ρ × Bytes)) := do
  let pads ← highs' D g s.S s.list sds
  tagged D i s.S s.vw tags
  (each _ fun j => (flag D i key s sds pads j).run : Code D _)
def respond (key : Key G) (s : Opened G) (j : Fin G.ρ.K) (r : Ready G.ρ × Bytes) : Code D Masked := do
  let m ← each _ fun l => if l ∈ s.S.honest.erase i then Code.seal D (pairMask s.vw j r.2 r.1.c i l) else pure 0
  pure ((fun p => Int.cast ((r.1.y.1 + scale r.1.c (key.answering i s.S)) p)) + ∑ l, if i < l then m l else -m l)

/-! ## The game -/
def take (s : State G) (h : ℕ) (step : Party G → Session G → Step D (β × State G)) : Code D (Option β × State G) :=
  s.sessions[h]?.elim (pure (none, s)) fun (i, u) =>
    (fun r => r.elim (none, s.put h i .gone ((s.books i).closed u.slots)) fun r => (some r.1, r.2)) <$> (step i u).run
variable (a : Rho × Mat) (key : Key G) (h : ℕ)
def onOpen (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (s : State G) (i : Party G) :
    Session G → Step D (Seed × State G)
  | .committed u => do
    let v ← «open» D i (← need s.gid) (a, ← need s.key) (s.books i) u F S list sums
    pure (u.sd, s.put h i (.opened v) (((s.books i).opened G.ρ.ns).drawn G.ρ.K))
  | _ => failure
def onRefine (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (s : State G) (i : Party G) :
    Session G → Step D ((Fin G.ρ.K → Option G.ρ.Fine) × State G)
  | .opened u => do let r ← refine D a.2 (← need s.gid) u sds es; pure (r.1, s.put h i (.refined r.2) (s.books i))
  | _ => failure
def onReveal (msg : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (s : State G) (i : Party G) :
    Session G → Step D ((Seed × (Party G → Tag)) × State G)
  | .refined u => do
    let r ← reveal D i (.of a (← need s.key)) u msg live
    pure ((u.sd', r.1), { s.put h i (.revealed r.2) (s.books i) with approved := msg :: s.approved })
  | _ => failure
def onSign (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) (s : State G) (i : Party G) : Session G → Step D ((Fin G.ρ.K → Bool) × State G)
  | .revealed u => do
    let r ← sign D i (← need s.gid) key u sds tags
    pure (fun j => (r j).isSome, { s.put h i (.flagged u.toOpened r) (s.books i) with
      flags := (List.finRange _).filterMap (fun j => (r j).map fun x => (i, u.S, u.vw, j, x.1.input)) ++ s.flags })
  | _ => failure
def onRespond (j : Fin G.ρ.K) (s : State G) (i : Party G) : Session G → Step D (Masked × State G)
  | .flagged u ready => do
    let r ← need (ready j); test ((s.books i).MayAnswer (u.first + j % G.ρ.ns))
    pure (← respond D i key u j r, s.put h i (.flagged u ready) ((s.books i).answered (u.first + j % G.ρ.ns) r.1.I r.1.c))
  | _ => failure
def answer : (m : Move G) → State G → Code D (m.Reply D × State G)
  | .hash y, s => (·, s) <$> Code.hash D y
  | .ask c, s => (·, s) <$> Code.ask D c
  | .deal rest, s => let t := image a.2 (nearest (key.piece G.C))
    pure (if s.key.isSome then (none, s) else (some t, { s with key := some (t + rest) }))
  | .name gid, s => pure ((), if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s)
  | .commit i, s => (s.gid.filter fun _ => i ∉ G.C.1).elim (pure (none, s)) fun gid =>
    (fun r => (r.map (·.1), { s with sessions := s.sessions ++ (r.map fun r => (i, .committed r.2)).toList })) <$> (commit D i a.2 gid).run
  | .open h F S list sums, s => take D s h (onOpen D a h F S list sums s)
  | .refine h sds es, s => take D s h (onRefine D a h sds es s)
  | .reveal h msg live, s => take D s h (onReveal D a h msg live s)
  | .sign h sds tags, s => take D s h (onSign D key h sds tags s)
  | .respond h j, s => take D s h (onRespond D key h j s)
  | .expire h, s => (fun r => ((), r.2)) <$> take (β := Unit) D s h fun _ _ => failure
end Direct

/-! ## The two chances on a fixed matrix, key and adversary -/
variable (a : Rho × Mat) (key : Key G) (w : Win) (p : Prog (Move G) (Move.Reply D) Forgery)
/-- The forgery is new for the state s. -/
def Fresh (o : Forgery) (s : State G) (input : Bytes) : Prop := if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input
def first : State G := ⟨none, none, [], fun _ => .empty, [], []⟩
/-- The laws of the oracles of the game. -/
def oracle₀ : (z : Bytes ⊕ Cell G ⊕ Keyed G) → PMF (Two (fun _ => Out) (Two (Cell.Ans D) Keyed.Ans) z)
  | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr c) => c.law
def judge₀ (o : Forgery) (s : State G) : Any.Code D Prop :=
  s.key.elim (pure False) fun t => forged (Any.Code.hash D) (.of a t) o fun _ => Fresh w o s
def judge (o : Forgery) (s : State G) : Code D Prop := s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ => Fresh w o s
def realWin : ℝ≥0∞ :=
  mean (lawWith (ro (oracle₀ D)) (p.serve (Any.answer D a key) first >>= fun r => judge₀ D a w r.1 r.2) fun _ => none) fun r => ind r.1
def directWin : ℝ≥0∞ := mean (run (p.serve (Direct.answer D a key) first >>= fun r => judge D a w r.1 r.2) fun _ => none) fun r => ind r.1
/-- The game against the direct game: labels collide. -/
def Labels : Prop := ∀ (G : Sharing) (D : Draws G) a key w (p : Prog (Move G) (Move.Reply D) Forgery) q n, Law.Calls Move.isOracle p q →
  Law.Calls (!·.isOracle) p n → realWin D a key w p ≤ directWin D a key w p + ((q + G.N * n : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 513
end RimeCapped.Levers.Any.Middle
