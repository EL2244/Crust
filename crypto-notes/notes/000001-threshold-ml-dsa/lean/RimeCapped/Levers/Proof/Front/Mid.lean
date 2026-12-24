import RimeCapped.Levers.Statement.Bound
import RimeCapped.Proof.Front.All
/-! # The middle game

The front and the core in closed form, with one record for each run of Commit and one table for all hashes. It draws nonces and seeds late, as the
front does, and its records are those of the party with the hidden fields left open. -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} (D : Draws ρ) {α β : Type}

/-! ## One table for all hashes -/
abbrev Spot (ρ : Row) := Bytes ⊕ Cell ρ ⊕ Dig
instance (priority := high) spotEq : DecidableEq (Spot ρ) := fun a b => propDecidable (a = b)
abbrev Val : Spot ρ → Type := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)
abbrev cell (c : Cell ρ) : Spot ρ := .inr (.inl c)
def oracle : (z : Spot ρ) → PMF (Val D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr _) => unif Dig
abbrev Table := Tab (Val D)
variable {D}
/-- The law of code on the table T. -/
def run (d : Code D α) (T : Table D) : PMF (α × Table D) := lawWith (ro (oracle D)) d T
abbrev Table.hash (T : Table D) (y : Bytes) : Option Out := T (.inl y)
abbrev Table.low (T : Table D) (g : Dig) (l : Fin ρ.T) (x : Seed) : Option (Dig × Option (LowPads ρ)) := T (cell (.low g l x))
abbrev Table.high (T : Table D) (g : Dig) (l : Fin ρ.T) (x : Seed) : Option (Dig × Option (HighPads ρ)) := T (cell (.high g l x))
abbrev Table.order (T : Table D) (vw : Dig) (sds : Fin ρ.T → Seed) (j : Fin ρ.K) : Option ρ.Keys := T (cell (.order vw sds j))
abbrev Table.rank (T : Table D) (vw : Dig) (sds : Fin ρ.T → Seed) (j : Fin ρ.K) : Option (Fin ρ.k) := T (cell (.rank vw sds j))
/-- Writes n values in turn. -/
def puts : (n : ℕ) → (c : Fin n → Spot ρ) → (∀ j, Val D (c j)) → Table D → Table D
  | 0, _, _, T => T
  | n + 1, c, v, T => puts n (fun j => c j.succ) (fun j => v j.succ) (update T (c 0) (some (v 0)))

/-! ## Records -/
/-- The index of a nonce, the top four bits of an index, and the pads that turn the nonces y into the vectors that were sent. -/
def idx (A : Mat) (y : Pair) : ρ.Index := index (image A y)
def top (k : ρ.Index) : Top := fun p => ((k p).val / ρ.Ls p : ℕ)
def lowPads (A : Mat) (sent : Fin ρ.K → ρ.Index) (y : Fin ρ.K → Pair) : LowPads ρ := fun j => low (sent j) - low (idx A (y j))
def highPads (A : Mat) (sent : Fin ρ.K → ρ.Index) (y : Fin ρ.K → Pair) (fine : Fin ρ.K → ρ.Fine) : HighPads ρ :=
  fun j => (top (sent j - idx A (y j)), fine j)
/-- The record of one run of Commit. The token is never read, nor a seed or a pad that has not shown. The two bits of a record that is gone say
which seeds were sent. -/
inductive Rec (ρ : Row)
  | committed (cm cm' : Dig) (sent : Fin ρ.K → ρ.Index)
  | opened (u : Opened ρ) (sent : Fin ρ.K → ρ.Index) (others : Option (Fin ρ.T → Seed × LowPads ρ)) (keys : Fin ρ.K → ρ.Keys)
  | refined (u : Refined ρ) (sent : Fin ρ.K → ρ.Index)
  | revealed (u : Revealed ρ) (seeds : Option (Fin ρ.T → Seed)) (aimed : Fin ρ.K → Option (Ready ρ))
  | flagged (first : ℕ) (ready : Fin ρ.K → Option (Ready ρ))
  | gone (shown shown' : Bool)
def Rec.shown : Rec ρ → Bool | committed .. => false | gone s _ => s | _ => true
def Rec.shown' : Rec ρ → Bool | revealed .. | flagged .. => true | gone _ s => s | _ => false
def Rec.drop (u : Rec ρ) : Rec ρ := gone u.shown u.shown'
def Rec.slots : Rec ρ → Finset ℕ
  | opened u .. => Ico u.first (u.first + ρ.ns) | refined u _ => Ico u.first (u.first + ρ.ns) | revealed u .. => Ico u.first (u.first + ρ.ns)
  | flagged f _ => Ico f (f + ρ.ns) | _ => ∅
/-- count is the number of runs of Commit, log holds their records, and handles gives the number of the run behind each session. -/
structure St (ρ : Row) where
  (key : Option (Vec 6 Fq)) (gid : Option Dig) (count : ℕ) (log : ℕ → Rec ρ) (handles : List ℕ) (books : Books ρ)
  (approved flagged aimed : List Bytes)
def St.start : St ρ := ⟨none, none, 0, fun _ => .gone true true, [], .empty, [], [], []⟩
def St.put (t : St ρ) (k : ℕ) (u : Rec ρ) : St ρ := { t with log := update t.log k u }
def St.lose (t : St ρ) (k : ℕ) : St ρ := { t.put k (t.log k).drop with books := t.books.closed (t.log k).slots }
/-- What a step gives: a reply with the new state, or a failure, and the table. -/
abbrev Done (D : Draws ρ) (β : Type) := Option (β × St ρ) × Table D
def take (t : St ρ) (T : Table D) (h : ℕ) (step : ℕ → Rec ρ → PMF (Done D β)) : PMF (Option β × St ρ × Table D) :=
  t.handles[h]?.elim (pure (none, t, T)) fun k =>
    (fun r => r.1.elim (none, t.lose k, r.2) fun v => (some v.1, v.2, r.2)) <$> step k (t.log k)

/-! ## The steps -/
variable (D) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair)
/-- The tests (C3) and (C7), as the party runs them. -/
def lows (g : Dig) (list : Fin ρ.T → Dig × Dig) (sds : Fin ρ.T → Seed) : Step D (Fin ρ.T → LowPads ρ) :=
  each _ fun l => do let x ← Code.ask D (.low g l (sds l)); test (x.1 = (list l).1); need x.2
def highs' (g : Dig) (list : Fin ρ.T → Dig × Dig) (sds : Fin ρ.T → Seed) : Step D (Fin ρ.T → HighPads ρ) :=
  each _ fun l => do let x ← Code.ask D (.high g l (sds l)); test (x.1 = (list l).2); need x.2
/-- The name of the file, and the view. -/
def viewOf (g : Dig) (F : Bytes) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) : Code D Dig :=
  Code.ask D (.file g F) >>= fun fd : Dig => Code.ask D (.view g fd list S)
variable {D} (t : St ρ) (T : Table D) (k : ℕ) (g : Dig)

def commit : PMF (Option (Dig × Dig × (Fin ρ.K → ρ.Index)) × St ρ) := do
  let ok ← every <$> each ρ.K fun _ => D.nonce a.2 <$> D.coins
  let out ← D.short; let out' ← D.short'; let r ← unif (Dig × Dig × (Fin ρ.K → ρ.Index))
  pure (if ok.isSome ∧ ¬ out ∧ ¬ out' then
    (some r, { t.put t.count (.committed r.1 r.2.1 r.2.2) with count := t.count + 1, handles := t.handles ++ [t.count] })
    else (none, { t.put t.count (.gone false false) with count := t.count + 1 }))
/-- The state and the table after Open, from the view, the table that holds it, and the draws. -/
def opened (key : Vec 6 Fq) (F : Bytes) (cm cm' : Dig) (sent : Fin ρ.K → ρ.Index) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (vw : Dig) (sd : Seed)
    (y : Fin ρ.K → Pair) (keys : Fin ρ.K → ρ.Keys) : St ρ × Table D :=
  let others := Front.found i sd fun l x p => T.low g l x = some ((list l).1, some p)
  let T' : Table D := update T (cell (.low g i sd)) (some (cm, some (lowPads a.2 sent y)))
  ({ t.put k (.opened ⟨⟨0, sd, 0, cm, cm', 0, y⟩, t.books.next, list, S, vw, (a, key), F⟩ sent others keys) with
    books := (t.books.opened ρ.ns).drawn ρ.K },
    others.elim T' fun o => puts ρ.K (fun j => cell (.order vw (fun l => (o l).1) j)) keys T')
def «open» (key : Vec 6 Fq) (F : Bytes) (cm cm' : Dig) (sent : Fin ρ.K → ρ.Index) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) : PMF (Done D Seed) :=
  if list i = (cm, cm') ∧ t.books.att + ρ.K ≤ ρ.Qa ∧ t.books.Holds ρ.ns then do
    let r ← run (viewOf D g F list S) T
    let sd ← unif Seed; let y ← each ρ.K fun _ => D.laws.nonce a.2; let keys ← unif (Fin ρ.K → ρ.Keys)
    let v := opened i a t r.2 k g key F cm cm' sent list S r.1 sd y keys
    pure (some (sd, v.1), v.2)
  else pure (none, T)
/-- The outcome of Refine on one attempt: offset, places and refinement. -/
def outcome (y : Pair) (os : ρ.Offsets) (base : ρ.Low) (keys : ρ.Keys) (e : Option (Fin ρ.J)) : PMF (Option (Vec 6 Fq × ρ.Places × Vec 6 ℤ)) :=
  e.elim (pure none) fun e => (offer os (low (idx a.2 y) + base) keys e).elim (pure none) fun v =>
    Option.map (v.1, v.2, ·) <$> D.laws.finer a.2 y v.2
/-- The record after Refine, from the outcomes r and the strings v that are sent. -/
def refined (u : Opened ρ) (lows : Fin ρ.T → LowPads ρ) (r : Fin ρ.K → Option (Vec 6 Fq × ρ.Places × Vec 6 ℤ)) (v : Fin ρ.K → ρ.Fine) : Refined ρ :=
  ⟨{ u with fine := fun j => (r j).elim 0 fun r => v j - steps r.2.1 r.2.2 }, lows,
    fun j => (r j).map fun r => ⟨r.1, r.2.1, (u.y j).1, (u.y j).2 + r.2.2⟩⟩
def refine (u : Opened ρ) (sent : Fin ρ.K → ρ.Index) (others : Option (Fin ρ.T → Seed × LowPads ρ)) (keys : Fin ρ.K → ρ.Keys)
    (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) : PMF (Done D (Fin ρ.K → Option ρ.Fine)) := do
  let l ← run (lows D g u.list sds).run T
  l.1.elim (pure (none, l.2)) fun lows => (others.filter fun o => (fun l => (o l).1) = sds).elim (pure (none, l.2)) fun o => do
    let r ← each ρ.K fun j => outcome (D := D) a (u.y j) (ρ.offsets u.pk u.file) (low (u.S j) - low (sent j) - ∑ l, (o l).2 j) (keys j) (es j)
    let v ← unif (Fin ρ.K → ρ.Fine)
    pure (some (fun j => (r j).map fun _ => v j, t.put k (.refined (refined u lows r v) sent)), l.2)
/-- What the rank n picks, from the vector a and the challenges. -/
def chosen (pk : Public) (mu : Bytes) (b : Kept ρ) (a : Vec 6 ℤ) (cs : Fin ρ.G → Challenge) (n : Fin ρ.k) : Option (Ready ρ) :=
  (picked (ρ.rate pk) mu b.I a cs n).map fun v => ⟨b.I, b.y, v.1, v.2⟩
/-- The challenges of one attempt, at Reveal. -/
def aim (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) (mu : Bytes) (live : Fin ρ.K → Option ρ.Fine)
    (others : Option (Fin ρ.T → Seed × HighPads ρ)) (j : Fin ρ.K) : Step D (Fin ρ.k → Option (Ready ρ)) := do
  let o ← need others; let S' ← need (live j); let b ← need (u.kept j)
  let w := position b.o b.I (u.S j - (sent j - idx a.2 (u.y j)) - ∑ l ∈ univ.erase i, pad (u.lows l j) ((o l).2 j).1)
    (S' - u.fine j - ∑ l, ((o l).2 j).2)
  let cs ← (challenges (Code.hash D) mu b.I w : Code D _)
  pure (chosen u.pk mu b w cs)
/-- The pads p'' once the spare ones are drawn. -/
def fines (u : Refined ρ) (spare : Fin ρ.K → ρ.Fine) : Fin ρ.K → ρ.Fine := fun j => if (u.kept j).isSome then u.fine j else spare j
/-- The table once the ranks are written. -/
def ranked (T : Table D) (vw : Dig) (others : Option (Fin ρ.T → Seed × HighPads ρ)) (ns : Fin ρ.K → Fin ρ.k) : Table D :=
  others.elim T fun o => puts ρ.K (fun j => cell (.rank vw (fun l => (o l).1) j)) ns T
def reveal (key : Vec 6 Fq) (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) : PMF (Done D Seed) :=
  if ∀ j, (live j).isSome → (u.kept j).isSome then do
    let m ← run (digest (Code.hash D) (.of a key) msg) T
    let sd ← unif Seed
    let others := Front.found i sd fun l x p => m.2.high g l x = some ((u.list l).2, some p)
    let r ← run (each ρ.K fun j => (aim (D := D) i a u sent m.1 live others j).run) m.2
    let ns ← each ρ.K fun _ => residue ρ.k
    let spare ← unif (Fin ρ.K → ρ.Fine)
    pure (some (sd, { t.put k (.revealed ⟨{ u with sd' := sd, fine := fines u spare }, m.1, live⟩ (others.map fun o l => (o l).1)
      fun j => (r.1 j).bind (· (ns j))) with approved := msg :: t.approved, aimed := m.1 :: t.aimed }),
      ranked (update r.2 (cell (.high g i sd)) (some (u.cm', some (highPads a.2 sent u.y (fines u spare))))) u.vw others ns)
  else pure (none, T)
/-- The flag of one attempt. -/
def flag (v : Option (Ready ρ)) : PMF (Option (Ready ρ)) := v.elim (pure none) fun v =>
  (fun b : Bool => if b then some v else none) <$> if ρ.admits v.I v.c then D.laws.accept (theta v.I v.c (real x) v.y) else pure false
def sign (u : Revealed ρ) (seeds : Option (Fin ρ.T → Seed)) (aimed : Fin ρ.K → Option (Ready ρ)) (sds : Fin ρ.T → Seed) :
    PMF (Done D (Fin ρ.K → Bool)) := do
  let l ← run (highs' D g u.list sds).run T
  if l.1.isSome ∧ seeds = some sds then do
    let r ← each ρ.K fun j => flag (D := D) x (aimed j)
    pure (some (fun j => (r j).isSome, { t.put k (.flagged u.first r) with
      flagged := (List.ofFn r).filterMap (·.map (·.input)) ++ t.flagged }), l.2)
  else pure (none, l.2)
def respond (first : ℕ) (ready : Fin ρ.K → Option (Ready ρ)) (j : Fin ρ.K) : Option (Vec 5 ℤ × St ρ) :=
  ((ready j).filter fun _ => t.books.MayAnswer (first + j % ρ.ns)).map fun r =>
    (r.y.1 + scale r.c (whole x).1, { t with books := t.books.answered (first + j % ρ.ns) r.I r.c })

variable (D)
def answer : (m : Move ρ) → St ρ × Table D → PMF (m.Reply D × St ρ × Table D)
  | .hash y, (t, T) => (fun r => (r.1, t, r.2)) <$> run (Code.hash D y) T
  | .ask c, (t, T) => (fun r => (r.1, t, r.2)) <$> run (Code.ask D c) T
  | .deal rest, (t, T) => let v := image a.2 (whole x)
    pure (if t.key.isSome then (none, t, T) else (some v, { t with key := some (v + rest) }, T))
  | .name gid, (t, T) => pure ((), if t.key.isSome ∧ t.gid = none then { t with gid := gid } else t, T)
  | .commit, (t, T) => if t.gid.isSome then (fun r => (r.1, r.2, T)) <$> commit (D := D) a t else pure (none, t, T)
  | .open h F list S, (t, T) => take t T h fun k => fun
    | .committed cm cm' sent => t.gid.elim (pure (none, T)) fun g => t.key.elim (pure (none, T)) fun key => «open» i a t T k g key F cm cm' sent list S
    | _ => pure (none, T)
  | .refine h sds es, (t, T) => take t T h fun k => fun
    | .opened u sent others keys => t.gid.elim (pure (none, T)) fun g => refine a t T k g u sent others keys sds es
    | _ => pure (none, T)
  | .reveal h msg live, (t, T) => take t T h fun k => fun
    | .refined u sent => t.gid.elim (pure (none, T)) fun g => t.key.elim (pure (none, T)) fun key => reveal i a t T k g key u sent msg live
    | _ => pure (none, T)
  | .sign h sds, (t, T) => take t T h fun k => fun
    | .revealed u seeds aimed => t.gid.elim (pure (none, T)) fun g => sign x t T k g u seeds aimed sds
    | _ => pure (none, T)
  | .respond h j, (t, T) => take t T h fun _ => fun
    | .flagged first ready => pure (respond x t first ready j, T)
    | _ => pure (none, T)
  | .expire h, (t, T) => (fun r => ((), r.2)) <$> take (β := Unit) t T h fun _ _ => pure (none, T)

/-! ## The three chances on a fixed matrix, piece and adversary -/
variable (w : Win) (p : Prog (Move ρ) (Move.Reply D) Forgery)
/-- The test of the forgery in the game and in the middle game. -/
def judge (o : Forgery) (s : State ρ) : Code D Prop := s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input =>
  if w = .approval then o.1 ∉ s.approved else input ∉ s.flagged
def judge' (o : Forgery) (t : St ρ) : Code D Prop :=
  t.key.elim (pure False) fun v => forged (Code.hash D) (.of a v) o (RimeCapped.Core.New w t.aimed t.flagged)
def realWin : ℝ≥0∞ := mean (run (p.serve (Levers.answer D i a x) ⟨none, none, [], .empty, [], []⟩ >>= fun r => judge D a w r.1 r.2) fun _ => none)
  fun r => ind r.1
def midWin : ℝ≥0∞ := mean (lawWith (answer D i a x) p (.start, fun _ => none)) fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1
def coreWin : ℝ≥0∞ :=
  law (Core.run D.laws w a x (Prod.fst <$> p.serve (Front.answer D i a) ⟨fun _ => none, none, none, []⟩)) (fun _ => none) True

/-! ## The two parts -/
/-- The game against the middle game. -/
def Hide : Prop := ∀ (ρ : Row) (D : Draws ρ) i a x w (p : Prog (Move ρ) (Move.Reply D) Forgery) q n, Law.Calls Move.isOracle p q →
  Law.Calls (!·.isOracle) p n →
    realWin D i a x w p ≤ midWin D i a x w p + .ofReal (onceTerm (hashes ρ q n) n + guessTerm ρ (hashes ρ q n) n)
/-- The middle game against the core behind the front. -/
def Link : Prop := ∀ ρ : Row, 1 ≤ ρ.ns → ρ.ns ≤ ρ.K → 0 ≤ ρ.η * ρ.V0 → 0 ≤ ρ.η * ρ.VB → 0 ≤ ρ.P →
  ∀ (D : Draws ρ) i a x w p, midWin D i a x w p ≤ coreWin D i a x w p
end RimeCapped.Levers.Mid
