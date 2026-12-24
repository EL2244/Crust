import RimeCapped.Levers.Proof.Any.Front.Direct
import RimeCapped.Levers.Proof.Front.Mid
/-! # Any T of N: the middle game

The front and the core in closed form, with one record for each run of Commit and one table for all hashes. It draws nonces and seeds late, as the front
does. What a team shares is kept under the view that names it. A win counts only if the records agree wherever their digests and views agree. -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads)
open Levers.Front (found)
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing} {D : Draws G} {α β : Type}

/-! ## Records -/
/-- The record of one run of Commit. passed is the last step up to Sign that it passed, and stage is passed, or 0 once the state is gone. vw and vw' are its first two
views, and last is its newest. A seed, a nonce or a pad that has not shown is never read. -/
structure Rec (G : Sharing) where
  (run : ℕ) (i : Party G) (stage passed : ℕ) (cm cm' : Dig) (sent : Fin G.ρ.K → G.ρ.Index) (first : ℕ) (S : Option (Signers G))
  (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (vw vw' last : Dig) (sd sd' : Seed) (y : Fin G.ρ.K → Pair)
  (fine : Fin G.ρ.K → G.ρ.Fine) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (lows : Fin G.ρ.T → LowPads G.ρ)
  (kept : Fin G.ρ.K → Option (Kept G.ρ)) (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes))
  (pk : Public) (file : Bytes)
def Rec.new (k : ℕ) (i : Party G) (n : ℕ) (r : Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) : Rec G :=
  ⟨k, i, n, n, r.1, r.2.1, r.2.2, 0, none, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => none, 0, fun _ => none, [], fun _ => none, fun _ => none, 0, []⟩
def Rec.slots (u : Rec G) : Finset ℕ := if 2 ≤ u.stage then Ico u.first (u.first + G.ρ.ns) else ∅
/-- A view that was joined: its input, all seeds, and for each attempt the sum of the indices modulo the cells and the keys of the order. -/
structure Joined (G : Sharing) where
  (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (seeds : Fin G.ρ.T → Seed) (x : Fin G.ρ.K → G.ρ.Low)
  (keys : Fin G.ρ.K → G.ρ.Keys) (pk : Public) (file : Bytes)
/-- The offsets of the team. -/
def Joined.os (J : Joined G) : G.ρ.Offsets := G.ρ.offsets J.pk J.file
/-- A view that was aimed: the record that aimed it, all seeds, and for each attempt the challenge input, its value c̃ and the vector c' of the pick. -/
structure Aimed (G : Sharing) where
  (S : Signers G) (lead : Rec G) (seeds : Fin G.ρ.T → Seed) (hit : Fin G.ρ.K → Option (Bytes × Bytes × Challenge))
/-- count is the number of runs of Commit, and dead holds the runs that failed. For a view and an attempt, done holds the parties that responded, owed the
sum of their responses without masks, and given the sum of what they sent. -/
structure St (G : Sharing) where
  (key : Option (Vec 6 Fq)) (gid : Option Dig) (count : ℕ) (sessions dead : List (Rec G)) (books : Party G → Books G.ρ)
  (approved aimed : List Bytes) (flags : List (Flag G)) (joined : Dig → Option (Joined G)) (aims : Dig → Option (Aimed G))
  (tags : Dig × Party G × Party G → Option Tag) (done : Dig × Fin G.ρ.K → Finset (Party G)) (owed : Dig × Fin G.ρ.K → Vec 5 ℤ)
  (given : Dig × Fin G.ρ.K → Masked)
def St.start : St G := ⟨none, none, 0, [], [], fun _ => .empty, [], [], [], fun _ => none, fun _ => none, fun _ => none, fun _ => ∅, 0, 0⟩
def St.all (t : St G) : List (Rec G) := t.sessions ++ t.dead
def St.put (t : St G) (h : ℕ) (u : Rec G) : St G := { t with sessions := t.sessions.set h u }
def St.lose (t : St G) (h : ℕ) (u : Rec G) : St G :=
  { t.put h { u with stage := 0 } with books := update t.books u.i ((t.books u.i).closed u.slots) }
/-- What a step gives: a reply with the new state, or a failure, and the table. -/
abbrev Done (D : Draws G) (β : Type) := Option (β × St G) × Table D
def take (t : St G) (T : Table D) (h n : ℕ) (step : Rec G → Dig → PMF (Done D β)) : PMF (Option β × St G × Table D) :=
  t.sessions[h]?.elim (pure (none, t, T)) fun u =>
    (fun r => r.1.elim (none, t.lose h u, r.2) fun v => (some v.1, v.2, r.2)) <$>
      if u.stage = n ∧ n ≠ 0 then t.gid.elim (pure (none, T)) (step u) else pure (none, T)
/-- The place of a party among the signers. -/
def place (S : Signers G) (i : Party G) : Option (Fin G.ρ.T) := (List.finRange _).find? (S.at · = i)
/-- Each other honest signer has a session that meets P. -/
def St.Mates (t : St G) (S : Signers G) (i : Party G) (P : Rec G → Prop) : Prop := ∀ l ∈ S.honest.erase i, ∃ v ∈ t.sessions, v.i = l ∧ P v

/-! ## The steps -/
variable (a : Rho × Mat) (key : Key G) (t : St G) (T : Table D) (h : ℕ) (u : Rec G) (g : Dig)
/-- The state after Commit, for the reply r. -/
def entered (i : Party G) (r : Option (Dig × Dig × (Fin G.ρ.K → G.ρ.Index))) : St G := r.elim
  { t with count := t.count + 1, dead := .new t.count i 0 0 :: t.dead } fun r =>
  { t with count := t.count + 1, sessions := t.sessions ++ [.new t.count i 1 r] }
def commit (i : Party G) : PMF (Option (Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) × St G) := do
  let ok ← every <$> each G.ρ.K fun _ => D.nonce a.2 <$> D.coins
  let out ← D.short; let out' ← D.short'; let r ← unif (Dig × Dig × (Fin G.ρ.K → G.ρ.Index))
  let v := if ok.isSome ∧ ¬ out ∧ ¬ out' then some r else none
  pure (v, entered t i v)
section Open
variable (pk : Public) (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (n : Fin G.ρ.T) (vw : Dig) (sd : Seed)
  (y : Fin G.ρ.K → Pair) (keys : Fin G.ρ.K → G.ρ.Keys)
/-- The seeds and pads of all others, if this Open joins the view. -/
def joins : Option (Fin G.ρ.T → Seed × LowPads G.ρ) := if t.Mates S u.i fun v => v.stage = 2 ∧ v.vw = vw then
  found n sd fun m x p => T.low g (S.at m) x = some ((list m).1, some p) else none
def Rec.opened (first : ℕ) : Rec G :=
  { u with stage := 2, passed := 2, first := first, S := S, list := list, sums := sums, vw := vw, last := vw, sd := sd, y := y, pk := pk, file := F }
/-- The state and the table after Open, from the view, the table that holds it, and the draws. -/
def opened : St G × Table D :=
  let o := joins t T u g S list n vw sd
  let T' : Table D := update T (cell (.low g u.i sd)) (some (u.cm, some (lowPads a.2 u.sent y)))
  ({ t.put h (u.opened pk F S list sums vw sd y (t.books u.i).next) with
    books := update t.books u.i (((t.books u.i).opened G.ρ.ns).drawn G.ρ.K)
    joined := o.elim t.joined fun o => update t.joined vw (some ⟨S, list, sums, fun m => (o m).1,
      fun j => low (idx a.2 (y j)) + (low (sums j) - low (u.sent j) - ∑ m, (o m).2 j), keys, pk, F⟩) },
    o.elim T' fun o => puts G.ρ.K (fun j => cell (.order vw (fun m => (o m).1) j)) keys T')
def «open» : PMF (Done D Seed) := t.key.elim (pure (none, T)) fun k => (place S u.i).elim (pure (none, T)) fun n =>
  if list n = (u.cm, u.cm') ∧ (t.books u.i).att + G.ρ.K ≤ G.ρ.Qa ∧ (t.books u.i).Holds G.ρ.ns then do
    let r ← run (viewOf D g F S list sums) T
    let sd ← unif Seed; let y ← each G.ρ.K fun _ => D.laws.nonce a.2; let keys ← unif (Fin G.ρ.K → G.ρ.Keys)
    let v := opened a t r.2 h u g (a, k) F S list sums n r.1 sd y keys
    pure (some (sd, v.1), v.2)
  else pure (none, T)
end Open
section Refine
variable (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (lows : Fin G.ρ.T → LowPads G.ρ)
/-- The image of the offset and the set of each attempt, from the team or from the table. -/
def sets : Code D (Fin G.ρ.K → Option (Vec 6 Fq × G.ρ.Places)) := (t.joined u.vw).elim
  (each G.ρ.K fun j => (es j).elim (pure none) fun e =>
    (fun keys => offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ m, lows m j) keys e) <$> Code.ask D (.order u.vw sds j))
  fun J => pure fun j => (es j).bind (offer J.os (J.x j) (J.keys j))
/-- The outcome of Refine on one attempt: offset, places and refinement. -/
def outcome (y : Pair) (c : Option (Vec 6 Fq × G.ρ.Places)) : PMF (Option (Vec 6 Fq × G.ρ.Places × Vec 6 ℤ)) :=
  c.elim (pure none) fun c => Option.map (c.1, c.2, ·) <$> D.laws.finer a.2 y c.2
/-- The record after Refine, from the outcomes r, the strings v that are sent and the new view. -/
def Rec.refined (r : Fin G.ρ.K → Option (Vec 6 Fq × G.ρ.Places × Vec 6 ℤ)) (v : Fin G.ρ.K → G.ρ.Fine) (vw : Dig) : Rec G :=
  { u with
    stage := 3, passed := 3, sds := sds, es := es, lows := lows, vw' := vw, last := vw
    fine := fun j => (r j).elim 0 fun r => v j - steps r.2.1 r.2.2
    kept := fun j => (r j).map fun r => ⟨r.1, r.2.1, (u.y j).1, (u.y j).2 + r.2.2⟩ }
def refine : PMF (Done D (Fin G.ρ.K → Option G.ρ.Fine)) := u.S.elim (pure (none, T)) fun S => do
  let l ← run (Middle.lows D g S u.list sds).run T
  l.1.elim (pure (none, l.2)) fun lows => if ∀ J ∈ t.joined u.vw, J.seeds = sds then do
      let c ← run (sets (D := D) t u sds es lows) l.2
      let r ← each G.ρ.K fun j => outcome (D := D) a (u.y j) (c.1 j)
      let v ← unif (Fin G.ρ.K → G.ρ.Fine)
      let w ← run (Code.ask D (.view2 u.vw sds es)) c.2
      pure (some (fun j => (r j).map fun _ => v j, t.put h (u.refined sds es lows r v w.1)), w.2)
    else pure (none, l.2)
end Refine
section Reveal
variable (S : Signers G) (n : Fin G.ρ.T) (msg mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (vw : Dig) (sd : Seed)
/-- The seeds and pads of all others, if this Reveal aims the team. -/
def completes : Option (Fin G.ρ.T → Seed × HighPads G.ρ) :=
  if (t.joined u.vw).isSome ∧ t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw then
    found n sd fun m x p => T.high g (S.at m) x = some ((u.list m).2, some p) else none
/-- The candidates of one attempt, on the offsets of the team. -/
def aim (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (j : Fin G.ρ.K) : Step D (Fin G.ρ.k → Option (Bytes × Bytes × Challenge)) := do
  let o ← need others; let S' ← need (live j); let b ← need (u.kept j); let J ← need (t.joined u.vw); let e ← need (u.es j)
  let w := position (J.os e (beta (J.x j))) b.I (u.sums j - (u.sent j - idx a.2 (u.y j)) - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1)
    (S' - u.fine j - ∑ m, ((o m).2 j).2)
  let hs ← (listed D mu b.I w : Code D _)
  pure (chosen u.pk mu b.I w hs)
/-- The table once the ranks are written. -/
def ranked (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (ns : Fin G.ρ.K → Fin G.ρ.k) : Table D :=
  others.elim T fun o => puts G.ρ.K (fun j => cell (.rank vw (fun m => (o m).1) j)) ns T
/-- The pads p'' once the spare ones are drawn. -/
def Rec.fines (spare : Fin G.ρ.K → G.ρ.Fine) : Fin G.ρ.K → G.ρ.Fine := fun j => if (u.kept j).isSome then u.fine j else spare j
def Rec.revealed (spare : Fin G.ρ.K → G.ρ.Fine) : Rec G :=
  { u with stage := 4, passed := 4, sd' := sd, fine := u.fines spare, mu := mu, live := live, last := vw }
/-- The end of Reveal, from the seeds of the others, the picks with the table that holds the challenges, the ranks, the spare pads and the tags. -/
def revealed (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (hit : Fin G.ρ.K → Option (Bytes × Bytes × Challenge))
    (ns : Fin G.ρ.K → Fin G.ρ.k) (spare : Fin G.ρ.K → G.ρ.Fine) (τ : Party G → Tag) : Done D (Seed × (Party G → Tag)) :=
  let u' := u.revealed mu live vw sd spare
  (some ((sd, fun l => if l ∈ S.honest.erase u.i then τ l else 0), { t.put h u' with
    approved := msg :: t.approved, aimed := mu :: t.aimed
    aims := others.elim t.aims fun o => update t.aims vw (some ⟨S, u', fun m => (o m).1, hit⟩)
    tags := fun z => if z.1 = vw ∧ z.2.1 = u.i then some (τ z.2.2) else t.tags z }),
    ranked (update T (cell (.high g u.i sd)) (some (u.cm', some (highPads a.2 u.sent u.y (u.fines spare))))) vw others ns)
def reveal : PMF (Done D (Seed × (Party G → Tag))) := u.S.elim (pure (none, T)) fun S => (place S u.i).elim (pure (none, T)) fun n =>
  t.key.elim (pure (none, T)) fun k => if ∀ j, (live j).isSome → (u.kept j).isSome then do
    let m ← run (digest (Code.hash D) (.of a k) msg) T
    let w ← run (Code.ask D (.view3 u.last m.1 live)) m.2
    let sd ← unif Seed
    let others := completes t w.2 u g S n w.1 sd
    let r ← run (each G.ρ.K fun j => (aim (D := D) a t u n m.1 live others j).run) w.2
    let ns ← each G.ρ.K fun _ => residue G.ρ.k
    let spare ← unif (Fin G.ρ.K → G.ρ.Fine); let τ ← unif (Party G → Tag)
    pure (revealed a t r.2 h u g S msg m.1 live w.1 sd others (fun j => (r.1 j).bind (· (ns j))) ns spare τ)
  else pure (none, T)
end Reveal
/-- The attempt j as it is tested, and its flag. -/
def Rec.target (X : Aimed G) (j : Fin G.ρ.K) : Option (Ready G.ρ × Bytes) := do
  let _ ← u.live j; let k ← u.kept j; let x ← X.hit j; pure (⟨k.I, k.y, x.1, x.2.2⟩, x.2.1)
def flag (x : Centre) (v : Option (Ready G.ρ × Bytes)) : PMF (Option (Ready G.ρ × Bytes)) := v.elim (pure none) fun v =>
  (fun b : Bool => if b then some v else none) <$> if G.ρ.admits v.1.I v.1.c then D.laws.accept (theta v.1.I v.1.c x v.1.y) else pure false
def flagged (S : Signers G) (r : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) : St G :=
  { t.put h { u with stage := 5, passed := 5, ready := r } with
    flags := (List.finRange _).filterMap (fun j => (r j).map fun x => (u.i, S, u.last, j, x.1.input)) ++ t.flags }
def sign (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) : PMF (Done D (Fin G.ρ.K → Bool)) := u.S.elim (pure (none, T)) fun S => do
  let l ← run (highs' D g S u.list sds).run T
  ((t.aims u.last).filter fun X => l.1.isSome ∧ (∀ x ∈ S.honest.erase u.i, t.tags (u.last, x, u.i) = some (tags x)) ∧ X.seeds = sds).elim
    (pure (none, l.2)) fun X => do
      let r ← each G.ρ.K fun j => flag (D := D) (key.rest u.i S) (u.target X j)
      pure (some (fun j => (r j).isSome, flagged t h u S r), l.2)
/-- The state after a response whose value without masks is z, and which sent out. -/
def answered (j : Fin G.ρ.K) (r : Ready G.ρ) (z : Vec 5 ℤ) (out : Masked) : St G :=
  { t with
    books := update t.books u.i ((t.books u.i).answered (u.first + j % G.ρ.ns) r.I r.c)
    done := update t.done (u.last, j) (insert u.i (t.done (u.last, j))), owed := update t.owed (u.last, j) (t.owed (u.last, j) + z)
    given := update t.given (u.last, j) (t.given (u.last, j) + out) }
def respond (j : Fin G.ρ.K) : PMF (Done D Masked) := u.S.elim (pure (none, T)) fun S =>
  ((u.ready j).filter fun _ => (t.books u.i).MayAnswer (u.first + j % G.ρ.ns)).elim (pure (none, T)) fun r => do
    let z := r.1.y.1 + scale r.1.c (key.answering u.i S)
    let out ← if S.honest.erase u.i ⊆ t.done (u.last, j) then pure ((fun p => Int.cast ((t.owed (u.last, j) + z) p)) - t.given (u.last, j))
      else unif Masked
    pure (some (out, answered t u j r.1 z out), T)

variable (D)
def answer : (m : Move G) → St G × Table D → PMF (m.Reply D × St G × Table D)
  | .hash y, (t, T) => (fun r => (r.1, t, r.2)) <$> run (Code.hash D y) T
  | .ask c, (t, T) => (fun r => (r.1, t, r.2)) <$> run (Code.ask D c) T
  | .deal rest, (t, T) => let v := image a.2 (nearest (key.piece G.C))
    pure (if t.key.isSome then (none, t, T) else (some v, { t with key := some (v + rest) }, T))
  | .name gid, (t, T) => pure ((), if t.key.isSome ∧ t.gid = none then { t with gid := gid } else t, T)
  | .commit i, (t, T) => if t.gid.isSome ∧ i ∉ G.C.1 then (fun r => (r.1, r.2, T)) <$> commit (D := D) a t i else pure (none, t, T)
  | .open h F S list sums, (t, T) => take t T h 1 fun u g => «open» a t T h u g F S list sums
  | .refine h sds es, (t, T) => take t T h 2 fun u g => refine a t T h u g sds es
  | .reveal h msg live, (t, T) => take t T h 3 fun u g => reveal a t T h u g msg live
  | .sign h sds tags, (t, T) => take t T h 4 fun u g => sign key t T h u g sds tags
  | .respond h j, (t, T) => take t T h 5 fun u _ => respond key t T u j
  | .expire h, (t, T) => (fun r => ((), r.2)) <$> take (β := Unit) t T h 0 fun _ _ => pure (none, T)

/-! ## Records that agree -/
/-- Equal digests name one run, and equal views have equal inputs. -/
structure St.Sound (t : St G) : Prop where
  cm : ∀ u ∈ t.sessions, ∀ v ∈ t.sessions, u.i = v.i → u.cm = v.cm → u.run = v.run
  view : ∀ u ∈ t.sessions, ∀ v ∈ t.sessions, 2 ≤ u.passed → 2 ≤ v.passed → u.vw = v.vw → u.S = v.S ∧ u.list = v.list ∧ u.sums = v.sums ∧ u.pk = v.pk ∧ u.file = v.file
  last : ∀ u ∈ t.sessions, ∀ v ∈ t.sessions, 4 ≤ u.passed → 4 ≤ v.passed → u.last = v.last → u.vw = v.vw ∧ u.lows = v.lows ∧ u.mu = v.mu ∧
    u.live = v.live ∧ ∀ j, ∀ k ∈ u.kept j, ∀ k' ∈ v.kept j, (u.es j = v.es j ∧ k.o = k'.o) ∧ k.I = k'.I

/-! ## The chances in the middle game and behind the front -/
variable (w : Win) (p : Prog (Move G) (Move.Reply D) Forgery)
def judge' (o : Forgery) (t : St G) : Code D Prop := t.key.elim (pure False) fun v => forged (Code.hash D) (.of a v) o fun mu input =>
  t.Sound ∧ if w = .approval then mu ∉ t.aimed else ¬ Released t.flags input
def midWin : ℝ≥0∞ :=
  mean (lawWith (answer D a key) p (.start, fun _ => none)) fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1
def coreWin : ℝ≥0∞ := law (Core.run D.laws w a key
  (Prod.fst <$> p.serve (Front.answer D a) ⟨fun _ => none, none, none, [], fun _ => none, 0⟩)) (fun _ => none) True
/-- The new cells that a move can fill, and the errors for a collision or late preimage at one new cell, for a guess at one call, and for old cells at one
move, with at most Q cells and N runs of Commit. -/
def most (G : Sharing) : ℕ := G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2)
def cost (m : Move G) : ℕ := if m.isOracle then 1 else most G
def clash (Q N : ℕ) : ℝ≥0∞ := (Q + N) / 2 ^ 512
def guess (N : ℕ) : ℝ≥0∞ := N / 2 ^ 384
def stale (Q : ℕ) : ℝ≥0∞ := 3 * Q / 2 ^ 384 + 2 * Q / 2 ^ 512
/-- The direct game against the middle game. -/
def Hide : Prop := ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → ∀ (D : Draws G) a key w (p : Prog (Move G) (Move.Reply D) Forgery) q n,
  Law.Calls Move.isOracle p q → Law.Calls (!·.isOracle) p n → let Q := q + most G * n + 7
    directWin D a key w p ≤ midWin D a key w p + (Q * (guess n + clash Q n) + n * stale Q + (holders G * G.ρ.Qa : ℕ) / 2 ^ 256)
/-- The middle game against the core behind the front. -/
def Link : Prop := ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → 0 ≤ G.ρ.η * G.ρ.V0 → 0 ≤ G.ρ.η * G.ρ.VB → 0 ≤ G.ρ.P →
  ∀ (D : Draws G) a key w p, midWin D a key w p ≤ coreWin D a key w p
end RimeCapped.Levers.Any.Middle
