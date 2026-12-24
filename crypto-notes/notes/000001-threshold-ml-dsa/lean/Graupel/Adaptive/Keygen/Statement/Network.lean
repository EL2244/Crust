import Graupel.Adaptive.Keygen.Statement.Claim
import Graupel.Keygen.Program.Statement.Joined
/-! # Graupel with no dealer under adaptive corruption, on the lattice engine

Rounds 0 to 22 run the engine's own code on the program of key generation (Keygen.Program), and parties may fall in these
rounds too. A fall shows all coins that the party drew in all its runs, down to the bytes of its samplers. When all honest
parties have passed the final check of one session, each party takes its own rows into the game of Game.

*Ideal, as in Moulin.Engine.Network:* a digest is the list of common replies, a tag of an echo is an entry of a log, a nonce is the number of its run, and the
common string is uniform. An echo passes if all parties that are honest at that time have tagged the digest. Openings have no
pads, and the adversary names the pad on the field Ko.
*Tosses.* In the specification a party opens its piece with its echo, on whatever digest it holds, and the total reads the
commitments in the first reply. So a toss is a uniform value for each echo and first reply. It shows once each honest party whose
run stands in this reply has sent the echo in this run. A coordinator can thus read several tosses and then pick its victims.
First replies that differ in their sums alone have independent tosses here and equal ones in the specification, so a step from real
messages must go by cells.
*Coins* are independent uniform values. The specification derives them from hk and one string, and a fall also shows hk, the
ML-KEM key, the pair keys and the unopened pieces of tosses. None of these exists here.
*The joint* is that of Keygen.Program.Statement.Dealerless. Only the rows cross it, and only the first session that passes
goes on. Each party starts at most n runs. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Setup Crs Echo Got Sent Steps PartyProg Coins Body scene)
open Graupel.Keygen.Whole (Held)
open Graupel.Keygen.Program (rules held)

/-! ## Runs on listed coins -/
/-- A sampler on uniform coins, which are added to the list c. -/
def listing {α : Type} : Coin.P α → List ℕ → PMF (α × List ℕ)
  | .ret a, c => .pure (a, c)
  | .coin n k, c => (unif (Fin (n + 1))).bind fun i => listing (k i) (i :: c)
  | .ask _ k, c => listing (k 0) c
/-- Runs a party up to its next message or its end. -/
def advance {G : Setup} {α : Type} : PartyProg G α → List ℕ → PMF ((α ⊕ Sent G × (Got G → PartyProg G α)) × List ℕ)
  | .ret a, c => .pure (.inl a, c)
  | .coin n k, c => (unif (Fin (n + 1))).bind fun i => advance (k i) (i :: c)
  | .ask (.draw l) k, c => (listing l.built c).bind fun z => advance (k z.1) z.2
  | .ask (.send m) k, c => .pure (.inr (m, k), c)

/-! ## The network -/
/-- The committee in the engine's terms. The code of a party does not read the set C, and a run that deals nothing does not read
the engine's threshold, which is N here. -/
abbrev setup (N : ℕ) (C : Finset Party) : Setup := Graupel.Keygen.Program.setup N N C 0
/-- All parties run the engine, and nothing is dealt. The engine's model calls such a task a batch. -/
def task (G : Setup) : Moulin.Engine.Task G := ⟨.batch univ 0 0 4⟩
variable (N : ℕ)
abbrev Seat := Fin N
abbrev Base : Setup := setup N ∅
/-- The common part of a reply, the cells that it hides for one party, and what a party keeps after the final check. -/
abbrev Heard := Moulin.Engine.Common (Base N)
abbrev Cells := Fin 192 → Moulin.Engine.Cell → Moulin.Fp
abbrev Ends := Moulin.Engine.Kept (Base N)
abbrev Digest := List (Heard N)
/-- A run: the common replies so far, the steps that wait for a reply, and what the party keeps after the final check. -/
structure Run where
  (dg : Digest N) (wait : Option (Option Echo × (Got (Base N) → Steps (Base N) (Ends N)))) (kept : Option (Ends N))
/-- The runs of each party, the tags, the coins of each party, and whether a session has passed. -/
structure World where (runs : Seat N → List (Run N)) (tags : List (Seat N × Echo × Digest N)) (tape : Seat N → List ℕ) (passed : Bool)
variable {N}
def Seat.party (j : Seat N) : Party := .ofNat 128 j.val
/-- The first reply, which names the tosses of a digest. -/
def root (d : Digest N) : Digest N := d.getLast?.toList
namespace World
variable (w : World N) (C : Finset Party)
def Tagged (e : Echo) (d : Digest N) : Prop := ∀ j : Seat N, j.party ∉ C → (j, e, d) ∈ w.tags
/-- Party j has sent the echo e in its run c, on any digest. -/
def Sent (j : Seat N) (e : Echo) (c : ℕ) : Prop := ∃ d, (j, e, d) ∈ w.tags ∧ ∃ r ∈ d.getLast?, r.nonces j = .inl c
/-- So has each honest party whose run stands in the first reply of d. -/
def Opened (e : Echo) (d : Digest N) : Prop := ∀ j : Seat N, j.party ∉ C → ∀ r ∈ d.getLast?, ∀ c, r.nonces j = .inl c → w.Sent j e c
/-- Run c of party j becomes a, with the tag e if there is one. -/
def put (j : Seat N) (c : ℕ) (a : Run N) (e : Option Echo) : World N :=
  { w with runs := update w.runs j ((w.runs j).set c a), tags := e.toList.map (j, ·, a.dg) ++ w.tags }
/-- Run c of party j goes on with the steps p, on the digest d. If all tests pass, it tags the final echo. -/
def settle (j : Seat N) (c : ℕ) (d : Digest N) (p : Steps (Base N) (Ends N)) : PMF (Option (Body (Base N)) × World N) :=
  (advance p.run (w.tape j)).map fun y => let w := { w with tape := update w.tape j y.2 }
    match y.1 with
    | .inr (m, k) => (some m.body, w.put j c ⟨d, some (m.echo, k), none⟩ m.echo)
    | .inl (some kept) => (some {}, w.put j c ⟨d, none, kept⟩ (some .final))
    | .inl none => (none, w.put j c ⟨d, none, none⟩ none)
/-- A new run of party j. -/
def fresh (j : Seat N) : World N := { w with runs := update w.runs j (w.runs j ++ [⟨[], none, none⟩]) }
/-- The tests on the reply r to run c of party j: its own nonce in the first reply, which may list no run that has not started (no party can test this, and it
stands for nonces that nobody guesses), and the echo e on the digest d. -/
def Takes (j : Seat N) (c : ℕ) (d : Digest N) (e : Option Echo) (r : Heard N) : Prop :=
  (d = [] → r.nonces j = .inl c ∧ ∀ i m, r.nonces i = .inl m → m < (w.runs i).length) ∧ ∀ n ∈ e, w.Tagged C n d
/-- The rows that each party keeps from its run on the digest d. -/
def rows (s : Crs (Base N)) (d : Digest N) (i : Party) : Held := Moulin.Engine.nth (fun j : Seat N =>
  (((w.runs j).find? (·.dg = d)).bind (·.kept)).elim 0 fun k => k.out.elim 0 fun out =>
    held (Keygen.Program.unlisted (out.held.map ((scene (rules N N ∅ 0 0) s (task _)).share j k.σ)))) i
end World
/-- The echoes that open a toss. -/
def Opens (e : Echo) : Prop := e = .one ∨ e = .two ∨ e = .three
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)
/-- A call of the later game, a start, a reply, a look at a toss, the pass of a session, and the coins of a fallen party. -/
inductive Move
  | base (x : Call T N F) | start (j : Seat N) | reply (j : Seat N) (c : ℕ) (r : Heard N) (held : Cells)
  | coin (e : Echo) (d : Digest N) | pass (d : Digest N) | tape (j : Seat N)
abbrev Move.Ans : Move T N F → Type
  | base x => Call.Ans T N D F x | start _ | reply .. => Option (Body (Base N)) | coin .. => Option (Coins (Base N))
  | pass _ => Unit | tape _ => List ℕ
/-- The moves in rounds 0 to 22, where begin and goes give the steps of a run and toss gives the tosses. -/
def engine {Q : Type} {R : Q → Type} (C : Finset Party) (toss : Echo → Digest N → Prog Q R (Coins (Base N)))
    (begin : Seat N → ℕ → World N → Prog Q R (Option (Body (Base N)) × World N))
    (goes : (j : Seat N) → ℕ → Heard N → Got (Base N) → Run N → World N →
      Prog Q R (Option (Body (Base N)) × World N)) :
    (Seat N ⊕ Seat N × ℕ × Heard N × Cells) → World N →
      Prog Q R (Option (Body (Base N)) × World N)
  | .inl j, w => if j.party ∉ C ∧ (w.runs j).length < n then begin j (w.runs j).length (w.fresh j) else pure (none, w)
  | .inr (j, i, r, held), w => ((w.runs j)[i]?.filter fun _ => j.party ∉ C).elim (pure (none, w)) fun a =>
      a.wait.elim (pure (none, w)) fun y => if w.Takes C j i a.dg y.1 r then do
        let x ← (y.1.filter Opens).elim (pure (0, 0, 1, 0)) (toss · a.dg)
        goes j i r ⟨r.body, held, 0, x, 0, none⟩ a w
      else pure (none, w.put j i ⟨a.dg, none, none⟩ none)
/-- A party's own steps. -/
def begin (s : Crs (Base N)) (j : Seat N) (i : ℕ) (w : World N) : PMF (Option (Body (Base N)) × World N) :=
  w.settle j i [] do (scene (rules N N ∅ 0 0) s (task _)).party j (← OptionT.lift (Moulin.Engine.drawn (G := Base N) j))
def goes (j : Seat N) (i : ℕ) (r : Heard N) (x : Got (Base N)) (a : Run N) (w : World N) :
    PMF (Option (Body (Base N)) × World N) := w.settle j i (r :: a.dg) (a.wait.elim failure (·.2 x))
/-- The oracles of Game, and the tosses. -/
abbrev Code := Prog (Ask ⊕ Echo × Digest N) (Two Ask.Ans fun _ => Coins (Base N))
def later {α : Type} (p : Keygen.Code α) : Code N α := p.via fun z => call (Sum.inl z)
def answer (s : Crs (Base N)) : (x : Move T N F) → World N × (host T N loads D F c).S →
    Code N (x.Ans T N D F × World N × (host T N loads D F c).S) := fun x (w, u) =>
  let C := fallen T N F u.2.2.1; let toss (e : Echo) (d : Digest N) : Code N (Coins (Base N)) := call (Sum.inr (e, root d))
  let go y := (fun r => (r.1, r.2, u)) <$> engine N n C toss (fun j i w => sample (begin N s j i w))
    (fun j i r x a w => sample (goes N j i r x a w)) y w
  match x with
  | .base x => (fun r => (r.1, w, r.2)) <$> later N ((host T N loads D F c).answer x u)
  | .start j => go (.inl j)
  | .reply j i r held => go (.inr (j, i, r, held))
  | .coin e d => if Opens e ∧ w.Opened C e d then (fun x => (some x, w, u)) <$> toss e d else pure (none, w, u)
  | .pass d => if ¬ w.passed ∧ w.Tagged C .final d then
      (fun u => ((), { w with passed := true }, u)) <$> later N ((host T N loads D F c).enter (w.rows s d) u) else pure ((), w, u)
  | .tape j => pure (if j.party ∈ C then w.tape j else [], w, u)
abbrev Adversary := Crs (Base N) → Prog (Move T N F) (Move.Ans T N D F) (Forgery types)
/-- The chance that A forges under the key that a party stored while it was honest. -/
def forge (A : Adversary T N D F) : ℝ := (Env.random (laws (laws Query.law Graupel.Keygen.Whole.Stream.dist) fun _ => unif _)).Pr do
  let s ← Moulin.Engine.draws Moulin.Engine.crs; let y ← later N (host T N loads D F c).init
  let r ← (A s).serve (answer T N loads D F c n s) (⟨fun _ => [], [], fun _ => [], false⟩, y.2)
  later N ((host T N loads D F c).last r.1 r.2.2)
end Graupel.Adaptive.Keygen.Net
