import Graupel.Adaptive.Keygen.Statement.NetBack
import Graupel.Adaptive.Keygen.Statement.Rounds
/-! # Part (b) on real messages in all rounds

The forger below makes no guess. It runs the real code of all parties in the game of Rounds on tables of its own, on exact draws
and under a common string with trapdoors at all places. Tags, tosses, commitments and dealt points are real. At the first last echo
that passes, it reads the sum of all rows as NetBack does. From then on the least honest party pads its shares with the move to dummy
secrets and with the offset of Back. At its fall, the pads that it or the next honest party has read for their pair take both.
Stored keys and coin keys of honest parties come from the layers below, and the forger writes them at falls.

*Limits.* The claim is for one start of each party, and for adversaries that read a tag of rounds 0 to 22 between two honest parties
only under names from a set that is fixed ahead without the default name, and that give honest pairs no name from this set (Discreet). This narrows the game
of Rounds, and KeyedBack joins RoundsKeyed to it. No claim bounds what the filter takes, and no witness wins the narrowed game.
The limits of Rounds, Wired, Back and NetBack hold here: there are no keys and no
KEM, the factor T stays on longRate and on all guesses, the guesses are paid on the way back too, the coins of a party are drawn given
its exact draws with no code for this, work and looks at tags and secret streams are not counted, and no witness plays the run on dummy secrets. RoundsBackCosts says when the claim gains. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Finset Function Common Common.Threshold Graupel.Falls MoulinUnaided.EngineWire
open Moulin.Engine (Crs Trapdoor FirstDraws O Q0 soundnessError learning)
open Graupel.Keygen.Whole (Held Names Made Draw Point Padded View Halves Public Stream follows through honest lead checks price)
open Graupel.Keygen.Links (Tools Order Lines among used guesses)
open Graupel.Keygen.Program (layout rules reduce draw Attacker)
open Net (Seat Base World rivals)
open Wire (Spare Vault Over Notes note noting)
open Rounds (Joint Front Toss Tag tracked tosses)
variable (T N : ℕ) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## Exact draws in rounds 23 to 32 -/
/-- The draws of each party, with its coins for masks and for errors. -/
abbrev Tapes := Party → Draw × Keygen.Links.Coins × Keygen.Links.Coins
def drawn (y : Keygen.Links.Coins × Keygen.Links.Coins) : Draw := { Keygen.Links.masks y.1.1 with e := Keygen.Links.errors y.2.2.1 }
/-- Exact draws, with coins that give them if there are such coins. -/
def tapes : PMF Tapes := indep fun _ => Back.exact.bind fun f => (given (unif _) (drawn · = f)).map (f, ·)
/-- A party that has sent m and stands at a takes the draws f in place of those that its coins gave. -/
def exacted {Λ : Tools} (f : Draw) (a : Keygen.Links.Seat Λ) (m : Keygen.Links.Message) : Keygen.Links.Seat Λ × Keygen.Links.Message :=
  if T ≤ a.me.val then (a, m) else if a.round = 23 then ({ a with draw := { f with e := 0 } },
    { m with padded := m.padded + used 23 (a.view.share 0 (f.own - a.draw.own) 0 23) })
  else if a.round = 24 then ({ a with draw := f }, { m with rows := f.rows a.view.table }) else (a, m)
variable {T N F} in
/-- Before an honest party i reads its coins, their cell is written. -/
def primed {Λ : Tools} {Q : Type} {R : Q → Type} (y : Tapes) (k : Wire.Desk Λ) (i : Party) : Order Λ → Over Λ R Unit
  | .begin s .. => if (k.seats i).round = 22 then note (.write (.inr (.inr (.masks s i))) (y i).2.1) else pure ()
  | .reply (.opened x ω) .. => let d := (k.seats i).hist
    if (k.seats i).round = 23 then note (.write (.inr (.inr (.errors d.1 i (d.1, .inr (.opened x ω) :: d.2)))) (y i).2.2) else pure ()
  | _ => pure ()
/-- The tables answer, and other calls pass. -/
def tabled {Λ : Tools} {Q α : Type} {R : Q → Type} (p : Over Λ R α) : Prog Q R α :=
  Prod.fst <$> p.serve (fun | .inl x, t => (·, t) <$> call x | .inr x, t => noting Λ x t) (fun _ => none : Notes Λ)
variable {F} in
/-- The sum of the points of all parties in S that have dealt, at each place. It names the shares that no honest party holds,
which the layers below read, in one way for the cell and for the run with no guess. -/
def spread {Λ : Tools} {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans) (k : Wire.Desk Λ) (S : Party → Prop) (x : Party → RQ) :
    Over Λ R (Party → RQ) := (fun y j => if j ∈ honest N k.fallen then x j else coefficientElement (∑ i, y i j : Point).1) <$>
  among (fun i => S i ∧ i.val < T ∧ (k.said i 24).isSome) fun i => through T N i (k.seats i).draw.dealt <$>
    among (· ∈ follows T N i) fun j => Prod.fst <$> k.vault.real N ask k.fallen (.inr (.point i j true (k.seats i).dealt))
/-- The layer of Wired on such coins for all parties but h, with these shares. -/
def priming (Λ : Tools) (h : Party) (e : Spare) (y : Tapes) (x : Wire.Call Λ T N F ⊕ Names) (k : Wire.Desk Λ) :
    Wire.Under T N F Λ (Tamper.Named (Wire.Call.Ans Λ T N F) Names x × Wire.Desk Λ) := do
  match x with
  | .inl (.order i o) => if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i o
  | _ => pure ()
  let r ← (Wire.serving Λ T N h loads F e false x k).via fun
    | .inl (.inl (.change z)) => do
      Wire.solo' T N F (.change { z with shares := ← spread T N (toSolo T N F) k (· ≠ h) z.shares })
    | z => call z
  pure (match x, r with
    | .inl (.order i _), (some m, k') => if i = h then (some m, k') else
      let z := exacted T (y i).1 (k'.seats i) m; (some z.2, { k' with seats := update k'.seats i z.1 })
    | _, r => r)
def wired (Λ : Tools) (h : Party) (A : Wire.Adversary Λ T N F) : (solo T N h F c).Adversary := fun _ => do
  let e ← sample Spare.law; let y ← sample tapes
  (fun r => kept N h r.2.fallen r.1) <$> tabled ((A ()).serve (priming T N loads F Λ h e y) (.start Λ))

/-! ## The moves of Rounds, with a test on the last echo -/
variable {N} (J : Joint N)
/-- All honest parties have ended their runs on the digest of run i of party j. This holds at a pass but for a guessed tag. -/
def Agreed (w : World N) (C : Finset Party) (j : Seat N) (i : ℕ) : Prop :=
  ∃ a ∈ (w.runs j)[i]?, ∀ k : Seat N, k.party ∉ C → ∃ b ∈ w.runs k, b.dg = a.dg ∧ b.kept.isSome
variable {T J F} in
def agreeing {Q : Type} {R : Q → Type} (P : Rounds.Parts T J F R) (x : Rounds.Move T J F) (u : Front J × Finset Party) :
    Prog Q R (x.Ans T J F × Front J × Finset Party) := match x with
  | .pass j i t => if Agreed u.1.world u.2 j i then tracked 1 P (.pass j i t) u else pure (false, u)
  | x => tracked 1 P x u

variable (shown : J.KeyName → Prop)
/-- A move that is allowed while the parties of C have fallen. A look at a tag of two honest parties needs a shown name, and a reply
gives no shown name for an honest peer. -/
def Fitting (C : Finset Party) : Rounds.Move T J F → Prop
  | .look z => shown z.1.1 ∨ z.2.2.1.party ∈ C ∨ z.2.2.2.1.party ∈ C
  | .reply j _ _ _ _ names => ∀ k : Seat N, k ≠ j → k.party ∉ C → ¬ shown (names k.party)
  | _ => True
def downed : (x : Rounds.Move T J F) → x.Ans T J F → Finset Party → Finset Party
  | .late (.fall i), some _, C => insert i C | _, _, C => C
/-- The program makes allowed moves alone. -/
def Discreet {α : Type} : Finset Party → Prog (Rounds.Move T J F) (Rounds.Move.Ans T J F) α → Prop
  | _, .ret _ => True
  | C, .draw _ k => ∀ b, Discreet C (k b)
  | C, .ask x k => Fitting T F J shown C x ∧ ∀ r, Discreet (downed T F J x r C) (k r)
/-- The adversary, where the other looks and replies are refused. -/
def narrowed (A : Rounds.Adversary T J F) : Rounds.Adversary T J F := fun s => Prod.fst <$> (A s).serve (fun
  | .look z, C => (·, C) <$> if Fitting T F J shown C (.look z) then call (Rounds.Move.look z) else pure none
  | .reply j i r x t n, C => (·, C) <$> if Fitting T F J shown C (.reply j i r x t n) then call (Rounds.Move.reply j i r x t n) else pure none
  | x, C => (fun r => (r, downed T F J x r C)) <$> call x) (∅ : Finset Party)

/-! ## One cell on exact draws -/
section
variable (h : Seat N)
/-- Rounds.far with exact draws for all parties but h. The pass of h is left to serving. -/
def far (s : Crs (Base N)) : Rounds.Parts T J F (Two (Rounds.Upper.Ans T J loads F c h) (Tosses.Call.Ans (J.plan ∅))) :=
  let P := Rounds.far T J loads F c h s
  { P with begin := fun j i w => if j ≠ h then sample ((NetBack.begin N s j i w).map (·.2)) else P.begin j i w
           goes := fun j i r x a w => if j ≠ h then sample (NetBack.goes N j i r x a w) else P.goes j i r x a w
           enter := fun j i k => if j ≠ h then P.enter j i k else pure () }
/-- The layer gives up once the adversary asks for a fall of h that the game would serve, or if the static game refuses the pass. -/
def serving (s : Crs (Base N)) (x : Rounds.Move T J F) (u : Prop × Front J × Finset Party) :
    Rounds.Under T J loads F c h (x.Ans T J F × Prop × Front J × Finset Party) := do
  let r ← agreeing (far T loads F c J h s) x u.2
  let refused : Prop ← if u.2.1.went h.party = none ∧ r.2.1.went h.party ≠ none then
    (· = none) <$> Rounds.static T J loads F c h (.pass 0 ()) else pure False
  pure (r.1, u.1 ∨ refused ∨ x = .late (.fall h.party) ∧ #u.2.2 + 1 < T, r.2)
/-- The forgery goes on if the layer has not given up and h has gone on to round 23. -/
def cell (A : Rounds.Adversary T J F) : Attacker (Rounds.after T J loads F c h) N N (rivals N h) 0 := fun y => let s := Net.string y.2
  aside (fun _ => unif Key) ((fun r => if r.1.2.1 ∨ r.1.2.2.1.went h.party = none then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else r.1.1) <$>
    ((A s).serve (serving T loads F c J h s) (False, .start J, ∅)).serve (Rounds.tossing T J loads F c h) (.init _))
def forger (A : Rounds.Adversary T J F) : After.Adversary After.ideal F T N := Solo.forger T N F c h.party
  (wired T N loads F c J.late h.party (reduce (Rounds.after T J loads F c h) N N (rivals N h) 0 1 (cell T loads F c J h A)))
end

/-! ## The later rounds on dummy secrets -/
section
variable {T F} {Λ : Tools} (N) (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (e : Spare) (y : Tapes)
abbrev Lower (Λ : Tools) (T N : ℕ) (F : Primitives E) := Over Λ (Two (After.Reply After.ideal F T N) Stream.Ans)
def lower {α : Type} (p : Below T N F α) : Lower Λ T N F α := p.via fun x => call (Sum.inl x)
/-- The real store, but for stored keys and coin keys. Party l adds o to its share in round 23. -/
def keeping (C : Finset Party) (l : Party) : (x : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ) → Vault Λ →
    Lower Λ T N F (Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ) x × Vault Λ)
  | .inr (.pad i ι s x), w => w.real N (relay T N F P) C (.inr (.pad i ι s (if i = l ∧ ι = 23 then x + o else x)))
  | .inr (.stored i j s), w => if j ∈ C then (·.2.2, w) <$> note (.fill (w.cell i j s) (e.named (min i j, max i j))) else pure (0, w)
  | .inr (.coinKey ..), w => pure (0, w)
  | x, w => w.real N (relay T N F P) C x
/-- What the echoes give but for a guess, as in Wire.Desk.Sound. Party i moves to a on the order r. -/
def Echoed (k : Wire.Desk Λ) (i : Party) (r : Order Λ) (a : Keygen.Links.Seat Λ) : Prop := let s := k.seats i
  (s.round = 28 ∨ 30 ≤ s.round → ∀ j ∈ honest N k.fallen, j ≠ i → k.said j s.round = some (s.hist, s.view) ∧
    k.vault.store.1.names j i = k.vault.store.1.names i j ∧ match r with
      | .reply (.vows x) .. => x j = (k.seats j).vow | .reply (.openings x) .. => x j = (k.seats j).opening | _ => True) ∧
  (s.round = 31 → ∀ g ∈ k.handle, a.group = g)
/-- The parties, the history and the view on which each has read pads for each round, and the move. -/
structure Stage (Λ : Tools) where (desk : Wire.Desk Λ) (read : Party → ℕ → Option (Λ.Hist × View)) (move : Option Held)
/-- One order to party i, where party l holds the move. The first store names the change. -/
def ordered (l : Party) (u : Stage Λ) (i : Party) (r : Order Λ) : Lower Λ T N F (Option Keygen.Links.Message × Stage Λ) := do
  let k := u.desk; let a := k.seats i
  primed y k i r
  let z ← (({ a with held := a.held + if i = l then u.move.getD 0 else 0 } : Keygen.Links.Seat Λ).step T N loads r).serve
    (keeping N P o e k.fallen l) k.vault
  let a' := { z.1.2.2 with held := a.held }
  let u := { u with read := if z.1.1.isSome then update u.read i (update (u.read i) a'.round (a'.hist, a'.view)) else u.read }
  if z.1.1.isSome ∧ ¬ Echoed N { k with vault := z.2 } i r a' then
    pure (none, { u with desk := { k with seats := update k.seats i { a with round := 0 }, vault := z.2 } }) else
  let k' := { k with seats := update k.seats i a', vault := z.2
                     said := if z.1.1.isSome then update k.said i (update (k.said i) a'.round (a'.hist, a'.view)) else k.said }
  (z.1.2.1.filter fun _ => k.handle.isNone).elim (pure (z.1.1.elim (none, { u with desk := k' }) fun m =>
      let x := exacted T (y i).1 a' m; (some x.2, { u with desk := { k' with seats := update k'.seats i x.1 } }))) fun p => do
    let keys ← k.keys N 0 e (relay T N F P); let v := a.view
    let x ← spread T N (relay T N F P) k (fun _ => True) fun j => coefficientElement fun n => v.opened (.ok n) + (k.seats j).points.1 n
    lower N (call (Sum.inl (Sum.inl (Sum.inr (Back.settle d.made b v (Back.totalOf d v) x keys (some p.handle))))))
    pure (z.1.1, { u with desk := { k' with handle := p.handle } })
/-- The cell of the pad that party i read with j for its message of round ι, and what the move and the offset add there. -/
def Stage.pad (u : Stage Λ) (i j : Party) (ι : ℕ) : Option (Λ.Paired Λ.Name Λ.Hist × Padded) := (u.read i ι).map fun z =>
  (Wire.turned (u.desk.vault.store.2 i) ((u.desk.vault.store.1.names i j, min i j, max i j), min i j, max i j, .pad (if ι = 30 then 31 else ι) z.1),
    NetBack.added (u.move.getD 0) ι z.2 + if ι = 23 then o else 0)
def shifted (z : Λ.Paired Λ.Name Λ.Hist × Padded) : Lower Λ T N F Unit := do
  let x : Lines ← note (.read (.inr (.inl z.1))); note (.write (.inr (.inl z.1)) (x.1 + z.2, x.2))
/-- At the fall of the least honest party i, the pads of i and the next one j take the move and the offset. Party i added these pads and
j took them off, so the old messages of i now read no move, and those of j read it. -/
def Stage.handing (u : Stage Λ) (i : Party) : Lower Λ T N F Unit := let j := lead N (insert i u.desk.fallen)
  if i ≠ lead N u.desk.fallen then pure () else [23, 25, 26, 27, 28, 29, 30].forM fun ι => do
    (u.pad o i j ι).elim (pure ()) (shifted N)
    ((u.pad o j i ι).filter fun z => (u.pad o i j ι).map (·.1) ≠ some z.1).elim (pure ()) (shifted N)
/-- The answers to the calls of Wire. -/
def acting : (x : Wire.Call Λ T N F) → Stage Λ → Lower Λ T N F (x.Ans Λ T N F × Stage Λ)
  | .move x, u => (·, u) <$> if Wire.Open Λ T N F u.desk.seats x then lower N (pass T N F x) else pure (refusal T N F x)
  | .stream z, u => (·, u) <$> lower N (relay T N F P (.inr z))
  | .hash x, u => (·, u) <$> note (.read (.inl x))
  | .order i r, u => if i ∉ honest N u.desk.fallen then pure (none, u) else ordered N loads P d b o e y (lead N u.desk.fallen) u i r
  | .fall j, u => let k := u.desk
    if N ≤ j.val then pure (none, u) else lower N (pass T N F (.corrupt j)) >>= (·.elim (pure (none, u)) fun g => do
      let g := (Wire.trim N g.1, g.2.map (Wire.trim N))
      u.handing N o j; k.shows T N 0 e j 0 g.1.secrets.share g.1.secrets.keys
      pure (some (k.seats j, if (k.seats j).round = 32 then g else blank T N j), { u with desk := { k with fallen := insert j k.fallen } }))
  | .look z, u => if Wire.Shown u.desk.fallen z then (fun x => (some x, u)) <$> note (.read (.inr z)) else pure (none, u)
  | .seat j x, u => pure ((), { u with desk.seats := update u.desk.seats j { u.desk.seats j with held := x, round := 22 } })
end

/-! ## The run on dummy secrets -/
/-- The later rounds, the tosses and tags, and two records: the first draws of a run, and the sum of all rows. -/
abbrev Calls := Wire.Call J.late T N F ⊕ (Toss J ⊕ Tag J) ⊕ (Seat N × Option (FirstDraws (Base N)) ⊕ World N × Net.Digest N)
abbrev Calls.Ans : Calls T F J → Type :=
  Two (Wire.Call.Ans J.late T N F) (Two (Two (Tosses.Call.Ans _) fun _ => Key) fun _ => Unit)
/-- The parties' own code in the engine, on exact draws, in the world w. -/
def near (s : Crs (Base N)) (w : World N) : Rounds.Parts T J F (Calls.Ans T F J) where
  later x := call (Sum.inl x)
  toss x := call (Sum.inr (Sum.inl (Sum.inl x)))
  tag z := call (Sum.inr (Sum.inl (Sum.inr z)))
  begin j i w := do let r ← sample (NetBack.begin N s j i w); call (R := Calls.Ans T F J) (.inr (.inr (.inl (j, r.1)))); pure r.2
  goes j i r x a w := sample (NetBack.goes N j i r x a w)
  enter j i k := do
    call (R := Calls.Ans T F J) (.inr (.inr (.inr (w, ((w.runs j)[i]?.map (·.dg)).getD []))))
    call (R := Calls.Ans T F J) (.inl (.seat j.party (Rounds.rows s j k)))
/-- The tosses, the tags, the first draws, whether no reading was short, and the later rounds. -/
abbrev Deck := Tosses.State (J.plan ∅) × Tab (fun _ : Tag J => Key) × (Seat N → List (Option (FirstDraws (Base N)))) × Bool × Stage J.late
section
variable (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (e : Spare) (y : Tapes) (s : Crs (Base N)) (π : Trapdoor (Base N))
  (who : Seat N → Prop)
def deck : (x : Calls T F J) → Deck J → Lower J.late T N F (x.Ans T F J × Deck J)
  | .inl x, (t, g, f, l, u) => (fun r => (r.1, t, g, f, l, r.2)) <$> acting N loads P d b o e y x u
  | .inr (.inl (.inl x)), (t, v) => (fun r => (r.1, r.2, v)) <$> sample (Tosses.host true x t)
  | .inr (.inl (.inr z)), (t, g, v) => (g z).elim ((fun x => (x, t, update g z x, v)) <$> sample (unif Key)) fun x => pure (x, t, g, v)
  | .inr (.inr (.inl (j, x))), (t, g, f, v) => pure ((), t, g, update f j (f j ++ [x]), v)
  | .inr (.inr (.inr (w, z))), (t, g, f, l, u) => pure ((), t, g, f, if u.move.isSome then (l, u) else
      let x := NetBack.total s π who w f u.desk.fallen z; (x.isNone, { u with move := d.whole - x.getD 0 }))
end
/-- The run on the dummy secrets κ, the string s and the trapdoors π, as NetBack.dummy. -/
def dummy (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop) (keep : Finset Party → Prop) (κ : Made)
    (A : Rounds.Adversary T J F) : After.Adversary After.ideal F T N := fun t => aside Stream.dist do
  let P ← sample (Back.publics t.1)
  let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  let b ← (Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inr x))
  let o := Back.offset P (Back.moved t.1.A t.1.t κ.s); let e ← sample Spare.law; let y ← sample tapes
  let r ← tabled (((A s).serve (fun x u => agreeing (near T F J s u.1.world) x u) (.start J, ∅)).serve
    (deck T loads F J P d (b.getD 0) o e y s π who) (.init _, fun _ => none, fun _ => [], false, ⟨.start _, fun _ _ => none, none⟩))
  pure (if ¬ r.2.2.2.2.1 ∧ keep r.2.2.2.2.2.desk.fallen then r.1.1 else { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ })
/-- **The key-only forger that makes no guess.** -/
def oblivious (A : Rounds.Adversary T J F) : Ladder.KeyOnly .rom := fun i => do
  let κ ← sample (given Made.law (·.bit = 1)); let s ← Moulin.Engine.draws Moulin.Engine.crs; let π ← Moulin.Engine.draws (NetBack.trapdoors N)
  (Back.toForger c.late).run (NetBack.lower T N F κ
    (dummy T loads F J (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ A)) i
/-- The solver for row g of the trapdoor at the place of h, as NetBack.toTrapdoor. -/
def toTrapdoor (h : Seat N) (g : Fin 32) (A : Rounds.Adversary T J F) (x : (Fin 6 → Fin 6 → O) × (Fin 6 → O)) : Closed Bool := do
  let κ ← sample (given Made.law (·.bit = 1)); let s ← Moulin.Engine.draws Moulin.Engine.crs; let π ← Moulin.Engine.draws (NetBack.trapdoors N)
  let s := NetBack.planted { s with Ae := fun e i => x.1 i e, W := update s.W h (update (s.W h) g x.2) } π fun i l => i ≠ h ∨ l < g
  (Back.judge c.late).run (NetBack.lower T N F κ (dummy T loads F J s π (· = h) (lead N · = h.party) κ A)) ()

/-! ## The claims -/
section
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Rounds.Adversary T J F) (qH q M m : ℕ) (ε e e' a₀ a₁ a₂ a₃ : ℝ)
/-- Back.core with y for the chance of a key-only forger. -/
def weighed (K : Ladder.KeyOnly .rom) : ℝ := (if c.late then 2 ^ (1.21 : ℝ) else 1) * y K + 2 ^ (-197 : ℝ)
/-- The bounds e, e' and a₀ to a₃ of NetBack.WayBack, with x for the generator's term. -/
def Terms : Prop := ∀ h : Seat N, h.val < T → let ρ := rules N N (rivals N h) 0 1
  let P := (draw (Rounds.after T J loads F c h) N N (rivals N h) 0).after layout
  let X := cell T loads F c J h A; let B := forger T loads F c J h A; let S := After.central F T N B
  P.trapdoorTerms ρ X ≤ e ∧ P.hidingTerms ρ X ≤ e' ∧ After.advCollision F T N B ≤ a₀ ∧ After.Ideal.table c.late S +
    x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S ≤ a₁ ∧
  advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
    (Back.longRate + 2 ^ (-20 : ℝ)) * weighed c y (Back.toLong c.late S) ≤ a₂ ∧
  ∑ g, learning 16 Q0 6 6 (toTrapdoor T loads F c J h g A) ≤ a₃
def limit : ℝ := let n := calls (qH + 6 * M) (M + 1); let g := tosses q m + guesses q M
  Real.exp (N * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * T * (2 * g + e + soundnessError 1 +
    Moulin.Engine.factor 1 * (e' + g + checks (qH + 6 * M) + price (bound n ε (a₀ + n / 2 ^ 256) a₁
      (Back.back a₂ (weighed c y (oblivious T loads F c J A) / T + a₃ + g + 2 * 2 ^ (-200 : ℝ))))))
end
/-- **Part (b) on real messages**, with x for the generator's term and y for the chance of both key-only forgers. -/
def WayBackWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) (c : Count) shown (A : Rounds.Adversary T J F) qH q M m ε e e' a₀ a₁ a₂ a₃,
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → ¬ shown default → (∀ s, Discreet T F J shown ∅ (A s)) →
  Rounds.Counted T J F A qH q M m → Terms T loads F c J x y A e e' a₀ a₁ a₂ a₃ →
  Rounds.forge T J loads F c 1 A ≤ limit T loads F c J y A qH q M m ε e e' a₀ a₁ a₂ a₃
/-- Each adversary meets the premise after the filter. -/
def Filters : Prop := ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) shown A s, Discreet T F J shown ∅ (narrowed T F J shown A s)
def WayBack : Prop := WayBackWith (advantage Graupel.generator) (World.rom.nma65 true)
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, WayBackWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → WayBackWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen.RoundsBack
