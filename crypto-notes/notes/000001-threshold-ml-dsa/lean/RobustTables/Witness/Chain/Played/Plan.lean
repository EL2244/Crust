import RobustTables.Statement.Chain.Translator
import RobustTables.Witness.Batches.Run.Plan
import RobustTables.Witness.Batches.Run.Phases
import RobustTables.Witness.Run.Play

/-! # An honest batch and its run for `u`: the coordinator, the hosts and the steps

No party is corrupt. The coordinator takes one batch to ready and then serves the run on the points that the batch gave. -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Wording Tallying Committing)
open RobustTools.Witness.Batch (Fn Sure host begin)
open Firm Firm.Course Batch
open RobustTables.Batch.Witness.Run (Choice Host Behind Goes Misses turns known)
open RobustTables.Witness.Run (collect message entered Served trueReply)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {Q : Type} {A : Q → Type} {α β : Type}

/-! ## The coordinator -/
section Script
variable (X : Rules F ∅ C') (c : Choice Y E)
open Batch.Witness.Run in
/-- One batch up to the taking of the results. It gives the name of the batch and its last digest. -/
def preparing : Batch.Player Y E (F.Dg × F.Dg) := do
  let _ ← asks (.key c.named)
  asks (.fix c.known c.marks c.beside)
  let ν ← all c.o.crew c.o.salt fun j => (fun a => (digest a).getD (c.o.salt j)) <$> asks (.draw j)
  let s := c.ask { c.o with salt := ν }
  let rid : F.Dg ← asks (.hash (.inl (.name (.inr s))))
  let o ← tally c (rid, none) (← all c.o.crew (fun _ => .refused) fun j => asks (.start j s))
  let (d, o) ← rounds X c (fun j => (digest (o j)).getD rid) (c.prog X).last 1 rid o
  let l ← tally c (rid, some d) o
  let _ ← all c.o.crew (fun _ => .refused) fun j => post j (.ready fun i => string (l i))
  let _ ← all c.o.crew (fun _ => False) fun j => asks (.collect j 1)
  pure (rid, d)
variable (R) in
/-- A player on batches, as a player of this game. -/
def up (P : Batch.Player Y E α) : Player E R α := P.via fun
  | .inl z => call (R := Two (fun _ => Out) (Act.Reply (E := E) (R := R))) (.inl z)
  | .inr x => call (R := Two (fun _ => Out) (Act.Reply (E := E) (R := R))) (.inr (.batch x))
variable (E) in
/-- A step of the run. -/
def turn (x : R.Turn ∅) : Player E R x.Reply := call (R := Two (fun _ => Out) (Act.Reply (E := E) (R := R))) (.inr (.run x))
/-- Runs `f j` for the listed parties in order, and notes the results. -/
def gather (f : p.Party → Player E R β) : List p.Party → (p.Party → β) → Player E R (p.Party → β)
  | [], m => pure m
  | j :: L, m => do gather f L (update m j (← f j))
variable (b : Name) (K : Finset Name)
/-- Runs `f` for each preparer. -/
def all (f : p.Party → Player E R (Option β)) : Player E R (p.Party → Option β) := gather f (Y.crew b).toList fun _ => none
variable (E)
/-- One reply to all preparers. It gives the next digest and the answers. -/
def round (n : ℕ) (g : R.Dg) (m : p.Party → R.Msg) : Player E R (R.Dg × (p.Party → Option (R.Msg ⊕ R.Dg))) := do
  let a : Option (R.Dg × R.Coins) ← turn E (.ask (.inl (.step (n + 1) g (collect R b n K m))))
  pure (a.elim g (·.1), ← all b fun j => turn E (.reply j b (collect R b n K m)))
/-- Root, reveals and list, under the last digest `g` and on the commitments `h`. -/
def tally (g : R.Dg) (h : p.Party → Option R.Dg) : Player E R Unit := do
  let ρ : Option R.Dg ← turn E (.ask (.inr (.root g fun j => if j ∈ Y.crew b then h j else none)))
  let e ← all b fun j => turn E (.root j b (ρ.getD g))
  let _ ← all b fun j => turn E (.list j b fun l => (e l).getD 0)
/-- The last `k + 1` replies and the tally. The script ends if a party stops. -/
def rounds : (k n : ℕ) → R.Dg → (p.Party → R.Msg) → Player E R Unit
  | 0, n, g, m => do let y ← round E b K n g m; tally E b y.1 fun j => (y.2 j).bind Sum.getRight?
  | k + 1, n, g, m => do
    let y ← round E b K n g m
    if ∀ j ∈ Y.crew b, y.2 j ≠ none then rounds k (n + 1) y.1 fun j => ((y.2 j).bind Sum.getLeft?).getD (m j) else pure ()
/-- The run on the batch `b` under the string `x`, with the known values `k` and `o`. -/
def serving (k : R.Known) (o : R.Offer) (x : Bytes) : Player E R Unit := do
  turn E (.fix k); turn E (.offer b o)
  let g : Option R.Dg ← turn E (.ask (.inl (.name (b, x))))
  let m ← all b fun j => turn E (.start j b x)
  rounds E b K (Sight.rounds R b - 1) 0 (g.getD (Classical.arbitrary _)) fun j => (m j).getD fun | .inl _ => 0 | .inr _ => 0
variable {E}
/-- The whole script. The set of audited attempts may read the name of the batch. It gives this name. -/
def script (code : F.Dg → Bytes) (K : F.Dg → Finset Name) (k : R.Known) (o : R.Offer) : Player E R F.Dg := do
  let y ← up R (preparing X c)
  serving E (Y.lot y.1 c.o.crew) (K y.1) k o (code y.2)
  pure y.1
end Script

/-! ## Hosts -/
section Hosts
variable (X : Rules F ∅ C') (N : ℕ) (late : Bool) (W : Ports E Q A) (code : F.Dg → Bytes) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds)
/-- The holders of `play`. -/
def acts : (x : Bytes ⊕ Act E R) → Hall R → Over R ∅ Q A (Two (fun _ => Out) Act.Reply x × Hall R)
  | .inl z, s => (·, s) <$> below (hashed z)
  | .inr x, s => act X N late W code key υ x s
/-- The run of a player under a key and the hidden streams of words and tallies, beside the oracles of the holders and of the run. -/
def played (ν : Shares → PMF Pair) (w : (R.words ∅).Table) (t : (R.tallying ∅).Table) (P : Player E R α) : Prog Q A (α × Hall R) :=
  aside (Inner.law ν) (tooled (trueTools w t) (.start _, ()) (P.serve (acts X N late W code key υ) {}))
variable (E R) in
/-- Functions for all oracles, and the hidden streams of words and tallies. -/
structure Point where
  (g : Fn E) (o : (z : Inner Y) → z.Val) (x : (z : R.Extra ∅) → z.Val) (w : (R.words ∅).Table) (t : (R.tallying ∅).Table)
variable (E R) in
/-- The state of the batches and the state of the tallies of runs. -/
abbrev Under := (E.Mem × E.Held) × (R.tallying ∅).commits.State
variable (ω : Point E R) (h : Host E A)
/-- The hash of tallies. -/
def Point.hash (z : (R.tallying ∅).commits.Hash) : R.Dg := ω.x (.inr z)
/-- The batches and the oracles of the holders. -/
def Point.low : (z : Q ⊕ Inner Y) → E.Mem × E.Held → PMF (Two A Inner.Val z × E.Mem × E.Held)
  | .inl z, e => fixed ω.g (h z e)
  | .inr z, e => .pure (ω.o z, e)
/-- All that the code of the holders calls. -/
def Point.tools : (z : ((Q ⊕ Inner Y) ⊕ R.Extra ∅) ⊕ R.Tool ∅) → Under E R → PMF (Two (Two (Two A Inner.Val) Course.Extra.Val) Tool.Reply z × Under E R)
  | .inl (.inl z), s => (ω.low h z s.1).map fun r => (r.1, r.2, s.2)
  | .inl (.inr z), s => .pure (ω.x z, s)
  | .inr (.inl z), s => .pure (Wording.real ω.w z, s)
  | .inr (.inr z), s => (fixed ω.hash (Tallying.steps (fun x _ => .pure (Tallying.real ω.t x, ())) (fun _ _ _ _ _ => True) False z (s.2, ()))).map
      fun y => (y.1, s.1, y.2.1)
/-- Each end of the script, from the state `s`, meets `P`. -/
def Ends (P : α → Hall R × Under E R → Prop) (S : Player E R α) (s : Hall R × Under E R) : Prop :=
  ∀ y ∈ (lawWith (under (ω.tools h) (acts X N late W code key υ)) S s).support, P y.1 y.2
end Hosts

/-! ## States -/
/-- The player makes no move of `Parties` and takes no look at `e_u`. -/
def Plain (P : Batch.Player Y E α) : Prop := Prog.Calls (fun | .inr (.move _) | .inr (.cover _) => true | _ => false) P 0
/-- All preparers have taken their results, from runs on one view `v` and on one table `T` of streams. -/
structure Taken (X : Rules F ∅ C') (o : Request F) (y : F.Dg × F.Dg) (s : Home Y) (e : E.Mem × E.Held) : Prop where
  ready : ∀ j ∈ o.crew, let b := Y.lot y.1 o.crew
    s.front.stage j b = .ready ∧ s.under j b = 1 ∧ j ∈ s.takers b ∧ ∀ z, o.Makes Y y.1 z → z ∈ s.has j
  results : ∃ (v : (F.setting ∅ C').View) (T : (F.setting ∅ C').Table), v.rid = y.1 ∧ v.now = y.2 ∧ ∀ j ∈ o.crew, ∃ (L : (F.setting ∅ C').Live) (m : Mine F),
    L.req.prog = o.program (X.layout o) ∧ L.view = v ∧ L.vals = (fun _ _ => none) ∧ L.car = 0 ∧ L.las = 0 ∧
    e.2.out j 1 = some (L.result T j) ∧ s.mine j = learn Y m y.1 o.crew (L.result T j)
variable (C' R) in
/-- The points that the preparers hold of the nonces `H` of a batch lie on polynomials of degree `f`, with the values `x` in the slots of the run. -/
def Share (b : Name) (H : Set Name) (x : Name → Pair) (named : Name → Named F.R) (mine : p.Party → Mine F) : Prop := ∀ j ∈ Y.crew b, ∀ a ∈ Y.firm.attempts b, a ∈ H →
  (∀ i, (mine j (some (.attempt a))).x₁ i j = F.R.pts₁.fill (F.R.slot₁ (R.slotOf a)) C'.1 ((x a).1 i) ((named a).x₁ i) j) ∧
  ∀ i, (mine j (some (.attempt a))).x₂ i j = F.R.pts₂.fill (F.R.slot₂ (R.slotOf a)) C'.1 ((x a).2 i) ((named a).x₂ i) j
variable (C') in
/-- The run on `b` may start under the string `x`, and the preparers hold the attempts `H`. -/
structure Ready (code : F.Dg → Bytes) (b : Name) (H : Set Name) (x : Bytes) (w : Hall R × Under E R) : Prop where
  runs : ∀ j ∈ Y.crew b, Runs w.1.home j b ∧ ∃ out, w.2.1.2.out j (w.1.home.under j b) = some out ∧ x = code out.digest
  takers : (w.1.home.takers b).Nonempty
  holds : ∀ j ∈ Y.crew b, ∀ a ∈ Y.firm.attempts b, .attempt a ∈ w.1.home.has j ↔ a ∈ H
  share : ∃ x named, Share C' R b H x named w.1.home.mine
  fresh : w.1.track = {} ∧ ¬ w.1.split ∧ w.1.home.front.chosen b = none ∧ w.2.2 = .start _
variable (C') in
/-- The pieces of the masks `r`, from the hidden pieces and the known ones. -/
def piecesOf (hid : Name → Fin 256 → Short) (s : Home Y) (b : Name) : Name → Sets p.Party p.f → Fin 256 → Short :=
  fun a => if a ∈ Y.firm.attempts b then update ((s.fixed.getD 0).1 a) C' (hid a) else 0
variable (C') in
/-- All preparers have passed with the set `K`, and hold the attempts `H`. Their points share nonces `x`, and their points of `û` come from pieces `r` and the true `e_u = u - r`. -/
structure Passed (key : Key) (b : Name) (K : Finset Name) (H : Set Name) (s : Hall R) : Prop where
  chosen : s.home.front.chosen b = some K
  stage : ∀ j ∈ Y.crew b, s.home.front.stage j b = .passed
  holds : ∀ j ∈ Y.crew b, ∀ a ∈ Y.firm.attempts b, .attempt a ∈ s.home.has j ↔ a ∈ H
  true : ∃ (x : Name → Pair) (named : Name → Named F.R) (r : Name → Sets p.Party p.f → Fin 256 → Short), Share C' R b H x named s.home.mine ∧
    ∀ j ∈ Y.crew b, ∀ a ∈ Y.firm.attempts b, a ∈ H → ∀ c, (s.home.mine j (some (.attempt a))).second c j = lifted (r a) (trueReply ⟨x, key.2, fun a => ∑ U, r a U⟩ a) c j
variable (C') in
/-- The end of the script: no two sets, and all have passed, unless the check folds and the coin of a level has met a node. -/
def Done (key : Key) (b : Name) (K : Finset Name) (H : Set Name) (s : Hall R) : Prop :=
  ¬ s.split ∧ (Passed C' key b K H s ∨ (R.blocks b ≠ none ∧ RobustTables.Witness.Run.Stopped b s.track))

variable (Y) in
/-- The attempts that a request makes under a name. -/
def made (o : Request F) (rid : F.Dg) : Set Name := {a | o.Makes Y rid (.attempt a)}
/-- No coin in an answer of the chain of the run meets a node. -/
def Clear (x : (z : R.Extra ∅) → z.Val) : Prop := ∀ n g y, ¬ SeedEngine.Meets R.node (show R.Dg × R.Coins from x (.inl (.step n g y))).2.2

/-! ## The steps -/
/-- A claim for all settings with no corrupt party, and all ports with a host. -/
def Always (S : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} (R : Y.firm.Course) [Fintype F.R.Slot] [Fintype F.R.R₁]
    {Q : Type} {A : Q → Type}, Rules F ∅ C' → ℕ → Bool → Ports E Q A → (F.Dg → Bytes) → Key → (F.Dg → Finset p.Party → F.Rounds) → Host E A → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C' : Sets p.Party p.f) (E : Extra (F.setting ∅ C')) (R : Y.firm.Course) [Fintype F.R.Slot] [Fintype F.R.R₁]
    (Q : Type) (A : Q → Type) (X : Rules F ∅ C') N late (W : Ports E Q A) code key υ (h : Host E A), S R X N late W code key υ h
/-- What holds at each end for all functions holds at each end of the run. -/
def FromPoints : Prop := Always fun {_ _ _ _ E} R _ _ _ _ X N late W code key υ h => ∀ (α : Type) (S : Player E R α) (P : α → Hall R → Prop) (g : Fn E) ν w t e,
  (∀ o x, Ends X N late W code key υ ⟨g, o, x, w, t⟩ h (fun a s => P a s.1) S ({}, e, .start _)) →
  ∀ y ∈ (fixed g ((played X N late W code key υ ν w t S).serve h e)).support, P y.1.1 y.1.2
/-- A plain player on batches changes the memory of the holders alone, and chooses no set. -/
def Lifts : Prop := Always fun {_ _ Y _ E} R _ _ _ _ X N late W code key υ h => ∀ (α : Type) (S : Batch.Player Y E α) (ω : Point E R) (s : Hall R) e τ Φ, Plain S →
  Goes X N late W key υ ω.g h S s.home e Φ → Ends X N late W code key υ ω h (fun a w => Φ a w.1.home w.2.1 ∧ w.1.track = s.track ∧ w.1.split = s.split ∧
    w.1.home.front.chosen = s.home.front.chosen ∧ w.2.2 = τ) (up R S) (s, e, τ)
/-- The batch ends with all results taken. -/
def Prepares : Prop := Always fun {_ _ Y _ E} _ _ _ _ _ X N late W _ key υ h => ∀ (c : Choice Y E) (g : Fn E) ε t, Behind X W h → Joined Y E X ε → c.Fits X →
  Misses (c.prog X) g → KeyTest key.2 →
  Plain (preparing X c) ∧ Goes X N late W key υ g h (preparing X c) {} (begin t) fun y s e => ∃ ν, Taken X { c.o with salt := ν } y s e
/-- Taken results share the nonces in the slots of the run. -/
def Shares : Prop := Always fun {_ F Y C' E} R _ _ _ _ X _ _ _ _ _ _ _ => ∀ (o : Request F) (t : Bytes) ε y (s : Home Y) (e : E.Mem × E.Held), Tied E R X ε →
  X.request t = some o → Taken X o y s e → ∃ x named, Share C' R (Y.lot y.1 o.crew) (made Y o y.1) x named s.mine
/-- The run passes on own points. -/
def Serves : Prop := Always fun {_ _ Y C' E} R _ _ _ _ X N late W code key υ h => ∀ (ω : Point E R) ε b (K : Finset Name) H k o x w, Behind X W h → Tied E R X ε →
  K ⊆ (Y.firm.attempts b).toFinset → ↑K ⊆ H → Ready C' code b H x w →
  Ends X N late W code key υ ω h (fun _ w => Done C' key b K H w.1 ∧ (Clear ω.x → Passed C' key b K H w.1)) (serving E b K k o x) w

end RobustTables.Chain.Witness.Played
