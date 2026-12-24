import Graupel.Adaptive.Keygen.Statement.Back
import Graupel.Adaptive.Keygen.Statement.Cell
/-! # Part (b) on the lattice engine

The forger below makes no guess. All parties run the engine's code on exact draws, under a common string with trapdoors at all
places. When a session passes, the forger reads the sum of all rows. From then on the least honest party carries, under the pads
of each round, the move from this sum to dummy secrets, coins and keys that the forger has drawn, and the offset of Back. So the
engine's own secrets play no part, and two parts of Theorem B in proofs/adaptive-graupel.md are not here: the factor for the chance of the two bits and the search for ρ. The
engine's hiding has 8 terms in each cell, as many as that theorem has for both ways. The trapdoors at the place of the party that never
falls cost 32 more terms of module-LWE.

The model is that of Network with the pads of Cell, with ideal channels, tosses and pair keys.

*Limits.* The claim is for one start of each party, so it says nothing on a key that is made at a retry. About 2.5 % of honest runs
stop at N = 128 (computed). The limits of Back hold here: the factor T stays on longRate, and the coins of a party are drawn given
its draws. This now covers the engine too, about 2 ^ 22.6 draws in the run of each party, each a weighted sum of up to 51 table
values. No code for these draws is written. Rejection takes about 2 ^ 162 table draws at N = 128, which leaves the figures no
content. Tables of partial sums would take about 2 ^ 51 steps (both computed; that they give the exact law is a guess). A look at
a pad counts as a call. Starts, replies, tapes and looks at tosses meet no count, and each new look at a toss draws 2 ^ 30.8 bytes.
No witness plays the game with pads on this engine or its run on dummy secrets. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Moulin.Engine (Setup Crs Trapdoor Echo Got Sent PartyProg Coins Body FirstDraws Field O Q0 Z Θ π0 cen pos rounded size nth scene
  soundnessError learning)
open Graupel.Keygen.Whole (Held Names Made Padded View Halves Public Stream Message lead checks price)
open Graupel.Keygen.Program (layout rules reduce draw Attacker held)
open Net (Seat Base Heard Cells World Opens alone rivals Caller static toss watch heard onward)
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)

/-! ## Exact draws in the engine -/
/-- Net.advance with exact draws, and with bytes that give them. -/
def advance {G : Setup} {α : Type} : PartyProg G α → List ℕ → PMF ((α ⊕ Sent G × (Got G → PartyProg G α)) × List ℕ)
  | .ret a, t => .pure (.inl a, t)
  | .coin m k, t => (unif (Fin (m + 1))).bind fun i => advance (k i) (i :: t)
  | .ask (.draw l) k, t => (l.pmf true).bind fun z => (given (Net.listing l.built t) (·.1 = z)).bind fun y => advance (k z) y.2
  | .ask (.send m) k, t => .pure (.inr (m, k), t)
variable {N} in
/-- World.settle on such draws. -/
def settle (w : World N) (j : Seat N) (i : ℕ) (d : Net.Digest N) (p : Moulin.Engine.Steps (Base N) (Net.Ends N)) :
    PMF (Option (Body (Base N)) × World N) :=
  (advance p.run (w.tape j)).map fun y => let w := { w with tape := update w.tape j y.2 }
    match y.1 with
    | .inr (m, k) => (some m.body, w.put j i ⟨d, some (m.echo, k), none⟩ m.echo)
    | .inl (some kept) => (some {}, w.put j i ⟨d, none, kept⟩ (some .final))
    | .inl none => (none, w.put j i ⟨d, none, none⟩ none)
/-- A start, which also gives the first draws. -/
def begin (s : Crs (Base N)) (j : Seat N) (i : ℕ) (w : World N) : PMF (Option (FirstDraws (Base N)) × Option (Body (Base N)) × World N) :=
  (advance (Moulin.Engine.drawn (G := Base N) j) (w.tape j)).bind fun y => y.1.elim (fun x => (settle { w with tape := update w.tape j y.2 } j i []
    ((scene (rules N N ∅ 0 0) s (Net.task _)).party j x)).map (some x, ·)) fun _ => .pure (none, none, w)
def goes (j : Seat N) (i : ℕ) (r : Heard N) (x : Got (Base N)) (a : Net.Run N) (w : World N) :=
  settle w j i (r :: a.dg) (a.wait.elim failure (·.2 x))

/-! ## One cell on exact draws -/
section
variable (h : Seat N)
/-- Net.serving with exact draws for all parties but h. It gives up once the adversary asks for a fall of h that the game would serve,
or if the static game refuses the pass. -/
def serving (s : Crs (Base N)) : (x : Net.Move T N F) → Prop × World N × Desk D × Net.Spare N →
    Caller T N F c h (x.Ans T N D F × Prop × World N × Desk D × Net.Spare N) := fun x (lost, w, k, p) =>
  let go y := (fun r => (r.1, lost, r.2, k, p)) <$> Net.engine N n k.fallen (toss T N F c h)
    (fun j i w => if j ≠ h then sample ((begin N s j i w).map (·.2)) else static T N F c h (.start h (Net.task _)) >>= watch T N F c h i [] w)
    (fun j i r x a w => if j ≠ h then sample (goes N j i r x a w) else
      static T N F c h (.reply i (heard h r) x.held 0) >>= watch T N F c h i (r :: a.dg) w) y w
  match x with
  | .start j => go (.inl j)
  | .reply j i r held => go (.inr (j, i, r, held))
  | .pass d => if ¬ w.passed ∧ w.Tagged k.fallen .final d then (fun y => ((), lost ∨ y = none, { w with passed := true },
      { k with run := { k.run with held := w.rows s d, round := fun _ => 22 } }, p)) <$>
        static T N F c h (.pass ((w.runs h).findIdx (·.dg = d)) ()) else pure ((), lost, w, k, p)
  | x => (fun r => (r.1, lost ∨ x = .base (.fall h.party) ∧ #k.fallen + 1 < T, r.2)) <$> Net.serving T N loads D F c n h s x (w, k, p)
/-- The forgery goes on if the layer has not given up, a session has passed, and h is the least party that never fell. -/
def ending (f : Forgery types) (u : Prop × World N × Desk D × Net.Spare N) : Forgery types :=
  if u.1 ∨ ¬ u.2.1.passed then { f with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.2.1.fallen f
def cell (A : Net.Padded.Adversary T N D F) : Attacker (alone T N F c h) N N (rivals N h) 0 := fun y => do
  let s := Net.string y.2; let f ← sample (Back.fitted D); let x ← sample (unif (Party → Party → Keygen.Whole.Point))
  let r ← (Net.Padded.padding T N D F A s).serve (serving T N loads D F c n h s) (False, ⟨fun _ => [], [], fun _ => [], false⟩,
    ⟨fun j => (f j).2, .start (update (fun j => (f j).1) h.party ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h.party 0) 0, ∅⟩, fun _ => none)
  pure (ending N D h r.1 r.2)
def forger (A : Net.Padded.Adversary T N D F) : After.Adversary After.ideal F T N :=
  Solo.forger T N F c h.party (reduce (alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A))
end

/-! ## Reading the sum of all rows -/
section
variable {N} (s : Crs (Base N)) (π : Trapdoor (Base N)) (V : Field (Base N) → O) (j : Seat N) (x : FirstDraws (Base N))
/-- The string with trapdoors at the places and rows that p names. -/
def planted (p : Seat N → Fin 32 → Prop) : Crs (Base N) :=
  { s with W := fun i g e => if p i g then pos Q0 (∑ l, (π i g).1 l * s.Ae l e + (π i g).2 e) else s.W i g e }
/-- The sum of the secret keys of all parties but j, and their part of each phase, from the sums V of the first round. -/
def otherKey : O := let m := (scene (rules N N ∅ 0 0) s (Net.task _)).first x 0
  ∑ g ∈ range 16, Z ^ g * nth (fun g => rounded Θ (cen Q0 (V (.line (.ub g)) - m (.line (.ub g)) -
    ∑ i with i ≠ j, ∑ e, (π i g).1 e * V (.line (.ua i e))))) g
def otherPhase (i : Fin 176) : O :=
  cen Moulin.Engine.Q ((π0 : ℤ) • (V (.ct i) - (scene (rules N N ∅ 0 0) s (Net.task _)).first x 0 (.ct i)) - s.a i * otherKey s π V j x)
/-- The whole key and the whole phases, as party j reads them, are short. Two short readings agree off a small set of strings. This
set and the tail of the first draws of h are the terms 2 ^ (-200) of the claim. -/
def Short : Prop := let D := scene (rules N N ∅ 0 0) s (Net.task _)
  size (otherKey s π V j x + x.w .sk) ≤ 2 ^ 28 ∧ ∀ i ∈ D.cts, size (otherPhase s π V j x i + D.phase x i) ≤ 2 ^ 72
/-- The sum of all rows of the session d, by the first short reading of a party outside C among those that who names. firsts
holds the first draws of the runs. -/
def total (who : Seat N → Prop) (w : World N) (firsts : Seat N → List (Option (FirstDraws (Base N)))) (C : Finset Party)
    (d : Net.Digest N) : Option Held :=
  let V := d.getLast?.elim 0 (·.body.ring); let D := scene (rules N N ∅ 0 0) s (Net.task _)
  (List.finRange N).findSome? fun j => do
    let i := (w.runs j).findIdx (·.dg = d); let k ← (← (w.runs j)[i]?).kept; let x ← ← (firsts j)[i]?; let out ← k.out
    guard (who j ∧ j.party ∉ C ∧ Short s π V j x)
    let v := D.values k.σ fun | .ph i => otherPhase s π V j x i | _ => 0
    pure (held (Keygen.Program.unlisted (out.held.map fun f => f.on v + f.2)))
end

/-! ## The run on dummy secrets -/
/-- The network, the first draws, the state of Pads, the move of the rows, how often the pads of each pair took it, and the parties
after round 22. The least honest party holds its rows plus the move. The run is lost if no reading was short. -/
structure Stage where
  (world : World N) (firsts : Seat N → List (Option (FirstDraws (Base N)))) (cover : Pads.Cover) (move : Held) (took : Party × Party → ℕ)
  (desk : Desk D) (lost : Bool)
/-- The calls of the ideal game, and private oracles for the streams, the pads and the tosses. -/
abbrev Under := Prog ((After.Call After.ideal F T N ⊕ Stream) ⊕ Pads.Edge ⊕ Echo × Net.Digest N)
  (Two (Two (After.Reply After.ideal F T N) Stream.Ans) (Two (fun _ => Padded) fun _ => Coins (Base N)))
/-- What the move y adds to a padded value in round ι on the view v. -/
def added (y : Held) (ι : ℕ) (v : View) : Padded := if ι = 30 then (0, 0, 0, v.check y) else v.share y 0 0 ι
/-- The state after the fall of party i. If it holds the move, the next honest party takes it, and so do their pads, so that the
messages that both have sent stay as they are. Nothing moves before a session has passed. -/
def Stage.handed (u : Stage N D) (i : Party) : Stage N D := let j := lead N (insert i u.desk.fallen); let y := u.desk.run.held
  if ¬ u.world.passed ∨ i ≠ lead N u.desk.fallen then u else { u with
    took := update u.took (i, j) (u.took (i, j) + 1)
    desk.run.held := update (update y i (y i - u.move)) j (y j + u.move)
    cover.check := update u.cover.check j (u.cover.check j - if 30 ≤ u.cover.round j then (u.cover.view j).check u.move else 0) }
variable (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded)
/-- A call of the later game or a look at a pad, by the layer of Pads over the parties of Back. -/
def later (x : Pads.Call T N F) (u : Stage N D) : Under T N F (x.Ans T N D F × Stage N D) :=
  (fun r => (r.1.1, { u with cover := r.1.2, desk := r.2.2 })) <$> (Pads.answer T N D F (Back.carry N o) x u.cover).serve (fun
    | .inl y, k => (Back.acting T N loads D F P d b y k).via fun z => call (Sum.inl z)
    | .inr z, k => (fun y => (y + u.took z.1 • added u.move z.2.1 z.2.2, k)) <$> call (Sum.inr (Sum.inl z))) (true, u.desk)
def answer (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop) : (x : Net.Move T N F ⊕ Pads.Edge) → Stage N D →
    Under T N F (Two (Net.Move.Ans T N D F) (fun _ => Option Padded) x × Stage N D) := fun x u =>
  let C := u.desk.fallen; let w := u.world; let toss (e : Echo) (y : Net.Digest N) : Under T N F (Coins (Base N)) := call (Sum.inr (Sum.inr (e, Net.root y)))
  match x with
  | .inr z => later T N loads D F P d b o (.inr z) u
  | .inl (.base (.fall i)) => (fun r => if r.1.isSome then r else (none, u)) <$>
      later T N loads D F P d b o (.inl (.inl (.fall i))) (u.handed N D i)
  | .inl (.base x) => later T N loads D F P d b o (.inl (.inl x)) u
  | .inl (.start j) => if j.party ∉ C ∧ (w.runs j).length < n then (fun r => (r.2.1, { u with
      world := r.2.2, firsts := update u.firsts j (u.firsts j ++ [r.1]) })) <$> sample (begin N s j (w.runs j).length (w.fresh j))
      else pure (none, u)
  | .inl (.reply j i r x) => (fun r => (r.1, { u with world := r.2 })) <$> Net.engine N n C toss (fun _ _ w => pure (none, w))
      (fun j i r x a w => sample (goes N j i r x a w)) (.inr (j, i, r, x)) w
  | .inl (.coin e y) => if Opens e ∧ w.Opened C e y then (fun x => (some x, u)) <$> toss e y else pure (none, u)
  | .inl (.pass y) => pure ((), if ¬ w.passed ∧ w.Tagged C .final y then
      let x := total s π who w u.firsts C y; let move := d.whole - x.getD 0; let rows := w.rows s y; let i := lead N C
      { u with world := { w with passed := true }, move, lost := x.isNone
               desk.run := { u.desk.run with held := update rows i (rows i + move), round := fun _ => 22 } } else u)
  | .inl (.tape j) => pure (if j.party ∈ C then w.tape j else [], u)
/-- The run on the dummy secrets κ, the string s and the trapdoors π. The forgery goes on if the run is not lost and keep holds
of the fallen parties. -/
def dummy (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop) (keep : Finset Party → Prop) (κ : Made) (A : Net.Padded.Adversary T N D F) :
    After.Adversary After.ideal F T N := fun y => aside Stream.dist (aside (laws (fun _ => unif _) fun _ => unif _) do
  let P ← sample (Back.publics y.1)
  let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  let b ← (Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inl (Sum.inr x)))
  let o := Back.offset P (Back.moved y.1.A y.1.t κ.s); let f ← sample (Back.fitted D); let x ← sample (unif _)
  let r ← (A s).serve (answer T N loads D F n P d (b.getD 0) o s π who) ⟨⟨fun _ => [], [], fun _ => [], false⟩, fun _ => [],
    .start (Back.carrier N o), 0, 0, ⟨fun j => (f j).2, .start (fun j => (f j).1) x 0, ∅⟩, false⟩
  pure (if ¬ r.2.lost ∧ keep r.2.desk.fallen then r.1 else { r.1 with sig := ⟨[], 0, fun _ => false⟩ }))
/-- Trapdoors for all places. -/
def trapdoors : Moulin.Engine.M (Trapdoor (Base N)) :=
  let g : Moulin.Engine.M (Fin 6 → O) := Moulin.Engine.family fun _ => Moulin.Engine.elt 16 (Coin.call (Moulin.Engine.Ask.gauss 3.2 0))
  Moulin.Engine.family fun _ => Moulin.Engine.family fun _ => do pure (← g, ← g)
/-- The layers below the ideal key generation, for the dummy secrets κ. -/
def lower (κ : Made) (B : After.Adversary After.ideal F T N) :=
  Back.fresh ((After.toCore Back.exactly).run (Back.central F T N (fun _ => ringElement κ.ok) (reseeded T N F B)))
/-- **The key-only forger that makes no guess.** -/
def oblivious (A : Net.Padded.Adversary T N D F) : Ladder.KeyOnly .rom := fun i => do
  let κ ← sample (given Made.law (·.bit = 1)); let s ← Moulin.Engine.draws Moulin.Engine.crs; let π ← Moulin.Engine.draws (trapdoors N)
  (Back.toForger c.late).run (lower T N F κ (dummy T N loads D F n (planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ A)) i
/-- The solver for row g of the trapdoor at the place of h. It plays the same run on the reading of h, and it counts a win only if h
is the least party that never falls. -/
def toTrapdoor (h : Seat N) (g : Fin 32) (A : Net.Padded.Adversary T N D F) (x : (Fin 6 → Fin 6 → O) × (Fin 6 → O)) : Closed Bool := do
  let κ ← sample (given Made.law (·.bit = 1)); let s ← Moulin.Engine.draws Moulin.Engine.crs; let π ← Moulin.Engine.draws (trapdoors N)
  let s := planted { s with Ae := fun e i => x.1 i e, W := update s.W h (update (s.W h) g x.2) } π fun i l => i ≠ h ∨ l < g
  (Back.judge c.late).run (lower T N F κ (dummy T N loads D F n s π (· = h) (lead N · = h.party) κ A)) ()

/-! ## The claim -/
/-- **Part (b) on the lattice engine.** Let e bound, for each guess, the engine's terms outside its factor and e' those inside it, let
a₀, a₁ and a₂ be as in Back.WayBack, and let a₃ bound the 32 terms for the trapdoors at the guessed place. -/
def WayBack : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Net.Padded.Adversary T N D F) qH M ε e e' a₀ a₁ a₂ a₃,
  let n := 1; 2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Net.Padded.Counted T N D F A qH M →
  (∀ h : Seat N, h.val < T → let ρ := rules N N (rivals N h) 0 n; let P := (draw (alone T N F c h) N N (rivals N h) 0).after layout
    let X := cell T N loads D F c n h A; let B := forger T N loads D F c n h A; let S := After.central F T N B
    P.trapdoorTerms ρ X ≤ e ∧ P.hidingTerms ρ X ≤ e' ∧ After.advCollision F T N B ≤ a₀ ∧
    After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S ≤ a₁ ∧
    advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
      (Back.longRate + 2 ^ (-20 : ℝ)) * Back.core c (Back.toLong c.late S) ≤ a₂ ∧
    ∑ g, learning 16 Q0 6 6 (toTrapdoor T N loads D F c n h g A) ≤ a₃) →
  let m := calls (qH + 9 * M) (M + 1)
  Net.Padded.forge T N loads D F c n A ≤ Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * T * (e + soundnessError n +
    Moulin.Engine.factor n * (e' + checks (qH + 9 * M) + price (bound m ε (a₀ + m / 2 ^ 256) a₁
      (Back.back a₂ (Back.core c (oblivious T N loads D F c n A) / T + a₃ + (n + 1) * 2 ^ (-200 : ℝ))))))
/-- The same with x in place of the generator's term and y in place of the chance of both key-only forgers. -/
def WayBackWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ T N loads D (E : Evaluator) (F : Primitives E) (c : Count) (A : Net.Padded.Adversary T N D F) qH M ε e e' a₀ a₁ a₂ a₃,
  let n := 1; let core (K : Ladder.KeyOnly .rom) := (if c.late then 2 ^ (1.21 : ℝ) else 1) * y K + 2 ^ (-197 : ℝ)
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Net.Padded.Counted T N D F A qH M →
  (∀ h : Seat N, h.val < T → let ρ := rules N N (rivals N h) 0 n; let P := (draw (alone T N F c h) N N (rivals N h) 0).after layout
    let X := cell T N loads D F c n h A; let B := forger T N loads D F c n h A; let S := After.central F T N B
    P.trapdoorTerms ρ X ≤ e ∧ P.hidingTerms ρ X ≤ e' ∧ After.advCollision F T N B ≤ a₀ ∧ After.Ideal.table c.late S +
      x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S ≤ a₁ ∧
    advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
      (Back.longRate + 2 ^ (-20 : ℝ)) * core (Back.toLong c.late S) ≤ a₂ ∧
    ∑ g, learning 16 Q0 6 6 (toTrapdoor T N loads D F c n h g A) ≤ a₃) →
  let m := calls (qH + 9 * M) (M + 1)
  Net.Padded.forge T N loads D F c n A ≤ Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * T * (e + soundnessError n +
    Moulin.Engine.factor n * (e' + checks (qH + 9 * M) + price (bound m ε (a₀ + m / 2 ^ 256) a₁
      (Back.back a₂ (core (oblivious T N loads D F c n A) / T + a₃ + (n + 1) * 2 ^ (-200 : ℝ))))))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, WayBackWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → WayBackWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen.NetBack
