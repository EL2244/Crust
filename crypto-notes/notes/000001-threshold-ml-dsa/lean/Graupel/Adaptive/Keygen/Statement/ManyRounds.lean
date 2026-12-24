import Graupel.Adaptive.Keygen.Statement.Many
import Graupel.Adaptive.Keygen.Statement.Rounds
/-! # Many key generations on real messages under adaptive corruption

This is the game of Rounds in which a party may go on to round 23 in each of its runs. A session is named by its nonces, and it has
parties, a key store, a state of signing and a record of its own. Sessions share the oracles, G and the random function of the
secret streams. A fall reaches all sessions, and a forgery under the key of any session wins. The win is split by the least party
h that never falls. All runs of h go to one static game. Over the ideal engine a second layer guesses the session among the Q that
go on, and it runs the other sessions itself. So the engine's terms are paid T times and the later terms T Q times.

*More than the protocol gives.* The specification lets a party go on to round 24 in one run alone and store one share. Here it may
do both in each session, and the caps of signing count for each key. *Differences.* There is one committee. At most Q sessions go
on, by a refusal that is no code of a party. The tags of rounds 0 to 22 are public, so each run of each party can open a session
alone, and the refusal never fires only if Q ≥ N n. The figures take Q = n, and at Q = N n they are up to 7 bits worse. The proof of Theorem B in
proofs/adaptive-graupel.md guesses among the runs of h, with no such cap. The streams of the coins of rounds 23 to 29 read no name of a session. The guesses of
tags and openings are paid in each term, where Theorem B pays once. At Q = 2 ^ 20 and 2 ^ 180 calls of G they cost 2 ^ (-129.4)
at T = 2 and 2 ^ (-123.4) at T = 128. Each forger runs all other sessions and keeps their streams, up to about 2 ^ 94 bytes at
2 ^ 64 messages (all computed). All other remarks of Rounds hold here too: no keys exist, looks at tags and secret streams
meet no count, and no claim counts work. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo)
open Graupel.Keygen.Links (Tools)
open Graupel.Keygen.Whole (Held Names Host handed honest checks price)
open Graupel.Keygen.Program (layout rules reduce rest draw Attacker everyChance)
open MoulinUnaided.EngineWire
open Net (Seat Base World rivals heard named)
open Rounds (Joint Nonces Line Toss Tag tested rows cells tossed unread tosses)
set_option exponentiation.threshold 512
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ)

/-! ## The later rounds -/
abbrev Stage := Wire.Stage J.late T N F
/-- A call in a session, a fall, the name for the next rows from the engine, and rows for a party. -/
inductive Among
  | within (s : Nonces N) (x : Wire.Call J.late T N F) | fall (i : Party) | name (s : Nonces N) | seat (s : Nonces N) (j : Party) (x : Held)
abbrev Among.Ans : Among T J F → Type
  | within _ x => Option (x.Ans J.late T N F) | fall _ => Option (List (Keygen.Links.Seat J.late × State E × List (State E)))
  | name _ | seat .. => Unit
variable {T J F} in
/-- The calls of oracles, streams and G and the looks need no session. An order to begin names its session. -/
def Shared : Wire.Call J.late T N F → Prop | .move (.oracle _) | .stream _ | .hash _ | .look _ => True | _ => False
variable {T J F} in
def Fits (s : Nonces N) : Wire.Call J.late T N F → Prop | .order _ (.begin a ..) => a = s | .fall _ | .seat .. => False | _ => True
/-- A new session, after the falls of the parties of L. -/
def fresh (L : List Party) : Stage T J F := (false, Keygen.Links.Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅),
  ⟨⟨Keygen.Whole.View.start.table, L.map .corrupt⟩, blank T N, ()⟩, [])
variable {T J F}
def fell (i : Party) (v : Stage T J F) : Stage T J F := (v.1, v.2.1, v.2.2.1, { v.2.2.2.1 with log := v.2.2.2.1.log.add (.corrupt i) }, v.2.2.2.2)
def shown (i : Party) (v : Stage T J F) := (v.2.1 i, v.2.2.2.1.state i)
/-- An honest party takes its rows once. -/
def seated (L : List Party) (j : Party) (x : Held) (v : Stage T J F) : Stage T J F :=
  if j ∈ honest N L.toFinset ∧ (v.2.1 j).round = 21 then (v.1, update v.2.1 j { v.2.1 j with held := x, round := 22 }, v.2.2) else v
/-- The list with the session s, which begins with a if it is new and fewer than Q have begun, and with f applied to it. -/
def placed {σ : Type} (l : List (Nonces N × σ)) (s : Nonces N) (a : σ) (f : σ → σ) : List (Nonces N × σ) :=
  (if l.lookup s = none ∧ l.length < Q then l ++ [(s, a)] else l).map fun y => if y.1 = s then (s, f y.2) else y
variable (T J F)
/-- The next name, the fallen parties with the last one first, and the sessions. -/
abbrev Halls (σ : Type) := Nonces N × List Party × List (Nonces N × σ)
/-- The answers. Party o, if there is one, cannot fall, and it takes its rows from the engine alone. -/
def halls (o : Option Party) : (x : Among T J F) → Halls (N := N) (Stage T J F) → Wire.Code J.late (x.Ans × Halls (N := N) (Stage T J F))
  | .within s x, (a, L, l) => if Shared x then (fun r => (some r.1, a, L, l)) <$> Wire.answer J.late T N loads F (.inl x) (fresh T J F L) else
      ((l.lookup s).filter fun _ => Fits s x).elim (pure (none, a, L, l)) fun v => (fun r => (some r.1, a, L,
        l.map fun y => if y.1 = s then (s, r.2) else y)) <$> Wire.answer J.late T N loads F (.inl x) v
  | .fall i, (a, L, l) => pure (if Many.Falls T N L i ∧ some i ≠ o then
      (some (l.map fun y => shown i y.2), a, i :: L, l.map fun y => (y.1, fell i y.2)) else (none, a, L, l))
  | .name s, (_, u) => pure ((), s, u)
  | .seat s j x, (_, L, l) => pure ((), s, L, placed Q l s (fresh T J F L) (if some j = o then id else seated L j x))
/-- A party has stored in the named session, and the forgery counts there. -/
def won (f : Nonces N × Forgery types) (u : Halls (N := N) (Stage T J F)) : Wire.Code J.late Prop := (u.2.2.lookup f.1).elim (pure False) fun v =>
  ((∃ i, (v.2.1 i).round = 32) ∧ ·) <$> Wire.onAsk J.late (onQuery ((model F T N).forged 4 (c.new T N F v.2.2.2.2) f.2 v.2.2.2.1))

/-! ## The game -/
/-- A call in a session, a fall, the last echo of a run, and the other moves of Rounds. -/
inductive Move
  | within (s : Nonces N) (x : Wire.Call J.late T N F) | fall (i : Party) | pass (j : Seat N) (i : ℕ) (tags : Seat N → Key)
  | early (x : Rounds.Move T J F)
abbrev Move.Ans : Move T J F → Type
  | within _ x => Option (x.Ans J.late T N F) | fall i => (Among.fall i : Among T J F).Ans | pass .. => Bool | early x => Option (x.Ans T J F)
/-- The runs, the run on which each party went on in each session, the runs that went on, and the fallen parties. -/
structure Desk where
  (front : Rounds.Front J) (went : Party → Nonces N → Option (Line J × Net.Digest N)) (gone : Seat N → ℕ → Prop) (fallen : Finset Party)
variable {T J F} in
/-- The moves, where P gives the steps in the engine, later the later rounds and enter the entry of rows into a session. -/
def moves {X : Type} {R : X → Type} (P : Rounds.Parts T J F R) (later : (x : Among T J F) → Prog X R x.Ans)
    (enter : Seat N → ℕ → Nonces N → Net.Ends N → Prog X R Unit) : (x : Move T J F) → Desk J → Prog X R (x.Ans × Desk J)
  | .within s (.order i (.begin _ _ _ keys)), u => (u.went i s).elim (pure (none, u)) fun y =>
      (·, u) <$> later (.within s (.order i (.begin s y.2 y.1.names keys)))
  | .within s x, u => (·, u) <$> later (.within s x)
  | .fall i, u => (fun r => (r, if r.isSome then { u with fallen := insert i u.fallen } else u)) <$> later (.fall i)
  | .pass j i t, u => let l := u.front.lines j i
    ((u.front.world.runs j)[i]?.bind fun a => a.kept.bind fun k => l.nonces.map (a, k, ·)).elim (pure (false, u)) fun (a, k, s) =>
      if j.party ∈ u.fallen ∨ u.gone j i then pure (false, u) else do
      if ¬ (← tested P.tag u.fallen l j .final a.dg (fun _ => []) t) then pure (false, u) else
      (fun _ => (true, { u with
        went := update u.went j.party (update (u.went j.party) s (l, a.dg)), gone := fun j' i' => u.gone j' i' ∨ j' = j ∧ i' = i })) <$> enter j i s k
  | .early (.late _), u | .early (.pass ..), u => pure (none, u)
  | .early x, u => (fun r => (some r.1, { u with front := r.2 })) <$> Rounds.moves n P u.fallen x u.front
def Desk.start : Desk J := ⟨.start J, fun _ _ => none, fun _ _ => False, ∅⟩
abbrev Adversary := Crs (Base N) → Prog (Move T J F) (Move.Ans T J F) (Nonces N × Forgery types)
/-- The parties' own steps in the engine. -/
def own (s : Crs (Base N)) : Rounds.Parts T J F (Two (Among.Ans T J F) (Rounds.Below.Ans J)) :=
  ⟨fun x => pure (unread T J F x), fun x => call (Sum.inr (Sum.inr x)), fun z => call (Sum.inr (Sum.inl (Sum.inr z))),
    fun j i w => sample (Net.begin N s j i w), fun j i r x a w => sample (Net.goes N j i r x a w), fun _ _ _ => pure ()⟩
def ownMoves (s : Crs (Base N)) := moves n (own T J F s) (fun x => call (Sum.inl x))
  fun j _ a k => call (R := Two (Among.Ans T J F) (Rounds.Below.Ans J)) (.inl (.seat a j.party (rows s j k)))
def below : (x : Among T J F ⊕ Rounds.Below J) → Halls (N := N) (Stage T J F) →
    Prog (Rounds.Below J) (Rounds.Below.Ans J) (Two (Among.Ans T J F) (Rounds.Below.Ans J) x × Halls (N := N) (Stage T J F))
  | .inl x, v => cells J (halls T J loads F Q none x v)
  | .inr z, v => (·, v) <$> call z
/-- **The chance that A forges** under the key of the session that it names, with real commitments and tosses. -/
def forge (A : Adversary T J F) : ℝ := (Env.random (laws (Wire.Cell.law J.late) fun _ => unif Key)).Pr (Prod.fst <$> Prog.serve
  (fun | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) (do
    let s ← Moulin.Engine.draws Moulin.Engine.crs
    let r ← ((A s).serve (ownMoves T J F n s) (.start J)).serve (below T J loads F Q) (default, [], [])
    cells J (won T J F c r.1.1 r.2) : Prog (Rounds.Below J) (Rounds.Below.Ans J) Prop) (.init _))

/-! ## The layer for one party -/
variable (h : Seat N)
/-- The later protocol of the static game, where the engine hands rows to h alone. -/
@[reducible] def after : Host (Nonces N × Forgery types) where
  S := Halls (N := N) (Stage T J F)
  Z := Wire.Cell J.late
  Q := Among T J F
  I := Unit
  V := Wire.Cell.Ans J.late
  R := Among.Ans T J F
  ν := Wire.Cell.law J.late
  init := pure ((), default, [], [])
  enter x u := pure (u.1, u.2.1, placed Q u.2.2 u.1 (fresh T J F u.2.1) (seated u.2.1 h.party (x h.party)))
  answer := halls T J loads F Q h.party
  last f u := (Keygen.Whole.lead N u.2.1.toFinset = h.party ∧ ·) <$> won T J F c f u
abbrev Static := Moulin.Engine.Move (rest (after T J loads F c Q h) N N (rivals N h) 0).face
abbrev Upper := Static T J loads F c Q h ⊕ Tag J
abbrev Upper.Ans : Upper T J loads F c Q h → Type := Two Moulin.Engine.Move.Reply fun _ => Key
/-- The tosses of the layer, as in Rounds. -/
def tossing : (x : Upper T J loads F c Q h ⊕ Toss J) → Tosses.State (J.plan {h}) → Prog (Upper T J loads F c Q h) (Upper.Ans T J loads F c Q h)
    (Two (Upper.Ans T J loads F c Q h) (Tosses.Call.Ans _) x × Tosses.State (J.plan {h}))
  | .inl x, z => (·, z) <$> call x
  | .inr (.reveal s j d), z => match z.vowed (s, j) with
    | some (y, none) => do
      let v ← call (R := Upper.Ans T J loads F c Q h) (.inl (.coin s.2 (named N h d)))
      sample (Tosses.opening (P := J.plan {h}) s j d y (v.elim (0, 0, 1, 0) (Net.coins ·.1)) () z)
    | _ => sample (tossed J h false (.reveal s j d) z)
  | .inr x, z => sample (tossed J h false x z)
abbrev Under := Prog (Upper T J loads F c Q h ⊕ Toss J) (Two (Upper.Ans T J loads F c Q h) (Tosses.Call.Ans _))
def static (x : Static T J loads F c Q h) : Under T J loads F c Q h x.Reply := call (Sum.inl (Sum.inl x))
def onward (x : Among T J F) : Under T J loads F c Q h x.Ans := (fun r : Option x.Ans => r.getD (match x with
  | .within .. | .fall _ => none | .name _ | .seat .. => ())) <$> static T J loads F c Q h (.base (.inl x))
def watch (i : ℕ) (d : Net.Digest N) (w : World N) (m : Moulin.Engine.Seen (Net.setup N (rivals N h))) :
    Under T J loads F c Q h (Option (Moulin.Engine.Body (Base N)) × World N) := do
  let e := (← static T J loads F c Q h .look)[i]?.bind (·.2.2); let ended ← static T J loads F c Q h (.coin .final (named N h d))
  pure (m.elim (none, w.put h i ⟨d, none, none⟩ none) fun m => (some (Net.body m.1),
    if ended.isSome then w.put h i ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
    else w.put h i ⟨d, some (e, fun _ => failure), none⟩ e))
def far (s : Crs (Base N)) : Rounds.Parts T J F (Two (Upper.Ans T J loads F c Q h) (Tosses.Call.Ans (J.plan ∅))) :=
  ⟨fun x => pure (unread T J F x), fun x => call (Sum.inr x), fun z => call (Sum.inl (Sum.inr z)),
    fun j i w => if j ≠ h then sample (Net.begin N s j i w) else static T J loads F c Q h (.start h (Net.task _)) >>= watch T J loads F c Q h i [] w,
    fun j i r x a w => if j ≠ h then sample (Net.goes N j i r x a w) else
      static T J loads F c Q h (.reply i (heard h r) x.held 0) >>= watch T J loads F c Q h i (r :: a.dg) w, fun _ _ _ => pure ()⟩
def farMoves (s : Crs (Base N)) := moves n (far T J loads F c Q h s) (onward T J loads F c Q h) fun j i a k =>
  if j ≠ h then onward T J loads F c Q h (.seat a j.party (rows s j k)) else do
    onward T J loads F c Q h (.name a); (fun _ => ()) <$> static T J loads F c Q h (.pass i ())
/-- The adversary in the static game. -/
def cell (A : Adversary T J F) : Attacker (after T J loads F c Q h) N N (rivals N h) 0 := fun y => let s := Net.string y.2
  aside (fun _ => unif Key) ((·.1.1) <$> ((A s).serve (farMoves T J loads F c n Q h s) (.start J)).serve (tossing T J loads F c Q h) (.init _))

/-! ## The layer for one session -/
abbrev Single := Prog (Wire.Call J.late T N F ⊕ Names) (Tamper.Named (Wire.Call.Ans J.late T N F) Names)
abbrev Kept := Tab (Tools.Secret.Ans J.late (S := J.late.Name) (D := J.late.Hist))
/-- The oracles of another session. A secret stream is read from the layer's table, by a look if it shows, and else it is drawn. -/
def reading (L : List Party) : (z : Wire.Cell J.late) → Kept J → Single T J F (z.Ans × Kept J)
  | .inl (.inl z), t => (·, t) <$> call (Sum.inl (Wire.Call.move (.oracle z))) | .inl (.inr z), t => (·, t) <$> call (Sum.inl (Wire.Call.stream z))
  | .inr (.inl x), t => (·, t) <$> call (Sum.inl (Wire.Call.hash x))
  | .inr (.inr z), t => (t z).elim (if Wire.Shown L.toFinset z then
      (fun y : Option _ => (y.getD (Tools.Secret.dist J.late z).support_nonempty.some, t)) <$> call (Sum.inl (Wire.Call.look z))
      else (fun y => (y, update t z y)) <$> sample (Tools.Secret.dist J.late z)) fun y => pure (y, t)
/-- Session number g has no state here, since the game runs it. -/
def guessing (g : ℕ) : (x : Among T J F ⊕ Names) → Halls (N := N) (Option (Stage T J F)) × Kept J →
    Single T J F (Tamper.Named (Among.Ans T J F) Names x × Halls (N := N) (Option (Stage T J F)) × Kept J) := fun x ((a, L, l), t) =>
  let new := if l.length = g then none else some (fresh T J F L)
  let run (y : Wire.Call J.late T N F) (v : Stage T J F) := (Wire.answer J.late T N loads F (.inl y) v).serve (reading T J F L) t
  match x with
  | .inl (.within s y) => if Shared y then (fun r => (some r.1.1, (a, L, l), r.2)) <$> run y (fresh T J F L) else
      ((l.lookup s).filter fun _ => Fits s y).elim (pure (none, (a, L, l), t)) fun v => v.elim
        ((fun r => (some r, (a, L, l), t)) <$> call (Sum.inl y)) fun v =>
        (fun r => (some r.1.1, (a, L, l.map fun u => if u.1 = s then (s, some r.1.2) else u), r.2)) <$> run y v
  | .inl (.fall i) => if Many.Falls T N L i ∧ i ≠ h.party then (fun r : Option _ => (some (l.map fun u => u.2.elim
      (r.getD (shown i (fresh T J F L))) (shown i)), (a, i :: L, l.map fun u => (u.1, u.2.map (fell i))), t)) <$> call (Sum.inl (Wire.Call.fall i))
      else pure (none, (a, L, l), t)
  | .inl (.name s) => pure ((), (s, L, l), t)
  | .inl (.seat s j y) => let l := placed Q l s new (Option.map (if j = h.party then id else seated L j y))
      (fun _ => ((), (s, L, l), t)) <$> if l.lookup s = some none then call (Sum.inl (Wire.Call.seat j y)) else pure ()
  | .inr σ => do
      let d ← sample Keygen.Whole.Drawn.law
      let l := placed Q l a new (Option.map (seated L h.party (handed N (others N h.party) σ d.whole h.party)))
      (fun _ => ((), (a, L, l), t)) <$> if l.lookup a = some none then call (Sum.inr σ) else pure ()
/-- The adversary that bets on session number g. -/
def atRun (g : ℕ) (B : (after T J loads F c Q h).Adversary) : Wire.Adversary J.late T N F := fun _ =>
  (·.1.2) <$> (B ()).serve (guessing T J loads F Q h g) ((default, [], []), fun _ => none)
/-- The forger after the ideal key generation. -/
def forger (g : ℕ) (A : Adversary T J F) : After.Adversary After.ideal F T N := Solo.forger T N F c h.party (Wire.wired J.late T N h.party
  loads F c false (atRun T J loads F c Q h g (reduce (after T J loads F c Q h) N N (rivals N h) 0 n (cell T J loads F c n Q h A))))

/-! ## The claims -/
/-- The counts of Rounds, over all sessions. -/
structure Counted (A : Adversary T J F) (qH q M m : ℕ) : Prop where
  oracles : ∀ s, Law.Calls (fun | .within _ x => Wire.isOracle J.late T N F (.inl x) | _ => false) (A s) qH
  hashes : ∀ s, Law.Calls (fun | .within _ (.hash _) | .early (.hash _) => true | _ => false) (A s) q
  later : ∀ s, Law.Calls (fun | .within _ x => Wire.isMessage J.late T N F (.inl x) | .fall _ | .pass .. => true | _ => false) (A s) M
  early : ∀ s, Law.Calls (fun | .early (.begin ..) | .early (.reply ..) | .early (.opening ..) => true | _ => false) (A s) m
def Always (p : ∀ T N (J : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) (_ _ : ℕ),
    Adversary T J F → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N J loads E F c n Q A qH q M m, 2 ≤ T → T ≤ N → N ≤ 128 → Counted T J F A qH q M m → p T N J loads E F c n Q A qH q M m
/-- **The split by parties.** -/
def Splits : Prop := Always fun T N J loads _ F c n Q A _ q _ m => forge T J loads F c n Q A ≤ ∑ h : Seat N with h.val < T,
  ((((rest (after T J loads F c Q h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n Q h A) + tosses q m)
/-- **The guess of the session**, over the ideal engine. -/
def Guess : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c Q h (B : (after T J loads F c Q h).Adversary), N ≤ 128 →
  everyChance (after T J loads F c Q h) N (rivals N h) B ≤ ∑ g ∈ range Q,
    (Wire.cellHost J.late T N h.party loads F c).chance N (rivals N h) (atRun T J loads F c Q h g B)
/-- A message in another session costs 2 ^ 14 calls of the oracles at most. -/
def Costs : Prop := Always fun T N J loads _ F c n Q A qH _ M _ => ∀ h g,
  After.Bounded F T N (forger T J loads F c n Q h g A) (qH + 16390 * M) (M + 1)
/-- **Many key generations on real messages**, for n starts of each party and Q sessions that go on. -/
def Holds (b : Net.Bound) : Prop := Always fun T N J loads E F c n Q A qH q M m => ∀ ε, 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  forge T J loads F c n Q A ≤ ∑ h : Seat N with h.val < T,
    let ρ := rules N N (rivals N h) 0 n; let P := (draw (after T J loads F c Q h) N N (rivals N h) 0).after layout; let B := cell T J loads F c n Q h A
    tosses q m + P.trapdoorTerms ρ B + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (P.hidingTerms ρ B + ∑ g ∈ range Q,
      (Keygen.Links.guesses (q + 128 * M) M + checks (qH + 16390 * M) + price (b T N F c ε (forger T J loads F c n Q h g A) (qH + 16390 * M) (M + 1))))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
/-- The bound of Holds Net.plain if all advantages are 0, read as in RoundsCosts. -/
def size (T N n Q qH q M m : ℕ) (ε : ℝ) : ℝ := let k := calls (qH + 16390 * M) (M + 1)
  T * (tosses q m + N / 2 ^ 294 + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (n * 2 ^ (-135 : ℝ) +
    Q * (Keygen.Links.guesses (q + 128 * M) M + checks (qH + 16390 * M) + price (bound k ε (k / 2 ^ 256) 0 0))))
/-- The size at T = N, n = Q up to 2 ^ 20, 2 ^ 64 messages and orders and 2 ^ 180 calls of G is Q times these figures, at 2 ^ 84 and at
2 ^ 128 calls. -/
def Figures : Prop := ∀ x ∈ [(2, -127.8, -123.7), (17, -124.7, -120.6), (67, -122.7, -118.6), ((128 : ℕ), (-121.8 : ℝ), (-117.7 : ℝ))],
  ∀ Q : ℕ, 1 ≤ Q → Q ≤ 2 ^ 20 → ∀ q ≤ 2 ^ 180, let s (qH : ℕ) := size x.1 x.1 Q Q qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ))
  s (2 ^ 84) ≤ Q * 2 ^ x.2.1 ∧ s (2 ^ 128) ≤ Q * 2 ^ x.2.2
end Graupel.Adaptive.Keygen.ManyRounds
