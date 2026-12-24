import ExactSeeds.Specified.Statement.Game
import SeedEngine.Specified.Statement.Layer
import ExactSeeds.Prep.Statement.KeyEngine
/-! # The whole protocol on the engine as specified: the reduction to one ideal key

The reduction guesses the run of the winning key, as in `Joined.Statement.KeyClaims`. It runs the simulator of the set-up over its ideal step, and the layer
of `SeedEngine.Specified.Statement.Layer` over the simulated engine of key generation. Under the planted key a second such layer turns calls in raw form
into typed calls, fills strings from public values, names known streams and answers for time. Under all other keys it runs the code of the game, on
uniform answers for hidden keys and on named answers for known ones.

No claim counts its cost, which is that of the forger, of the parties under all other keys, of the simulators, of the pickers, of `F` under named keys, and of
the free maps `read`, `fill` and `shown`. The simulator of the set-up on a KEM makes all its slots at the start. The tables of both layers, the uniform
answers and the named streams are whole tables, which is cheap only entry by entry. The pages alone are tables of over `2⁶⁰⁰` entries, and no claim
bounds the entries that are read. At a spoil of key generation the simulator of the engine runs the written sampler. -/
noncomputable section
namespace ExactSeeds.Joined.Specified
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash User hiddenKeys frontBy sampler)
open SeedEngine.Specified (Lots Notes gate layer blank)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Look Draw naming front)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB)

/-! ## Set-up and key generation -/

variable (Z) in
/-- The code between the levels, the simulator `V` of the set-up with its ideal step and uniform values, and the layer for key generation. -/
structure Front where
  gate : SeedEngine.Setup.Setting.Gate S.E P
  step : V.σ × P.Func
  draws : (z : P.Draw) → Option (Draw.Ans P z)
  notes : Notes Z.top
/-- The first state of a layer, on the pages `τ`. -/
def notes₀ {E : SeedEngine.Setting} {Y : SeedEngine.Specified.Hashing E} (K : SeedEngine.Specified.Streaming Y) (τ : Y.Book) : Notes K :=
  ((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (τ, fun _ => none), none)
/-- The ideal world of the set-up, as in `SeedEngine.Specified.beneath`. -/
def lower : (c : (B ⊕ P.Look) ⊕ SeedEngine.Specified.Down Z.top P) → V.σ × P.Func →
    Prog (Z.top.Act ⊕ P.Draw) (Two SeedEngine.Specified.Streaming.Act.Ans (Draw.Ans P))
      (Two (Two RB Look.Ans) SeedEngine.Specified.Down.Ans c × V.σ × P.Func)
  | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((front opens V c s.1).serve SeedEngine.Setup.Setting.step s.2).via fun w => .ask (.inr w) .ret
  | .inr (.fix n), s => .ask (.inr (.inl n)) fun hid =>
      .ask (.inl (.fix (naming T F n ((s.2.named n).getD (Classical.arbitrary _)) hid))) fun _ => .ret ((), s)
  | .inr (.run c _), s => .ask (.inl (.run c)) fun a => .ret (a, s)
  | .inr (.draw i z), s => .ask (.inl (.draw i z)) fun a => .ret (a, s)
  | .inr (.stream _ _ a x), s => .ask (.inl (.read a x)) fun a => .ret (a, s)
  | .inr (.hash z), s => .ask (.inl (.hash z)) fun a => .ret (a, s)
  | .inr (.clock i n u _), s => .ask (.inl (.clock i n u)) fun a => .ret (a, s)
/-- A call of set-up or engine, down to calls of the plain engine. -/
def through (ω : Lots Z.Y₀) (g : Z.top.long.Streams) (c : Above Z P B) (f : Front Z V) :
    Prog S.E.Call (Call.Ans S.E) (c.Ans RB × Front Z V) :=
  (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2, y.2.1, y.2.2⟩)) <$> ((gate T c f.gate).serve (lower T F opens V) f.step).serve (fun
    | .inl a, (d, n) => (fun r => (r.1, d, r.2)) <$> layer S.X (filling Z.fill₀) {S.E.plus} (Classical.arbitrary _) ω.1 g a n
    | .inr z, (d, n) => (fun r => (r.1, r.2, n)) <$> fetch (Draw.law P) z d) (f.draws, f.notes)
variable {V} in
/-- The answers of `F` under a key, as the set-up has named them. -/
def Front.told (f : Front Z V) (kid : S.Kid) : (Z.low (mat kid)).short.Streams := fun l =>
  (((f.notes.2.2.map Prod.fst).getD (Classical.arbitrary _)).at (Classical.arbitrary _)
    (.inr (Z.lift _ ((Z.low _).short.keyOf l), ⟨kid, l⟩))).2

/-- A call of the engine for key generation, as in `Suite.Bench.answer`, where the simulator of the engine runs the written sampler at a spoil. -/
def sampled {Q : Type} {R : Q → Type} (rho : Rho) (t : Vec 6 Fq) (k : ℕ) (c : S.E.Call) (b : S.Bench) : Prog Q R (Call.Ans S.E c × S.Bench) :=
  let up := call (R := Two (User.Ans S.E) (Prep.Key.Ask.Ans (G := S.E)))
  (fun y => (y.1.1.1.1, ⟨y.1.1.1.2, y.1.1.2, y.1.2, y.2⟩)) <$>
    ((((frontBy S.X S.π.matching (sampler S.K.tools) c b.sim).serve (fun
      | .inl c, pages => (·, pages) <$> up (.inl c)
      | .inr c, pages => (Prep.Key.simulator S.π.link S.π.matching c pages).via fun y => up (.inr y)) b.pages).serve
      (plants rho t k) b.state).via fun z => call (R := Two R (Hash.Ans S.E)) (.inr z)).serve (keeps (Hash.law S.E)) b.table

/-! ## The keys that are not planted -/

variable (Z) in
/-- What runs under a key, uniform answers for its hidden keys, and the named answers. -/
abbrev Cell (kid : S.Kid) := Store Z kid × (Z.low (mat kid)).short.Streams × Option (Z.low (mat kid)).short.Named
variable (H : Bytes → Out) (C : Finset G.H) {Q : Type} {R : Q → Type}
/-- A call under such a key. The first ask that names streams takes the answers `told`. -/
def Cell.answer (kid : S.Kid) (told : (Z.low (mat kid)).short.Streams) (key : G.H → G.Wires) (x : Under Z (mat kid)) (w : Cell Z kid) :
    Prog Q R (x.Ans × Cell Z kid) :=
  let known := match x with
    | .ask (.fix ..) => if w.1.1.1.known = none then some (w.2.2.getD fun _ => .inr told) else w.2.2
    | _ => w.2.2
  (fun y => (y.1, y.2, w.2.1, known)) <$> onStore Z H C kid (fun _ l => pure (if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus}
    then w.2.1 l else (w.2.2.getD (Classical.arbitrary _)).at (Classical.arbitrary _) l)) key x w.1
variable (Z) in
/-- Its first state. -/
def Cell.start (kid : S.Kid) : PMF (Cell Z kid) := (unif (Z.low (mat kid)).short.Streams).map (Store.start Z kid, ·, none)

/-! ## The planted key -/

variable (Z) in
/-- The layer for batches, and the number of the salt of each batch of a party. -/
abbrev Seat (A : Mat) := Notes (Z.low A) × (G.H → List ℕ)
section Planted
variable {A : Mat} (ω : Lots (Z.Y A)) (g : (Z.low A).long.Streams) (told : (Z.low A).short.Streams) (y : G.H → G.Wires)
/-- A call of the layer goes on as the ask for batch `b`, and the answer to the ask is kept. The last two cases never occur. -/
def relay (streams : G.Streams) (b : ℕ) : (c : (S.J A).E.Call) → (S.J A).Answer → (S.J A).Caller (c.Ans × (S.J A).Answer) :=
  let ask (x : (S.J A).Ask) : (S.J A).Caller (S.J A).Answer := call (R := (S.J A).Answers) (.inr x)
  let sent (a : (S.J A).Answer) : (S.J A).E.Sent × (S.J A).Answer := (match a with | .batch m => m | _ => .stop, a)
  let i := (S.J A).holder.symm
  fun
  | .hash z, a => (·, a) <$> call (R := (S.J A).Answers) (.inl (.inl z))
  | .fix t, _ => ((), ·) <$> ask (.fix t streams y)
  | .draw j, _ => (fun a => (match a with | .salt v => some v | _ => none, a)) <$> ask (.draw (i j))
  | .start j x _, _ => (fun a => (match a with | .named rid m => some (rid, m) | _ => none, a)) <$> ask (.start (i j) x)
  | .join j _ v _, _ => sent <$> ask (.join (i j) b v)
  | .reply j _ e _, _ => sent <$> ask (.round (i j) b e)
  | .verdict j _ v, _ => ((), ·) <$> ask (.verdict (i j) b v)
  | .store .., a | .aside .., a => pure ((), a)
  | .result .., a | .peek .., a => pure (none, a)
/-- A call under the planted key. The known streams of runs are named as the pages stand, and `y` holds the points of `C⁺`. An ask that is refused
leaves the layer as it was. -/
def handOn (x : Under Z A) (s : Seat Z A) : (S.J A).Caller (x.Ans × Seat Z A) :=
  let J := S.J A
  let streams := Use.table fun u => Z.read A u ((Z.low A).lengthened s.1.2.1.1 (Z.spot A u) (told _))
  let via (b : ℕ) (c : (Z.low A).Act) :=
    (layer J.X (filling (Z.fill A)) {J.E.plus} (Classical.arbitrary _) ω.1 g c s.1).serve (relay y streams b) .refused
  let step (b : ℕ) (c : (Z.low A).Act) (runs : G.H → List ℕ) : J.Caller (J.Answer × Seat Z A) :=
    (fun r => (r.2, if r.2 = .refused then s else (r.1.2, runs))) <$> via b c
  let run (i : G.H) (b : ℕ) := (s.2 i).getD b 0
  match x with
  | .hash z => (fun r => (r.1.1, r.1.2, s.2)) <$> via 0 (.hash z)
  | .oracle z => (·, s) <$> call (R := J.Answers) (.inl (.inr z))
  | .draw i z => step 0 (.draw (J.holder i) z) s.2
  | .clock i b u => (s.2 i)[b]?.elim (pure (none, s)) fun n => (fun r => (r.1.1, s)) <$> via b (.clock (J.holder i) n u)
  | .ask (.fix ..) => step 0 (.fix fun _ => .inr told) s.2
  | .ask (.draw _) => pure (.refused, s)
  | .ask (.start i x) => step 0 (.run (.start (J.holder i) x ())) (update s.2 i (s.2 i ++ [s.1.1.1.count (J.holder i)]))
  | .ask (.join i b v) => step b (.run (.join (J.holder i) (run i b) v fun _ => ())) s.2
  | .ask (.round i b e) => step b (.run (.reply (J.holder i) (run i b) e ())) s.2
  | .ask (.verdict i b v) => step b (.run (.verdict (J.holder i) (run i b) v)) s.2
  | .ask x => (·, s) <$> call (R := J.Answers) (.inr x)
end Planted

/-! ## The forger for one key -/

variable (Z P B) in
/-- The calls below the parties: set-up and engine, and calls under a key with the stored points. -/
abbrev Below := Above Z P B ⊕ (kid : S.Kid) × (G.H → G.Wires) × Under Z (mat kid)
variable (RB) in
abbrev Below.Ans : Below Z P B → Type := Two (Above.Ans RB) fun y => y.2.2.Ans
variable (Z) (rho : Rho) in
/-- Set-up and layer, the simulated engine of key generation, the keys that are not planted, and the planted key. -/
structure Ground where
  front : Front Z V
  bench : S.Bench
  cells : (kid : S.Kid) → Option (Cell Z kid)
  seat : Seat Z (S.K.expandA rho)
variable (rho : Rho) (t : Vec 6 Fq) (k : ℕ) (ω₀ : Lots Z.Y₀) (g₀ : Z.top.long.Streams) (ω : Lots (Z.Y (S.K.expandA rho)))
  (g : (Z.low (S.K.expandA rho)).long.Streams)
/-- Calls under the planted key go on from its draw, and all others are answered here. -/
def routes : (c : Below Z P B) → Ground Z V rho → (S.J (S.K.expandA rho)).Caller (c.Ans RB × Ground Z V rho)
  | .inl c, u => (fun r => (r.1.1, { u with front := r.1.2, bench := r.2 })) <$>
      (through T F opens V ω₀ g₀ c u.front).serve (sampled rho t k) u.bench
  | .inr ⟨⟨rid, rho', t'⟩, key, x⟩, u =>
    if e : rho' = rho ∧ t' = t ∧ u.bench.state.2.2 = some rid then by
      obtain ⟨rfl, -⟩ := e
      exact (fun r => (r.1, { u with seat := r.2 })) <$> handOn ω g (u.front.told (rid, rho', t')) u.bench.named x u.seat
    else do
      let kid : S.Kid := (rid, rho', t')
      let r ← Cell.answer H C kid (u.front.told kid) key x (← (u.cells kid).elim (sample (Cell.start Z kid)) pure)
      pure (r.1, { u with cells := update u.cells kid (some r.2) })
/-- The forger for one ideal key, which guesses among `n + 1` draws of a seed. -/
def toOne (n : ℕ) (A : Attacker Z P RB) : Joined.Forger S.J := fun pk =>
  if e : S.K.expandA pk.1.1 = pk.1.2 then e ▸ do
    let k ← sample (unif (Fin (n + 1)))
    let (ω₀, g₀) ← sample (unif (Lots Z.Y₀ × Z.top.long.Streams))
    let (ω, g) ← sample (unif (Lots (Z.Y (S.K.expandA pk.1.1)) × (Z.low (S.K.expandA pk.1.1)).long.Streams))
    let down (c : Below Z P B) := call (R := Below.Ans RB) c
    let u : Ground Z V pk.1.1 := ⟨⟨⟨none, fun _ => none, fun _ => False⟩, (← sample V.first, blank P), fun _ => none, notes₀ _ ω₀.2⟩,
      .start S, fun _ => none, notes₀ _ ω.2, fun _ => []⟩
    (·.1.1.2) <$> (A.serve (parties (fun c => down (.inl c)) C fun kid key x (_ : Unit) => (·, ()) <$> down (.inr ⟨kid, key, x⟩))
      (⟨0, fun _ => [], fun _ _ => none⟩, ())).serve (routes T F opens V H C pk.1.1 pk.2 k ω₀ g₀ ω g) u
  else pure ([], ⟨[], 0, 0⟩)
end ExactSeeds.Joined.Specified
