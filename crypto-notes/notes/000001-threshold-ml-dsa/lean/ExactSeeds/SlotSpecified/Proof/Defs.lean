import ExactSeeds.SlotSpecified.Statement.Claims
import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
/-! # The whole protocol on the engine as specified: the worlds of the proof -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash)
open SeedEngine.Specified (Lots Notes layer given blank)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Look)
open Joined.Proof.Keys (Desk Tape Upper base layers namedOn truePoints Sane Kept memory₀ upper₀ desk₀ oneKey)
open Joined.Proof.Whole (Forged kidOf)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Z : Paging S) {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}

/-! ## Worlds under keys -/

/-- Named answers under a key. -/
abbrev Told (A : Mat) := (Z.low A).short.Streams
/-- What runs under each key, and when a pair is a forgery there. A world that nobody has called is none. -/
structure Family where
  σ : S.Kid → Type
  start : (kid : S.Kid) → PMF (σ kid)
  answer : (kid : S.Kid) → Told Z (mat kid) → (G.H → G.Wires) → (x : Under Z (mat kid)) → σ kid → PMF (x.Ans × σ kid)
  wins : (kid : S.Kid) → (G.H → G.Wires) → Option (σ kid) → Bytes → Sig → Prop
/-- A call under a key, with the named answers and the stored points. -/
abbrev Lodged := (kid : S.Kid) × Told Z (mat kid) × (G.H → G.Wires) × Under Z (mat kid)
abbrev Lodged.Ans (y : Lodged Z) : Type := y.2.2.2.Ans
/-- The calls above and below the two simulators. -/
abbrev Down := S.E.Call ⊕ Lodged Z
abbrev Down.Ans : Down Z → Type := Two (Call.Ans S.E) (Lodged.Ans Z)
abbrev Low := Joined.Proof.Keys.Ask S ⊕ Lodged Z
abbrev Low.Ans : Low Z → Type := Two (Joined.Proof.Keys.Told S) (Lodged.Ans Z)
variable {Z}
abbrev Family.All (F : Family Z) := (kid : S.Kid) → Option (F.σ kid)
def Family.call (F : Family Z) (y : Lodged Z) (w : F.All) : PMF (y.Ans × F.All) :=
  (((w y.1).elim (F.start y.1) pure).bind (F.answer y.1 y.2.1 y.2.2.1 y.2.2.2)).map fun r => (r.1, update w y.1 (some r.2))
def upper : (c : Down Z) → Upper S → Prog (Low Z) (Low.Ans Z) (c.Ans × Upper S)
  | .inl c, u => (fun y => (y.1.1, y.1.2, y.2)) <$> (layers c u).via fun z => call (R := Low.Ans Z) (.inl z)
  | .inr z, u => (·, u) <$> call (R := Low.Ans Z) (.inr z)

/-! ## Between the parties and the engine -/

/-- The calls of the engine that draw a salt, start a run or read a result. -/
def loud : S.E.Call → Bool
  | .draw _ | .start .. | .result .. => true
  | _ => false
/-- The calls of the parties that may become such calls. -/
def Above.loud : Above Z P B → Bool
  | .inr (.draw ..) => true
  | .inr (.run c) => Proof.loud c
  | _ => false
variable (Z P RB) in
/-- Code that stands between the parties and the plain engine of key generation. -/
structure Filter (φ : Type) where
  go : (c : Above Z P B) → φ → Prog S.E.Call (Call.Ans S.E) (c.Ans RB × φ)
  told : φ → (kid : S.Kid) → Told Z (mat kid)
  quiet : ∀ c f, Above.loud c = false → (go c f).Calls loud 0
  draw : ∀ j z f, go (.inr (.draw j z)) f = pure (none, f) ∨
    ∃ k : Option S.E.Dg → φ, go (.inr (.draw j z)) f = (fun a => (a, k a)) <$> call (R := Call.Ans S.E) (.draw j)
  start : ∀ j x f, ∃ k : Call.Ans S.E (.start j x ()) → φ,
    go (.inr (.run (.start j x ()))) f = (fun a => (a, k a)) <$> call (R := Call.Ans S.E) (.start j x ())
  result : ∀ j n f, go (.inr (.run (.result j n))) f = (·, f) <$> call (R := Call.Ans S.E) (.result j n)
variable {φ : Type} (Φ : Filter Z P RB φ) (C : Finset G.H)
def routed : (c : Below Z P B) → φ → Prog (Down Z) (Down.Ans Z) (c.Ans RB × φ)
  | .inl c, f => (Φ.go c f).via fun c => call (R := Down.Ans Z) (.inl c)
  | .inr ⟨kid, key, x⟩, f => (·, f) <$> call (R := Down.Ans Z) (.inr ⟨kid, Φ.told f kid, key, x⟩)
variable (RB) in
/-- The honest parties of key generation. -/
def atop : (c : Act Z P B) → S.Memory × Unit → Prog (Below Z P B) (Below.Ans RB) (c.Ans RB × S.Memory × Unit) :=
  parties (fun c => call (R := Below.Ans RB) (.inl c)) C fun kid key x (_ : Unit) =>
    (·, ()) <$> call (R := Below.Ans RB) (.inr ⟨kid, key, x⟩)

/-! ## All keys true -/

variable (F : Family Z)
/-- A seed is drawn under which a world was called before. -/
def Hit (w : F.All) (v v' : S.E.Dg → Option (Rho × Pair)) : Prop :=
  ∃ (kid : S.Kid) (y : Rho × Pair), w kid ≠ none ∧ v kid.1 = none ∧ v' kid.1 = some y ∧ y.1 = kid.2.1
abbrev Ground := (Desk S × Tape S) × F.All × Prop
def low (o : Option (Rho × Pair)) (k : ℕ) : (c : Low Z) → Ground F → PMF (Low.Ans Z c × Ground F)
  | .inl c, (d, w, hit) => (base o k c d).map fun r => (r.1, r.2, w, hit ∨ Hit F w d.1.1.2 r.2.1.1.2)
  | .inr y, (d, w, hit) => (F.call y w).map fun r => (r.1, d, r.2, hit)
variable (φ) in
abbrev Left := (S.Memory × Unit) × φ × Upper S × Ground F
def left (o : Option (Rho × Pair)) (k : ℕ) : (x : Act Z P B) → Left φ F → PMF (x.Ans RB × Left φ F) :=
  under (under (under (low F o k) upper) (routed Φ)) (atop RB C)
def Left.start (f : φ) : Left φ F := (memory₀ S, f, upper₀ S, desk₀ S, fun _ => none, False)
/-- An honest party has stored the key, and the pair is a forgery under it. -/
def Won (r : (S.Kid × Bytes × Sig) × Left φ F) : Prop :=
  (∃ i ∉ C, r.2.1.1.keys i r.1.1 ≠ none) ∧
    F.wins r.1.1 (fun i => (r.2.1.1.keys i r.1.1).getD 0) (r.2.2.2.2.2.1 r.1.1) r.1.2.1 r.1.2.2
def Good (N : Finset S.E.Name) (u : Left φ F) : Prop := Sane N u.2.2.2.1 ∧ Kept u.1.1 u.2.2.2.1.1

/-! ## One key planted -/

variable (Z) in
/-- A call of a game for one key, with the named answers and the named points. -/
abbrev Handed (A : Mat) := Told Z A × (G.H → G.Wires) × Under Z A
abbrev Handed.Ans {A : Mat} (c : Handed Z A) : Type := c.2.2.Ans
variable (Z) in
/-- A game for the one key with the seed rho. -/
structure Single (rho : Rho) where
  τ : Type
  first : τ
  hand : (c : Handed Z (S.K.expandA rho)) → τ → PMF (c.Ans × τ)
  wins : τ → Bytes → Sig → Prop
variable {rho : Rho} (O : Single Z rho) (t : Vec 6 Fq) (k : ℕ)
def Single.cast {rho' : Rho} (e : rho' = rho) (c : Handed Z (S.K.expandA rho')) (u : O.τ) : PMF (c.Ans × O.τ) := by
  subst e; exact O.hand c u
abbrev Field := (Desk S × Tape S) × F.All × O.τ
def lowOn : (c : Low Z) → Field F O → PMF (Low.Ans Z c × Field F O)
  | .inl c, (d, w, u) => (base (some (rho, standIn t)) k c d).map fun r => (r.1, r.2, w, u)
  | .inr y, (d, w, u) =>
    if e : y.1.2.1 = rho ∧ y.1.2.2 = t ∧ d.1.2[k]? = some y.1.1 then
      (O.cast e.1 (y.2.1, (namedOn d.1 y.1.1).getD 0, y.2.2.2) u).map fun r => (r.1, d, w, r.2)
    else (F.call y w).map fun r => (r.1, d, r.2, u)
variable (φ) in
abbrev Right := (S.Memory × Unit) × φ × Upper S × Field F O
def right : (x : Act Z P B) → Right φ F O → PMF (x.Ans RB × Right φ F O) :=
  under (under (under (lowOn F O t k) upper) (routed Φ)) (atop RB C)
def Right.start (f : φ) : Right φ F O := (memory₀ S, f, upper₀ S, desk₀ S, fun _ => none, O.first)
/-- The chance of a win in the game for one key, inside the game for all keys and alone. -/
def inside (A : Attacker Z P RB) (f : φ) : ℝ≥0∞ :=
  mean (lawWith (right Φ C F O t k) A (Right.start F O f)) fun z => ind (O.wins z.2.2.2.2.2.2 z.1.2.1 z.1.2.2)
def alone (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) : ℝ≥0∞ :=
  mean (lawWith O.hand D O.first) fun z => ind (O.wins z.2 z.1.1 z.1.2)

/-- The call is a call of an oracle, or the points are named and it is for no party or for one in D. -/
def Allowed {A : Mat} (Y : Option (G.H → G.Wires)) (D : G.H → Prop) : Under Z A → Prop
  | .hash _ | .oracle _ => True
  | .draw i _ | .clock i .. => Y ≠ none ∧ D i
  | .ask x => Y ≠ none ∧ ∀ i ∈ x.party, D i
/-- The world under a key with the seed rho and the key s is the single game, if the parties in D hold true points for the named
points Y. -/
structure Mirrors (s : Pair) where
  Match : (rid : S.E.Dg) → Option (G.H → G.Wires) → (G.H → Prop) → Option (F.σ (rid, rho, image (S.K.expandA rho) s)) → O.τ → Prop
  first : ∀ rid, Match rid none (fun _ => False) none O.first
  more : ∀ rid Y Y' D D' w u, Match rid Y D w u → (Y = none ∨ Y' = Y) → (∀ i, D i → D' i) → Match rid Y' D' w u
  step : ∀ rid Y D w u told key x, Match rid Y D w u → (∀ y ∈ Y, ∀ i, D i → key i = truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i) →
    Allowed Y D x → Coupled (fun r r' => r.1 = r'.1 ∧ Match rid Y D (some r.2) r'.2) 1 0
      ((w.elim (F.start (rid, rho, image (S.K.expandA rho) s)) pure).bind (F.answer (rid, rho, image (S.K.expandA rho) s) told key x))
      (O.hand (told, Y.getD 0, x) u)
  wins : ∀ rid y D w u key m σ, Match rid (some y) D w u → (∀ i, D i → key i = truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i) →
    F.wins (rid, rho, image (S.K.expandA rho) s) key w m σ → O.wins u m σ

/-! ## The worlds of the reduction -/

section Concrete
variable (Z) (H : Bytes → Out) (cap : ℕ) (strong : Bool)
def cells : Family Z where
  σ := Cell Z
  start := Cell.start Z
  answer kid told key x w := LowerBounds.Exact.law (Cell.answer H C kid told key x w)
  wins kid key w := Forged H C cap strong kid key (w.elim (.start _) (·.1.1.1))
variable {Z} in
/-- The points of the chosen set after a call: those that come with the first ask that names streams. -/
def pointed {A : Mat} (st : (S.J A).State) (y y' : G.H → G.Wires) : Under Z A → G.H → G.Wires
  | .ask (.fix ..) => if st.known = none then y' else y
  | _ => y
variable (rho) (s : Pair)
/-- One such world, in which all parties hold true points. It starts at its first call. -/
def cell : Single Z rho where
  τ := Option (Cell Z (kidOf S rho s)) × (G.H → G.Wires)
  first := (none, 0)
  hand c u := (u.1.elim (Cell.start Z _) pure).bind fun w =>
    let y := pointed w.1.1.1 u.2 c.2.1 c.2.2
    (LowerBounds.Exact.law (Cell.answer H C (kidOf S rho s) c.1 (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y) c.2.2 w)).map fun r => (r.1, some r.2, y)
  wins u := Forged H C cap strong (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s u.2) (u.1.elim (.start _) (·.1.1.1))
/-- The game for one ideal key behind the code that hands calls on. It starts at its first call. -/
def seated (ω : Lots (Z.Y (S.K.expandA rho))) (g : (Z.low (S.K.expandA rho)).long.Streams) : Single Z rho where
  τ := Seat Z (S.K.expandA rho) × Option (S.J (S.K.expandA rho)).World
  first := ((notes₀ _ ω.2, fun _ => []), none)
  hand c u := (lawWith (fun x (v : Option _) => ((v.elim Setup.World.start pure).bind (oneKey H C (rho, S.K.expandA rho) s x)).map
    fun z => (z.1, some z.2)) (handOn ω g c.1 c.2.1 c.2.2 u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
  wins u := (Joined.Proof.Keys.single S H C cap strong rho s).wins u.2

/-! ## One key as an environment of the engine as specified -/

variable {Z rho}
/-- The calls of honest code under a key, as calls of such an environment. -/
def toActs (kid : S.Kid) (told : Told Z (mat kid)) (salt : Option (Z.Y (mat kid)).Beside) : (c : Needs kid) →
    ((z : G.Hash) → Option z.Ans) → (Z.low (mat kid)).Holder (c.Ans × ((z : G.Hash) → Option z.Ans)) :=
  let act := call (R := SeedEngine.Specified.Streaming.Act.Ans (S := Z.low (mat kid)))
  fun
  | .inl (.inl (.fix _)), T => (·, T) <$> act (.fix fun _ => .inr told)
  | .inl (.inl (.draw j)), T => salt.elim (pure (none, T)) fun z => (·, T) <$> act (.draw j z)
  | .inl (.inl c), T => (·, T) <$> act (.run c)
  | .inl (.inr z), T => fetch G.uniform z T
  | .inr (_, u), T => (fun v => (Z.read _ u v, T)) <$> act (.read (Z.keyAt _ u) (Z.label _ u))
variable (S) in
/-- The parties, the table of the oracle of runs, and the named points. -/
abbrev Lobby (A : Mat) := (S.J A).State × ((z : G.Hash) → Option z.Ans) × (G.H → G.Wires)
def lodge (c : Handed Z (S.K.expandA rho)) (w : Lobby S (S.K.expandA rho)) :
    (Z.low (S.K.expandA rho)).Holder (c.Ans × Lobby S (S.K.expandA rho)) :=
  let kid := kidOf S rho s
  let act := call (R := SeedEngine.Specified.Streaming.Act.Ans (S := Z.low (mat kid)))
  let y := pointed w.1 w.2.2 c.2.1 c.2.2
  let run (x : kid.J.Ask) (salt : Option (Z.Y (mat kid)).Beside) : (Z.low (mat kid)).Holder (kid.J.Answer × Lobby S (mat kid)) :=
    (fun r => (r.1.1, r.1.2, r.2, y)) <$>
      (asking H C kid (truePoints kid.J (mat kid) s y) (.inr x) w.1).serve (toActs kid c.1 salt) w.2.1
  match c with
  | (_, _, .hash z) => (·, w) <$> act (.hash z)
  | (_, _, .oracle z) => (fun r => (r.1, w.1, r.2, w.2.2)) <$> fetch G.uniform z w.2.1
  | (_, _, .draw i z) => run (.draw i) (some z)
  | (_, _, .ask x) => run x none
  | (_, _, .clock i b u) => (·, w) <$> (w.1.party i).books[b]?.elim (pure none) fun K => act (.clock (kid.J.holder i) K.run u)
/-- The program with the parties of the signer. -/
def env (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) : (Z.low (S.K.expandA rho)).Holder Prop :=
  (fun r => Forged H C cap strong (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s r.2.2.2) r.2.1 r.1.1 r.1.2) <$>
    D.serve (lodge C H s) (.start _, fun _ => none, 0)
end Concrete

/-- The layer, where a read under a known key takes the pages as they stood when keys were named. -/
def settled {E : SeedEngine.Setting} [E.Chosen] {Y : SeedEngine.Specified.Hashing E} {K : SeedEngine.Specified.Streaming Y}
    (X : E.Profile) (I : SeedEngine.Specified.Intake E) (ω : Lots Y) (g : K.long.Streams) :
    (c : K.Act) → Notes K → Prog E.Call (Call.Ans E) (c.Ans × Notes K)
  | .read a x, s => pure (given {E.plus} (Classical.arbitrary _) (s.2.2.elim s.2.1.1 Prod.snd) g
      ((s.2.2.map Prod.fst).getD (Classical.arbitrary _)) (.inr (a, x)), s)
  | c, s => layer X I {E.plus} (Classical.arbitrary _) ω.1 g c s

/-- The counts of a program that calls one key. -/
structure Tally {A : Mat} {α : Type} (D : Prog (Handed Z A) Handed.Ans α) (n : Counts) (t : ℕ) : Prop where
  batchHashes : D.Calls (fun | (_, _, .hash _) => true | _ => false) n.batch.hashes
  batchSteps : D.Calls (fun | (_, _, .ask (.start ..)) | (_, _, .ask (.join ..)) | (_, _, .ask (.round ..)) => true | _ => false)
    n.batch.steps
  salts : D.Calls (fun | (_, _, .draw ..) => true | _ => false) n.batch.salts
  batchTests : D.Calls (fun | (_, _, .ask (.join ..)) | (_, _, .ask (.verdict ..)) => true | _ => false) n.batch.tests
  names : SeedEngine.Setting.Few (β := (S.J A).E.Name)
    (fun | (_, _, .ask (.start _ x)), .named .. => some x | _, _ => none) n.batch.names D ∅
  steps : D.Calls (fun | (_, _, .ask (.run ..)) | (_, _, .ask (.reply ..)) => true | _ => false) n.steps
  approvals : D.Calls (fun | (_, _, .ask (.approved ..)) => true | _ => false) n.approvals
  clocks : D.Calls (fun | (_, _, .clock ..) => true | _ => false) t

/-- The first state of set-up and layer. -/
def front₀ (V : P.Simulator B RB) (z : V.σ) (τ : Z.Y₀.Book) : Front Z V :=
  ⟨⟨none, fun _ => none, fun _ => False⟩, (z, blank P), fun _ => none, notes₀ _ τ⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
