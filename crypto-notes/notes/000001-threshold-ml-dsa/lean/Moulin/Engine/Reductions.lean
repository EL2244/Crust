import Common.Hops.Game
import Common.OracleGames.Proof.Law
import Moulin.Engine.Rules
/-! # The real game, the simulator and the solvers, around one adversary

The adversary is a program that draws from any distributions. The real game, the simulator and each solver are layers
around it, which run it once. A solver keeps the oracles of the later protocol as its own, and draws from exact
distributions. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT)
open _root_.Common (Layer Game Nothing Closed odds)
open Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β ι Q' : Type} {R' : Q' → Type}

/-- The game after the final check, on the oracles `Z` with the distributions `ν`. `answer` holds the ideal functionality,
`enter` takes the real outputs, and `last` judges the adversary's output. -/
structure After (F : Face G) (α : Type) where
  (σ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (init : Common.Prog Z V (F.I × σ))
  (answer : (x : F.Q) → σ → Common.Prog Z V (F.R x × σ)) (enter : F.W → Outputs G → σ → Common.Prog Z V (Option F.T × σ))
  (last : α → σ → Common.Prog Z V Bool)
/-- The draws of a program of the engine, which calls no hash. -/
def draws (p : M β) : Common.Prog Q' R' β := (ofCoins p).via fun
  | .hash _ => pure 0 | .gauss s c => sample (Common.gauss s c) | .pick μ => sample μ
variable (K : After F α) (ρ : Rules G)
/-- The ideal game. -/
def After.ideal : Game F.I F.R α := .on K.ν K.init K.answer K.last
/-- How the later game answers the runs. -/
def After.around : (x : Top F) → K.σ → Common.Prog K.Z K.V (x.Reply F × K.σ)
  | .base x, w => K.answer x w
  | .draw exact l, w => (·, w) <$> sample (l.pmf exact)
  | .enter v e, w => K.enter v e w
/-- The engine's steps between the adversary and the later game. `pre` reads the input, `post` gives the common string and
the mode, and a win counts if `accept` holds of the runs. -/
def After.under (pre : ι → M β) (post : β → Mid F (Crs G × Mode F)) (accept : World G → Prop) :
    Layer (F.I × Crs G) (Move.Reply (F := F)) α ι Nothing Bool where
  σ := (Crs G × Mode F) × World G × K.σ
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := lower do
    let b ← draws (pre i); let y ← K.init; let r ← (ofCoins (post b)).serve K.around y.2
    pure ((y.1, r.1.1), r.1, ⟨[], [], [], []⟩, r.2)
  host x t := lower ((fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
  last a t := lower ((· && decide (accept t.2.1)) <$> K.last a t.2.2)
/-- The real game, on a uniform common string. -/
def After.real : Game (F.I × Crs G) (Move.Reply (F := F)) α :=
  K.under ρ (fun _ => crs) (fun s => pure (s, Engine.real ρ s)) fun _ => True

/-- The simulator makes calls of the ideal game and draws, and it never enters outputs itself. -/
def inIdeal (p : Mid F β) : Common.Prog (F.Q ⊕ Empty) (Two F.R Nothing) β := (ofCoins p).via fun
  | .base x => Common.call (Sum.inl x) | .draw exact l => sample (l.pmf exact) | .enter .. => pure none
/-- The simulator plants trapdoors in the matrices `W` of corrupt parties, runs the honest parties' own code, with exact draws for `i₀` and a stop before its
last echo in a run that is not sound, reads the
corrupt parties' contributions by the trapdoors, and calls the functionality when `i₀` passes the final check. -/
def simulator : Layer (F.I × Crs G) (Move.Reply (F := F)) α F.I F.R α where
  σ := (Crs G × Trapdoor G) × World G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := inIdeal do let s ← crs; let π ← trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)
  host x t := inIdeal ((fun r => (r.1, t.1, r.2)) <$> answer ρ t.1.1 (hybrid ρ t.1.1 t.1.2 ρ.nb) x t.2)
  last a _ := pure a

/-- The advantage of `D` against decision LWE of rank `k` over the subring of powers of `Z^d`, modulo `N`, with `m`
samples, and with secret and errors from the discrete Gaussian of deviation 3.2. Ring-LWE in degree 16,384 has `d = k
= 1`. Module-LWE of rank 6 in degree 1,024 has `d = 16`. -/
def learning (d N k m : ℕ) (D : (Fin m → Fin k → O) × (Fin m → O) → Closed Bool) : ℝ :=
  let A : M (Fin m → Fin k → O) := each m fun _ => each k fun _ => elt d (below N)
  let g : M O := elt d (Coin.call (Ask.gauss 3.2 0))
  |odds (draws (do
      let A ← A; let s ← each k fun _ => g; let e ← each m fun _ => g
      pure (A, fun i => pos N (∑ j, A i j * s j + e i))) >>= D) -
    odds (draws (do pure (← A, ← each m fun _ => elt d (below N))) >>= D)|
/-- The solver for row `n` of the trapdoors. The challenge stands in that row, and earlier rows are planted. -/
def After.forTrapdoor (n : ℕ) := K.under ρ
  (fun x : (Fin 6 → Fin 6 → O) × (Fin 6 → O) => (·, x) <$> (crs : M (Crs G))) (fun y => do
    let s := { y.1 with Ae := fun e i => y.2.1 i e }.withTrapdoor (← trapdoor) n
    let s := { s with W := fun c g => if c ∈ G.C ∧ 32 * c.val + g.val = n then y.2.2 else s.W c g }
    pure (s, Engine.real ρ s)) fun _ => True
/-- A solver for run `i`. It takes a common string and the program of `i₀` with the challenge built in, and accepts only
if run `i` has passed. -/
def After.solving (i : ℕ) (back : Bool) (pre : ι → M (Crs G × Code G)) := K.under ρ pre
  (fun y => do let π ← trapdoor; let s := y.1.withTrapdoor π; pure (s, hybrid ρ s π i y.2 back)) (i ∈ ·.passed)
/-- The challenge replaces the commitment to the masks of the proof (ring-LWE, 3 samples). -/
def forCk (x : (Fin 3 → Fin 1 → O) × (Fin 3 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  pure ({ ← crs with ca := pos Q0 (A 0 0), cm := A 1 0, cb := pos Q0 (A 2 0 + Θ • A 1 0) },
    Scene.covered fun | .line .ca => b 0 | .cm g => low (b 1) g | .line (.cb g) => low (b 2 + Θ • b 1) g | _ => 0)
/-- The challenge replaces the commitment to the secret keys of party `j` (module-LWE, 38 samples). The solver gives up if
`i₀` is another party. -/
def forRk (j : Party G) (x : (Fin 38 → Fin 6 → O) × (Fin 38 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs G ← crs
  let s := { s with Ae := fun e => A (e.castAdd 32), W := Function.update s.W j fun g => A (g.natAdd 6) }
  let y ← samples s
  pure (s, fun D h x => if h ≠ j then failure else D.formed (fun
    | .line (.ua i e) => if i = j then b (e.castAdd 32) else 0 | .line (.ub g) => b (g.natAdd 6) + y (.line (.ub g))
    | f => y f) h x)
/-- The challenge replaces the encryption of the secret key (ring-LWE, 1 sample). -/
def forUk (x : (Fin 1 → Fin 1 → O) × (Fin 1 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs G := { ← crs with ka := fun r => pos Q (-A r 0) }
  let g : M O := elt 1 (Coin.call (Ask.gauss 3.2 0))
  let sk ← g; let e0 ← family fun _ => g; let nz ← family fun _ => g; let u ← flat
  pure (s, fun D h => D.formed (blank h u fun
    | .ka r => s.ka r * sk + e0 r | .kb r => b r + Γ • sk | .ct k => s.a k * sk + (P : ℤ) • nz k | _ => 0) h)
/-- The challenge replaces the public key and all ciphertexts (ring-LWE, 177 samples). -/
def forSk (x : (Fin 177 → Fin 1 → O) × (Fin 177 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs G := { ← crs with ka := fun r => A (r.castAdd 176) 0, a := fun k => pos Q ((P : ℤ) • A (k.natAdd 1) 0) }
  let u ← flat
  pure (s, fun D h => D.formed (blank h u fun
    | .ka r => b (r.castAdd 176) | .kb r => u (.kb r) | .ct k => (P : ℤ) • b (k.natAdd 1) | _ => 0) h)

variable (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)
/-- Planting the trapdoors: one term of module-LWE for each row, and the chance of a long row. -/
def After.trapdoorTerms : ℝ := ∑ n ∈ range (32 * G.n), learning 16 Q0 6 6 ((K.forTrapdoor ρ n).run A) + G.n / 2 ^ 294
/-- Hiding the secrets of `i₀`: four hops on the way to uniform messages and four on the way back, in each run, and the
tails. -/
def After.hidingTerms : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (learning 1 Q 1 3 ((K.solving ρ i back forCk).run A) +
  ∑ j ∈ univ \ G.C, learning 16 Q0 6 38 ((K.solving ρ i back (forRk j)).run A) +
  learning 1 Q 1 1 ((K.solving ρ i back forUk).run A) + learning 1 Q 1 177 ((K.solving ρ i back forSk).run A)) +
  ρ.nb * 2 ^ (-135 : ℝ)
def After.Bound : Prop := (K.real ρ).chance A ≤
  K.trapdoorTerms ρ A + soundnessError ρ.nb + factor ρ.nb * (K.hidingTerms ρ A + K.ideal.chance ((simulator ρ).run A))

/-- A program of the engine's kind with the distribution `p`. -/
def ofLaw (p : PMF β) : M β :=
  let code := (Set.countable_iff_exists_injOn.1 p.support_countable).choose
  have : Nonempty β := ⟨p.support_nonempty.some⟩
  .ask (.pick (p.map code)) fun n => .ret (Function.invFunOn code p.support n)
/-- A step on the state and on the table of values drawn so far. -/
def After.step (p : Common.Prog K.Z K.V (β × K.σ)) (T : Tab K.V) : M (β × K.σ × Tab K.V) :=
  ofLaw ((lazyT K.ν p T).map fun r => (r.1.1, r.1.2, r.2))
/-- The later game, with its oracles drawn as they are read. -/
def After.upper : Upper F := ⟨K.σ × Tab K.V, K.step K.init fun _ => none, fun x w => K.step (K.answer x w.1) w.2,
  fun v e w => K.step (K.enter v e w.1) w.2⟩
/-- The later game meets these rules, and its verdict does not read the list of tosses. -/
def After.IdealRules (lay : Task G → Layout G) : Prop := ∃ (base : K.σ → Tossed G) (coins : K.σ → Tossed G → K.σ) (takes : Task G → K.σ → Prop),
  Engine.IdealRules 0 K.upper (base ·.1) (fun w c => (coins w.1 c, w.2)) (takes · ·.1) lay ∧
   ∀ a w c, K.last a (coins w c) = K.last a w
def Realizes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (K : After F α) (ρ : Rules G) A, G.Ok → ρ.Ok → K.IdealRules ρ.lay →
  K.Bound ρ A
end Moulin.Engine
