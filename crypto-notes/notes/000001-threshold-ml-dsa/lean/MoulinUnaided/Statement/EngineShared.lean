import Moulin.Engine.Reductions
/-! # The engine when committees share commitment matrices

A task reads the matrix `W` of each signer by a name. The common string holds one matrix for each name, and the
simulator plants trapdoors at a set of names. The adversary may also read each of the first three tosses as soon as
`i₀` has opened it. -/
open _root_.Common Common.Coin Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open _root_.Common (ofCoins)
open _root_.Common (Layer Game Nothing)
open Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β ι : Type}

/-- The names are the parties of `N`, and those with a trapdoor are its corrupt ones. -/
structure Naming (G : Setup) where
  (N : Setup) (name : Engine.Task G → Party G → Party N) (cover : Finset (Finset (Party N)))
variable (ν : Naming G)
/-- In each task the signers have names of their own, each corrupt signer has a name with a trapdoor, `i₀` has none, and
the names of the corrupt signers lie in one set of the cover, which has at most 127 names. -/
def Naming.Ok : Prop := (∀ B ∈ ν.cover, #B ≤ 127) ∧ ∀ t : Engine.Task G, t.Ok → Set.InjOn (ν.name t) t.old ∧
  (∀ c ∈ t.old ∩ G.C, ν.name t c ∈ ν.N.C) ∧ (∀ h ∈ (honest t.old).head?, ν.name t h ∉ ν.N.C) ∧
  ∃ B ∈ ν.cover, ∀ c ∈ t.old ∩ G.C, ν.name t c ∈ B
/-- The common string that a run of the task `t` reads. -/
def Naming.str (s : Crs ν.N) (t : Engine.Task G) : Crs G := ⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, fun j => s.W (ν.name t j)⟩
/-- The trapdoors at the signers of the task `t`. -/
def Naming.keys (π : Trapdoor ν.N) (t : Engine.Task G) : Trapdoor G := fun j => π (ν.name t j)
/-- A trapdoor for each name. -/
def trapdoors : Mid F (Trapdoor ν.N) :=
  let g : Mid F (Fin 6 → O) := family fun _ => elt 16 (Coin.call (Top.draw true (.around 3.2 0)))
  family fun _ => family fun _ => do pure (← g, ← g)

/-- A string for the moves that read none. -/
def noStr : Crs G := ⟨0, 0, 0, 0, 0, 0, 0⟩
variable (ρ : Rules G) (S : Engine.Task G → Crs G)
/-- The party `i₀` has opened one of the first three tosses. -/
def Early (w : World G) (e : Echo) (d : Digest G) : Prop := e ≠ .four ∧ ((honest d.1.old).head?.bind (w.tag e d)).isSome
/-- The network game, where a run starts on the string of its task. -/
def answer (μ : Mode F) : (x : Move F) → World G → Mid F (x.Reply × World G)
  | .coin e d, w => if Early w e d then pure (some (w.coin e d, 0), w) else Engine.answer ρ noStr μ (.coin e d) w
  | x, w => Engine.answer ρ (match x with | .start _ t => S t | _ => noStr) μ x w
/-- The protocol's own steps. -/
def real : Mode F := Engine.real ρ noStr
/-- Game `i` of the chain, on the string and the trapdoors of each run's task. -/
def hybrid (π : Engine.Task G → Trapdoor G) (i : ℕ) (own : Option (Code G) := none) (back := false) : Mode F :=
  ⟨fun c => (own.filter fun _ => c = i).getD fun D => D.party, fun c => c < i ∨ c = i ∧ own.isSome,
    fun w a => World.read (π a.dg.1) w a,
    fun a kept => a.Leads ∧ ¬ (scene ρ (S a.dg.1) a.dg.1).Sound a.sums a.first a.rest kept, fun w d => w.points ρ (S d.1) d,
    fun w c a => if c < i ∨ c = i ∧ back then w.finalCall ρ (S a.dg.1) a else (real ρ).pass w c a⟩
variable (K : After F α)
/-- The engine's steps between the adversary and the later game. `pre` reads the input, `post` gives the common string and
the mode, and a win counts if `accept` holds of the runs. -/
def under (pre : ι → M β) (post : β → Mid F (Crs ν.N × Mode F)) (accept : World G → Prop) :
    Layer (F.I × Crs ν.N) (Move.Reply (F := F)) α ι Nothing Bool where
  σ := (Crs ν.N × Mode F) × World G × K.σ
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := lower do
    let b ← draws (pre i); let y ← K.init; let r ← (ofCoins (post b)).serve K.around y.2
    pure ((y.1, r.1.1), r.1, ⟨[], [], [], []⟩, r.2)
  host x t := lower ((fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (answer ρ (ν.str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2)
  last a t := lower ((· && decide (accept t.2.1)) <$> K.last a t.2.2)
/-- The real game. -/
def game : Game (F.I × Crs ν.N) (Move.Reply (F := F)) α :=
  under ν ρ K (fun _ => crs) (fun s => pure (s, real ρ)) fun _ => True
/-- The simulator makes calls of the ideal game and draws, and it never enters outputs itself. -/
def simulator : Layer (F.I × Crs ν.N) (Move.Reply (F := F)) α F.I F.R α where
  σ := (Crs ν.N × Trapdoor ν.N) × World G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := inIdeal do let s ← crs; let π ← trapdoors ν; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)
  host x t := inIdeal ((fun r => (r.1, t.1, r.2)) <$>
    answer ρ (ν.str t.1.1) (hybrid ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb) x t.2)
  last a _ := pure a

/-- The solver for row `n` of the trapdoors. The challenge stands in that row, and earlier rows are planted. -/
def forTrapdoor (n : ℕ) := under ν ρ K
  (fun x : (Fin 6 → Fin 6 → O) × (Fin 6 → O) => (·, x) <$> (crs : M (Crs ν.N))) (fun y => do
    let s := { y.1 with Ae := fun e i => y.2.1 i e }.withTrapdoor (← trapdoors ν) n
    let s := { s with W := fun c g => if c ∈ ν.N.C ∧ 32 * c.val + g.val = n then y.2.2 else s.W c g }
    pure (s, real ρ)) fun _ => True
/-- A solver for run `i`. It plants the trapdoors, plays game `i`, and accepts only if run `i` has passed. -/
def solving (i : ℕ) (back : Bool) (pre : ι → M (Crs ν.N × Code G)) := under ν ρ K pre
  (fun y => do let π ← trapdoors ν; let s := y.1.withTrapdoor π; pure (s, hybrid ρ (ν.str s) (ν.keys π) i y.2 back)) (i ∈ ·.passed)
/-- The string without its matrices `W`. -/
def Naming.bare (s : Crs ν.N) : Crs G := ⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, 0⟩
/-- The challenge replaces the commitment to the masks of the proof. -/
def forCk (x : (Fin 3 → Fin 1 → O) × (Fin 3 → O)) : M (Crs ν.N × Code G) := do
  let A := x.1; let b := x.2
  pure ({ ← crs with ca := pos Q0 (A 0 0), cm := A 1 0, cb := pos Q0 (A 2 0 + Θ • A 1 0) },
    Scene.covered fun | .line .ca => b 0 | .cm g => Engine.low (b 1) g | .line (.cb g) => Engine.low (b 2 + Θ • b 1) g | _ => 0)
/-- The challenge replaces the commitment under the name `n`. The solver gives up if `i₀` has another name. -/
def forRk (n : Party ν.N) (x : (Fin 38 → Fin 6 → O) × (Fin 38 → O)) : M (Crs ν.N × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs ν.N ← crs
  let s := { s with Ae := fun e => A (e.castAdd 32), W := Function.update s.W n fun g => A (g.natAdd 6) }
  let y ← samples (ν.bare s)
  pure (s, fun D h x => if ν.name D.t h ≠ n then failure else D.formed (fun
    | .line (.ua i e) => if i = h then b (e.castAdd 32) else 0 | .line (.ub g) => b (g.natAdd 6) + y (.line (.ub g))
    | f => y f) h x)
/-- The challenge replaces the encryption of the secret key. -/
def forUk (x : (Fin 1 → Fin 1 → O) × (Fin 1 → O)) : M (Crs ν.N × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs ν.N := { ← crs with ka := fun r => pos Q (-A r 0) }
  let g : M O := elt 1 (Coin.call (Ask.gauss 3.2 0))
  let sk ← g; let e0 ← family fun _ => g; let nz ← family fun _ => g; let u ← flat
  pure (s, fun D h => D.formed (blank h u fun
    | .ka r => s.ka r * sk + e0 r | .kb r => b r + Γ • sk | .ct k => s.a k * sk + (Moulin.P : ℤ) • nz k | _ => 0) h)
/-- The challenge replaces the public key and all ciphertexts. -/
def forSk (x : (Fin 177 → Fin 1 → O) × (Fin 177 → O)) : M (Crs ν.N × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs ν.N := { ← crs with ka := fun r => A (r.castAdd 176) 0, a := fun k => pos Q ((Moulin.P : ℤ) • A (k.natAdd 1) 0) }
  let u ← flat
  pure (s, fun D h => D.formed (blank h u fun
    | .ka r => b (r.castAdd 176) | .kb r => u (.kb r) | .ct k => (Moulin.P : ℤ) • b (k.natAdd 1) | _ => 0) h)

variable (A : F.I × Crs ν.N → Common.Prog (Move F) Move.Reply α)
/-- One term of module-LWE for each row of each name, and the chance of a long row in a set of the cover. -/
def trapdoorTerms : ℝ := ∑ n ∈ range (32 * ν.N.n), learning 16 Q0 6 6 ((forTrapdoor ν ρ K n).run A) + 128 * #ν.cover / 2 ^ 294
/-- As for separate matrices, with one term of module-LWE for each name that has no trapdoor. -/
def hidingTerms : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (learning 1 Q 1 3 ((solving ν ρ K i back (forCk ν)).run A) +
  ∑ n ∈ univ \ ν.N.C, learning 16 Q0 6 38 ((solving ν ρ K i back (forRk ν n)).run A) +
  learning 1 Q 1 1 ((solving ν ρ K i back (forUk ν)).run A) + learning 1 Q 1 177 ((solving ν ρ K i back (forSk ν)).run A)) +
  ρ.nb * 2 ^ (-135 : ℝ)
def Realizes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (ν : Naming G) (K : After F α) (ρ : Rules G) A, G.Ok → ν.Ok → ρ.Ok →
  K.IdealRules ρ.lay → (game ν ρ K).chance A ≤
    trapdoorTerms ν ρ K A + soundnessError ρ.nb + factor ρ.nb * (hidingTerms ν ρ K A + K.ideal.chance ((simulator ν ρ).run A))
end MoulinUnaided.Engine.Shared
