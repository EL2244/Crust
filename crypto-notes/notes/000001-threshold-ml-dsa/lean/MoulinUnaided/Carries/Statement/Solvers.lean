import Moulin.Engine.Reductions
import MoulinUnaided.Carries.Statement.Party
/-! # Multiply by carries: the real game, the simulator and the solvers

Each definition is that of `Moulin.Engine.Simulator` or `Moulin.Engine.Reductions` with the same name less the last letter,
on the steps of `Statement/Party`. Only `Scene.formedC` has new lines. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open _root_.Common (ofCoins Layer Game Nothing)
open Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β ι : Type}

section
variable (ρ : Rules G) (s : Crs G) (π : Trapdoor G)
/-- Game `i` of the chain. The runs of `i₀` below `i` draw from ideal distributions and pass by the functionality. `own`
is the program of `i₀` in run `i`, and `back` says how that run passes. -/
def hybridC (i : ℕ) (own : Option (Scene G → Party G → FirstDraws G → Steps G (Kept G)) := none) (back := false) : Mode F :=
  ⟨fun c => (own.filter fun _ => c = i).getD fun D => D.partyC, fun c => c < i ∨ c = i ∧ own.isSome, World.read π,
    fun a kept => a.Leads ∧ ¬ (scene ρ s a.dg.1).Sound a.sums a.first a.rest kept, World.points ρ s,
    fun w c a => if c < i ∨ c = i ∧ back then w.finalCall ρ s a else (realC ρ s).pass w c a⟩
end
/-- The steps of `i₀`, with the samples `y` in the commitment to masks. -/
def Scene.coveredC (y : Field G → O) (D : Scene G) (j : Party G) (x : FirstDraws G) : Steps G (Kept G) := do
  let k ← covers
  let x := { x with w := coverW k.known x.w, e := coverE k.known x.e }
  let F ← D.frontC j x (D.first x y)
  let c ← toss; let γ := challenge c.2.2
  let mask := (← k.times 0 γ) - γ • k.known
  let (mw, me) ← secrets j (.wide 3 0)
  F.back j x (D.first x y) (coverW mask mw) (coverE mask me - γ • F.D.b y) (pure c)
/-- The steps of `i₀`, with the samples `y` in its keys, ciphertexts and the commitment to keys. The lines from `X` to the
shares are new. They are form (C) in the proof of Lemma 2 of proofs/engine-carries.md: `X` and the total `pv` of the other parties read samples, messages
and the hints `lf` and `hp` alone, and the party keeps the true product less `pv`. -/
def Scene.formedC (y : Field G → O) (D : Scene G) (j : Party G) (x : FirstDraws G) : Steps G (Kept G) := do
  let n ← hidden (fun _ : Fin 176 => 1) Moulin.P (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
  let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
  let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
  let k ← covers
  let cuL : Fin 3 → Fin 8 → ℤ ← family fun _ => family fun _ => interval (G := G) (9 * 2 ^ 152)
  let cu : Fin 2 → O ← family fun _ => elt 1 (interval (G := G) (3 * 2 ^ 47))
  guard ((∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cuL l d)) ∧ ∀ r, ∀ i < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu r) i))
  let part (b : Fin 4 → O) (c : Fin 44 → O) : Part G → O
    | .sk => b 0 | .uk => b 1 | .rk i e => if i = j then nth c e else 0 | _ => 0
  let noise (c : Fin 44 → O) : Relation G → O | .ua i e => if i = j then nth c (6 + e) else 0 | .ub g => nth c (12 + g) | _ => 0
  let slot (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) : Slot G → O
    | .ph i => n i | .sk => b 0 | .uk => b 1 | .e0 r => nth b (2 + r) | .e1 r => nth b (3 + r)
    | .rk i e => part b c (.rk i e) | .e2 i e => noise c (.ua i e) | .e3 g => noise c (.ub g)
  let x : FirstDraws G := ⟨part b.known c.known, noise c.known, n.known, (nth b.known <| 2 + ·), (nth b.known <| 3 + ·), 0, 0, 0, x.loose⟩
  let u : Field G → O ← (flat : PartyProg G _)
  let m := D.first x fun | .cm g => u (.cm g) | .line .ca => u (.line .ca) | .line (.cb g) => u (.line (.cb g)) | f => y f
  let res (i : Fin 176) := cen π0 (pos Q (D.s.a i * x.w .sk + x.nz i + y (.ct i)))
  let σ : Var → Fp := Sum.elim (fun v => cell (x.nz v.1 - res v.1) v.2) 0
  let (r1, D) ← D.exchange j 1 { body.ring := m }
  let some keys := r1.rest | failure
  let R := D.rest D.V m keys
  guard (D.Good R)
  let c3 ← toss; let γ := challenge c3.2.2
  let cross (b : Fin 4 → O) (r : Fin 2) : O := let i : Fin 1 := 0
    if r.val < 1 then b 0 * (R .sk) + R .sk * (b 0)
    else nth b (3 + i) * R .sk + R (.e1 i) * b 0 + nth b (2 + i) * R .uk + R (.e0 i) * b 1
  let lf ← b.hint 0 (.wide 13 28143753123) (fun _ => 1) cross
  let yr (r : Fin 1) := R .sk * (R .sk) + nth lf r
  let ko (r : Fin 1) := Γ • yr r + nth lf (1 + r) + R (.e1 r) * R .sk + R (.e0 r) * R .uk - D.V (.kb r) * R .sk - D.V (.ka r) * R .uk
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko r + padOf r1.held) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ x.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let ph (i : Fin 176) := R (.ph i)
  let cr (n : Fin 176 → O) (p : Fin 192) := if p ∈ D.pairs then D.dot p n ph + D.dot p ph n else 0
  let pr : Fin 3 → Fin 256 → ℤ := ![(← n.hintℤ 0 (.wide 21 182778553957199204) fun n => D.proj (slot n 0 0) 0) -
      D.proj (slot res 0 0) 0, ← b.hintℤ 2 (.wide 5 5778) fun b => D.proj (slot 0 b 0) 1,
    ← c.hintℤ 0 (.wide 6 0) fun c => D.proj (slot 0 0 c) 2]
  let hp := (← n.hint 1 (.wide 45 0) (fun _ => 1) cr) - cr res
  let val := D.values σ R
  let held ← (Coin.unif (Fin 192 → Cell → Fp) : PartyProg G _)
  let wp (p : Fin 192) := D.dot p ph ph
  let N (p : Fin 192) := D.J (-R .sk) yr p - D.dot p D.ct D.ct
  let X := D.term j fun p => N p + wp p + hp p
  let pv (p : Fin 192) := if p ∈ D.pairs then cell (wp p + hp p - X p) else held p
  let ps (p : Fin 192) (c : Cell) := val (.inr (p, c)) - pv p c
  let (r3, D) ← D.productsC j (X, ps) pr
  let (kept, D) ← D.middle j (Sum.elim (σ ∘ .inl) (D.keeps j ps r3)) r2.given x.loose r3
  let crL (n : Fin 176 → O) (z : Fin 24) := co (D.weigh (z / 8) (z % 8) (cr n) n) 0
  let hl := (← n.hintℤ 2 (.wide 51 0) crL) - crL res
  let t (l : Fin 3) := moved (fun d => nth hl (8 * l + d) + cuL l d) ((D.lane l).1.on (Sum.elim (σ ∘ .inl) (val ∘ .inr)) -
    ∑ d ∈ range 8, 45 ^ d * (co (D.weigh l d wp 0) 0 : Fp))
  let const (c : Fin 36) : ℤ := if c.val < 12 then ∑ r : Fin 256, D.η c r * nth pr (c / 4) r else
    let l := (c.val - 12) / 8; let d := (c.val - 12) % 8
    co (D.weigh l d (wp + N) fun i => -((π0 : ℤ) • m (.ct i))) 0 + nth (nth t l) d
  let B : Field G → O | .line (.ko r) => ko r
                      | .line (.cl c) => let a := u (.line (.cl c)); pos (Relation.cl (G := G) c).mod (a + (const c - co a 0 : ℤ))
                      | f => m f
  let zb ← b.hint 3 (.wide 3 0) (fun _ : Fin 2 => 1) fun b i => γ * nth b i
  let zc ← c.times 1 γ; let zk ← k.times 0 γ
  let zl := γ • lf + (← b.hint 1 (.wide 15 881438214802) (fun _ => 1) fun b => -γ • cross b) + cu
  let z : Part G → O | .lk r => nth zl r | p => coverW zk (part (nth zb ·) zc) p
  let ze : Relation G → O | .ko r => nth zl (1 + r) | l => coverE zk (noise zc) l
  let m6 : Field G → O | .line (.cl c) => B (.line (.cl c)) | .tau l => tau (D.map z + ze - γ • D.b B) l | _ => 0
  let (_, D) ← D.exchange j 6 { body.ring := m6 }
  let _ ← opening .three c3
  D.finish j γ (m + m6) z r3.body.pr
  pure kept

variable (K : After F α) (ρ : Rules G)
/-- The engine's steps between the adversary and the later game. `pre` reads the input, `post` gives the common string and
the mode, and a win counts if `accept` holds of the runs. -/
def After.underC (pre : ι → M β) (post : β → Mid F (Crs G × Mode F)) (accept : World G → Prop) :
    Layer (F.I × Crs G) (Move.Reply (F := F)) α ι Nothing Bool where
  σ := (Crs G × Mode F) × World G × K.σ
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := lower do
    let b ← draws (pre i); let y ← K.init; let r ← (ofCoins (post b)).serve K.around y.2
    pure ((y.1, r.1.1), r.1, ⟨[], [], [], []⟩, r.2)
  host x t := lower ((fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.answerC ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
  last a t := lower ((· && decide (accept t.2.1)) <$> K.last a t.2.2)
/-- The real game, on a uniform common string. -/
def After.realC : Game (F.I × Crs G) (Move.Reply (F := F)) α :=
  K.underC ρ (fun _ => crs) (fun s => pure (s, Engine.realC ρ s)) fun _ => True

/-- The simulator plants trapdoors in the matrices `W` of corrupt parties, runs the honest parties' own code, with exact draws for `i₀` and a stop before its
last echo in a run that is not sound, reads the
corrupt parties' contributions by the trapdoors, and calls the functionality when `i₀` passes the final check. -/
def simulatorC : Layer (F.I × Crs G) (Move.Reply (F := F)) α F.I F.R α where
  σ := (Crs G × Trapdoor G) × World G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := inIdeal do let s ← crs; let π ← trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)
  host x t := inIdeal ((fun r => (r.1, t.1, r.2)) <$> answerC ρ t.1.1 (hybridC ρ t.1.1 t.1.2 ρ.nb) x t.2)
  last a _ := pure a

/-- The solver for row `n` of the trapdoors. The challenge stands in that row, and earlier rows are planted. -/
def After.forTrapdoorC (n : ℕ) := K.underC ρ
  (fun x : (Fin 6 → Fin 6 → O) × (Fin 6 → O) => (·, x) <$> (crs : M (Crs G))) (fun y => do
    let s := { y.1 with Ae := fun e i => y.2.1 i e }.withTrapdoor (← trapdoor) n
    let s := { s with W := fun c g => if c ∈ G.C ∧ 32 * c.val + g.val = n then y.2.2 else s.W c g }
    pure (s, Engine.realC ρ s)) fun _ => True
/-- A solver for run `i`. It takes a common string and the program of `i₀` with the challenge built in, and accepts only
if run `i` has passed. -/
def After.solvingC (i : ℕ) (back : Bool) (pre : ι → M (Crs G × Code G)) := K.underC ρ pre
  (fun y => do let π ← trapdoor; let s := y.1.withTrapdoor π; pure (s, hybridC ρ s π i y.2 back)) (i ∈ ·.passed)
/-- The challenge replaces the commitment to the masks of the proof (ring-LWE, 3 samples). -/
def forCkC (x : (Fin 3 → Fin 1 → O) × (Fin 3 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  pure ({ ← crs with ca := pos Q0 (A 0 0), cm := A 1 0, cb := pos Q0 (A 2 0 + Θ • A 1 0) },
    Scene.coveredC fun | .line .ca => b 0 | .cm g => low (b 1) g | .line (.cb g) => low (b 2 + Θ • b 1) g | _ => 0)
/-- The challenge replaces the commitment to the secret keys of party `j` (module-LWE, 38 samples). The solver gives up if
`i₀` is another party. -/
def forRkC (j : Party G) (x : (Fin 38 → Fin 6 → O) × (Fin 38 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs G ← crs
  let s := { s with Ae := fun e => A (e.castAdd 32), W := Function.update s.W j fun g => A (g.natAdd 6) }
  let y ← samples s
  pure (s, fun D h x => if h ≠ j then failure else D.formedC (fun
    | .line (.ua i e) => if i = j then b (e.castAdd 32) else 0 | .line (.ub g) => b (g.natAdd 6) + y (.line (.ub g))
    | f => y f) h x)
/-- The challenge replaces the encryption of the secret key (ring-LWE, 1 sample). -/
def forUkC (x : (Fin 1 → Fin 1 → O) × (Fin 1 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs G := { ← crs with ka := fun r => pos Q (-A r 0) }
  let g : M O := elt 1 (Coin.call (Ask.gauss 3.2 0))
  let sk ← g; let e0 ← family fun _ => g; let nz ← family fun _ => g; let u ← flat
  pure (s, fun D h => D.formedC (blank h u fun
    | .ka r => s.ka r * sk + e0 r | .kb r => b r + Γ • sk | .ct k => s.a k * sk + (P : ℤ) • nz k | _ => 0) h)
/-- The challenge replaces the public key and all ciphertexts (ring-LWE, 177 samples). -/
def forSkC (x : (Fin 177 → Fin 1 → O) × (Fin 177 → O)) : M (Crs G × Code G) := do
  let A := x.1; let b := x.2
  let s : Crs G := { ← crs with ka := fun r => A (r.castAdd 176) 0, a := fun k => pos Q ((P : ℤ) • A (k.natAdd 1) 0) }
  let u ← flat
  pure (s, fun D h => D.formedC (blank h u fun
    | .ka r => b (r.castAdd 176) | .kb r => u (.kb r) | .ct k => (P : ℤ) • b (k.natAdd 1) | _ => 0) h)

variable (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)
/-- Planting the trapdoors: one term of module-LWE for each row, and the chance of a long row. -/
def After.trapdoorTermsC : ℝ := ∑ n ∈ range (32 * G.n), learning 16 Q0 6 6 ((K.forTrapdoorC ρ n).run A) + G.n / 2 ^ 294
/-- Hiding the secrets of `i₀`: four hops on the way to uniform messages and four on the way back, in each run, and the
tails. -/
def After.hidingTermsC : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (learning 1 Q 1 3 ((K.solvingC ρ i back forCkC).run A) +
  ∑ j ∈ univ \ G.C, learning 16 Q0 6 38 ((K.solvingC ρ i back (forRkC j)).run A) +
  learning 1 Q 1 1 ((K.solvingC ρ i back forUkC).run A) + learning 1 Q 1 177 ((K.solvingC ρ i back forSkC).run A)) +
  ρ.nb * 2 ^ (-135 : ℝ)
end Moulin.Engine
