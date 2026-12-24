import Moulin.Engine.Network
/-! # The simulator's tools and the programs of the solvers

With a trapdoor in the matrices `W` of corrupt parties, the simulator reads their joint keys from the sums of the
first round, and so their shares of all random values. It stops `i₀` before its last echo if the parts of all holders but `i₀` are too long or
an opened value is false. The solvers replace the messages of `i₀` by LWE samples, and simulate its later messages as
Gaussian hints on hidden values. Real Gaussians are discrete Gaussians on the grid `2^-160 ℤ`. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset Matrix
variable {G : Setup} {F : Face G} {α ι κ : Type} [Fintype ι] [Fintype κ]

/-- A trapdoor `(S, E)` for each row of each party. -/
abbrev Trapdoor (G : Setup) := Party G → Fin 32 → (Fin 6 → O) × (Fin 6 → O)
/-- Draws the trapdoors. -/
def trapdoor : Mid F (Trapdoor G) :=
  let g : Mid F (Fin 6 → O) := family fun _ => elt 16 (Coin.call (Top.draw true (.around 3.2 0)))
  family fun _ => family fun _ => do pure (← g, ← g)
/-- The string with `W = S Ae + E` in the rows of corrupt parties, up to row `n`. -/
def Crs.withTrapdoor (s : Crs G) (π : Trapdoor G) (n : ℕ := 32 * G.n) : Crs G := { s with
  W := fun c g i => if c ∈ G.C ∧ 32 * c.val + g.val < n then pos Q0 (∑ e, (π c g).1 e * s.Ae e i + (π c g).2 i) else s.W c g i }
/-- The sum of the keys of all holders but `i₀`, read by the trapdoors. -/
def readKeys (π : Trapdoor G) (S : Finset (Party G)) (h : Party G) (V : Field G → O) (m : Party G → Field G → O)
    (w : Party G → Part G → O) : O × O :=
  let k (g : ℕ) : O := nth (fun g => rounded Θ (cen Q0 (V (.line (.ub g)) - ∑ i ∈ S \ G.C, m i (.line (.ub g)) -
    ∑ c ∈ S ∩ G.C, ∑ e, (π c g).1 e * V (.line (.ua c e))))) g
  (∑ g ∈ range 16, Z ^ g * k g + ∑ i ∈ (S \ G.C).erase h, w i .sk,
    ∑ g ∈ range 16, Z ^ g * k (16 + g) + ∑ i ∈ (S \ G.C).erase h, w i .uk)
/-- These keys, if the first reply lists the honest parties' entries truly. -/
def World.read (π : Trapdoor G) (w : World G) (a : Run G) (r : Common G) : Option (O × O) :=
  let S := a.dg.1.old; let run (i : Party G) := (r.nonces i).getLeft?.bind (w.runs[·]?)
  if a.Leads ∧ ∀ i ∈ S \ G.C, ∃ b ∈ run i, b.party = i ∧ b.dg.1 = a.dg.1 ∧
      ∀ e, r.body.ring (.line (.ua i e)) = b.first (.line (.ua i e)) then
    some (readKeys π S a.party r.body.ring (fun i => (run i).elim 0 (·.first)) fun i => (run i).elim 0 (·.x.w)) else none
/-- The parts of all holders but `i₀` in the first two vectors. -/
def Scene.rest (D : Scene G) (V m : Field G → O) (k : O × O) : Slot G → O
  | .ph i => cen Q ((π0 : ℤ) • (V (.ct i) - m (.ct i)) - D.s.a i * k.1) | .sk => k.1 | .uk => k.2
  | .e0 r => cen QK (V (.ka r) - m (.ka r) - D.s.ka r * k.1)
  | .e1 r => cen QK (V (.kb r) - m (.kb r) - Γ • k.1 + D.s.ka r * k.2) | _ => 0
/-- These parts are short. -/
def Scene.Good (D : Scene G) (v : Slot G → O) : Prop := ∀ i : Fin 2, (len2 fun s : {s // D.Has i s} => v s : ℝ) ≤
  ![128 * √(17 * 2 ^ 127 / 25) + 2 ^ (59.05 : ℝ), 128 * √(5 * 2 ^ 39 / 25) + 1120] i ^ 2
/-- The values of all cells, with exact products. -/
def Scene.values (D : Scene G) (σ : Var → Fp) (v : Slot G → O) : Var → Fp :=
  let fresh (x : Spot) := σ (.inl x) + cell (v (.ph x.1)) x.2
  Sum.elim fresh fun x => fresh ((D.pair x.1).1, x.2) * fresh ((D.pair x.1).2, x.2)
/-- The run is good, and each opened value is true. -/
def Scene.Sound (D : Scene G) (V m : Field G → O) (rest : Option (O × O)) (kept : Kept G) : Prop :=
  ∃ k ∈ rest, let v := D.rest V m k; let val := D.values kept.σ v
    D.Good v ∧ (∀ p c, D.L.Shown D.t p c → kept.cells p c = val (.inr (p, c))) ∧ ∀ y ∈ kept.seen, y.2 = y.1.on val + y.1.2
variable (ρ : Rules G) (s : Crs G) (π : Trapdoor G)
/-- The sums of the first round. -/
def Run.sums (a : Run G) : Field G → O := a.dg.2.getLast?.elim 0 (·.body.ring)
/-- The parts of all holders but `i₀` in the first two vectors, as the simulator reads them. -/
def Run.parts (a : Run G) : Slot G → O := (scene ρ s a.dg.1).rest a.sums a.first (a.rest.getD 0)
/-- The dealing that the simulator names for holder `o'` and receiver `o`. -/
def World.point (w : World G) (d : Digest G) (o o' : Option (Party G)) : Dealt :=
  let t := d.1; let h := (honest t.old).head?
  let seals (j : Party G) : Points G := if j ∈ t.old \ G.C then (w.nearTag .one d.rid j).elim 0 (·.dealing) else 0
  let parts := (w.runs.find? fun a => a.Leads ∧ a.dg.rid.near = d.rid.near).elim 0 (·.parts ρ s)
  match o' with
  | some j => seals j o
  | none => (fun p => (base (ρ.lay t) t p).on (Sum.elim (fun x => cell (parts (.ph x.1)) x.2) 0) -
      ∑ j with some j ≠ h, (seals j none).1 p, 0)
/-- The sum of the named dealings to `o`. -/
def World.dealt (w : World G) (d : Digest G) (o : Option (Party G)) : Dealt :=
  ∑ o' ∈ insert none (d.1.old.image some), w.point ρ s d o o'
/-- The dealt values that are named before the toss. -/
def World.points (w : World G) (d : Digest G) : Points G
  | none => w.dealt ρ s d none
  | some i => w.holds d i
/-- The simulator's account of a session. Corrupt parties hold 0, and the coordinator holds what is left of each value. -/
def World.past (w : World G) (a : Run G) (κ : Kept G) : Account G :=
  let t := a.dg.1; let P := t.old; let kept (j : Party G) := (w.run a.dg j).bind (·.kept)
  let σ (j : Party G) : Var → Fp := if j ∈ P \ G.C then (kept j).elim 0 (·.σ) else 0
  { t := t, L := ρ.lay t, h := a.party, cells := κ.cells, g₀ := κ.h.g, seen := κ.seen, last := κ.h
    σ := fun | none => (scene ρ s t).values κ.σ (a.parts ρ s) - ∑ j, σ j | some j => if j = a.party then 0 else σ j
    lo := fun | none => 0 | some j => if j ∈ (P \ G.C).erase a.party then (kept j).elim 0 (·.lo) else 0
    off := fun j => w.points ρ s a.dg (some j) - w.dealt ρ s a.dg (some j) }
/-- The secrets that the simulator names. -/
def Run.hid (a : Run G) (κ : Kept G) : Secrets := (fun v => κ.σ (.inl v) + cell (a.parts ρ s (.ph v.1)) v.2, κ.lo)
/-- The final call for the run of `i₀`. -/
def World.finalCall (w : World G) (a : Run G) (v : F.W) : Mid F (Option F.T) := do
  let some κ := a.kept | pure none
  let some out := κ.out | pure none
  inTop F (F.box (some v) (.final (w.past ρ s a κ) (a.hid ρ s κ) out))
/-- Game `i` of the chain. The runs of `i₀` below `i` draw from ideal distributions and pass by the functionality. `own`
is the program of `i₀` in run `i`, and `back` says how that run passes. -/
def hybrid (i : ℕ) (own : Option (Scene G → Party G → FirstDraws G → Steps G (Kept G)) := none) (back := false) : Mode F :=
  ⟨fun c => (own.filter fun _ => c = i).getD fun D => D.party, fun c => c < i ∨ c = i ∧ own.isSome, World.read π,
    fun a kept => a.Leads ∧ ¬ (scene ρ s a.dg.1).Sound a.sums a.first a.rest kept, World.points ρ s,
    fun w c a => if c < i ∨ c = i ∧ back then w.finalCall ρ s a else (real ρ s).pass w c a⟩
variable (𝒜 : Adv F α)
def sim (i : F.I) : Mid F α := do
  let s ← crs; let π ← trapdoor; let s := s.withTrapdoor π
  Prod.fst <$> runs ρ s (hybrid ρ s π ρ.nb) 𝒜 i

/-- The coefficients of a list of elements of subrings. -/
abbrev Coord (d : ι → ℕ) := Σ i, Fin (16384 / d i)
/-- Ring elements from their coefficients. -/
def build {d : ι → ℕ} (x : Coord d → ℤ) (i : ι) : O := poly (d i) (nth fun n => x ⟨i, n⟩)
/-- A Gaussian of deviation `s` on the grid. -/
def grid (s : ℝ) : PartyProg G ℝ := (fun z : ℤ => z / 2 ^ 160) <$> draw (.around (2 ^ 160 * s) 0)
/-- A list is `known` plus `a` times a hidden part, and `χ` holds real hints on it. -/
structure Hidden (d : ι → ℕ) where (a : ℕ) (μ : List ℝ) (known : ι → O) (χ : ℕ → Coord d → ℝ)
/-- Splits a Gaussian list into a known part and a hidden part of deviation 3.2. -/
def hidden (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) : Steps G (Hidden d) := .lift do
  let x ← family fun _ : Coord d => draw l
  let y ← family fun j : Fin μ.length => family fun _ : Coord d => grid (a / √μ[j])
  let χ (j : ℕ) (k : Coord d) : ℝ := x k + nth y j k
  let v := ((a / l.aim.1) ^ 2 + μ.sum)⁻¹
  let coset ← family fun _ : Coord d => below a
  let flat ← family fun k => draw (.around √(v - 3.2 ^ 2) ((v * ∑ j : Fin μ.length, μ[j] * χ j k - coset k) / a))
  pure ⟨a, μ, build (coset + a • flat), χ⟩
/-- Hint number `j`: `f` of the list plus a mask, drawn with no sight of the hidden part. -/
def Hidden.hint {d : ι → ℕ} (h : Hidden d) (j : ℕ) (l : Dist) (d' : κ → ℕ) (f : (ι → O) → κ → O) : Steps G (κ → O) := .lift do
  let M : Matrix (Coord d') (Coord d) ℝ := fun r k => co (f (build (Pi.single k 1)) r.1) (d' r.1 * r.2)
  let W : Matrix (Coord d') (Coord d') ℝ := open scoped MatrixOrder in
    CFC.sqrt ((l.aim.1 ^ 2 - 6.25) • 1 - (h.a ^ 2 / h.μ.getD j 0) • (M * Mᵀ))
  let u ← family fun _ => grid 1
  build <$> family fun r => draw (.around 2.5 ((M *ᵥ h.χ j + W *ᵥ u) r))
/-- A hint with integer values. -/
def Hidden.hintℤ {d : ι → ℕ} (h : Hidden d) (j : ℕ) (l : Dist) (f : (ι → O) → κ → ℤ) : Steps G (κ → ℤ) :=
  (fun y r => co (y r) 0) <$> h.hint j l (fun _ => 16384) fun v r => f v r

/-- A response: the challenge times the list, plus a mask. -/
def Hidden.times {d : ι → ℕ} (h : Hidden d) (j : ℕ) (γ : O) : Steps G (ι → O) := h.hint j (.wide 3 0) d (γ • ·)

/-- A setup with one party. -/
def oneSeat : Setup := ⟨1, 0, 0, 0, 0, ∅, 0, 0, 0⟩
/-- The relation, with the one party in place of its party. -/
def Relation.merged : Relation G → Relation oneSeat
  | .ua _ i => .ua ⟨0, one_pos⟩ i | .ub g => .ub g | .ca => .ca | .cb g => .cb g | .ko r => .ko r | .cl c => .cl c
/-- The secret, with the one party in place of its party. -/
def Part.merged : Part G → Part oneSeat
  | .sk => .sk | .uk => .uk | .ck => .ck | .rk _ i => .rk ⟨0, one_pos⟩ i | .cn g => .cn g | .lk r => .lk r
/-- The field, with the one party in place of its party. -/
def Field.merged : Field G → Field oneSeat
  | .line l => .line l.merged | .ct k => .ct k | .ka r => .ka r | .kb r => .kb r | .cm g => .cm g | .x p => .x p
  | .tau l => .tau l.merged | .z p => .z p.merged
/-- A uniform value for each field. In a list with an entry for each party all parties share one value, since a run reads
the entry of one party alone. -/
def flat {Q' : Type} {R : Q' → Type} : Coin.Prog Q' R (Field G → O) := (fun u f => u f.merged) <$>
  family fun f : Field oneSeat => elt f.stride (below (match f with | .line l => l.mod | .ka _ | .kb _ => QK | _ => Q))
/-- The list of the key and noise of the commitment to masks. -/
def covers : Steps G (Hidden fun i : Fin 86 => if i.val < 2 then 1 else 128) := hidden _ 1 .small [0.0035]
/-- The secrets, with the keys of the commitment to masks taken from `v`. -/
def coverW (v : Fin 86 → O) (w : Part G → O) : Part G → O | .ck => v 0 | .cn g => nth v (2 + g) | p => w p
/-- The noise terms, with those of that commitment taken from `v`. -/
def coverE (v : Fin 86 → O) (e : Relation G → O) : Relation G → O | .ca => v 1 | .cb g => nth v (44 + g) | l => e l
/-- The steps of `i₀`, with the samples `y` in the commitment to masks. -/
def Scene.covered (y : Field G → O) (D : Scene G) (j : Party G) (x : FirstDraws G) : Steps G (Kept G) := do
  let k ← covers
  let x := { x with w := coverW k.known x.w, e := coverE k.known x.e }
  let F ← D.front j x (D.first x y)
  let c ← toss; let γ := challenge c.2.2
  let mask := (← k.times 0 γ) - γ • k.known
  let (mw, me) ← secrets j (.wide 3 0)
  F.back j x (D.first x y) (coverW mask mw) (coverE mask me - γ • F.D.b y) (pure c)
/-- The steps of `i₀`, with the samples `y` in its keys, ciphertexts and the commitment to keys. -/
def Scene.formed (y : Field G → O) (D : Scene G) (j : Party G) (x : FirstDraws G) : Steps G (Kept G) := do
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
  let v (p : Fin 192) := uncell fun c => if D.L.Shown D.t p c then val (.inr (p, c)) else held p c
  let wp (p : Fin 192) := D.dot p ph ph
  let N (p : Fin 192) := D.J (-R .sk) yr p - D.dot p D.ct D.ct
  let (r3, D) ← D.products j (fun p => N p + wp p + near (hp p) (v p - wp p)) pr
  let (kept, D) ← D.middle j (Sum.elim (σ ∘ .inl) fun z => val (.inr z) - cell (v z.1) z.2 + D.back j r3 z) r2.given x.loose r3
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

variable (U : Upper F) (event : α → U.σ → Prop)
/-- The solver for row `n` of the trapdoors. -/
def toPlant (n : ℕ) (A : Fin 6 → Fin 6 → O) (b : Fin 6 → O) : M Bool := do
  let s ← crs
  let ((f, _), w) ← U.play fun i => do
    let s := { s with Ae := fun e i => A i e }.withTrapdoor (← trapdoor) n
    let s := { s with W := fun c g => if c ∈ G.C ∧ 32 * c.val + g.val = n then b else s.W c g }
    runs ρ s (real ρ s) 𝒜 i
  pure (decide (event f w))
/-- Plants the trapdoors and plays game `i` with the program `own` for `i₀`. It accepts if the event occurs and run `i`
has passed. -/
def solve (i : ℕ) (back : Bool) (s : Crs G) (own : Scene G → Party G → FirstDraws G → Steps G (Kept G)) : M Bool := do
  let ((f, v), w) ← U.play fun k => do
    let π ← trapdoor; let s := s.withTrapdoor π
    runs ρ s (hybrid ρ s π i own back) 𝒜 k
  pure (decide (event f w ∧ i ∈ v.passed))
/-- The solver for the commitment to masks. -/
def toCk (i : ℕ) (back : Bool) (A : Fin 3 → Fin 1 → O) (b : Fin 3 → O) : M Bool := do
  solve ρ 𝒜 U event i back { ← crs with ca := pos Q0 (A 0 0), cm := A 1 0, cb := pos Q0 (A 2 0 + Θ • A 1 0) }
    (Scene.covered fun | .line .ca => b 0 | .cm g => low (b 1) g | .line (.cb g) => low (b 2 + Θ • b 1) g | _ => 0)
/-- LWE samples on fresh hidden keys. The field Ub holds the strands of these keys times `Θ` with no mask, and the solver adds its challenge to it. -/
def samples (s : Crs G) : M (Field G → O) := do
  let g : M O := elt 1 (Coin.call (Ask.gauss 3.2 0))
  let sk ← g; let uk ← g; let e0 ← family fun _ => g; let e1 ← family fun _ => g; let nz ← family fun _ => g
  pure fun | .line (.ub g) => Θ • strand 16 (g % 16) (if g.val < 16 then sk else uk) | .ka r => s.ka r * sk + e0 r
           | .kb r => Γ • sk - s.ka r * uk + e1 r | .ct k => s.a k * sk + (Moulin.P : ℤ) • nz k | _ => 0
/-- The solver for the commitment to the keys of party `j`. It gives up if `i₀` is another party. -/
def toRk (i : ℕ) (back : Bool) (j : Party G) (A : Fin 38 → Fin 6 → O) (b : Fin 38 → O) : M Bool := do
  let s : Crs G ← crs
  let s := { s with Ae := fun e => A (e.castAdd 32), W := Function.update s.W j fun g => A (g.natAdd 6) }
  let y ← samples s
  solve ρ 𝒜 U event i back s fun D h x => if h ≠ j then failure else D.formed (fun
    | .line (.ua i e) => if i = j then b (e.castAdd 32) else 0 | .line (.ub g) => b (g.natAdd 6) + y (.line (.ub g))
    | f => y f) h x
/-- The fields `y`, with uniform values in the commitment to keys. -/
def blank (h : Party G) (u y : Field G → O) : Field G → O
  | .line (.ua i e) => if i = h then u (.line (.ua i e)) else 0 | .line (.ub g) => u (.line (.ub g)) | f => y f
/-- The solver for the encryption of the secret key. -/
def toUk (i : ℕ) (back : Bool) (A : Fin 1 → Fin 1 → O) (b : Fin 1 → O) : M Bool := do
  let s : Crs G := { ← crs with ka := fun r => pos Q (-A r 0) }
  let g : M O := elt 1 (Coin.call (Ask.gauss 3.2 0))
  let sk ← g; let e0 ← family fun _ => g; let nz ← family fun _ => g; let u ← flat
  solve ρ 𝒜 U event i back s fun D h => D.formed (blank h u fun
    | .ka r => s.ka r * sk + e0 r | .kb r => b r + Γ • sk | .ct k => s.a k * sk + (Moulin.P : ℤ) • nz k | _ => 0) h
/-- The solver for the public key and the ciphertexts. -/
def toSk (i : ℕ) (back : Bool) (A : Fin 177 → Fin 1 → O) (b : Fin 177 → O) : M Bool := do
  let s : Crs G := { ← crs with ka := fun r => A (r.castAdd 176) 0, a := fun k => pos Q ((Moulin.P : ℤ) • A (k.natAdd 1) 0) }
  let u ← flat
  solve ρ 𝒜 U event i back s fun D h => D.formed (blank h u fun
    | .ka r => b (r.castAdd 176) | .kb r => u (.kb r) | .ct k => (Moulin.P : ℤ) • b (k.natAdd 1) | _ => 0) h

variable (H : Bytes → Out)
/-- Planting the trapdoors: one term of module-LWE for each row, and the chance of a long row. -/
def plantTerm : ℝ := ∑ n ∈ range (32 * G.n), lwe H 16 Q0 6 6 (toPlant ρ 𝒜 U event n) + G.n / 2 ^ 294
/-- The soundness of the final check over `nb` runs, and the chance of a common string on which commitments do not bind. -/
def soundnessError (nb : ℕ) : ℝ := 1 / 2 ^ 93000 + nb * 2 ^ (-130.7 : ℝ)
/-- The factor for the parties' table samplers and for the Gaussian masks, over `nb` runs. -/
def factor (nb : ℕ) : ℝ := Real.exp (nb * 2 ^ (-75.77 : ℝ))
/-- Hiding: each hop on the way to uniform messages and on the way back, and the tails. -/
def hide : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) +
  ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) + lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) +
  lwe H 1 Q 1 177 (toSk ρ 𝒜 U event i back)) + ρ.nb * 2 ^ (-135 : ℝ)
/-- The engine's bound, where `x` bounds the probability in the ideal game. -/
def bound (x : ℝ) : ℝ := plantTerm ρ 𝒜 U event H + soundnessError ρ.nb + factor ρ.nb * (hide ρ 𝒜 U event H + x)
def shut : (x : Top F) → U.σ → M (x.Reply F × U.σ)
  | .enter .., w => pure (none, w)
  | x, w => around U x w
def boxedAt (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop) : ℝ := PrM H do
  let (i, w) ← U.init
  let (f, w) ← (sim ρ 𝒜 i).serve (shut U) w
  pure (decide (event f w))
end Moulin.Engine
