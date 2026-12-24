import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.Old
-- A copy of `Moulin.Proof.Engine.FormDef`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
variable {G : Setup} {α β ι : Type} {M : Type → Type}

abbrev Hint (M : Type → Type) (ι : Type) :=
  (j : ℕ) → (l : Dist) → (k : ℕ) → (d' : Fin k → ℕ) → ((ι → O) → Fin k → O) → M (Fin k → O)
def hintOn (x : ι → O) : Hint (Steps G) ι := fun _ l _ d' f =>
  .lift ((fun g => f x + g) <$> family fun r => elt (d' r) (draw l))
def hintFrom [Fintype ι] {d : ι → ℕ} (h : Hidden d) : Hint (Steps G) ι := fun j l _ d' f => h.hint j l d' f
def source [Fintype ι] (two : Bool) (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) : Steps G ((ι → O) × Hint (Steps G) ι) :=
  if two then do
    let h ← hidden d a l μ; let x : ι → O ← family fun i => hard (G := G) (d i)
    pure (h.known + (a : ℤ) • x, hintFrom h)
  else do let x : ι → O ← family fun i => elt (d i) (draw (G := G) l); pure (x, hintOn x)
abbrev strides (i : Fin 86) : ℕ := if i.val < 2 then 1 else 128
def whole (D : Scene G) (j : Party G) (own : Code G) : Steps G (Kept G) := do own D j (← drawn j)
def coverRun [Monad M] (up : ∀ {β : Type}, Steps G β → M β) (hint : Hint M (Fin 86)) (D : Scene G)
    (j : Party G) (X : Fin 86 → O) : M (Kept G) := do
  let x ← up (.lift (drawn j))
  let x := { x with w := coverW X x.w, e := coverE X x.e }
  let F ← up (D.front j x (D.first x))
  let c ← up toss; let γ := challenge c.2.2
  let mask := (← hint 0 (.wide 3 0) 86 strides (γ • ·)) - γ • X
  let r ← up (.lift (secrets j (.wide 3 0)))
  up (F.back j x (D.first x) (coverW mask r.1) (coverE mask r.2) (pure c))
def coverGame (D : Scene G) (j : Party G) (two : Bool) : Steps G (Kept G) := do
  let k ← source two strides 1 .small [0.0035]
  coverRun id k.2 D j k.1

section
variable (j : Party G)
def part (b : Fin 4 → O) (c : Fin 44 → O) : Part G → O
  | .sk => b 0 | .uk => b 1 | .rk i e => if i = j then nth c e else 0 | _ => 0
def noise (c : Fin 44 → O) : Relation G → O | .ua i e => if i = j then nth c (6 + e) else 0 | .ub g => nth c (12 + g) | _ => 0
def slot (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) : Slot G → O
  | .ph i => n i | .sk => b 0 | .uk => b 1 | .e0 r => nth b (2 + r) | .e1 r => nth b (3 + r)
  | .rk i e => part j b c (.rk i e) | .e2 i e => noise j c (.ua i e) | .e3 g => noise j c (.ub g)
def sec (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) (loose : Inputs) : FirstDraws G :=
  ⟨part j b c, noise j c, n, (nth b <| 2 + ·), (nth b <| 3 + ·), 0, 0, 0, loose⟩
end
def padded (u y : Field G → O) : Field G → O
  | .cm g => u (.cm g) | .line .ca => u (.line .ca) | .line (.cb g) => u (.line (.cb g)) | f => y f
variable (D : Scene G) (R : Slot G → O)
def cross (b : Fin 4 → O) (r : Fin 2) : O := let i : Fin 1 := 0
  if r.val < 1 then b 0 * (R .sk) + R .sk * (b 0)
  else nth b (3 + i) * R .sk + R (.e1 i) * b 0 + nth b (2 + i) * R .uk + R (.e0 i) * b 1
def yr (lf : Fin 2 → O) (r : Fin 1) : O := R .sk * (R .sk) + nth lf r
def ko (lf : Fin 2 → O) (r : Fin 1) : O :=
  Γ • yr R lf r + nth lf (1 + r) + R (.e1 r) * R .sk + R (.e0 r) * R .uk - D.V (.kb r) * R .sk - D.V (.ka r) * R .uk
def ph (i : Fin 176) : O := R (.ph i)
def cr (n : Fin 176 → O) (p : Fin 192) : O := if p ∈ D.pairs then D.dot p n (ph R) + D.dot p (ph R) n else 0
def wp (p : Fin 192) : O := D.dot p (ph R) (ph R)
def big (lf : Fin 2 → O) (p : Fin 192) : O := D.J (-R .sk) (yr R lf) p - D.dot p D.ct D.ct
def mixed (val : Var → Fq) (held : Fin 192 → Cell → Fq) (p : Fin 192) : O :=
  uncell fun c => if D.L.Shown D.t p c then val (.inr (p, c)) else held p c
def crL (n : Fin 176 → O) (z : Fin 24) : ℤ := co (D.weigh (z / 8) (z % 8) (cr D R n) n) 0
def lanes (σ : Var → Fq) (hl : Fin 24 → ℤ) (cuL : Fin 3 → Fin 8 → ℤ) (l : Fin 3) : Fin 8 → ℤ :=
  moved (fun d => nth hl (8 * l + d) + cuL l d) ((D.lane l).1.on (Sum.elim (σ ∘ .inl) (D.values σ R ∘ .inr)) -
    ∑ d ∈ range 8, 45 ^ d * (co (D.weigh l d (wp D R) 0) 0 : Fq))
def const (m : Field G → O) (lf : Fin 2 → O) (pr : Fin 3 → Fin 256 → ℤ) (t : Fin 3 → Fin 8 → ℤ) (c : Fin 36) : ℤ :=
  if c.val < 12 then ∑ r : Fin 256, D.η c r * nth pr (c / 4) r else
    let l := (c.val - 12) / 8; let d := (c.val - 12) % 8
    co (D.weigh l d (wp D R + big D R lf) fun i => -((π0 : ℤ) • m (.ct i))) 0 + nth (nth t l) d
def claim (u : Field G → O) (k : Fin 36 → ℤ) (c : Fin 36) : O :=
  let a := u (.line (.cl c)); pos (Relation.cl (G := G) c).mod (a + (k c - co a 0 : ℤ))
def fields (m : Field G → O) (ko : Fin 1 → O) (cl : Fin 36 → O) : Field G → O
  | .line (.ko r) => ko r | .line (.cl c) => cl c | f => m f
def withLk (zl : Fin 2 → O) (z : Part G → O) : Part G → O | .lk r => nth zl r | p => z p
def withKo (zl : Fin 2 → O) (ze : Relation G → O) : Relation G → O | .ko r => nth zl (1 + r) | l => ze l
def closing (j : Party G) (c3 : Coins G) (m : Field G → O) (ko : Fin 1 → O) (cl : Fin 36 → O) (z : Part G → O)
    (ze : Relation G → O) (pr : Fin 3 → Fin 256 → ℤ) (kept : Kept G) : Steps G (Kept G) := do
  let γ := challenge c3.2.2
  let m6 : Field G → O | .line (.cl c) => cl c | .tau l => tau (D.map z + ze - γ • D.b (fields m ko cl)) l | _ => 0
  let (_, D) ← D.exchange j 6 { body.ring := m6 }
  let _ ← opening .three c3
  D.finish j γ (m + m6) z pr
  pure kept

structure Ops (G : Setup) (M : Type → Type) where
  up : ∀ {β : Type}, Steps G β → M β
  n : Hint M (Fin 176)
  b : Hint M (Fin 4)
  c : Hint M (Fin 44)
structure Start (G : Setup) where
  (m : Field G → O) (res : Fin 176 → O) (σ : Var → Fq) (loose : Inputs) (k : Hidden strides)
  (cuL : Fin 3 → Fin 8 → ℤ) (cu : Fin 2 → O) (u : Field G → O)
def ints [Monad M] (h : Hint M ι) (j : ℕ) (l : Dist) (k : ℕ) (f : (ι → O) → Fin k → ℤ) : M (Fin k → ℤ) :=
  (fun y r => co (y r) 0) <$> h j l k (fun _ => 16384) fun v r => f v r
def answers (j : Party G) (zb : Fin 2 → O) (zc : Fin 44 → O) (zk : Fin 86 → O) (zl : Fin 2 → O) : Part G → O :=
  withLk zl (coverW zk (part j (nth zb ·) zc))
def noises (j : Party G) (zc : Fin 44 → O) (zk : Fin 86 → O) (zl : Fin 2 → O) : Relation G → O :=
  withKo zl (coverE zk (noise j zc))
def Ops.run [Monad M] (o : Ops G M) (j : Party G) (a : Start G) : M (Kept G) := do
  let (r1, D) ← o.up (D.exchange j 1 { body.ring := a.m })
  let some keys := r1.rest | o.up failure
  let R := D.rest D.V a.m keys
  o.up (guard (D.Good R))
  let c3 ← o.up toss; let γ := challenge c3.2.2
  let lf ← o.b 0 (.wide 13 28143753123) 2 (fun _ => 1) (cross R)
  let ko := ko D R lf
  let (r2, D) ← o.up (D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko r + padOf r1.held) | _ => 0
                                       echo := some .one, dealing := D.dealing j a.σ a.loose, coin := some (← o.up toss) })
  o.up (guard D.E1)
  let D := { D with c1 := r2.coin.1 }
  let pr : Fin 3 → Fin 256 → ℤ := ![(← ints o.n 0 (.wide 21 182778553957199204) 256 fun n => D.proj (slot j n 0 0) 0) -
      D.proj (slot j a.res 0 0) 0, ← ints o.b 2 (.wide 5 5778) 256 fun b => D.proj (slot j 0 b 0) 1,
    ← ints o.c 0 (.wide 6 0) 256 fun c => D.proj (slot j 0 0 c) 2]
  let hp := (← o.n 1 (.wide 45 0) 192 (fun _ => 1) (cr D R)) - cr D R a.res
  let val := D.values a.σ R
  let held : Fin 192 → Cell → Fq ← o.up (.lift (Common.Coin.unif _))
  let v := mixed D val held
  let (r3, D) ← o.up (D.products j (fun p => big D R lf p + wp D R p + near (hp p) (v p - wp D R p)) pr)
  let (kept, D) ← o.up (D.middle j (Sum.elim (a.σ ∘ .inl) fun z => val (.inr z) - cell (v z.1) z.2 + D.back j r3 z)
    r2.given a.loose r3)
  let hl := (← ints o.n 2 (.wide 51 0) 24 (crL D R)) - crL D R a.res
  let zb ← o.b 3 (.wide 3 0) 2 (fun _ => 1) fun b i => γ * nth b i
  let zc ← o.c 1 (.wide 3 0) 44 (fun _ => 16) (γ • ·)
  let zk ← o.up (a.k.times 0 γ)
  let zl := γ • lf + (← o.b 1 (.wide 15 881438214802) 2 (fun _ => 1) fun b => -γ • cross R b) + a.cu
  o.up (closing D j c3 a.m ko (claim a.u (const D R a.m lf pr (lanes D R a.σ hl a.cuL))) (answers j zb zc zk zl)
    (noises j zc zk zl) r3.body.pr kept)
def res (x : FirstDraws G) (i : Fin 176) : O := cen π0 (pos Q (D.s.a i * x.w .sk + x.nz i))
def shares (x : FirstDraws G) : Var → Fq := Sum.elim (fun y => cell (D.phase x y.1) y.2) 0
def Accepts (cuL : Fin 3 → Fin 8 → ℤ) (cu : Fin 2 → O) : Prop :=
  (∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cuL l d)) ∧ ∀ r, ∀ i < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu r) i)
def Ops.whole [Monad M] (o : Ops G M) (j : Party G) (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) :
    M (Kept G) := do
  let loose ← o.up (.lift drawLoose)
  let k ← o.up covers
  let cuL : Fin 3 → Fin 8 → ℤ ← o.up (.lift (family fun _ => family fun _ => interval (9 * 2 ^ 152)))
  let cu : Fin 2 → O ← o.up (.lift (family fun _ => elt 1 (interval (3 * 2 ^ 47))))
  o.up (guard (Accepts cuL cu))
  let u : Field G → O ← o.up (.lift flat)
  let x := sec j n b c loose
  o.run D j ⟨D.first x (padded u 0), res D x, shares D x, loose, k, cuL, cu, u⟩
def sourceN (two : Bool) := source (G := G) two (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
def sourceB (two : Bool) := source (G := G) two (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
def sourceC (two : Bool) := source (G := G) two (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
def game (j : Party G) (tn tb tc : Bool) : Steps G (Kept G) := do
  let n ← sourceN tn; let b ← sourceB tb; let c ← sourceC tc
  Ops.whole D ⟨id, n.2, b.2, c.2⟩ j n.1 b.1 c.1
end Moulin.Engine.Hiding
