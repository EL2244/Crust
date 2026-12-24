import Ml87.Glaze.Moulin.Proof.Engine.FormDef
-- A copy of `Moulin.Proof.Engine.FormProg`, cut to what is used here, with no constant changed.
open Common.Coin
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

def own (x : FirstDraws G) (r : Fin 2) : O := let i : Fin 1 := 0
  if r.val < 1 then x.w .sk * (x.w .sk) else x.e1 i * x.w .sk + x.e0 i * x.w .uk
def keyed (x : FirstDraws G) (g : Fin 2 → O) : Part G → O := withLk (g - own x) x.w
def koOwn (x : FirstDraws G) (g : Fin 2 → O) (r : Fin 1) : O := D.plain (keyed x g) (.ko r) + nth (g - own x) (1 + r)
def ow (x : FirstDraws G) (p : Fin 192) : O := D.dot p (D.phase x) (D.phase x)
def view (x : FirstDraws G) : Slot G → O
  | .ph k => D.phase x k | .sk => x.w .sk | .uk => x.w .uk | .e0 r => x.e0 r | .e1 r => x.e1 r
  | .rk i e => x.w (.rk i e) | .e2 i e => x.e (.ua i e) | .e3 g => x.e (.ub g)
def hm (u : Fin 192 → Cell → Fq) (p : Fin 192) : O := uncell fun c => if D.L.Shown D.t p c then 0 else u p c
def masks (cu ga : Fin 3 → Fin 8 → ℤ) (u : Fin 36 → O) (c : Fin 36) : O :=
  let ln (c : ℕ) : ℤ := if c < 12 then 0 else nth (nth (fun l => moved (cu l + ga l) 0) ((c - 12) / 8)) ((c - 12) % 8)
  u c + (ln c - co (u c) 0 : ℤ)
def clOwn (x : FirstDraws G) (g : Fin 2 → O) (ym : Fin 3 → Fin 256 → ℤ) (gm : Fin 36 → O) (c : Fin 36) : O :=
  pos (Relation.cl (G := G) c).mod (D.Ξ c (six ym) (view D x) (x.w .sk) (fun r => keyed x g (.lk r)) + gm c)

def drawYm : PartyProg G (Fin 3 → Fin 256 → ℤ) :=
  family fun i => family fun _ => draw (![.wide 21 182778553957199204, .wide 5 5778, .wide 6 0] i)
def drawCu : PartyProg G (Fin 3 → Fin 8 → ℤ) := family fun _ => family fun _ => interval (9 * 2 ^ 152)
def drawGa : PartyProg G (Fin 3 → Fin 8 → ℤ) := family fun _ => family fun _ => draw (.wide 51 0)
def drawGm : PartyProg G (Fin 36 → O) := family fun _ => elt 128 (below Q)
def drawCube : PartyProg G (Fin 2 → O) := family fun _ => elt 1 (interval (3 * 2 ^ 47))
def drawList (k d : ℕ) (l : Dist) : PartyProg G (Fin k → O) := family fun _ => elt d (draw l)
def drawCover (l : Dist) : PartyProg G (Fin 86 → O) := family fun i => elt (strides i) (draw l)
structure Draws (G : Setup) where
  (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) (loose : Inputs) (k : Hidden strides) (u : Field G → O)
def draws : Steps G (Draws G) := do
  let n ← .lift (drawList 176 1 (.wide 16 9062201101803)); let b ← .lift (drawList 4 1 .small); let c ← .lift (drawList 44 16 .small)
  let loose ← .lift drawLoose; let k ← covers; let u ← .lift flat
  pure ⟨n, b, c, loose, k, u⟩
def Draws.sec (a : Draws G) (j : Party G) : FirstDraws G := Hiding.sec j a.n a.b a.c a.loose
def Draws.msg (a : Draws G) (D : Scene G) (j : Party G) : Field G → O := D.first (a.sec j) (padded a.u 0)
def full (x : FirstDraws G) (X : Fin 86 → O) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O) : FirstDraws G :=
  { x with w := coverW X x.w, e := coverE X x.e, ym := ym, cu := cu, gm := gm }

structure Mid (G : Setup) where
  (g : Fin 2 → O) (ym : Fin 3 → Fin 256 → ℤ) (pr : Fin 3 → Fin 256 → ℤ) (kept : Kept G) (D : Scene G)
def midB (pad : O) (x : FirstDraws G) (getYm : Steps G (Fin 3 → Fin 256 → ℤ)) : Steps G (Mid G) := do
  let g ← .lift (drawList 2 1 (.wide 13 28143753123))
  let σ := shares D x
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (koOwn D x g r + pad) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ x.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let ym ← getYm
  let u : Fin 192 → Cell → Fq ← .lift (unif _)
  let pm ← .lift (drawList 192 1 (.wide 45 0))
  let (r3, D) ← D.products j (fun p => D.J (x.w .sk) (fun r => keyed x g (.lk r)) p - ow D x p +
    near (pm p) (ow D x p + hm D u p)) (ym + D.proj (view D x))
  let (kept, D') ← D.middle j (Sum.elim (σ ∘ .inl) fun y => D.back j r3 y - cell (hm D u y.1) y.2) r2.given x.loose r3
  pure ⟨g, ym, r3.body.pr, kept, D'⟩
def midC (pad : O) (a : Draws G) (R : Slot G → O) : Steps G (Mid G) := do
  let x := a.sec j; let σ := shares D x
  let lf ← hintOn a.b 0 (.wide 13 28143753123) 2 (fun _ => 1) (cross R)
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko D R lf r + pad) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ a.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let pr : Fin 3 → Fin 256 → ℤ :=
    ![(← ints (hintOn a.n) 0 (.wide 21 182778553957199204) 256 fun n => D.proj (slot j n 0 0) 0) -
      D.proj (slot j (res D x) 0 0) 0, ← ints (hintOn a.b) 2 (.wide 5 5778) 256 fun b => D.proj (slot j 0 b 0) 1,
    ← ints (hintOn a.c) 0 (.wide 6 0) 256 fun c => D.proj (slot j 0 0 c) 2]
  let hp := (← hintOn a.n 1 (.wide 45 0) 192 (fun _ => 1) (cr D R)) - cr D R (res D x)
  let val := D.values σ R
  let held : Fin 192 → Cell → Fq ← .lift (unif _)
  let v := mixed D val held
  let (r3, D) ← D.products j (fun p => big D R lf p + wp D R p + near (hp p) (v p - wp D R p)) pr
  let (kept, D) ← D.middle j (Sum.elim (σ ∘ .inl) fun z => val (.inr z) - cell (v z.1) z.2 + D.back j r3 z) r2.given a.loose r3
  pure ⟨lf, pr, r3.body.pr, kept, D⟩
def Mid.hinted (t : Mid G) (j : Party G) (a : Draws G) (R : Slot G → O) : Mid G :=
  { t with g := cross R a.b + t.g, ym := t.ym + t.D.proj (view t.D (a.sec j)) }

def last (x : FirstDraws G) (m : Field G → O) (t : Mid G) (k : Hidden strides) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O)
    (c : Coins G) : Steps G (Kept G) := do
  let D := t.D; let γ := challenge c.2.2
  let zk ← k.times 0 γ
  let r ← .lift (secrets j (.wide 3 0))
  guard (∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cu l d + co (D.weigh l d (ow D x) 0) 0))
  let cb ← .lift drawCube
  let ga ← .lift (drawList 2 1 (.wide 15 881438214802))
  guard (∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cb i - γ * own x i) n))
  let zl := γ • (t.g - own x) + ga + cb
  closing D j c m (koOwn D x t.g) (clOwn D x t.g t.ym gm) (withLk zl (coverW zk (r.1 + γ • x.w)))
    (withKo zl (coverE zk (r.2 + γ • x.e))) t.pr t.kept
def lastB (a : Draws G) (m : Field G → O) (t : Mid G) (c : Coins G) : Steps G (Kept G) := do
  let cu ← .lift drawCu; let ga ← .lift drawGa; let u ← .lift drawGm
  last j (a.sec j) m t a.k cu (masks cu ga u) c
def lastC (a : Draws G) (m : Field G → O) (R : Slot G → O) (t : Mid G) (c : Coins G) : Steps G (Kept G) := do
  let D := t.D; let γ := challenge c.2.2; let x := a.sec j
  let cuL ← .lift drawCu; let cu ← .lift drawCube
  guard (Accepts cuL cu)
  let u : Field G → O ← .lift flat
  let hl := (← ints (hintOn a.n) 2 (.wide 51 0) 24 (crL D R)) - crL D R (res D x)
  let zb ← hintOn a.b 3 (.wide 3 0) 2 (fun _ => 1) fun b i => γ * nth b i
  let zc ← hintOn a.c 1 (.wide 3 0) 44 (fun _ => 16) (γ • ·)
  let zk ← a.k.times 0 γ
  let zl := γ • t.g + (← hintOn a.b 1 (.wide 15 881438214802) 2 (fun _ => 1) fun b => -γ • cross R b) + cu
  closing D j c m (ko D R t.g) (claim u (const D R m t.g t.ym (lanes D R (shares D x) hl cuL))) (answers j zb zc zk zl)
    (noises j zc zk zl) t.pr t.kept

def formA : Steps G (Kept G) := do
  let a ← draws
  let ym ← .lift drawYm; let cu ← .lift drawCu; let ga ← .lift drawGa; let u ← .lift drawGm
  let m := D.first (full (a.sec j) a.k.known ym cu (masks cu ga u)) (padded a.u 0)
  let r ← D.exchange j 1 { body.ring := m }
  let t ← midB r.2 j (padOf r.1.held) (a.sec j) (pure ym)
  last j (a.sec j) m t a.k cu (masks cu ga u) (← toss)
def tailB (pad : O) (a : Draws G) (m : Field G → O) : Steps G (Kept G) := do
  let t ← midB D j pad (a.sec j) (.lift drawYm)
  lastB j a m t (← toss)
def tailC (pad : O) (a : Draws G) (m : Field G → O) (R : Slot G → O) : Steps G (Kept G) := do
  let t ← midC D j pad a R
  lastC j a m R t (← toss)
def ifGood (m : Field G → O) (r : Got G × Scene G) (f : (Slot G → O) → Steps G (Kept G)) : Steps G (Kept G) := do
  let some keys := r.1.rest | failure
  guard (r.2.Good (r.2.rest r.2.V m keys))
  f (r.2.rest r.2.V m keys)
def formB : Steps G (Kept G) := do
  let a ← draws
  let r ← D.exchange j 1 { body.ring := a.msg D j }
  tailB r.2 j (padOf r.1.held) a (a.msg D j)
def formG : Steps G (Kept G) := do
  let a ← draws
  let r ← D.exchange j 1 { body.ring := a.msg D j }
  ifGood (a.msg D j) r fun _ => tailB r.2 j (padOf r.1.held) a (a.msg D j)
def formC : Steps G (Kept G) := do
  let a ← draws
  let r ← D.exchange j 1 { body.ring := a.msg D j }
  ifGood (a.msg D j) r (tailC r.2 j (padOf r.1.held) a (a.msg D j))
def Calm (x : FirstDraws G) (c : Coins G) : Prop :=
  (len2 (D.phase x) : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 ∧ ∀ r, size (challenge c.2.2 * own x r) ≤ 17 * 2 ^ 15
def Later (D' : Scene G) : Prop := D'.s = D.s ∧ D'.t = D.t ∧ D'.L = D.L ∧ ∀ f : Field G, f.step = 1 → D'.V f = D.V f
def Lanes : Prop := ∀ l v, (D.lane l).1.1 v ≠ 0 → v.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length)
structure Read (a : Draws G) (m : Field G → O) (R : Slot G → O) : Prop where
  fits : D.L.Fits D.t
  msg : m = a.msg D j
  rest : ∃ keys, R = D.rest D.V m keys
end Moulin.Engine.Hiding
