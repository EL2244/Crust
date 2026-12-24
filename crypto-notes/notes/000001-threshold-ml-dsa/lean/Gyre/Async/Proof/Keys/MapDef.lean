import Gyre.Async.Proof.Arith.KeyTrits
import Gyre.Async.Proof.Fallback.MapDef
import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.MapDef
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L}

structure One (L : Type) where (own : Sd L → Stmts ℕ (V L) → ℕ → Fq) (out : Sd L → ℕ → ℕ → V L × V L)
variable (E : Env L) (ω : Ω I) (Θ : One L) (σ : State ℕ (V L))
def Env.zeros (s : Sd L) : List ℕ := let C := s.positions.filter fun h => (s.party h).any E.p.cor
  C ++ List.range' (s.n + 1) (s.f - C.length)
def held (out : Sd L → ℕ → ℕ → V L × V L) (s : Sd L) (i k : ℕ) : V L × V L := (s.out.map fun o => out o.sid i k).getD 0
def Env.real (s : Sd L) (D : Stmts ℕ (V L)) (j : ℕ) : Wire → V L :=
  onFirst ((E.c ω).wires .none s (pub0 D) ((E.c ω).truePt s j))
def boxOf (p : Game.Setup L) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (circ : Circ Fq (V L) ℕ) :
    BoxP (V L) ℕ :=
  let ask s ds st j n hs ts v := υ ⟨s, ds, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩
  Plan.boxP p.counts
    { dealRounds := rounds, rounds := 0, mask := fun _ _ _ _ _ _ => .key 0
      dealTheta := fun s i prev N ro b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩)) b)
      dealCalls := fun s i prev N ro => chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
      chkCalls := fun s _ _ st j dg ts => chain fun last v => τ (.check s st j last ⟨dg, [], ts, v⟩)
      mulTheta := fun s _ pub st j hs ts b => diag (nth (ask s pub.deals st j 1 hs ts []) b)
      mulCalls := fun s _ pub st j hs ts => chain fun last v => ask s pub.deals st j (if last then 3 else 2) hs ts v }
abbrev Env.box : BoxP (V L) ℕ := boxOf E.p ω.τ ω.υ (E.p.circuit E.u ω.H)

def ownWire (η : Shape) (u : ℕ) : Wire := Plan.wireAt (Plan.placeIn 1 η.eta u)
def Env.first (s : Sd L) (D : Stmts ℕ (V L)) : Wire → V L := let c := E.c ω; let η := c.shape .none s 1 D
  fun
  | .a b r e => if b = 1 ∧ e < η.eta ∧ r * η.eta + e < E.p.counts.own s (E.p.counts.tau s η) then
      algebraMap Fq _ (Θ.own s D (r * η.eta + e)) else 0
  | .key k => if k < s.chunks then c.I.interp (((Ctx.counted .none s 1 D).take (s.d + 1)).map (·.1))
      (fun i => if E.p.pair s i i then (held Θ.out s i k).1 else 0) 0 else 0
  | _ => 0
def Env.sim (s : Sd L) (D : Stmts ℕ (V L)) (j : ℕ) : Wire → V L :=
  E.real ω s D j + (E.p.lag s j : Fq) • E.first ω Θ s D

def Env.list (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) : List (V L) :=
  (E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.real ω s pub.deal j)
def Env.list' (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) : List (V L) :=
  let c := E.c ω; let η := c.shapeOn .none s pub
  (c.preVals s η pub.vals k (E.sim ω Θ s pub.deal j)).mapIdx fun v y =>
    y + (E.p.lag s j : Fq) • ((E.list ω s pub k 0).getD v 0 - (c.preVals s η pub.vals k (E.sim ω Θ s pub.deal 0)).getD v 0)
def Env.pads (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) : ℕ → ℕ → ℕ → V L :=
  let c := E.c ω
  if h : ∃ π : ℕ → ℕ → ℕ → V L, (∀ v i l, i ∈ E.zeros s ∨ l ∈ E.zeros s → π v i l = 0) ∧
      (∀ v i l, π v i l ∈ Set.range (algebraMap Fq (V L))) ∧
      ∀ p p' : Step → ℕ → ℕ → ℕ → V L, p' (.pre k) = p (.pre k) + π → ∀ king key, ∀ h ∈ groupOf s.f (Ctx.dealersOn .none s pub) king,
        (withPads c p').partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king h (E.list' ω Θ s pub k h) key =
          (withPads c p).partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king h (E.list ω s pub k h) key
  then h.choose else 0
def Env.nus (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) (dg : Digest ℕ (V L)) : ℕ → V L :=
  let c := E.c ω; let η := c.shapeOn .none s pub
  if h : ∃ δ : ℕ → V L, (∀ i, δ i ∈ inE L (degree s.committee)) ∧ ∀ (j : ℕ) (x x' : Wire → V L),
      (∀ i, 1 ≤ i → i ≤ s.f → x' (c.circ.nu s η (.pre k) i) = x (c.circ.nu s η (.pre k) i) + (E.p.lag s j : Fq) • δ i) →
      c.chkPoint s η (.pre k) j dg (E.list' ω Θ s pub k j) x' = c.chkPoint s η (.pre k) j dg (E.list ω s pub k j) x
  then h.choose else 0

def Env.second (s : Sd L) (D : Stmts ℕ (V L)) : Wire → V L := fun w =>
  let c := E.c ω; let η := c.shape .none s 1 D
  if h : ∃ k i, E.p.counts.Live1 s (E.p.counts.tau s η) η.proved (.nu k i) ∧ w = c.circ.nu s η (.pre k) i then
    match pubOf σ s h.choose, digOf σ s h.choose with
    | some pub, some dg => E.nus ω Θ s pub h.choose dg h.choose_spec.choose
    | _, _ => 0
  else E.first ω Θ s D w
def Env.kmask (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) (dg : Digest ℕ (V L)) (j : ℕ) (pf : Proof ℕ (V L)) (n : ℕ) :
    V L :=
  let c := E.c ω; let η := c.shapeOn .none s pub; let B := E.box ω
  let cl := B.chkCalls s η pub (.pre k) j (some dg) pf.ts; let m := B.rounds s [η] (.pre k) 1
  let xw (x : Wire → V L) t := evL x (digestWeights c (some dg) t • (tripleAt (listOf c s η pub.vals (.pre k)) t).1)
  let yw (x : Wire → V L) t := evL x (tripleAt (listOf c s η pub.vals (.pre k)) t).2.1
  if c.honest s j then
    let x := c.wires .none s pub (c.truePt s j); let x' := E.sim ω Θ s pub.deal j
    let F0 := (c.chkForms s η pub (.pre k) j pf 0).ev x; let G0 := (c.chkForms s η pub (.pre k) j pf 1).ev x
    Ring.inverse (algebraMap Fq (V L) (E.p.lag s j)) * (masksFor m cl.rnd cl.zeta (xw x') (yw x') pf.masked F0 G0 n -
      masksFor m cl.rnd cl.zeta (xw x) (yw x) pf.masked F0 G0 n)
  else
    let Δ := E.second ω Θ σ s pub.deal
    let W := ∑ t ∈ Finset.range (c.circ.prods s η pub.vals k).length, digestWeights c (some dg) t *
      ((E.list ω s pub k 0).getD t 0 - (c.preVals s η pub.vals k (E.sim ω Θ s pub.deal 0)).getD t 0)
    endShift (half c) m cl.rnd cl.zeta (fun t => linL Δ (digestWeights c (some dg) t • (tripleAt (listOf c s η pub.vals (.pre k)) t).1))
      (fun t => linL Δ (tripleAt (listOf c s η pub.vals (.pre k)) t).2.1)
      (linL Δ (chkSum c s η pub (.pre k) j (some dg) (pf.ts.getD 0 0)) - W) pf.masked n

def Env.target (s : Sd L) (D : Stmts ℕ (V L)) : Wire → V L := fun w =>
  let c := E.c ω; let η := c.shape .none s 1 D
  if h : ∃ k j n, E.p.counts.Live1 s (E.p.counts.tau s η) η.proved (.mask k j n) ∧ w = Plan.mask1 E.p.counts s η k j n then
    match pubOf σ s h.choose, digOf σ s h.choose, proofOf σ s h.choose h.choose_spec.choose with
    | some pub, some dg, some pf => E.kmask ω Θ σ s pub h.choose dg h.choose_spec.choose pf h.choose_spec.choose_spec.choose
    | _, _, _ => 0
  else E.second ω Θ σ s D w
def Env.onRows (s : Sd L) (D : Stmts ℕ (V L)) : Wire → V L := fun w => match w with
  | .a b r g => if h : ∃ w' p n, (w' = .pk (2 + E.p.counts.e s) p) ∧ p[n]? = some (b, r, g) ∧ E.target ω Θ σ s D w' ≠ 0 then
      algebraMap Fq _ ((E.p.X (degree s.committee)).basis.repr (onto L _ ((E.target ω Θ σ s D h.choose) 0))
        ⟨h.choose_spec.choose_spec.choose % (E.p.X _).dim, Nat.mod_lt _ (E.p.X _).dim_pos⟩)
    else E.target ω Θ σ s D w
  | w => E.target ω Θ σ s D w
def Env.rows (s : Sd L) (D : Stmts ℕ (V L)) : ℕ → ℕ → V L :=
  let c := E.c ω
  if h : ∃ R : ℕ → ℕ → ℕ → V L, (∀ b r, ∀ i ∈ E.zeros s, R b r i = 0) ∧
      (∀ b r i, R b r i ∈ Set.range (algebraMap Fq (V L))) ∧ ∀ g : ℕ → Header ℕ (V L) → Val → V L,
      (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e, c.wire .none s (c.shapes .none s [D]) (Ctx.countedAll .none s [D]) g
        (.a b r e) = E.onRows ω Θ σ s D (.a b r e)
  then fun i r => h.choose 1 r i else fun _ _ => 0

def Env.eff (s : Sd L) (D : Stmts ℕ (V L)) (Δ : Shift L) : Wire → V L :=
  onFirst ((E.c ω).wires .none s (pub0 D) (fun i H v => Δ.val s H.b i v))

def proofM (s : Sd L) (k j : ℕ) : Option (Proof ℕ (V L)) :=
  if h : ∃ pf, ∃ pf', (σ.Had (.proved s (.pre k) 2 j pf') ∨ σ.Had (.proofHeld s (.pre k) 2 j pf')) ∧ pf = E.p.veil s j pf'
  then some h.choose else none
def Env.len (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) : ℕ :=
  ((E.c ω).circ.prods s ((E.c ω).shapeOn .none s pub) pub.vals k).length
def Env.zerosOf (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) : ℕ → ℕ → ℕ → V L :=
  let c := E.c ω; let ys := c.shapes .none s pub.deals
  if h : ∃ δ : ℕ → ℕ → ℕ → V L, (∀ q g i, δ q g i ∈ Set.range (algebraMap Fq (V L))) ∧ ∀ (j : ℕ) (x x' : Wire → V L),
      ZerosMoved c s ys (.pre k) (E.zeros s) (E.len ω s pub k) j δ x x' → ∀ l ∈ E.zeros s,
      (c.mulCols s ys (.pre k) j (E.list' ω Θ s pub k j) x').map (fun col => evalCol col l) =
        (c.mulCols s ys (.pre k) j (E.list ω s pub k j) x).map fun col => evalCol col l
  then h.choose else 0
def Env.musOf (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) (pf : Proof ℕ (V L)) : ℕ → V L :=
  let c := E.c ω; let ys := c.shapes .none s pub.deals; let w := c.weight s pub.deals (.pre k) j pf.hashes
  if h : ∃ μ : ℕ → V L, (∀ g, μ g ∈ inE L (degree s.committee)) ∧ ∀ x x' : Wire → V L,
      ZerosMoved c s ys (.pre k) (E.zeros s) (E.len ω s pub k) j (E.zerosOf ω Θ s pub k) x x' →
      (∀ g ≤ s.f, x' (c.circ.mu s ys (.pre k) j g) = x (c.circ.mu s ys (.pre k) j g) + (E.p.lag s j : Fq) • μ g) →
      tsOf s.f w (c.mulCols s ys (.pre k) j (E.list' ω Θ s pub k j) x') (c.mulMasks s ys (.pre k) j x') =
        tsOf s.f w (c.mulCols s ys (.pre k) j (E.list ω s pub k j) x) (c.mulMasks s ys (.pre k) j x)
  then h.choose else 0
def Env.mmask (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) (pf : Proof ℕ (V L)) (n : ℕ) : V L :=
  let c := E.c ω; let ys := c.shapes .none s pub.deals; let B := E.box ω; let lst := listOf c s (.first ys) pub.vals (.pre k)
  let cl := B.mulCalls s ys pub (.pre k) j pf.hashes pf.ts; let m := B.rounds s ys (.pre k) 2
  let w := mulW c B s ys pub (.pre k) j pf.hashes pf.ts
  let xw (x : Wire → V L) t := evL x (w t • (tripleAt lst t).1)
  let yw (x : Wire → V L) t := evL x (tripleAt lst t).2.1
  if c.honest s j then
    let x := c.wires .none s pub (c.truePt s j); let x' := E.sim ω Θ s pub.deal j
    let F0 := (c.mulForms s ys pub (.pre k) j pf 0).ev x; let G0 := (c.mulForms s ys pub (.pre k) j pf 1).ev x
    Ring.inverse (algebraMap Fq (V L) (E.p.lag s j)) * (masksFor m cl.rnd cl.zeta (xw x') (yw x') pf.masked F0 G0 n -
      masksFor m cl.rnd cl.zeta (xw x) (yw x) pf.masked F0 G0 n)
  else
    let Δ := E.first ω Θ s pub.deal
    let Z := ∑ q ∈ Finset.range ((lst.length + s.f) / (s.f + 1)), ∑ g ∈ Finset.range s.f, ∑ i ∈ Finset.range s.f,
      c.weight s pub.deals (.pre k) j pf.hashes q * omegaAt B s ys pub (.pre k) j pf.hashes pf.ts (g + 1) * (j : V L) ^ (1 + i) *
        E.zerosOf ω Θ s pub k q (g + 1) (1 + i)
    let W := ∑ t ∈ Finset.range (c.circ.prods s (.first ys) pub.vals k).length, w t *
      ((E.list ω s pub k 0).getD t 0 - (c.preVals s (.first ys) pub.vals k (E.sim ω Θ s pub.deal 0)).getD t 0)
    endShift (half c) m cl.rnd cl.zeta (fun t => linL Δ (w t • (tripleAt lst t).1)) (fun t => linL Δ (tripleAt lst t).2.1)
      (linL Δ (thirdSum w lst) - Z - W) pf.masked n
def Env.later (s : Sd L) : Plan.Use2 → V L
  | .zero k q g i => match pubM σ s k with | some pub => E.zerosOf ω Θ s pub k q g i | none => 0
  | .mu k j g => match pubM σ s k, proofM E σ s k j with
    | some pub, some pf => if (E.c ω).honest s j then E.musOf ω Θ s pub k j pf g else 0
    | _, _ => 0
  | .mask k j n => match pubM σ s k, proofM E σ s k j with
    | some pub, some pf => E.mmask ω Θ s pub k j pf n
    | _, _ => 0
def Env.onLater (s : Sd L) (ys : List Shape) (q : ℕ × ℕ × ℕ) : V L :=
  if h : ∃ z : Plan.Use2 × ℕ, E.p.counts.Live2 s (E.p.counts.tau s (.first ys)) z.1 ∧ (E.p.counts.places2 s ys z.1)[z.2]? = some q
  then algebraMap Fq _ ((E.p.X (degree s.committee)).basis.repr (onto L _ (E.later ω Θ σ s h.choose.1 0))
    ⟨h.choose.2 % (E.p.X _).dim, Nat.mod_lt _ (E.p.X _).dim_pos⟩)
  else 0
def Env.rowsM (s : Sd L) (Ds : List (Stmts ℕ (V L))) : ℕ → ℕ → ℕ → V L :=
  let c := E.c ω
  if h : ∃ R : ℕ → ℕ → ℕ → V L, (∀ b r, ∀ i ∈ E.zeros s, R b r i = 0) ∧
      (∀ b r i, R b r i ∈ Set.range (algebraMap Fq (V L))) ∧ ∀ g : ℕ → Header ℕ (V L) → Val → V L,
      (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e, c.wire .none s (c.shapes .none s Ds) (Ctx.countedAll .none s Ds) g
        (.a b r e) = E.onLater ω Θ σ s (c.shapes .none s Ds) (b, r, e)
  then fun b i r => h.choose b r i else 0

def Env.dmasks (s : Sd L) (R : ℕ → V L) (i : ℕ) (H : Header ℕ (V L)) : ℕ → V L :=
  let c := E.c ω; let x := c.truePt s 0 i H
  let d : Val → V L := fun v => match v with
    | .a r => R r | .share k => (held Θ.out s i k).1 | .opn k => (held Θ.out s i k).2 | _ => 0
  if h : ∃ δ : ℕ → V L, (∀ n, δ n ∈ inE L (degree s.committee)) ∧ ∀ y : Val → V L,
      (∀ v ∈ c.layout s H.prev, (∀ n, v ≠ .mask n) → y v = x v) → c.masked s i H.prev H.N H.roots y = H.masked →
      (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).ev y = (H.shown.getD e []).headD 0) →
      let d' : Val → V L := fun v => match v with | .mask n => δ n | v => d v
      c.masked s i H.prev H.N H.roots (y + d') = H.masked ∧
        (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).lin d' = 0) ∧
        c.score s i H (c.total (c.weighs s i H) s H.prev d') = 0
  then h.choose else 0

structure Plan (L : Type) where
  mk ::
  (rows : Sd L → ℕ → ℕ → ℕ → V L) (masks : Sd L → ℕ → ℕ → ℕ → V L)
  (pads : Sd L → Step → ℕ → ℕ → ℕ → V L) (out : Sd L → ℕ → ℕ → V L × V L)
def Plan.val (E : Env L) (pl : Plan L) (s : Sd L) (b i : ℕ) (v : Val) : V L :=
  if ¬ E.p.pair s i i then 0 else match v with
  | .a r => pl.rows s b i r | .mask n => pl.masks s b i n
  | .share k => (held pl.out s i k).1 | .opn k => (held pl.out s i k).2
def Plan.move (E : Env L) (pl : Plan L) (s : Sd L) (b i l : ℕ) : Use → V L
  | .point v => (E.p.lag s l : Fq) • pl.val E s b i v
  | .part st v => pl.pads s st v i l
def Traded (s : Sd L) (b i l : ℕ) (u : Use) : Prop :=
  (∃ z ∈ dealtOf σ s b i, Usable (E.c ω) s z.2 u) ∧ E.p.pair s i l ∧ l ∈ s.members ∧ l ≠ i
def Env.rowsAt (s : Sd L) (b i r : ℕ) : V L :=
  if b = 1 then match heldOf σ s with | some D => E.rows ω Θ σ s D i r | none => 0
  else match dealsM σ s with | some Ds => E.rowsM ω Θ σ s Ds b i r | none => 0
def Env.plan : Plan L where
  rows := E.rowsAt ω Θ σ
  masks s b i n := match dealtOf σ s b i with
    | some (_, H) => E.dmasks ω Θ s (E.rowsAt ω Θ σ s b i) i H n
    | none => 0
  pads s st v i l := match st, pubOf σ s (Plan.preNo st) with
    | .pre k, some pub => E.pads ω Θ s pub k v i l
    | _, _ => 0
  out := Θ.out
def Env.moves (s : Sd L) (pub : Pub ℕ (V L)) : Wire → V L :=
  (E.c ω).wires .none s pub fun i H v => (E.plan ω Θ σ).val E s H.b i v
def Env.cols (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) : List (List (V L)) × List (V L) :=
  let c := E.c ω; let ys := c.shapes .none s pub.deals; let x := c.wires .none s pub (c.truePt s j)
  (c.mulCols s ys (.pre k) j (E.list ω s pub k j) x, c.mulMasks s ys (.pre k) j x)
def Env.cols' (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) : List (List (V L)) × List (V L) :=
  let c := E.c ω; let ys := c.shapes .none s pub.deals
  let x := c.wires .none s pub (c.truePt s j) + (E.p.lag s j : Fq) • E.moves ω Θ σ s pub
  (c.mulCols s ys (.pre k) j (E.list' ω Θ s pub k j) x, c.mulMasks s ys (.pre k) j x)
def Env.shift : Shift L where
  val := (E.plan ω Θ σ).val E
  vec s st j l u := match st, pubM σ s (Plan.preNo st) with
    | .pre k, some pub => (Ctx.vecFor (E.cols' ω Θ σ s pub k j).1 (E.cols' ω Θ σ s pub k j).2 l).getD u 0 -
        (Ctx.vecFor (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 l).getD u 0
    | _, _ => 0
  out := Θ.out

variable (ms : List (Sd L × ℕ × ℕ))
def Env.val (s : Sd L) (D : Stmts ℕ (V L)) (u : ℕ) : Fq := E.p.sc (E.now ω s D (ownWire ((E.c ω).shape .none s 1 D) u) 0)
def comsOf (s : Sd L) : Option (Pub ℕ (V L)) := if h : ∃ pub, σ.Had (.used s .coms 1 pub) then some h.choose else none
def fixOf (s : Sd L) : Option (Acks (V L)) := if h : ∃ acks, σ.Had (.held (.fix s acks)) then some h.choose else none
def keygenOf (κ : ℕ) : Option (Sd L × Pub ℕ (V L)) :=
  if h : ∃ z : Sd L × Pub ℕ (V L), z.1.hd.kind = .keygen ∧ origin z.1 = κ ∧ comsOf σ z.1 = some z.2 then some h.choose else none
def Env.chunk (s : Sd L) (pub : Pub ℕ (V L)) (k j : ℕ) : V L × V L :=
  (E.c ω).newChunk s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k j
def Env.blank (κ y : ℕ) : Fq := (keygenOf σ κ).elim 0 fun z => E.p.sc (nth ((E.c ω).newVal z.1
  ((E.c ω).shapeOn .none z.1 z.2) z.2.vals (E.now ω z.1 z.2.deal) (y / 1280)) (y % 1280))
def Env.dval (κ k : ℕ) : V L :=
  if (keygenOf σ κ).isSome ∧ k < 3 then vec fun i : Fin 1280 => (ω.β κ).chunk k i - E.blank ω σ κ (1280 * k + i) else 0
def Env.outZeros (s : Sd L) : List ℕ := let Z := s.positions'.filter fun h =>
    ¬ ((fixOf σ s).all (fun acks => (acks.lookup h).isSome) ∧ (s.party' h).any (!E.p.cor ·))
  Z ++ List.range' (s.n' + 1) (s.d' - Z.length)
def Env.out (s : Sd L) (j k : ℕ) : V L × V L :=
  if s.hd.kind ≠ .sign ∧ (s.party' j).any (!E.p.cor ·) then
    (Hiding.lag nodes (E.outZeros σ s) j • E.dval ω σ (origin s) k, match ms.idxOf? (s, j, k), comsOf σ s with
      | some n, some pub => vec fun y : Fin 3584 => bits (ω.ρ n) y - E.p.sc ((E.chunk ω s pub k j).2 y)
      | _, _ => 0)
  else 0
def Env.coefs (s : Sd L) (k : ℕ) : ℕ → Fin 1280 → Fq :=
  if h : ∃ e : ℕ → Fin 1280 → Fq, (∀ x, ∀ i : Fin 1280, E.p.counts.clen k ≤ i → e x i = 0) ∧ ∀ j : ℕ,
      E.dval ω σ (origin s) k + ((List.range' 1 s.d').map fun x => (j : V L) ^ x * vec (e x)).sum =
        Hiding.lag nodes (E.outZeros σ s) j • E.dval ω σ (origin s) k
  then h.choose else 0
def Env.sign (s : Sd L) (w : ℕ) : Fq :=
  if ∃ pub j k n, ∃ y : Fin 3584, comsOf σ s = some pub ∧ ms.idxOf? (s, j, k) = some n ∧
    ((E.p.counts.kept s pub.vals)[E.p.counts.bitNo s k j y]?).map (·.2) = some w ∧
      E.p.sc ((E.chunk ω s pub k j).2 y) ≠ bits (ω.ρ n) y then -1 else 1
def Ω.trit (κ m : ℕ) : Fq := let x := table I.K ω.2.2.1 κ
  let v : ℕ := if m / 2 < 1280 then (nth x.1 (m / 2)).val else (nth x.2.1 (m / 2 - 1280)).val
  ((if m % 2 = 0 then v / 3 else v % 3 : ℕ) : Fq) - 1
def Env.root (s : Sd L) (pub : Pub ℕ (V L)) (i : ℕ) : Fq :=
  if h : ∃ z : Fin 3 × ℕ, z.2 < 5632 ∧ (∃ place, passing 5632 (fun x : Fin 5640 =>
      (E.p.scalars (valsAt pub.vals (.pre 1))).getD x 0 ≠ 0) = some place ∧ place z.2 = i) ∧
      Key.tritOf (Key.ω ^ z.1.val * E.val ω s pub.deal (2 * i)) = ω.trit (origin s) z.2
  then Key.ω ^ h.choose.1.val else 1
def Env.slot (s : Sd L) (u : ℕ) : Fq := (comsOf σ s).elim 0 fun pub => let a := E.val ω s pub.deal
  if u < 11280 then
    if u % 2 = 0 then (E.root ω s pub (u / 2) - 1) * a u else (E.root ω s pub (u / 2) ^ 2 - 1) * a (u - 1) ^ 2
  else nth (ω.β (origin s)).ω (u - 11280) - a u
def Env.one : One L where
  own s D u := let z := E.p.counts
    if s.hd.kind = .sign then ω.t (origin s) (attemptNo s (u / 137077)) (u % 137077) - E.val ω s D u
    else if u < z.h0 s then E.slot ω σ s u
    else if h : ∃ y : ℕ × ℕ × Fin 1280, y.1 < s.chunks' ∧ 1 ≤ y.2.1 ∧ y.2.1 ≤ s.d' ∧ y.2.2.val < z.clen y.1 ∧
        u = z.start1 s 0 false (.coef y.1 y.2.1) + y.2.2 then E.coefs ω σ s h.choose.1 h.choose.2.1 h.choose.2.2
    else (E.sign ω σ ms s (u - z.start1 s 0 false .bits) - 1) * E.val ω s D u
  out := E.out ω σ ms

def Φtab (pl : Plan L) : Tabs I :=
  (fun x => match x.1 with
    | .stream s b i l κ u => if Traded E ω σ s b i l u ∧ κ = hid ω.τ s b i l then ω.raw' (.stream s b i l 0 u) else ω.raw x.1
    | _ => ω.raw x.1,
   fun x => match x.1 with
    | .stream s b i l κ u => if Traded E ω σ s b i l u ∧ κ = 0 then
        ω.raw (.stream s b i l (hid ω.τ s b i l) u) + rawOf u (pl.move E s b i l u) else ω.raw' x.1
    | _ => ω.raw' x.1,
   ω.1.2.2.1, ω.1.2.2.2.1, ω.1.2.2.2.2.1,
   fun x => let (q, s, j, _, k, b) := x.1
     ω.π x.1 - if s.party' j = some q then (if b then (pl.out s j k).2 else (pl.out s j k).1) else 0)
def Φtape : Tapes I :=
  (fun t u => if h : ∃ z : Sd L × Stmts ℕ (V L) × ℕ, z.1.hd.kind = .sign ∧ heldOf σ z.1 = some z.2.1 ∧
      z.2.2 < E.p.counts.tau z.1 ((E.c ω).shape .none z.1 1 z.2.1) ∧ t.1 = (origin z.1, attemptNo z.1 z.2.2) then
      E.fresh ω h.choose.1 h.choose.2.1 h.choose.2.2 u else ω.2.1 t u,
   fun κ => if (keygenOf σ κ.1).isSome then (fun i => .ofNat 9 (E.blank ω σ κ i + 4).val,
      fun i => .ofNat 9 (E.blank ω σ κ (1280 + i) + 4).val, fun i => E.blank ω σ κ (2816 + i)) else ω.2.2.1 κ,
   fun n => match ms[n.1]? with
     | some (s, j, k) => (comsOf σ s).elim (ω.2.2.2 n) fun pub y => decide (E.p.sc ((E.chunk ω s pub k j).2 y) = 1)
     | none => ω.2.2.2 n)
abbrev Env.oneAt (E : Env L) (a : Foe L) (n : ℕ) (ω : Ω I) : One L := E.one ω (realAt E ω a n).st (made E ω a n)
def Φ (a : Foe L) (n : ℕ) (ω : Ω I) : Ω I := let σ := (realAt E ω a n).st
  (Φtab E ω σ (E.plan ω (E.oneAt a n ω) σ), Φtape E ω σ (made E ω a n))
abbrev Env.chg (E : Env L) (a : Foe L) (n : ℕ) (ω : Ω I) : Shift L := E.shift ω (E.oneAt a n ω) (realAt E ω a n).st
end Gyre.Async.Coupling
