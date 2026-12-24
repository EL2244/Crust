import Aggregate.Circuit.Statement.Fidelity.Opening
import Aggregate.Kernel.Proof.Fast.InnerVerifier

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Opening

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Paths

open Aggregate.Iop.Fidelity.Top (Weights PcsClaim)

export Aggregate.Iop.Fidelity.Opening (Grp)

export Aggregate.Iop.Fidelity.Opening (Lvl)

export Aggregate.Iop.Fidelity.Opening (Sched)

export Aggregate.Iop.Fidelity.Opening (capBits)

def capOf {α : Type} (queries depth : Nat) (w : List α) : List (List α) :=
  capOrder (digestsOf (2 ^ capBits queries depth) w)

export Aggregate.Iop.Fidelity.Opening (families)

variable {R : Type} [Add R] [Mul R] [Kernel.Ck R] (O : Ops R)

def batch (u : Lc R) (x : List (Lc R)) : M R (Lc R) :=
  eachFold O x.dropLast.reverse (x.getLastD []) fun s v => mulAdd O s u v

def low (r : List (Lc R)) : M R (List (Lc R)) := eqFirst O (r.take 4) (2 ^ min r.length 4)

export Aggregate.Iop.Fidelity.Opening (Red)

def switch (S : Sched) (kappa : Nat) (rho s : List (Lc R)) : T R (Red R) := do
  lift (flush O)
  let ch ← chals O 2
  let t ← lift (do
    let t ← rsTarget O 32 S.unfrob ch s
    flush O
    pure t)
  let r ← plain O t kappa
  pure ⟨r.1, rho, ch, r.2⟩

def aligned (s pbit : List (Lc R)) (v : Lc R) : M R Unit := do
  let lo ← low O pbit
  let a ← foldListWith O s pbit lo
  assertEq O a v

def reduce0 (S : Sched) (pcol pbit prow : List (Lc R)) (v : Lc R) : T R (Red R) := do
  lift (need (pcol.length == S.g0.kappa && pbit.length == 6 && prow.length == S.g0.logMsg))
  let _ ← chal O
  lift (flush O)
  let s ← readList O 64
  lift (aligned O s pbit v)
  switch O S S.g0.kappa (prow ++ pcol) s

export Aggregate.Iop.Fidelity.Opening (fitsW)

def tabled (r lo : List (Lc R)) : Weights R → M R (List (Lc R))
  | .eq _ => pure []
  | .table v => do
    let x ← foldListWith O v r lo
    pure [x]

def tables (pc ps lc ls : List (Lc R)) (c : PcsClaim R) : M R (Option (Lc R)) := do
  let x ← tabled O pc lc c.wCol
  let y ← tabled O ps ls c.wBit
  if (x ++ y).isEmpty then pure none else do
    let p ← prod O (x ++ y)
    pure (some p)

export Aggregate.Iop.Fidelity.Opening (pointOf)

def factorAt (r : List (Lc R)) (k : Nat) : Option (Lc R) × Option (List (Lc R)) → M R (Option (Lc R))
  | (a, none) => pure a
  | (none, some p) => pure (some (eq1 O (p.getD k []) (r.getD k [])))
  | (some x, some p) => do
    let y ← mul O x (eq1 O (p.getD k []) (r.getD k []))
    pure (some y)

def factors (r : List (Lc R)) (own : List (Option (List (Lc R)))) (a : List (Option (Lc R))) :
    M R (List (Option (Lc R))) :=
  eachFold O (List.range r.length).reverse a fun a k => seq (factorAt O r k) (a.zip own)

def alignment (u h : Lc R) (pr pc ps s : List (Lc R)) (cs : List (PcsClaim R)) : M R Unit := do
  flush O
  let ls ← low O ps
  flush O
  let lc ← low O pc
  flush O
  let f ← foldListWith O s ps ls
  let a ← each O cs (tables O pc ps lc ls)
  let a ← factors O pr (cs.map fun c => some c.pRow) a
  let a ← factors O pc (cs.map fun c => pointOf c.wCol) a
  let a ← factors O ps (cs.map fun c => pointOf c.wBit) a
  need (a.all Option.isSome)
  let w ← batch O u (a.map fun x => x.getD [])
  assertMul w f h

def reduce1 (S : Sched) (cs : List (PcsClaim R)) : T R (Red R) := do
  lift (need (cs.length == 9 && cs.all fun c =>
    fitsW S.g1.kappa c.wCol && fitsW 6 c.wBit && c.pRow.length == S.g1.logMsg))
  let u ← chal O
  let h ← lift (batch O u (cs.map (·.value)))
  let pr ← plain O h S.g1.logMsg
  let pc ← plain O pr.1 S.g1.kappa
  let ps ← plain O pc.1 6
  let s ← readList O 64
  lift (alignment O u ps.1 pr.2 pc.2 ps.2 s cs)
  switch O S S.g1.kappa (pr.2 ++ pc.2) s

def term (s rho : List (Lc R)) (n at' : Nat) : M R (Hx R) := do
  let f := List.zipWith (add O) (s.take n ++ s.drop at') rho
  let p ← prod O f.dropLast
  pure (.prod p (f.getLastD []))

export Aggregate.Iop.Fidelity.Opening (Rung)

def rung (rho0 rho1 : List (Lc R)) (n0 n1 k0 : Nat) (x0 x1 : List (Hx R)) (s : List (Lc R)) :
    M R (Rung R) := do
  let a ← term O s rho0 n0 n0
  let b ← term O s rho1 n1 (n0 + k0)
  pure ⟨s, x0 ++ [a], x1 ++ [b]⟩

def ladders (r0 r1 : Red R) (n1 : Nat) (p col0 col1 : List (Lc R)) : M R (Lc R × Lc R) := do
  flush O
  let tab ← each O (r0.rho ++ r1.rho) (fix O)
  let step := rung O (tab.take r0.rho.length) (tab.drop r0.rho.length) p.length n1 col0.length
  let first ← step [] [] ((p ++ col0 ++ col1).map (compl O))
  let all ← eachFold O (List.range 63) first fun x _ => do
    let s ← each O x.s (sqrtHint O)
    step x.x0 x.x1 s
  flush O
  let a ← horner O 32 r0.ch fun i => all.x0.getD i (.lin [])
  flush O
  let b ← horner O 32 r1.ch fun i => all.x1.getD i (.lin [])
  flush O
  pure (a, b)

export Aggregate.Iop.Fidelity.Opening (Drawn)

def drawn (pow t rounds : Nat) : T R (Drawn R) := do
  grind O pow
  let w ← seqT (fun _ => chalK O) (List.range ((t + 2) / 3))
  let g ← chal O
  let ms ← eachT O (List.range rounds) fun _ => readRound O
  pure ⟨w, g, ms⟩

export Aggregate.Iop.Fidelity.Opening (Commit)

def commit (lv : Lvl) (tot pow t : Nat) : T R (Commit R) := do
  let cap ← readDigests O (2 ^ capBits lv.queries (tot - lv.fold + lv.rate))
  let z ← chal O
  let v ← readE O
  let d ← drawn O pow t lv.fold
  pure ⟨cap, z, v, d⟩

export Aggregate.Iop.Fidelity.Opening (Tape)

def tape (S : Sched) : T R (Tape R) := do
  lift (flush O)
  let b0 ← commit O S.a S.g0.logMsg S.pow0 S.g0.queries
  lift (flush O)
  let zj ← chal O
  let b1 ← commit O S.b (S.g1.logMsg + 1) S.pow1 (S.a.queries + S.g1.queries)
  lift (flush O)
  let fin ← readList O (2 ^ S.last)
  let b2 ← drawn O S.pow2 S.b.queries S.last
  lift (flush O)
  pure ⟨b0, b1, zj, fin, b2⟩

def querySet (S : Sched) (n rate queries : Nat) (words : Bool) (trees : List (Opened R)) :
    QuerySet R :=
  let capb := capBits queries (n + rate)
  ⟨const O S.tag, S.dl, S.dn, n, n + rate, capb, List.replicate (n + rate - capb) 1, families queries,
    words, trees⟩

def weights (g : Grp) (col : List (Lc R)) : M R (Option (List (Lc R))) :=
  if g.loose then do
    let t ← scope O (eqFirst O col (2 ^ g.kappa))
    pure (some t)
  else pure none

def groupSet (S : Sched) (g : Grp) (coms : List (List (Lc R))) (w : Option (List (Lc R))) :
    QuerySet R :=
  querySet O S g.logMsg g.rate g.queries true ((g.oracles.zip coms).map fun x =>
    ⟨x.1.length, capOf g.queries (g.logMsg + g.rate) x.2, x.1.headD 0,
      w.map fun t => x.1.map fun i => t.getD i []⟩)

def levelSet (S : Sched) (lv : Lvl) (n : Nat) (cap : List (Lc R)) : QuerySet R :=
  querySet O S n lv.rate lv.queries false [⟨4 * 2 ^ lv.fold, capOf lv.queries (n + lv.rate) cap, 0, none⟩]

variable (salt : Nat → Lc R)

def high (loose : Bool) (i : Lc R) (r : List (Lc R)) : M R (List (Lc R)) :=
  if loose then pure [i] else eqTabScaled O (some i) (r.drop 4)

def sample (z : Lc R) (own : List (Lc R)) : M R (Lc R) := do
  let r ← scope O (turns (fun (x : Lc R × Lc R) o => do
    let y ← sq O x.1
    let e ← mul O x.2 (add O y o)
    pure (y, e)) own.dropLast.reverse (z, add O z (own.getLastD [])))
  pure r.2

def sampled (b : Commit R) (own : List (Lc R)) (d u : Lc R) : M R (Lc R) := do
  let s ← mul O u b.d.gamma
  let e ← sample O b.z own
  let s ← mul O d (add O s e)
  mul O (add O s b.v) b.d.gamma

def claims (ms : List (Lc R × Lc R × Lc R)) (t x : Lc R) : M R (Lc R) :=
  turns (fun t m => do
    flush O
    nextClaim O t m.1 m.2.1 m.2.2) ms (add O t x)

export Aggregate.Iop.Fidelity.Opening (Fixed)

def fixed (t : Tape R) (g0 g1 : Red R) : M R (Fixed R) := do
  let of := fun (d : Drawn R) => d.ms.map (·.2.2)
  let tab ← each O (of t.b0.d ++ (of t.b1.d ++ (of t.b2 ++ (g0.col ++ g1.col)))) (fix O)
  let t1 := tab.drop t.b0.d.ms.length
  let t2 := t1.drop t.b1.d.ms.length
  let t3 := t2.drop t.b2.ms.length
  pure ⟨(tab.take t.b0.d.ms.length).reverse, (t1.take t.b1.d.ms.length).reverse,
    (t2.take t.b2.ms.length).reverse, t3.take g0.col.length, t3.drop g0.col.length⟩

export Aggregate.Iop.Fidelity.Opening (Scales)

def scales (f : Fixed R) (fin : List (Lc R)) : M R (Scales R) := do
  let los ← each O [f.col0, f.r0, f.col1, f.r1, f.r2] (low O)
  let gv ← scope O (foldListWith O fin f.r2 (los.getD 4 []))
  let q ← each O f.pt fun p => do
    let i ← inv O p
    pure (compl O i)
  let igv ← inv O gv
  let i ← inv O f.top
  let ix ← inv O (compl O i)
  let d ← mul O gv (compl O i)
  let id ← mul O igv ix
  pure ⟨los, q, gv, igv, compl O i, d, id⟩

def bound (words : List (Lc R)) (fields : List (List (Lc R))) (sets : List (QuerySet R)) : M R Unit :=
  bindIndex O words fields (sets.flatMap fun s => freeBits s.depth s.fam)
    (sets.flatMap fun s => fixedBits s.depth s.fam)

def oneSet (S : Sched) (s : QuerySet R) (loose : Bool) (i : Lc R) (r lo q : List (Lc R)) (d : Drawn R) :
    M R (Lc R × List (Qv R)) := do
  flush O
  let hi ← high O loose i r
  let c ← checkQueries O salt S.basis s lo hi q d.gamma []
  flush O
  bound O d.words c.2.1 [s]
  pure (c.1, c.2.2)

def twoSets (S : Sched) (s s' : QuerySet R) (f : Fixed R) (k : Scales R) (d : Drawn R) :
    M R (Lc R × List (Qv R) × List (Qv R)) := do
  flush O
  let hi ← high O false k.id f.r0
  let c ← checkQueries O salt S.basis s (k.los.getD 1 []) hi k.q d.gamma []
  flush O
  let hi' ← high O S.g1.loose k.igv f.col1
  let u ← mul O c.1 k.x
  let c' ← checkQueries O salt S.basis s' (k.los.getD 2 []) hi' k.q d.gamma u
  flush O
  bound O d.words (c.2.1 ++ c'.2.1) [s, s']
  pure (c'.1, c.2.2, c'.2.2)

export Aggregate.Iop.Fidelity.Opening (Out)

def closing (S : Sched) (c1 : List (Lc R)) (c23 : List (List (Lc R))) (g0 g1 : Red R) (t : Tape R) :
    M R (Out R) := do
  let f ← fixed O t g0 g1
  let w0 ← weights O S.g0 f.col0
  let w1 ← weights O S.g1 f.col1
  let k ← scales O f t.fin
  let u0 ← oneSet O salt S (groupSet O S S.g0 [c1] w0) S.g0.loose k.id f.col0 (k.los.getD 0 []) k.q t.b0.d
  let a0 ← sampled O t.b0 k.q k.d u0.1
  let u1 ← twoSets O salt S (levelSet O S S.a S.g1.logMsg t.b0.cap) (groupSet O S S.g1 c23 w1) f k t.b1.d
  let a1 ← sampled O t.b1 (k.q.take S.g1.logMsg ++ [k.x]) k.gv u1.1
  let v ← mul O t.zj g1.h
  let u2 ← oneSet O salt S (levelSet O S S.b S.last t.b1.cap) false k.igv f.r1 (k.los.getD 3 []) k.q t.b2
  let s ← mul O u2.1 t.b2.gamma
  let s ← mul O k.gv s
  let a2 ← mul O s t.b2.gamma
  let h ← claims O t.b0.d.ms g0.h a0
  let h ← claims O t.b1.d.ms h (add O a1 v)
  let h ← claims O t.b2.ms h a2
  let ring ← ladders O g0 g1 S.g1.logMsg f.pt f.col0 f.col1
  let x ← mul O ring.1 (compl O f.top)
  let y ← prod O [ring.2, t.zj, f.top]
  assertMul (add O x y) k.gv h
  pure ⟨t.b0.cap, t.b1.cap, u0.2, u1.2.1, u1.2.2, u2.2⟩

def verify (S : Sched) (c1 : List (Lc R)) (c : PcsClaim R) (c2 c3 : List (Lc R))
    (cs : List (PcsClaim R)) : T R (Out R) := do
  let w := fun (g : Grp) => 7 * 2 ^ capBits g.queries (g.logMsg + g.rate)
  lift (do
    need (S.ok && (pointOf c.wCol).isSome && (pointOf c.wBit).isSome)
    need (c1.length == w S.g0 && c2.length == w S.g1 && c3.length == w S.g1)
    flush O)
  let g0 ← reduce0 O S ((pointOf c.wCol).getD []) ((pointOf c.wBit).getD []) c.pRow c.value
  lift (flush O)
  let g1 ← reduce1 O S cs
  let t ← tape O S
  lift (closing O salt S c1 [c2, c3] g0 g1 t)

end Aggregate.Iop.Fidelity.Fast.Opening
