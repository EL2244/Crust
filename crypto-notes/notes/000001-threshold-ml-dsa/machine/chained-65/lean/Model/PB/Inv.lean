import Model.PB.Defs
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

def AllLegal (E : Env) (cap : Caps) : VH → Prop
  | [] => True
  | x :: h => Legal E h cap x.1 ∧ AllLegal E cap h

structure EngOk (R : Par) (t : RunSt) : Prop where
  fresh : ∀ i, t.join i = none → t.tr i = []
  joined : ∀ i, (t.join i).isSome → i ∈ R.places ∧ R.C i = false
  tags : ∀ g ∈ t.tags, (t.join g.i).isSome ∧ g.cs.length ≤ (t.tr g.i).length
  len : ∀ i, (t.tr i).length ≤ R.stop i
  all : ∀ i, ¬ (R.pk ∧ i ∉ R.S) → 2 ≤ (t.tr i).length → ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ t.tr j ≠ []
  link : ∀ i ∈ R.S, ∀ J, t.join i = some J → R.kind = .batch → 2 ≤ (t.tr i).length → ∀ j ∈ R.hon R.S, j ≠ i → J.link j = true
  held : R.pk → ∀ i ∈ R.S, 10 ≤ (t.tr i).length → ∀ j ∈ R.hon R.places, 9 ≤ (t.tr j).length

structure Base (E : Env) (cap : Caps) (k : FKey) (j : Nat) (h : VH) (g : G2) : Prop where
  legal : AllLegal E cap h
  pars : g.s.runs.map (·.1) = h.pars
  kinds : g.s.v.kinds = h.pars.map (·.kind)
  ok : ∀ R ∈ h.pars, R.Ok
  eng : ∀ (n : Nat) R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → EngOk R t
  join : ∀ (n : Nat) R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → ∀ i, ((t.join i).isSome ↔ ∃ src, h.Joined n i src) ∧
    ∀ J, t.join i = some J → J.key = g.s.v.key n i
  key : ∀ n i, (∀ p, h.Joined n i (some p) → g.s.v.key n i = g.s.v.disk p) ∧
    ((¬ ∃ p, h.Joined n i (some p)) → g.s.v.key n i = .nil)
  pass : ∀ (n : Nat) R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → ∀ i cs,
    h.Passed n i cs ↔ (t.join i).isSome ∧ R.keeps i ∧ (t.tr i).length = R.stop i ∧ cs = (t.tr i).map (·.com)
  passRun : ∀ n i cs, h.Passed n i cs → n < h.pars.length
  fix : ∀ (n : Nat) R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → (R.kind = .reshare → fx = none) ∧
    (R.kind ≠ .reshare → (fx.isSome ↔ ∃ i cs, h.Passed n i cs)) ∧
    ∀ x, fx = some x → ∀ i cs, h.Passed n i cs → cs.take (R.k + 6) = x.cs
  out0 : ∀ n i, (¬ ∃ cs, h.Passed n i cs) → g.s.v.out n i = Vec.nil.sec
  nk : g.s.nk = (h.firsts .keygen).length
  lin : ∀ n, n ∈ g.s.lin ↔ ∃ n0, (h.firsts .keygen)[j]? = some n0 ∧ h.Root n n0
  disks : ∀ p, p ∈ g.s.disks ↔ ∃ m i k' d, h.Stored m i p k' d ∧ m ∈ g.s.lin
  store : ∀ m i p k' d, h.Stored m i p k' d → ∃ R, h.pars[m]? = some R ∧ g.s.own p = (R.cStore, i) ∧
    g.s.v.disk p = stored R.kind (g.s.v.out m i) d
  disk0 : ∀ p, (¬ ∃ m i k' d, h.Stored m i p k' d) → g.s.v.disk p = .nil
  form : ∀ n i w v, h.Formed n i w v → v = g.entry E k n i w

noncomputable def famKB (R : Par) (ω : Om) (t : RunSt) (x : Fix) (i : Id) : Sec := (R.outAt ω t x.cs i).add (x.mv.at R.cOld i)
noncomputable def famR (R : Par) (ω : Om) (t : RunSt) (i : Id) : Sec := (R.outAt ω t [] i).add ((R.kappa t).at R.cNew i)

/-- The key k' is the key of the target, under the shift that its Sum of round 24 gives. -/
def KeyAt (E : Env) (k : FKey) (h : VH) (g : G2) (k' : Key) : Prop :=
  ∃ n ∈ g.s.lin, ∃ i ρ d v, h.Formed n i (.tz ρ d) v ∧ k' = k.key E (shiftOf g.s.vq d)
structure Vis (E : Env) (k : FKey) (h : VH) (g : G2) : Prop where
  ka : g.s.lin ≠ [] → g.s.sd = k.sd
  kb : ∀ n ∈ g.s.lin, ∀ R ω t x, g.s.runs[n]? = some (R, ω, t, some x) →
    (∀ i cs, h.Passed n i cs → g.s.v.out n i = (famKB R ω t x i).add (R.priv (R.viewAt (fun _ => 0, ω.2) t i) i)) ∧ x.lt = (fun _ => 0) ∧ ∃ a, FitS R.f (R.hon R.S) (famKB R ω t x) a ∧
      (R.kind = .keygen → (∀ m, m < 4480 → a.p m = 0) ∧ a.p 4480 = 1 ∧ a.p 4481 = 1 ∧ (∀ m, m < 12 → a.p (4482 + m) = (k.sd m : FP)) ∧
        a.q = g.s.vq) ∧
      (R.kind = .batch → a = visB R.K (g.s.yk n) (g.d n).sh ∧ g.s.ws n = wsOf E k (g.bat R n) ∧ ∀ b s, ((g.d n).nonceKit b).r s < 16291530649)
  rs : ∀ n ∈ g.s.lin, ∀ R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → R.kind = .reshare → ∀ i cs, h.Passed n i cs →
    g.s.v.out n i = famR R ω t i ∧ (∀ m, (R.kappa t).p m = 0) ∧
    FitS R.f' (R.hon R.N) (fun j => (stored .reshare (famR R ω t j) (cs.getD 2 .nil).sum).sec) (R.kappa t)
  key : ∀ m ∈ g.s.lin, ∀ i p k' d, h.Stored m i p k' d → KeyAt E k h g k' ∧ testSum k.s 0 = 1 ∧ testSum k.s 1 = 1
def Inv (E : Env) (cap : Caps) (k : FKey) (j : Nat) (s : VH × G2) : Prop := Base E cap k j s.1 s.2 ∧ Vis E k s.1 s.2

def strip (t : RunSt) : RunSt := Par.rekey t fun _ => .nil

def coreOf (s : SSt) : SSt :=
  { s with te := none, d2 := none, pz := fun _ => none, gz := fun _ => none, cz := fun _ => [], msgs := [], out := none }
/-- The true late coin of a phase, and the true commitments of its nonces. -/
def psiOf (B : HBat) (I : List Nat) : List FP := tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP)
noncomputable def wTrue (E : Env) (k : FKey) (g : G2) (R : Par) (cs : List Common) (n : Nat) (I : List Nat) : List (Nat → Fq) :=
  (nonces I).map fun a m => (g.bat R n).w E k a m + knAt E g.s R cs n a m
/-- The table τ holds late shifts and picks for all positions, with the results o. -/
def SeedT (E : Env) (τ : Tb) (A : Mat) (μ : Y) (ψ : List FP) (ws : List (Nat → Fq)) (o : List (Option (Sig.NP Int × Sig.NP Int))) : Prop :=
  o.length = ws.length ∧ ∀ j w y, ws[j]? = some w → o[j]? = some y → ∃ d ys, look τ (gPt ψ j) = some d ∧
    (pickPts A μ (wShift A w d)).map (look τ) = ys.map some ∧ selOf E (pickPts A μ (wShift A w d)) ys = y
/-- Nonce, side and challenge by the number of a challenge; the sides with their true values; and the hidden terms of a challenge. -/
noncomputable def rowsOf (R : Par) (cs : List Common) (I : List Nat) (o : List (Sig.NP Int)) : List (Nat × Nat × Sig.NP Int) := withKits I (R.kits cs I) o
def opened (_ : Env) (k : FKey) (B : HBat) (rows : List (Nat × Nat × Sig.NP Int)) : List (Nat × FP) := rows.map fun x => (x.2.1, B.v k x.1 x.2.1 x.2.2)
noncomputable def termsOf (_ : Env) (k : FKey) (B : HBat) (I : List Nat) (rows : List (Nat × Nat × Sig.NP Int)) (g : ChalIxIn) (i : Id) : List FP :=
  if i ∉ B.H then [] else tab (60 * g.m) fun e => g.term i e (B.d.ex (8192 * phNo I + 10 + e)) (nuOf (rows.map fun x => B.bit k x.1 x.2.1 x.2.2) (e % 60 / 10)) +
    padAt B.st .late B.H i (8192 * phNo I + e) + if e / 60 = g.pos i then B.xi (phNo I) i (e % 60) else 0
/-- Two inputs of chalIx that agree at the places H. -/
def GAt (H : List Id) (a b : ChalIxIn) : Prop := a.m = b.m ∧ ∀ i ∈ H, a.av i = b.av i ∧ a.nv i = b.nv i ∧ a.lam i = b.lam i ∧
  a.ell i = b.ell i ∧ a.pos i = b.pos i ∧ a.xv i = b.xv i ∧ a.zv i = b.zv i ∧ a.elq i = b.elq i
def d2Of (k : FKey) (w : Nat → Int) (V : List (List Int)) (l : Nat) : Int :=
  if l < 49 then Sig.sumTo 2816 (fun n => (V.getD l []).getD n 0 * k.s n) + w (2816 + l) else 0
def IsBat (g : G2) (n : Nat) (R : Par) (x : Fix) : Prop :=
  n ∈ g.s.lin ∧ R.kind = .batch ∧ ∃ ω t, g.s.runs[n]? = some (R, ω, t, some x)
structure LinkB (E : Env) (cap : Caps) (k : FKey) (j : Nat) (s : VH × G2) (s' : SSt × FS) (τ : Tb) : Prop where
  core : s.2.s = coreOf s'.1
  out : s'.1.out = none
  live : ∀ x ∈ s.1, ¬ x.1.final
  tbl : ∀ x y, (.hash x, .y y) ∈ s.1 → look τ x = some y
  kr : s'.2.kr = if s.2.s.nk ≤ j then {} else ⟨some s.2.w, s'.1.te.map (·.1), s'.1.d2.isSome⟩
  ten : s'.1.te = none → ∀ n ∈ s.2.s.lin, ∀ i ρ d v, ¬ s.1.Formed n i (.tz ρ d) v
  tes : ∀ x, s'.1.te = some x → ∃ n ∈ s.2.s.lin, ∃ i ρ d v, s.1.Formed n i (.tz ρ d) v ∧ x = (shiftOf s.2.s.vq d, tOf (E.xa k.rho) k.s)
  d2n : s'.1.d2 = none → ∀ n ∈ s.2.s.lin, ∀ i V v, ¬ s.1.Formed n i (.tee V) v
  d2s : ∀ d, s'.1.d2 = some d → ∃ n ∈ s.2.s.lin, ∃ i V v, s.1.Formed n i (.tee V) v ∧ d = d2Of k s.2.w V
  blen : s'.2.bats.length = s.2.s.nb
  bsum : (s'.2.bats.map (·.K / 4)).sum ≤ s.1.blocks
  bat : ∀ n R x, IsBat s.2 n R x → s'.2.bats[s.2.s.blk n]? = some (s.2.bat R n) ∧
    ∀ n' R' x', IsBat s.2 n' R' x' → s.2.s.blk n' = s.2.s.blk n → n' = n
  /-- each phase of the functionality was begun by a form, on the true values -/
  phs : ∀ φ ∈ s'.2.phs, ∃ n R x, IsBat s.2 n R x ∧ φ.b = s.2.s.blk n ∧ φ.ts = R.kits x.cs φ.I ∧
    s'.1.pz (n, φ.I) = some (psiOf (s.2.bat R n) φ.I) ∧
    (∃ i M v μ o y tr, s.1.Formed n i (.psi φ.I M) v ∧ s'.1.te = some y ∧ look τ (k.key E y.1).pk = some tr ∧
      look τ (bytesOf tr ++ M) = some μ ∧
      SeedT E τ (E.xa k.rho) μ (psiOf (s.2.bat R n) φ.I) (wTrue E k s.2 R x.cs n φ.I) o ∧ φ.o = (o.mapM id).map flatP) ∧
    s'.1.gz (n, φ.I) = φ.g.map (termsOf E k (s.2.bat R n) φ.I φ.rows) ∧
    ∀ g, φ.g = some g → (∃ i lam pos m L v, s.1.Formed n i (.gate φ.I lam pos m L) v) ∧ (∀ i ∈ R.hon R.S, ∃ cs, s.1.Passed n i cs) ∧
      GAt (R.hon R.S) g (gateIn s.2.s R n φ.I (opened E k (s.2.bat R n) φ.rows) (φ.rows.map fun y => y.2.2))
  one : ∀ (u u' : Nat) φ φ', s'.2.phs[u]? = some φ → s'.2.phs[u']? = some φ' → φ.b = φ'.b → φ.I = φ'.I → u = u'
  pz : ∀ n I, ((s'.1.pz (n, I)).isSome ∨ (s'.1.gz (n, I)).isSome) → ∃ R x, IsBat s.2 n R x ∧ ∃ φ ∈ s'.2.phs, φ.b = s.2.s.blk n ∧ φ.I = I
  psi : ∀ n R x, IsBat s.2 n R x → ∀ i I M v, s.1.Formed n i (.psi I M) v → (s'.1.pz (n, I)).isSome
  cz : ∀ n R x, IsBat s.2 n R x → ∀ i st I L v, s.1.Formed n i (.v st I L) v → s'.1.cz (n, I) = L.map (·.2.2)
  gate : ∀ n R x, IsBat s.2 n R x → ∀ i I lam pos m L v, s.1.Formed n i (.gate I lam pos m L) v → (s'.1.gz (n, I)).isSome
  ret : ∀ n R x, IsBat s.2 n R x → ∀ i I l y, s.1.Formed n i (.key I l y) ⟨[1], []⟩ → ∀ c ∈ back I l, (s.2.s.blk n, c) ∈ s'.2.ret
  msgs : ∀ M ∈ s'.2.msgs, ∃ n ∈ s.2.s.lin, ∃ i I v, s.1.Formed n i (.psi I M) v
  sg : s'.2.msgs = s'.1.msgs

end E2E.PB
