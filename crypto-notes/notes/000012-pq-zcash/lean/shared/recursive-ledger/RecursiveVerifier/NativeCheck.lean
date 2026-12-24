import RecursiveVerifier.NodeText
import RecursiveVerifier.ProductWeightTable
import LedgerRules.GateRelation
/-! The native check: the verifier's text run on an object. fill is advice; the test is that all terms vanish, both claims have their true values and the accumulator decides. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf LedgerRules.BackendDecider LedgerRules.ChainCircuits ProductDecider
def top (N : Nd) (s : Sp) : M (D Tm × Fo × List E × E) := do
  let d ← kh7 1 N.ka (hdr N 0); let y ← ver ⟨0, FrameRows.v 1, s.dm⟩ s (FrameRows.v4 2) (cs 1 :: d.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]); pure (d, y)
def env (c : Cf) (m : List K) (σ : Array K) (x : Nat → List K → List K := fun _ _ => []) : Env := ⟨fun i => if i < 9000 then m.getD i 0 else σ.getD i 0, c, x⟩
def f3 (m : List K) (n : Nat) : Fs := (Array.range n).map fun i => fT ⟨m.getD (3 * i) 0, m.getD (3 * i + 1) 0, m.getD (3 * i + 2) 0⟩
def fE (ρ : Env) (x : E) : F := fT ⟨x.a.v ρ, x.b.v ρ, x.c.v ρ⟩
def fs (ρ : Env) (l : List E) : Fs := (l.map (fE ρ)).toArray
variable (c : Cf) (N : Nd) (s : Sp) (k : ByteArray) (C : Nat → ByteArray) (m : List K) (pf : Array K)
def hints (kk : Array (List K)) (q : Nat) (x : List K) : List K := if q = 9 then kk[2 * x[1]!.toNat + x[0]!.toNat]! else
  let a := f3 x (x.length / 3)
  let y : F := match q with
    | 1 => a[0]! * inv a[1]!
    | 3 => let w := a[0]! * a[1]!; let (z, y) := (a[2]!, a[3]!); let d := (inv (kf (km z.b y.c ^^^ km z.c y.b))).a; let e1 := km d (km w.b y.c ^^^ km w.c y.b); let e2 := km d (km z.b w.c ^^^ km z.c w.b); ⟨(w + z * kf e1 + y * kf e2).a, e1, e2⟩
    | 4 => v1n k a[0]! a[1]! (a.extract 4 12) (a.extract 12 20) (a.extract 20)
    | _ => let n := s.nb + 2; v2n (C (m.getD 0 0).toNat) (a.extract (2 * n + 6)) (.replicate 6 0 ++ a.extract 0 n) (a.extract n (2 * n + 6))
  [y.a.toBitVec, y.b.toBitVec, y.c.toBitVec]
/-- values of the variables, and the number of proof words read -/
def fill (y : S) : Array K × Nat := Id.run do
  let kk := dk "pq shielded test proof keys" (#[(2 ^ 54 + 2 ^ 40 + s.dm * 2 ^ 32 + (m.getD 1 0).toNat * 2 ^ 12).toUInt64] ++ (((m.drop 2).take 4).map (⟨·⟩)).toArray) 8
  let X := hints s k C m ((Array.range 256).map fun i => (encW (cls (of4 kk (4 - 4 * (i % 2))) (i / 2))).l); let mut σ := Array.replicate y.nv (0 : K); let mut i := 0; let mut l := []
  for e in y.ev do match e with
    | .p v => σ := σ.set! v (pf.getD i 0); i := i + 1
    | .d v (.out j t) => if j = 0 then l := t.ev (env c m σ X)
                         σ := σ.set! v (l.getD j 0)
    | .d v t => let u := t.v (env c m σ X); σ := σ.set! v u
    | _ => pure ()
  return (σ, i)
def natEnv : Env := env c m (fill c s k C m pf ((top N s).run {}).2).1
/-- m = the header's words (id, rank, key, root, accumulator), pf = the proof's words -/
def natOk : Bool := let y := (top N s).run {}; let σ := fill c s k C m pf y.2; let ρ := env c m σ.1; let f := y.1.2.1
  m.length = N.n && σ.2 = pf.size && y.2.z.all (·.v ρ = 0) && fE ρ f.v1 = v1n k (fE ρ f.z) (fE ρ f.al) (fs ρ f.xz) (fs ρ f.rl) (fs ρ f.s) &&
  fE ρ y.1.2.2.2 = v2n (C (m.getD 0 0).toNat) (fs ρ f.cf) (fs ρ f.xz) (fs ρ y.1.2.2.1) && decider k C (N.nb + 2) N.nb N.ib (f3 (m.drop 10) (N.pt + 1))
/-- the calls that the check makes: owner 99 the header, owner 0 the proof -/
def natCalls : List (Nat × Cu) := ((top N s).run {}).2.c.map fun u => (u.1, u.2 (natEnv c N s k C m pf))
end RecursiveVerifier.NodeText
