import Model.AB.Stmt
import Model.AL.Flat
import Model.AW.Data
import Model.PB.Main
/-! The two sides of hop B as programs over H, the invariant of the left side and the link. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel E2E.AD E2E.AD.UB E2E.AL
open E2E.PB hiding val guarded won core1 coreF winF AllLegal Base KeyAt PhAt act1
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def val {σ α : Type} (impl : σ → VQA → PH (VAA × σ)) (g : σ → Tb → Rat) (T : Prog VQA VAA α) (s : σ) (τ : Tb) : Rat :=
  ((T.via impl s).run lz τ).E fun r => g r.1.2 r.2
noncomputable def coreQ (G : End) (E : Env) (k : Option FKey) (j : Nat) (s : S1) : VQ → PH (VA × S1)
  | .hash x => (askH x).map fun y => (.y y, s)
  | .new R => ofD (new1 s R)
  | .join n i link known src => ofD (act1 k j (s.join n i src) n (.join i ⟨link, known, s.src src⟩))
  | .reply n i x => ofD (act1 k j s n (.reply i x))
  | .fin n i => ofD (act1 k j s n (.fin i))
  | .peek n i link known => ofD (act1 k j s n (.peek i ⟨link, known, .nil⟩))
  | .form n i w => .ret (.vec (form E (s.v.out n i) (s.v.key n i).sec w), s)
  | .encResp n i I x => (shut (s.v.out n i) (s.v.key n i).sec I x).map fun b => (.bytes b, s)
  | .store n i p _ d => .ret (.bit true, s.store n i p d)
  | .forge _ k M σ => (G.ver E k M σ).map fun b => (.bit b, s)
  | .guess _ p g => .ret (.bit (decide (g.Ok E s.v.disk p)), s)
noncomputable def core1 (X : Explain) (G : End) (E : Env) (k : Option FKey) (j : Nat) (s : S1) : VQA → PH (VAA × S1)
  | .q x _ => (coreQ G E k j s x).map fun r => (.a r.1, r.2)
  | .corruption pl ps => .ret (.opened (moves X trueT pl s.runs).1 (ps.map s.v.disk), { s with runs := (moves X trueT pl s.runs).2 })
noncomputable def guarded {σ : Type} (G : End) (E : Env) (nC : Nat) (cap : Caps) (c : σ → VQA → PH (VAA × σ)) (s : VHA × σ) (q : VQA) :
    PH (VAA × (VHA × σ)) :=
  if LegalA G E nC cap s.1 q then (c s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else Prog.fail
noncomputable def won {σ : Type} (j : Nat) (s : VHA × σ) : Rat := ind (decide (WonA j s.1))
abbrev ZF (N : Nat) := StS × Us N × Lt N
noncomputable def coreF (X : Explain) (E : Env) (cap : Caps) (k : FKey) (j : Nat) (s : SE × ZF cap.run) (q : VQA) :
    PH (VAA × (SE × ZF cap.run)) := ((simE X E j s.1 q).via (funZ E k cap.blk) s.2).map fun r => (r.1.1, (r.1.2, r.2))
noncomputable def winF {N : Nat} (G : End) (E : Env) (k : FKey) (s : SE × ZF N) (τ : Tb) : Rat :=
  match s.1.out with
  | some o => if k.pass then ex (finishN G E k s.2.1.h.kr o s.2.1.h.msgs) τ fun b _ => ind b else 0
  | none => 0

/-- R is R' with more places corrupt; g holds the calls of g', with later sets. -/
def Was (R' R : Par) : Prop := R = withC R' R.C ∧ ∀ i, R'.C i = true → R.C i = true
structure Le (g' g : VH) : Prop where
  mem : ∀ q a, (∀ R, q ≠ .new R) → (q, a) ∈ g' → (q, a) ∈ g
  par : ∀ (n : Nat) R', g'.pars[n]? = some R' → ∃ R, g.pars[n]? = some R ∧ Was R' R
def AllLegal (G : End) (E : Env) (nC : Nat) (cap : Caps) : VHA → Prop
  | [] => True
  | x :: h => LegalA G E nC cap h x.1 ∧ AllLegal G E nC cap h
def outV (r : VS) (i : Id) : Sec := if r.1.R.kind = .reshare then r.2.O i else (r.2.O i).add (r.2.W i)
/-- Run n of the history g, with the vault v. -/
structure RunOk (g : VH) (v : VSt) (n : Nat) (r : VS) : Prop where
  join : ∀ i, (r.1.t.join i).isSome → ∃ src, g.Joined n i src
  key : ∀ i src, g.Joined n i src → r.2.key i = v.key n i
  all : r.1.cs.isSome ∨ r.1.md.isSome → ∀ i ∈ r.1.R.hon r.1.R.places, ∃ src, g.Joined n i src
  md : (r.1.R.kind ≠ .reshare → r.1.md = none) ∧ (r.1.R.kind = .reshare → r.1.cs.isSome → r.1.md = some true)
  short : r.1.R.kind = .reshare → r.1.md = none → ∀ i, (r.1.t.tr i).length < 2
  cs : r.1.cs.isSome → ∃ i cs, g.Passed n i cs
  pass : ∀ i cs, g.Passed n i cs → i ∈ (if r.1.R.kind = .reshare then r.1.R.N else r.1.R.S) ∧ (∃ src, g.Joined n i src) ∧
    (r.1.md = some false ∨ v.out n i = outV r i ∧ if r.1.R.kind = .reshare then r.1.cs.isSome ∧
      FitS r.1.R.f' news' (fun c => (stored .reshare (r.2.O c) (cs.getD 2 .nil).sum).sec) r.2.κ else r.1.cs = some (cs.take (r.1.R.k + 6)))
  low : ∀ i, (∀ m, m < pv → (r.2.W i).p m = 0) ∧ (∀ m, (r.2.W i).q m = 0) ∧ (r.1.R.kind ≠ .batch → r.2.W i = .zero)
  store : ∀ i p k d, g.Stored n i p k d → r.1.md = some false ∨ v.disk p = stored r.1.R.kind (outV r i) d
structure Base (G : End) (E : Env) (nC : Nat) (cap : Caps) (h : VHA) (s : S1) : Prop where
  legal : AllLegal G E nC cap h
  pars : s.runs.map (·.1.R) = (flat h).pars
  kinds : s.v.kinds = (flat h).pars.map (·.kind)
  nk : s.nk = ((flat h).firsts .keygen).length
  run : ∀ (n : Nat) r, s.runs[n]? = some r → RunOk (flat h) s.v n r
  key : ∀ n i src, (flat h).Joined n i src → s.v.key n i = s.src src
  form : ∀ n i w v, (flat h).Formed n i w v → v = form E (s.v.out n i) (s.v.key n i).sec w

section
variable {N : Nat} (E : Env) (k : FKey) (j : Nat) (g : VH) (s : S1) (σ : SE) (z : ZF N)
def tru (m : Nat) (c : Id) : Sec := z.1.tru k z.2.1 m c
/-- The stored shares on sharing x.1 with the Sum x.2, and their secret under the shift e. -/
def sto (x : Nat × Vec) (c : Id) : Sec := (stored (kindOf x.1) (tru k z x.1 c) x.2).sec
def kap (e : Nat → Fq) : Sec := (hk k).add (shiftS e)
def upS (R : Par) (c : Id) : Id := if R.kind = .reshare then c + 128 else c
def deg (R : Par) : Nat := if R.kind = .reshare then R.f' else R.f
/-- The run r has written sharing m. -/
structure Shr (m : Nat) (r : VS) : Prop where
  kind : r.1.R.kind = kindOf m
  cs : r.1.cs.isSome
  fam : ∃ F, z.1.shs[m]? = some F ∧ F.f = deg r.1.R
  O : ∀ c : Id, c.val < 128 → r.2.O (upS r.1.R c) = tru k z m c
  C : σ.C m = z.1.C m ∧ (σ.C m).Nodup ∧ ∀ c, c ∈ σ.C m ↔ c.val < 128 ∧ r.1.R.C (upS r.1.R c) = true
  sh : ∀ c ∈ σ.C m, σ.sh m c = tru k z m c
  key : m = 0 → ∃ a : Sec, FitS r.1.R.f olds (tru k z 0) (a.add (hidK k (z.1.h.kr.w.getD fun _ => 0))) ∧ (∀ n, n < 4480 → a.p n = 0) ∧
    a.p 4480 = 1 ∧ a.p 4481 = 1 ∧ (∀ n, n < 12 → a.p (4482 + n) = (k.sd n : FP)) ∧ a.q = σ.vq
/-- Run n is batch b; V are the views on which funS works. -/
structure Bat (n b : Nat) (r : VS) (c0 : List Common) (B : HBat) (V : Views) : Prop where
  kind : r.1.R.kind = .batch
  cs : r.1.cs = some c0
  bat : z.1.h.bats[b]? = some B
  rd : ∃ V0, z.1.rd b = some ((σ.par n).1, (σ.par n).2, V0) ∧ V = z.1.full k z.2.1 B.f b (σ.par n).1 (σ.par n).2 V0
  dim : B.f = r.1.R.f ∧ B.K = 32 ∧ B.lt = r.2.lt ∧ ∀ i ∈ r.1.R.hon r.1.R.S, i ∈ B.H
  pub : V.W = r.1.R.S ∧ V.vt = r.1.R.valid c0 ∧ V.live = liveOf r.1.R c0 ∧ V.ins = r.1.R.inX
  out : ∀ c : Id, c.val < 128 → V.out k B c = outV r c ∧ AW.low (V.out k B c) = r.2.O c
  fit : ∃ yk, V.kn = knOf (E.xa k.rho) yk r.1.R c0 ∧
    FitS r.1.R.f olds r.2.O ((visB 32 yk B.d.sh).add (hidB k B.f B.K V.live V.ins B.xk B.d))
/-- Runs, disks and families. -/
structure LinkR : Prop where
  blind : σ.c.runs.map (·.1) = s.runs.map (·.1) ∧ σ.c.nk = s.nk ∧ σ.c.v.kinds = s.v.kinds
  off : ∀ n, n ∉ σ.lin → σ.c.runs[n]? = s.runs[n]? ∧ σ.c.v.out n = s.v.out n ∧ σ.c.v.key n = s.v.key n
  disk : ∀ p, σ.own p = none → σ.c.v.disk p = s.v.disk p
  lin : ∀ n, n ∈ σ.lin ↔ ∃ n0, (g.firsts .keygen)[j]? = some n0 ∧ g.Root n n0
  own : ∀ p o, σ.own p = some o ↔ ∃ m i k', g.Stored m i p k' o.1.2 ∧ σ.ix m = some o.1.1 ∧ o.2 = if i.val < 128 then i else i - 128
  par : ∀ n ∈ σ.lin, ∀ m k' d, g.Parent n m k' d → σ.ix m = some (σ.par n).1 ∧ (σ.par n).2 = d
  ix : ∀ n m, σ.ix n = some m → n ∈ σ.lin ∧ (∃ r, s.runs[n]? = some r ∧ Shr k σ z m r) ∧ ∀ n', σ.ix n' = some m → n' = n
  blk : ∀ n b, σ.blk n = some b → n ∈ σ.lin ∧ (∃ r c0 B V, s.runs[n]? = some r ∧ Bat E k σ z n b r c0 B V) ∧ ∀ n', σ.blk n' = some b → n' = n
  has : ∀ n ∈ σ.lin, ∀ r, s.runs[n]? = some r → r.1.md ≠ some false ∧
    (r.1.cs.isSome → if r.1.R.kind = .batch then (σ.blk n).isSome else (σ.ix n).isSome) ∧
    (r.1.md = some true → ∃ e, σ.e = some e ∧ r.2.κ = kap k e ∧ ∀ c : Id, c.val < 128 → r.2.K c = sto k z (σ.par n) c)
  key : ∀ n m r i p k' d, σ.ix n = some m → s.runs[n]? = some r → g.Stored n i p k' d →
    ∃ e, σ.e = some e ∧ k' = k.key E e ∧ k.pass = true ∧ FitS (deg r.1.R) olds (sto k z (m, d)) (kap k e)
  sd : σ.lin ≠ [] → σ.sd = k.sd
  len : z.1.shs.length = σ.ns ∧ z.1.h.bats.length = σ.nb ∧ σ.ns + σ.nb ≤ s.runs.countP (·.1.cs.isSome) ∧ (σ.ns = 0 ↔ s.nk ≤ j)
  rd : ∀ b, z.1.rd b ≠ none ↔ b < σ.nb
  bsum : (z.1.h.bats.map (·.K / 4)).sum ≤ g.blocks
/-- Each value that a phase of funS holds came with a form. -/
def PhAt (φ : PhH) (n : Nat) : Prop := (∃ i v, g.Formed n i (.psi φ.I φ.M) v) ∧
  ∀ y, φ.y = some y → ∃ i st L v, g.Formed n i (.v st φ.I L) v ∧ y = L.map (·.2.2)
/-- Calls of H, of key generation and of phases. -/
structure LinkF (τ : Tb) : Prop where
  out : σ.out = none
  live : ∀ x ∈ g, ¬ x.1.final
  tbl : ∀ x y, (.hash x, .y y) ∈ g → look τ x = some y
  kr : if s.nk ≤ j then z.1.h.kr = {} else ∃ w, z.1.h.kr = ⟨some w, σ.e, σ.tied⟩
  ten : σ.e = none → ∀ n ∈ σ.lin, ∀ i ρ d v, ¬ g.Formed n i (.tz ρ d) v
  tes : ∀ e, σ.e = some e → ∃ n ∈ σ.lin, ∃ i ρ d v, g.Formed n i (.tz ρ d) v ∧ e = shiftOf σ.vq d
  tie : if σ.tied then ∃ n ∈ σ.lin, ∃ i V v, g.Formed n i (.tee V) v ∧ z.1.tie = some V else ∀ n ∈ σ.lin, ∀ i V v, ¬ g.Formed n i (.tee V) v
  phs : ∀ φ ∈ z.1.h.phs, ∃ n, σ.blk n = some φ.b ∧ PhAt g φ n
  one : ∀ (u u' : Nat) φ φ', z.1.h.phs[u]? = some φ → z.1.h.phs[u']? = some φ' → φ.b = φ'.b → φ.I = φ'.I → u = u'
  cov : ∀ n b, σ.blk n = some b → ∀ i w v, g.Formed n i w v → Covers [n] z.1.h n b v w
  msgs : z.1.h.msgs = (z.1.h.phs.map (·.M)).reverse
end
def Link {N : Nat} (E : Env) (k : FKey) (j : Nat) (a : VHA × S1) (b : SE × ZF N) (τ : Tb) : Prop :=
  LinkR E k j (flat a.1) a.2 b.1 b.2 ∧ LinkF j (flat a.1) a.2 b.1 b.2 τ

end E2E.AB
