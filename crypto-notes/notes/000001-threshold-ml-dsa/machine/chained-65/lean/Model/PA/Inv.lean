import Model.PA.Safe
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups FirstRound)

def rhoC (R : Par) (cs : List Common) : Rho := rhoOf (valV R.S (cs.getD 23 .nil).ents (12, 0)).p
def tieC (cs : List Common) : List (List Int) := tieOf (cs.getD 23 .nil).word
noncomputable def stC (R : Par) (cs : List Common) : List FP := readLong ptP R.f R.S (fun j => ((cs.getD (R.k + 8) .nil).ents j).p) 2816
noncomputable def whC (R : Par) (cs : List Common) : List Fq :=
  readLong ptQ R.f R.S (fun j => ((cs.getD (R.k + 8) .nil).ents j).q) (1536 * R.K)
def tzW (R : Par) (cs : List Common) : What := .tz (rhoC R cs) (cs.getD 22 .nil).sum
def ldW (hd : Head) : What := .load (rhoAt hd.kh) hd.K
def LenOk : What → Vec → Prop | .key .., _ => True | w, v => v.Len w.len
/-- An item that a process may hold or has used. -/
def CodeOk (h : VH) (R : Par) (n : Nat) (cs : List Common) (c : Nat) : Prop :=
  (c < 1024 → c % 32 < R.K ∧ (32 ≤ c → ∃ i I j x, h.Formed n i (.key I j x) ⟨[1], []⟩ ∧ c ∈ back I j)) ∧
  (1024 ≤ c → c - 1024 < R.nph cs)
noncomputable def vW (R : Par) (cs : List Common) (I : List Nat) (L : List (Sig.NP Int)) : What :=
  .v (stC R cs) I (withKits I (R.kits cs I) L)
def dC (k : Kind) (cs : List Common) : Vec := (cs.getD (if k = .keygen then 22 else 2) .nil).sum
def FirstP (R : Par) (e : Id → Vec) (len : Nat) (j : Id) (Q : List FP) : Prop := ∀ g, g < groups R.f len →
  FirstRound ptP R.f len R.S (R.hon R.S) (fun t i => (e i).p.getD t 0) g j (Q.getD g 0)
def FirstQ (R : Par) (e : Id → Vec) (len : Nat) (j : Id) (Q : List Fq) : Prop := ∀ g, g < groups R.f len →
  FirstRound ptQ R.f len R.S (R.hon R.S) (fun t i => (e i).q.getD t 0) g j (Q.getD g 0)
def Mu (h : VH) (k : Key) (M : Bytes) (μ : Y) : Prop := ∃ tr, look h.tbl k.pk = some tr ∧ look h.tbl (bytesOf tr ++ M) = some μ

abbrev MuE (_ : Env) := Mu
def srcOf (U : Setup) (P : Proc) : Option Party :=
  if (P.hd.kind ≠ .keygen ∧ P.i.val < 128) ∧ P.i ∈ (U.par P.hd).S then some P.p else none
def BatchOk (U : Setup) (hd : Head) : Prop :=
  hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 2 ≤ hd.kap ∧
    2 * ((U.com hd.desc).f + hd.kap - 1) + 1 ≤ hd.S.length ∧ (U.com hd.desc).T ≤ hd.w ∧ hd.w ≤ hd.S.length)
def HeadOk (U : Setup) (hd : Head) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ (U.com hd.desc).T ≤ hd.S.length ∧
  (hd.kind = .keygen → hd.S = (U.com hd.desc).parties) ∧ (hd.kind = .batch → BatchOk U hd) ∧
  (hd.kind = .reshare → hd.desc ≠ hd.newDesc)
structure Static (U : Setup) (s : World) (P : Proc) : Prop where
  head : HeadOk U P.hd
  lt : P.p.2.val < (U.com P.p.1).N
  hon : (U.com P.p.1).cor P.p.2 = false
  key : P.key = P.hd.kh
  role : (P.hd.kind = .keygen ∧ P.p.1 = P.hd.desc ∧ P.i = oldId P.p.2) ∨
    (P.hd.kind ≠ .keygen ∧ Loads s P.p P.hd P.name ∧ P.i = oldId P.p.2) ∨
    (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc ∧ P.i = newId P.p.2)
def AtRun (s : World) (n : Nat) (i : Id) (P : Proc) : Prop := ∃ (t : Nat) (ns : Id → Nat), s.procs[t]? = some P ∧ P.run = some (n, ns) ∧ P.i = i
def Solo (s : World) (n : Nat) (i : Id) (t : Nat) : Prop := (∃ Q, AtRun s n i Q) ∧
  ∀ (t' : Nat) Q ns, s.procs[t']? = some Q → Q.run = some (n, ns) → Q.i = i → t' = t
def AllBegun (U : Setup) (s : World) (n : Nat) (r : Rid) (cs : List Common) (I : List Nat) (M : Bytes) : Prop :=
  ∀ i ∈ (U.par r.hd).hon (U.par r.hd).S, .begun n i cs I M ∈ s.log

section
variable (U : Setup) (E : Env) (s : World) (h : VH)

def EntFact (n : Nat) (r : Rid) (i j : Id) (th : Th) (x : Vec) : Tn → Prop :=
  let R := U.par r.hd; let _E := E
  fun
  | .omega => h.Formed n i .seed x ∧ ∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ th.1 <+: cs
  | .Tz => (∃ v, h.Formed n i (tzW R th.1) v ∧ x = syms R.f v j) ∧
      ∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ th.1 <+: cs
  | .T => ∃ e Q v, h.All R n (tzW R th.1) e ∧ FirstQ R e 1536 i Q ∧ Q.length = groups R.f 1536 ∧
      h.Formed n i (.tee (tieC th.1)) v ∧ x = ⟨v.p, Q ++ v.q⟩
  | .load => ∃ v, h.Formed n i (ldW r.hd) v ∧ x = syms R.f v j
  | .loaded => ∃ e, h.All R n (ldW r.hd) e ∧ FirstP R e 2816 i x.p ∧ FirstQ R e (1536 * R.K) i x.q
  | .sign => ∀ I M ps, th.2 = some (I, M, ps) → .begun n i th.1 I M ∈ s.log
  | .wListed => ∀ I M ps, th.2 = some (I, M, ps) → h.Formed n i (.psi I M) x
  | .gv L => ∀ I M ps, th.2 = some (I, M, ps) → h.Formed n i (vW R th.1 I L) x
  | _ => True
def TagFact (t : PTag) : Prop := ∃ r, s.runs[t.n]? = some r ∧ EntFact U E s h t.n r t.i t.j t.th t.x t.nm

structure PhaseFact (n : Nat) (r : Rid) (i : Id) (cs : List Common) (φ : Phase) : Prop where
  begun : .begun n i cs φ.I φ.M ∈ s.log
  shape : Shape φ.I
  live : ∀ c ∈ φ.I, CodeOk h (U.par r.hd) n cs c
  mu : ∀ k, r.hd.kh = some k → MuE E h k φ.M φ.μ
  le : φ.cs.length ≤ 3
  s1 : φ.cs.length = 1 → h.Formed n i (.psi φ.I φ.M) φ.sent
  s2 : φ.cs.length = 2 → φ.picks.length = 2 * (nonces φ.I).length ∧ h.Formed n i (vW (U.par r.hd) cs φ.I φ.picks) φ.sent
  s3 : φ.cs.length = 3 → φ.picks.length = 2 * (nonces φ.I).length ∧ ∃ lam pos m L v, h.Formed n i (.gate φ.I lam pos m L) v

structure PostFact (n : Nat) (r : Rid) (P : Proc) (cs : List Common) : Prop where
  pass : ∃ c0, h.Passed n P.i c0 ∧ c0 <+: cs ∧ c0.length = (U.par r.hd).stop P.i ∧ (U.par r.hd).keeps P.i
  k23 : r.hd.kind = .keygen → cs.length = 23 → h.Formed n P.i .seed P.sent
  k24 : r.hd.kind = .keygen → cs.length = 24 → h.Formed n P.i (tzW (U.par r.hd) cs) P.sent
  tie : r.hd.kind = .keygen → 24 ≤ cs.length → TieOk (.tie (tieC cs))
  k25 : r.hd.kind = .keygen → cs.length = 25 → EntFact U E s h n r P.i P.i (cs, none) P.sent .T
  b16 : r.hd.kind = .batch → cs.length = (U.par r.hd).k + 7 → h.Formed n P.i (ldW r.hd) P.sent
  b17 : r.hd.kind = .batch → cs.length = (U.par r.hd).k + 8 → EntFact U E s h n r P.i P.i (cs, none) P.sent .loaded
  b18 : r.hd.kind = .batch → cs.length = (U.par r.hd).k + 9 → (P.st = stC (U.par r.hd) cs ∧ P.wh = whC (U.par r.hd) cs) ∧
    (∃ e, h.All (U.par r.hd) n (ldW r.hd) e ∧ LongP (U.par r.hd) e 2816 P.st ∧ LongQ (U.par r.hd) e (1536 * r.hd.K) P.wh) ∧
    ∀ c ∈ P.unused, CodeOk h (U.par r.hd) n cs c
  ph : ∀ φ ∈ P.phases, r.hd.kind = .batch ∧ cs.length = (U.par r.hd).k + 9 ∧ PhaseFact U E s h n r P.i cs φ ∧ ∀ a ∈ φ.I, a ∉ P.unused
  apart : ∀ (t t' : Nat) (φ φ' : Phase), P.phases[t]? = some φ → P.phases[t']? = some φ' → t ≠ t' → ∀ a ∈ φ.I, a ∉ φ'.I

structure ProcFact (t : Nat) (P : Proc) : Prop where
  st : Static U s P
  idle : P.run = none → P.cs = none
  nophase : P.cs = none → P.phases = []
  run : ∀ n ns, P.run = some (n, ns) → s.runs[n]? = some ⟨P.hd, P.name, ns⟩ ∧ Solo s n P.i t ∧ h.Joined n P.i (srcOf U P) ∧
    ∀ cs, P.cs = some cs → PostFact U E s h n ⟨P.hd, P.name, ns⟩ P cs

def FormFact (n : Nat) (i : Id) : What → Prop
  | .load .. => ∃ P cs, AtRun s n i P ∧ P.cs = some cs
  | .tz ρ d => ∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ 24 ≤ cs.length ∧ ρ = rhoC (U.par P.hd) cs ∧ d = (cs.getD 22 .nil).sum
  | .tee V => ∃ P cs, AtRun s n i P ∧ P.cs = some cs ∧ 25 ≤ cs.length ∧ V = tieC cs
  | .psi I M => ∃ r cs, s.runs[n]? = some r ∧ r.hd.kind = .batch ∧ AllBegun U s n r cs I M
  | _ => True
def DiskFact (m : Nat) (j : Id) (p : Party) (k : Key) (d : Vec) : Prop :=
  ∃ dk r cs, s.disk p = some dk ∧ dk.key = k ∧ s.runs[m]? = some r ∧ dk.name = .at r.hd r.name r.ns cs ∧ d = dC r.hd.kind cs ∧
    (∃ c0, h.Passed m j c0) ∧
    ((r.hd.kind = .keygen ∧ p.1 = r.hd.desc ∧ j = oldId p.2 ∧ ∃ e tt, h.All (U.par r.hd) m (.tz k.ρ d) e ∧
        LongQ (U.par r.hd) e 1536 tt ∧ k.t = moveT (E.xa k.ρ) tt (dOf d)) ∨
      (r.hd.kind = .reshare ∧ p.1 = r.hd.newDesc ∧ j = newId p.2 ∧ r.hd.kh = some k)) ∧
    ∃ n r', dk.name.root = some r' ∧ s.runs[n]? = some r' ∧ h.Root m n ∧ r'.hd.kind = .keygen ∧ ∃ i c, h.Passed n i c
def CallFact : VQ × VA → Prop
  | (.join n i _ _ src, _) => ∃ P, AtRun s n i P ∧ src = srcOf U P
  | (.form n i w, .vec v) => LenOk w v ∧ FormFact U s n i w
  | (.store m j p k d, _) => DiskFact U E s h m j p k d
  | (.reply n _ _, _) => n < s.runs.length
  | (.forge .., _) => False
  | (.guess .., _) => False
  | _ => True
def LogFact : Ev → Prop
  | .begun n i cs I M => ∃ P φ, AtRun s n i P ∧ P.cs = some cs ∧ φ ∈ P.phases ∧ φ.I = I ∧ φ.M = M
  | .wrote n p k => ∃ i d, h.Stored n i p k d
  | .approved .. => True
def spread : What → Prop | .load .. => True | .tz .. => True | _ => False

structure Core : Prop where
  pars : h.pars = s.runs.map fun r => U.par r.hd
  nodup : s.runs.Nodup
  heads : ∀ r ∈ s.runs, HeadOk U r.hd
  procs : ∀ (t : Nat) P, s.procs[t]? = some P → ProcFact U E s h t P
  tags : ∀ t ∈ s.tags, TagFact U E s h t
  calls : ∀ x ∈ h, CallFact U E s h x
  once : ∀ n i w v v', spread w → h.Formed n i w v → h.Formed n i w v' → v = v'
  log : ∀ e ∈ s.log, LogFact s h e
  disk : ∀ p dk, s.disk p = some dk → ∃ m j d, h.Stored m j p dk.key d
structure Cnt (cap : Caps) : Prop where
  kg : h.firsts .keygen = s.kgs
  bat : ∀ n, n ∈ h.firsts .batch ↔ n ∈ s.bats
  blk : h.blocks = s.blocks
  kg_le : s.kgs.length ≤ cap.kg
  blk_le : s.blocks ≤ cap.blk
def Inv (cap : Caps) : Prop := Core U E s h ∧ Cnt s h cap
end

structure Ext (h h' : VH) : Prop where
  mem : ∀ x ∈ h, x ∈ h'
  pars : h.pars <+: h'.pars
  tbl : ∀ x y, look h.tbl x = some y → look h'.tbl x = some y
structure PLe (P P' : Proc) : Prop where
  p : P'.p = P.p
  hd : P'.hd = P.hd
  name : P'.name = P.name
  i : P'.i = P.i
  run : ∀ x, P.run = some x → P'.run = some x
  cs : ∀ c, P.cs = some c → ∃ c', P'.cs = some c' ∧ c <+: c' ∧ (P.phases ≠ [] → c' = c)
  ph : ∀ φ ∈ P.phases, ∃ φ' ∈ P'.phases, φ'.I = φ.I ∧ φ'.M = φ.M ∧ φ.cs.length ≤ φ'.cs.length
structure Grow (s : World) (h : VH) (s' : World) (h' : VH) : Prop where
  ext : Ext h h'
  runs : s.runs <+: s'.runs
  log : ∀ e ∈ s.log, e ∈ s'.log
  disk : ∀ p d, s.disk p = some d → s'.disk p = some d
  procs : ∀ (t : Nat) P, s.procs[t]? = some P → ∃ P', s'.procs[t]? = some P' ∧ PLe P P'
  fresh : ∀ (t : Nat) Q' n ns, s'.procs[t]? = some Q' → Q'.run = some (n, ns) →
    (∃ Q, s.procs[t]? = some Q ∧ Q.run = some (n, ns) ∧ Q.i = Q'.i) ∨ ¬ ∃ R, AtRun s n Q'.i R

end E2E.PA
