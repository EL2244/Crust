import Model.Vault
namespace E2E
open Lean.Grind MM Fields Classical Skel
open MM.Share (sym groups)
attribute [local instance] Semiring.natCast Ring.intCast

/-- A committee: the least number T of parties of a run, N, the order number, its corrupt parties, the number t of approvals,
and the overlap b. -/
structure Cmt where
  T : Nat
  N : Nat
  order : Nat
  cor : Fin 128 → Bool
  t : Nat
  b : Nat
def Cmt.f (c : Cmt) : Nat := (c.T - 1) / 2
/-- The holders, of w, that bind a request, and those in which two such sets meet. -/
def Cmt.need (c : Cmt) (w : Nat) : Nat := max (max c.t c.T) ((w + c.b + 1) / 2)
def Cmt.gap (c : Cmt) (w : Nat) : Nat := 2 * c.need w - w
/-- Index i + 1 is a corrupt party. -/
def Cmt.bad (c : Cmt) (i : Fin 128) : Bool := decide (i.val < c.N) && c.cor i
def Cmt.parties (c : Cmt) : List (Fin 128) := (List.finRange 128).filter (·.val < c.N)
/-- All descriptions that honest parties take, by number, each within its bound. -/
structure Setup where
  com : Nat → Cmt
  fit : ∀ d, 3 ≤ (com d).T ∧ (com d).T ≤ (com d).N ∧ (com d).N ≤ 128 ∧ ((com d).parties.filter (com d).cor).length ≤ (com d).f
  fit2 : ∀ d, (com d).f + 1 ≤ (com d).t ∧ (com d).t ≤ (com d).N ∧ (com d).f + 1 ≤ (com d).b ∧ (com d).b ≤ max (com d).t (com d).T
/-- Caps on run identifiers, on key generations that pass the commit point, and on blocks of batches that pass it. -/
structure Caps where
  run : Nat
  kg : Nat
  blk : Nat

/-- The parts of a task beside the name of the sharing. -/
structure Head where
  kind : Kind
  K : Nat
  desc : Nat
  S : List (Fin 128)
  newDesc : Nat
  kh : Option Key
  /-- the packing factor (0 for a plain batch) and the number of holders of a packed batch (specs/moulin-packed.md, section 1) -/
  kap : Nat := 0
  w : Nat := 0
/-- The holders: all of S, or its w least parties in a packed batch. -/
def Head.W (hd : Head) : List (Fin 128) := if hd.kind = .batch ∧ hd.kap ≠ 0 then hd.S.take hd.w else hd.S
/-- The name of a sharing: the transcript hash at which it was stored, as a term. -/
inductive Name
  | nil
  | at (hd : Head) (old : Name) (ns : Id → Nat) (cs : List Common)
structure Rid where
  hd : Head
  name : Name
  ns : Id → Nat
/-- The public parts of a stored share. link j: the stored pairwise key toward j is the true one. -/
structure Disk where
  name : Name
  old : Name
  key : Key
  link : Id → Bool
structure Appr where
  name : Name
  M : Bytes
  set : Option (List (Fin 128))
/-- An approval of a key generation (name nil) or of a resharing. A new party reads the old description and the key in it. -/
structure RAppr where
  name : Name
  old : Nat
  new : Nat
  key : Option Key
structure Report where
  desc : Nat
  name : Name
  key : Key
  old : Name

/-- The th of a tag after the commit point: the common parts of the run, and of a phase with its I and M'. -/
abbrev Th := List Common × Option (List Nat × Bytes × List Common)
structure PTag where
  n : Nat
  nm : Tn
  i : Id
  j : Id
  th : Th
  x : Vec
/-- A process. The nonces of a run are labels that the adversary picks, and a place of a run takes one process (Taken). -/
structure Proc where
  p : Party
  hd : Head
  name : Name
  i : Id
  key : Option Key
  run : Option (Nat × (Id → Nat)) := none
  link : Id → Bool := fun _ => false
  dead : Bool := false
  /-- the common parts from round 2 on, once it keeps only outputs -/
  cs : Option (List Common) := none
  sent : Vec := .nil
  st : List FP := []
  wh : List Fq := []
inductive Ev
  | approved (p : Party) (a : Appr)
  /-- p wrote a share of the key k in run n -/
  | wrote (n : Nat) (p : Party) (k : Key)
structure World where
  disk : Party → Option Disk := fun _ => none
  mark : Party → Bool := fun _ => false
  okRun : List (Party × RAppr) := []
  appr : List (Party × Appr) := []
  /-- Hash(holds; report), which the adversary may fix, at any number of values -/
  holds : List (Report × Bytes) := []
  procs : List Proc := []
  runs : List Rid := []
  tags : List PTag := []
  /-- the key generations and batches that have passed the commit point at some honest party, and the blocks of these batches -/
  kgs : List Nat := []
  bats : List Nat := []
  blocks : Nat := 0
  log : List Ev := []
  /-- the entries of phases: run, place, form and value -/
  said : List (Nat × Id × What × Vec) := []

/-- A step of a phase. e is a list of entries; the step changes no process and may be repeated. -/
inductive Say
  | psi (I : List Nat) (M : Bytes)
  | v (I : List Nat) (M : Bytes) (e : Id → Vec)
  | row (I : List Nat) (e : Id → Vec)
  | shut (I : List Nat) (x : Shut)
  | key (I : List Nat) (g : Nat) (x : List FP)
  | chk (I : List Nat) (j : Nat) (ys : List FP)
/-- The adversary's commands: H, the operators and applications, and the coordinator and network. -/
inductive Cmd
  | hash (x : Bytes)
  | okRun (p : Party) (a : RAppr)
  | approve (p : Party) (a : Appr)
  | withdraw (p : Party) (a : Appr)
  | holds (r : Report) (b : Bytes)
  | task (p : Party) (hd : Head) (name : Name)
  /-- the reply to round 1: the nonces, whether each ciphertext is the partner's own, and the streams toward corrupt parties -/
  | first (h : Nat) (ns : Id → Nat) (intact : Id → Bool) (known : Strm)
  | reply (h : Nat) (x : Reply)
  | fin (h : Nat)
  /-- the message of round 2 of place i in the run (hd, name, ns) under the keys link and known; no process is needed -/
  | peek (hd : Head) (name : Name) (ns : Id → Nat) (i : Id) (link : Id → Bool) (known : Strm)
  | say (h : Nat) (x : Say)
  /-- a reply that no reader takes, a crash, or a deadline -/
  | drop (h : Nat)
inductive Ans
  | y (y : Y)
  | out (o : RunOut)
  | nonce (h : Nat)
  | report (r : Report)

def oldId (i : Fin 128) : Id := ⟨i.val, by omega⟩
def newId (i : Fin 128) : Id := ⟨128 + i.val, by omega⟩
/-- It takes T, f, the list of parties, its index, ρ and t for all later steps from what it holds, never from the task. -/
def Setup.par (U : Setup) (hd : Head) : Par where
  kind := hd.kind
  K := hd.K
  f := (U.com hd.desc).f
  f' := (U.com hd.newDesc).f
  S := hd.W.map oldId
  N := if hd.kind = .reshare then (U.com hd.newDesc).parties.map newId else (hd.S.drop hd.W.length).map oldId
  kap := hd.kap
  C j := if h : j.val < 128 then (U.com hd.desc).bad ⟨j.val, h⟩ else (U.com hd.newDesc).bad ⟨j.val - 128, by omega⟩

/-- The sizes of a task: T and t parties or more, and in a batch as many holders. -/
def Sizes (c : Cmt) (hd : Head) : Prop := c.T ≤ hd.S.length ∧ c.t ≤ hd.S.length ∧ (hd.kind = .batch → c.T ≤ hd.W.length ∧ c.t ≤ hd.W.length)
/-- The tests of a batch on the stored share (specs/moulin-majority.md, section 2, item 3). -/
def Loads (s : World) (p : Party) (hd : Head) (name : Name) : Prop :=
  p.1 = hd.desc ∧ p.2 ∈ hd.S ∧ ∃ d, s.disk p = some d ∧ d.name = name ∧ hd.kh = some d.key
/-- The approval a admits the run at p (items 2 and 4). -/
def Grants (p : Party) (hd : Head) (name : Name) (a : RAppr) : Prop :=
  if hd.kind = .keygen then a.name = .nil ∧ a.new = hd.desc
  else a.name = name ∧ a.new = hd.newDesc ∧ (p.1 = hd.newDesc → a.old = hd.desc ∧ a.key = hd.kh ∧ hd.kh.isSome)
/-- Admit (specs/moulin-majority.md, section 2), apart from the approval. Left out: plain batches (kap = 0), the key file that a new party tests, and rule 3 of
section 11. -/
def Admit (U : Setup) (s : World) (p : Party) (hd : Head) (name : Name) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ Sizes (U.com hd.desc) hd ∧
  match hd.kind with
  | .keygen => p.1 = hd.desc ∧ hd.S = (U.com hd.desc).parties ∧ s.disk p = none ∧ hd.K = 0 ∧ name = .nil ∧ hd.kh = none
  | .batch => Loads s p hd name ∧ hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 1 ≤ hd.kap ∧
      2 * ((U.com hd.desc).f + hd.kap - 1) + 1 ≤ hd.S.length ∧ (U.com hd.desc).T ≤ hd.w ∧ hd.w ≤ hd.S.length)
  | .reshare => hd.K = 0 ∧ (U.com hd.desc).order < (U.com hd.newDesc).order ∧
      (Loads s p hd name ∨ (p.1 = hd.newDesc ∧ s.disk p = none))

/-- specs/moulin-majority-bytes.md, section 3: the symbols of an entry for j. -/
def syms (f : Nat) (v : Vec) (j : Id) : Vec :=
  ⟨tab (groups f v.p.length) fun g => sym f v.p.length (v.p.getD · 0) g (ptP j),
   tab (groups f v.q.length) fun g => sym f v.q.length (v.q.getD · 0) g (ptQ j)⟩
noncomputable def coefs {F : Type} [Field F] (pt : Id → F) (f : Nat) (G : List Id) (y : Id → F) : Nat → F :=
  if h : ∃ c : Nat → F, ∀ j ∈ G, y j = MM.lsum (List.range (f + 1)) fun r => c r * pt j ^ r then choose h else fun _ => 0
/-- specs/moulin-majority-bytes.md, section 4.5: The values are the coefficients of the fitted polynomials, the constant first and group after group, cut to n. -/
noncomputable def readLong {F : Type} [Field F] (pt : Id → F) (f : Nat) (G : List Id) (e : Id → List F) (n : Nat) : List F :=
  tab n fun t => coefs pt f G (fun j => (e j).getD (t / (f + 1)) 0) (t % (f + 1))
def FitV (f : Nat) (G : List Id) (e : Id → Vec) (len : Nat × Nat) : Prop :=
  FitAll ptP f G (fun j => (e j).p) 0 len.1 ∧ FitAll ptQ f G (fun j => (e j).q) 0 len.2
def valV (G : List Id) (e : Id → Vec) (len : Nat × Nat) : Vec :=
  ⟨tab len.1 (valAt ptP G fun j => (e j).p), tab len.2 (valAt ptQ G fun j => (e j).q)⟩

/-- Place i of run n in a round among G at the transcript hash th. -/
structure At where
  n : Nat
  i : Id
  G : List Id
  f : Nat
  C : Id → Bool
  link : Id → Bool
  th : Th
inductive Verdict | drop | complain (j : Id) | ok (e : Id → Vec)
namespace At
variable (a : At)
def mkTags (nm : Tn) (x : Id → Vec) : List PTag :=
  (a.G.filter fun j => j ≠ a.i ∧ a.link j).map fun j => ⟨a.n, nm, a.i, j, a.th, x j⟩
/-- Form and Own (pre), then Auth on the entries e, then Fit. -/
noncomputable def judge (tags : List PTag) (nm : Tn) (pre : Prop) (ok : Id → Bool) (e : Id → Vec) (len : Nat × Nat) : Verdict :=
  if ¬ pre then .drop else
  match a.G.filter fun j => j ≠ a.i ∧ ¬ (ok j = true ∧ (a.C j = true ∨ (a.link j = true ∧ ⟨a.n, nm, j, a.i, a.th, e j⟩ ∈ tags))) with
  | j :: _ => .complain j
  | [] => if FitV a.f a.G e len then .ok e else .drop
/-- The reply to an Echo with entries of the lengths len. wd is the test of the Word. -/
noncomputable def echo (tags : List PTag) (nm : Tn) (sent : Vec) (len : Nat × Nat) (wd : Word → Prop) (x : Reply) : Verdict :=
  a.judge tags nm (x.com.sum.Len (0, 0) ∧ wd x.com.word ∧ (∀ j ∈ a.G, (x.com.ents j).Len len) ∧ x.com.ents a.i = sent)
    x.prv.ok x.com.ents len
/-- The reply to a Spread: Party j takes its own share of Q(j) from its memory, never from the reply. -/
noncomputable def spread (tags : List PTag) (nm : Tn) (sent : Vec) (x : Reply) : Verdict :=
  let len := (groups a.f sent.p.length, groups a.f sent.q.length)
  a.judge tags nm (x.com.sum.Len (0, 0) ∧ x.com.word = .none ∧ ∀ j ∈ a.G, j ≠ a.i → (x.prv.sym j).Len len) x.prv.ok
    (fun j => if j = a.i then syms a.f sent a.i else x.prv.sym j) len
end At

/-- ρ = (∑_{i<12} sd_i P^i) mod 2^256. -/
def rhoOf (sd : List FP) : Rho := ⟨Sig.sumTo 12 (fun i => (sd.getD i 0).val * 16291530649 ^ i) % 2 ^ 256, Nat.mod_lt _ (by decide)⟩
def TieOk : Word → Prop
  | .tie V => V.length = 86 ∧ ∀ r ∈ V, r.length = 2816 ∧ ∀ x ∈ r, -8 ≤ x ∧ x ≤ 7
  | _ => False
def tieOf : Word → List (List Int) | .tie V => V | _ => []
/-- The key test and Tie, on the values o beside the symbols and the Sum d of round 24. -/
def KeyTie (o d : Vec) (V : List (List Int)) : Prop :=
  o.p.getD 0 0 = 1 ∧ o.p.getD 1 0 = 1 ∧ ∀ l, l < 86 →
    ((cenP (o.p.getD (2 + l) 0 - d.p.getD (2816 + l) 0) : Int) : Fq) - rowV V (fun n => ((cenP (d.p.getD n 0) : Int) : Fq)) l
      = o.q.getD l 0 + rowV V (d.q.getD · 0) l + d.q.getD (2816 + l) 0
/-- The Word of round 7 is w^pub. -/
def wpub (_ : Mat) (_ : Par) (cs : List Common) (a m : Nat) : Fq :=
  match (cs.getD 5 .nil).word with | .wrnd w => w.getD (1536 * a + m) 0 | _ => 0
/-- The commitment of nonce a, from the opened list wh. -/
noncomputable def wFull (A : Mat) (R : Par) (cs : List Common) (wh : List Fq) (a m : Nat) : Fq := wh.getD (1536 * a + m) 0 + wpub A R cs a m
/-- The kits that are not empty, and those of the phase with the items I: one for each place. -/
noncomputable def Par.valid (R : Par) (cs : List Common) : List Nat := (List.range R.T).filter fun t => (R.cand cs t).isSome
noncomputable def Par.kits (R : Par) (cs : List Common) (I : List Nat) : List Nat :=
  ((R.valid cs).drop (3 * phNo I)).take (nonces I).length
/-- The phase numbers of a batch that is ready. -/
noncomputable def Par.nph (R : Par) (cs : List Common) : Nat := min nPh ((R.valid cs).length / 3)
noncomputable def Par.codes (R : Par) (cs : List Common) : List Nat := List.range R.K ++ tab (R.nph cs) (1024 + ·)
/-- The challenges of a phase by number, if each place has a pair. -/
noncomputable def picksOf (E : Env) (A : Mat) (R : Par) (cs : List Common) (wh : List Fq) (μ : Y) (ψ : List FP) (I : List Nat) :
    Prog Bytes Y (Option (List (Sig.NP Int))) :=
  (pickSeed E A μ ψ (((nonces I).map (wFull A R cs wh)).zipIdx)).map fun o => (o.mapM id).map flatP
def withKits (I ts : List Nat) (c : List (Sig.NP Int)) : List (Nat × Nat × Sig.NP Int) :=
  c.zipIdx.map fun x => ((nonces I).getD (x.2 / 2) 0, 2 * ts.getD (x.2 / 2) 0 + x.2 % 2, x.1)
/-- The sides of the kits ts. -/
def sides (ts : List Nat) : List Nat := ts.flatMap fun t => [2 * t, 2 * t + 1]
def Par.partySlot (R : Par) (i : Id) : PartySlot := ⟨R.f, R.S, i⟩
/-- The sides of a phase with the values that the entries e open. -/
noncomputable def Par.opens (R : Par) (cs : List Common) (I : List Nat) (e : Id → Vec) : List (Nat × FP) :=
  (sides (R.kits cs I)).zip (valV R.S e (2 * (nonces I).length, 0)).p
def What.isV (I : List Nat) (w : What) : Prop := ∃ st L, w = .v st I L
/-- The rules on earlier entries F (place, form, value) of the run: items are fresh or reclaimed; the challenges stand; a string
under a key has true arguments. -/
def Fresh (F : Id → What → Vec → Prop) (I : List Nat) (M : Bytes) : Prop :=
  (∀ j I' M' v, F j (.psi I' M') v → (I' = I ∧ M' = M) ∨ ∀ c ∈ I, c ∉ I') ∧
  ∀ c ∈ I.dropLast, 32 ≤ c → ∃ j I' g x, F j (.key I' g x) ⟨[1], []⟩ ∧ c ∈ back I' g
def Tested (F : Id → What → Vec → Prop) (I : List Nat) : Prop := ∃ j st L v, F j (.v st I L) v
def ShutOk (F : Id → What → Vec → Prop) (i : Id) (I : List Nat) : Shut → Prop
  | .encResp g c => ∃ st L v a t, F i (.v st I L) v ∧ L[g]? = some (a, t, c)
  | .part G L j => G.W.length ≤ 128 ∧ 0 < j ∧ j < (nonces I).length ∧ ∃ v, F i (.row G I L) v
/-- The items that are reclaimed at a process with the phases of the items used and the items unused. -/
def returns (used unused I : List Nat) (j : Nat) : List Nat := unused ++ (back I j).filter fun c => c ∉ used ∧ c ∉ unused

end E2E
