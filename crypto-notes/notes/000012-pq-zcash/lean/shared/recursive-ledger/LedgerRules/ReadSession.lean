/-! The read session as a program. Servers are any functions of (pass number, need).
    Not modelled: pads, counts, pointers (Look and own row are one need), prefetch, the clock, Disc's inside. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ReadSession
/-- n note, t height, e epoch, x evidence (path, row, block hash) -/
inductive Fact (N B X : Type) | found (n : N) (t : Nat) (x : X) | cred (n : N) (t : Nat) (x : X) | own (n : N) (t : Nat) (y : B) (x : X)
  | row (n : N) (e : Nat) (x : X) | mem (n : N) (e : Nat) (x : X) | miss (n : N) (e : Nat)
inductive Need (N : Type) | disc (lo e : Nat) | spend (n : N) (e : Nat) | leaf (n : N) (t : Nat) | file (n : N) (e : Nat)
/-- switches for tests: each changes one rule of the session -/
structure Mu where (noMemberDebt noFall keepMiss dropFound strictLoad : Bool := false)
/-- what the wallet knows from keys and headers: b blocks, files out, the checks, the change that a body names -/
structure Env (N B X : Type) where
  (E b fork : Nat)     -- fork: blocks shared with the chain of the last session
  out : Nat → Bool
  ok : Fact N B X → Bool
  chg : B → List N
  beta : Bool := false
  pad : Nat := 1
  mu : Mu := {}
structure Srv (N B X : Type) where
  void : Nat → Bool
  ans : Nat → Need N → List (Fact N B X)
structure St (N B X : Type) where
  F : List (Fact N B X) := []
  (a dc : Nat := 0)     -- cursors: the history slot's (epoch), Disc's (height)
  τ : Nat := 0
  (bad stop : Bool := false)
variable {N B X : Type} [DecidableEq N] (v : Env N B X) (S : Srv N B X)
section
variable (F : List (Fact N B X))
def founds := F.filterMap fun | .found n t _ => some (n, t) | _ => none
def creds := F.filterMap fun | .cred n t _ => some (n, t) | _ => none
def owns := F.filterMap fun | .own n t y _ => some (n, t, y) | _ => none
def rows := F.filterMap fun | .row n e _ => some (n, e) | _ => none
def mems := F.filterMap fun | .mem n e _ => some (n, e) | _ => none
def misses := F.filterMap fun | .miss n e => some (n, e) | _ => none
/-- spent: an own row, and all the change it names is credited -/
def marked (n : N) : Bool := (owns F).any fun y => y.1 = n ∧ ∀ c ∈ v.chg y.2.2, (c, y.2.1) ∈ creds F
def pend (e : Nat) := (creds F).eraseDups.filter fun y => y.2 / v.E ≤ e ∧ marked v F y.1 = false ∧ (y.1, e) ∉ rows F
def owed (e : Nat) := (founds F ++ (owns F).flatMap fun y => (v.chg y.2.2).map (·, y.2.1)).eraseDups.filter fun y => y.2 / v.E = e ∧ y ∉ creds F
def look (e : Nat) : List (Need N) := ((pend v F e).filter fun y => (∀ z ∈ owns F, z.1 ≠ y.1) ∧
  (v.beta = true → v.out e = true → (y.1, e) ∈ mems F) ∧ (v.mu.keepMiss = true → (y.1, e) ∉ misses F)).map (.spend ·.1 e)
def get (e : Nat) : List (Need N) := (owed v F e).map fun y => .leaf y.1 y.2
def test (e : Nat) : List (Need N) := if v.out e then ((pend v F e).filter fun y => (y.1, e) ∉ mems F).map (.file ·.1 e) else []
end
def fits : Need N → Fact N B X → Bool
  | .disc lo e, .found _ t _ => lo ≤ t ∧ t / v.E = e | .spend n e, .own m t _ _ => m = n ∧ t / v.E = e | .leaf n t, .cred m u _ => m = n ∧ u = t
  | .file n e, .row m j _ | .file n e, .mem m j _ => m = n ∧ j = e | _, _ => false
def Need.must : Need N → Bool | .leaf .. | .file .. => true | _ => false
/-- a hit on a non-member whose row lacks the word is no failure -/
def Need.lax (F : List (Fact N B X)) : Need N → Bool | .spend n e => (n, e) ∉ mems F | _ => false
def took (τ : Nat) (q : Need N) := (S.ans τ q).filter fun f => fits v q f && v.ok f
/-- one pass: a void ends the session; what passes its check is kept -/
def pass (qs : List (Fact N B X) → List (Need N)) (s : St N B X) : St N B X :=
  if s.stop || S.void s.τ then { s with stop := true } else
  { s with
    τ := s.τ + 1
    F := (qs s.F).flatMap (fun q => took v S s.τ q ++ match q with
      | .spend n e => if v.mu.keepMiss && (S.ans s.τ q).isEmpty then [.miss n e] else [] | _ => []) ++ s.F
    bad := s.bad || (qs s.F).any fun q => (!q.lax s.F && (S.ans s.τ q).any fun f => !(fits v q f && v.ok f)) || (q.must && (S.ans s.τ q).isEmpty) }
def turn (e : Nat) (s : St N B X) := pass v S (test v · e) (pass v S (get v · e) (pass v S (look v · e) s))
/-- k turns done; after a failure of this session no turn past the pads -/
def loop (e : Nat) : Nat → Nat → St N B X → St N B X
  | 0, _, s => s
  | f+1, k, s => let r := turn v S e s
    if r.F.length = s.F.length ∨ (r.bad = true ∧ v.pad ≤ k + 1) then r else loop e f (k+1) r
def debt (s : St N B X) (e : Nat) : Bool := (pend v s.F e).any (fun y => !(v.mu.noMemberDebt && decide ((y.1, e) ∈ mems s.F))) ||
  !(owed v s.F e).isEmpty || !v.out e || s.dc < (e + 1) * v.E
def disc (e : Nat) (s : St N B X) : St N B X := if s.dc < (e + 1) * v.E then
  let r := pass v S (fun _ => [.disc s.dc e]) s
  if e * v.E ≤ s.dc ∧ r.stop = false ∧ ∀ f ∈ S.ans s.τ (.disc s.dc e), (fits v (.disc s.dc e) f && v.ok f) = true then
    { r with dc := max s.dc (min ((e + 1) * v.E) v.b) } else r else s
def unit (s : St N B X) (e : Nat) : St N B X :=
  let r := loop v S e (2 * v.E + 2) 0 (disc v S e s)
  let r := if v.mu.dropFound then { r with F := r.F.filter fun | .found .. => false | _ => true } else r
  if r.a = e ∧ debt v r e = false ∧ r.bad = false then { r with a := e + 1 } else r
def fall (s : St N B X) : St N B X := if v.mu.noFall then s else { s with a := ((List.range s.a).find? (debt v s)).getD s.a }
/-- facts fall with their headers; an own row falls with its note -/
def load (s : St N B X) : St N B X :=
  let G := s.F.filter fun f => v.ok f || (v.mu.keepMiss && f matches .miss ..)
  let G := G.filter fun | .own n .. => (creds G).any (·.1 = n) | _ => true
  fall v { F := G, a := s.a, dc := min s.dc v.fork, bad := v.mu.strictLoad && !((owns G).all (marked v G ·.1) && (mems G).all (marked v G ·.1)) }
def units (a : Nat) (s : St N B X) := (List.range' a ((v.b - 1) / v.E + 1 - a)).foldl (unit v S) s
def session (s : St N B X) := let r := load v s; fall v (units v S r.a r)
/-- a late note, handed over with its evidence, runs alone from its first epoch -/
def lone (n : N) (t : Nat) (x : X) (s : St N B X) :=
  let r := load v s; fall v (units v S (t / v.E) (if v.ok (.found n t x) then { r with F := .found n t x :: r.F } else r))
/-- a send reads files for credited inputs (here out = the turn), keeps rows and members, moves no cursor up -/
def send (ns : List (N × Nat)) (s : St N B X) :=
  fall v (pass v S (fun F => (ns.filter fun y => v.out y.2 && (creds F).any (·.1 = y.1)).map fun y => .file y.1 y.2) (load v s))
/-- an input passes at index x: credited, a row in each file below x, no hit from x on -/
def gate (z : St N B X) (x : Nat) (n : N) (t : Nat) : Bool := (n, t) ∈ creds z.F ∧ (z.stop = false ∧ S.void z.τ = false) ∧ (∀ y ∈ owns z.F, y.1 ≠ n) ∧
  ∀ e < (v.b - 1) / v.E + 1, t / v.E ≤ e → if e < x then (n, e) ∈ rows z.F else S.ans z.τ (.spend n e) = []

/-- the chain to b, as it bears on the wallet: receipts, those that Disc lists (the rest come late), leaves, spends -/
structure World (N B : Type) where
  (Rc Rd Lf : N → Nat → Prop)
  Sp : N → Nat → B → Prop
variable (w : World N B)
def World.In (n : N) (e : Nat) : Prop := ∃ t y, w.Sp n t y ∧ t / v.E = e
def World.Tr : Fact N B X → Prop
  | .found n t _ => w.Rc n t | .cred n t _ => w.Lf n t | .own n t y _ => w.Sp n t y
  | .row n e _ => ¬ w.In v n e | .mem n e _ => w.In v n e | .miss .. => False
inductive Scan (R : N → Nat → Prop) : N → Nat → Prop
  | root {n t} : R n t → Scan R n t
  | chg {p u t y n} : Scan R p u → w.Sp p t y → n ∈ v.chg y → Scan R n t
/-- the recursive design's ledger facts -/
structure World.Ok : Prop where
  pos : 0 < v.E
  rc : ∀ {n t}, w.Rc n t → w.Lf n t
  rd : ∀ {n t}, w.Rd n t → w.Rc n t
  chg : ∀ {p t y n}, w.Sp p t y → n ∈ v.chg y → w.Lf n t
  lt : ∀ {n t}, w.Lf n t → t < v.b
  sp : ∀ {n t y u}, w.Sp n t y → w.Lf n u → u < t ∧ t < v.b
  once : ∀ {n t y t' y' u}, w.Lf n u → w.Sp n t y → w.Sp n t' y' → t = t' ∧ y = y'
  out : ∀ {e}, v.out e = true → (e + 1) * v.E ≤ v.b
def Srv.Disc : Prop := ∀ τ n t lo, w.Rd n t → lo ≤ t → ∃ x, .found n t x ∈ S.ans τ (.disc lo (t / v.E))
structure Srv.True : Prop where
  void : ∀ τ, S.void τ = false
  good : ∀ τ q, ∀ f ∈ S.ans τ q, (fits v q f = true ∧ v.ok f = true ∧ w.Tr v f) ∨
    (v.ok f = false ∧ ∃ n e, q = .spend n e ∧ ¬ w.In v n e)     -- a false print
  disc : S.Disc v w
  only : ∀ τ q n t x, .found n t x ∈ S.ans τ q → w.Rd n t
  spend : ∀ τ n e, w.In v n e → S.ans τ (.spend n e) ≠ []
  leaf : ∀ τ n t, w.Lf n t → S.ans τ (.leaf n t) ≠ []
  file : ∀ τ n e u, w.Lf n u → v.out e = true → S.ans τ (.file n e) ≠ []
end LedgerRules.ReadSession
