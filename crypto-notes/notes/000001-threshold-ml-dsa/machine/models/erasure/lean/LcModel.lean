set_option linter.unusedSectionVars false
namespace Lc

/-- Update of a two-argument function at one point. -/
def up2 {A B X : Type} [DecidableEq A] [DecidableEq B] (g : A → B → X) (a : A) (b : B) (v : X) : A → B → X :=
  fun a' b' => if a' = a ∧ b' = b then v else g a' b'

/-- Committees and runs. src r = none for a key generation. -/
structure Setting (H D K R : Type) where
  mem : D → List H
  T : D → Nat
  f : D → Nat
  ord : D → Nat
  tgt : R → D
  key : R → K
  src : R → Option R
  fit : D → Bool
  prot : K → Bool

/-- Premises on the setting. rule1 is one sentence of the operators' rule 1 in specs/moulin-majority.md, section 11: "A description is the target of key
generation or of resharings of one key, never of both, also if its runs fail." f < T covers majority
Moulin (f = (T-1)/2) and helped Moulin (f ≤ T-1). protKG: a protected key is born in a fit committee.
Unfit committees and keys of the adversary's own may occur anywhere else. -/
structure Setting.WF0 {H D K R : Type} (S : Setting H D K R) : Prop where
  nodup : ∀ c, (S.mem c).Nodup
  fT : ∀ c, S.f c < S.T c
  TN : ∀ c, S.T c ≤ (S.mem c).length
  keySrc : ∀ r q, S.src r = some q → S.key r = S.key q
  protKG : ∀ r, S.src r = none → S.prot (S.key r) = true → S.fit (S.tgt r) = true

/-- The premises with the sentence of rule 1 on one key per description. -/
structure Setting.WF {H D K R : Type} (S : Setting H D K R) : Prop extends S.WF0 where
  rule1 : ∀ r r', S.tgt r = S.tgt r' → S.src r ≠ none → S.src r' ≠ none ∧ S.key r' = S.key r

/-- Readings and mutations. The primary reading is Opts.Primary below. -/
structure Opts where
  clearRes : Bool
  gEnd : Bool
  rEnd : Bool
  dmgOn : Bool
  anyOld : Bool
  timer : Bool
  lose : Bool
  atomic : Bool
  noMark : Bool
  shareFirst : Bool
  cntFile : Bool
  always : Bool
  recGo : Bool
  noRetest : Bool
  lazy : Bool
  weakFile : Bool

def Opts.Primary (o : Opts) : Prop :=
  o.clearRes = true ∧ (o.lose = false ∨ (o.gEnd = true ∧ o.rEnd = true)) ∧ o.noMark = false ∧ o.shareFirst = false ∧
    o.cntFile = false ∧ o.weakFile = false ∧ o.recGo = false ∧ o.anyOld = false ∧ o.lazy = false ∧ o.timer = false

def Opts.Basic (o : Opts) : Prop :=
  o.always = true ∧ o.noMark = false ∧ o.noRetest = false ∧ o.shareFirst = false ∧ o.lazy = false ∧
    o.dmgOn = false ∧ o.timer = false ∧ o.weakFile = false

structure St (H D K R : Type) where
  keys : H → D → Bool
  share : H → D → Option R
  dmg : H → D → Bool
  res : H → D → Option R
  recd : H → D → Option K
  mark : H → D → Option R
  file : H → R → Bool
  batch : H → D → Option R
  rpc : H → D → Nat
  rf : H → D → Option R
  gpc : H → D → Nat
  nal : H → R → Bool
  apN : H → R → Bool
  oal : H → R → Bool
  apO : H → R → Bool
  npc : H → R → Nat
  opc : H → R → Nat
  lost : H → R → Bool
  erased : H → D → Bool
  adv : H → D → Bool
  cap : H → D → Bool
  cnt : H → D → Bool
  made : R → Bool
  kf : R → Bool
  gu : D → Bool

inductive Act (H D K R : Type) where
  | apprKG (h : H) (r : R) | apprNew (h : H) (r q : R) | apprOld (h : H) (r q : R)
  | admitN (h : H) (r : R) | admitO (h : H) (r q : R)
  | echoN (h : H) (r : R) | echoO (h : H) (r q : R) | deal (h : H) (r q : R) (W : List H)
  | store (h : H) (r : R) (W : List H) | cut (h : H) (r : R) (W : List H)
  | echoS (h : H) (r : R) | mark (h : H) (r : R) | report (h : H) (r : R)
  | reportOnly (h : H) (r : R) | make (r : R) (W : List H) | heal (h : H) (c : D) | revert (h : H) (c : D) | timer (h : H) (r : R)
  | admitB (h : H) (q : R) | sign (r : R) (W : List H) | getFile (h : H) (r : R)
  | ret1 (h : H) (c : D) (r : R) | ret2 (h : H) (c : D) (r : R) | ret3 (h : H) (c : D) (r : R)
  | ret4 (h : H) (c : D) (r : R) | endOnly (h : H) (c : D) (r : R)
  | giveUp (c : D) | gA (h : H) (c : D) | gB (h : H) (c : D) | gC (h : H) (c : D)
  | crash (h : H) | damage (h : H) (c : D) | lose (h : H) (c : D) | loseKey (h : H) (c : D)
  | corrupt (h : H) (c : D) (b1 b2 : Bool)

variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable (S : Setting H D K R) (o : Opts)

/-- The old description of a resharing. -/
def sd (r : R) : Option D := match S.src r with | some q => some (S.tgt q) | none => none

def isRS (c : D) : Prop := ∃ r, S.tgt r = c ∧ S.src r ≠ none

/-- A stored key file of key k has an order above that of c. -/
def below (s : St H D K R) (h : H) (k : K) (c : D) : Prop :=
  ∃ r, s.file h r = true ∧ S.key r = k ∧ S.ord c < S.ord (S.tgt r)

/-- Holds a share, a record, an approval or a run for key k in committee c (specs/moulin-majority.md, section 11). -/
def holdsFor (s : St H D K R) (h : H) (c : D) (k : K) : Prop :=
  s.recd h c = some k ∨ ∃ r, S.key r = k ∧
    ((s.share h c = some r ∧ s.dmg h c = false) ∨ s.batch h c = some r ∨
     (S.tgt r = c ∧ S.src r ≠ none ∧ (s.nal h r = true ∨ s.apN h r = true)) ∨
     (S.tgt r = c ∧ s.nal h r = true ∧ 3 ≤ s.npc h r) ∨
     (sd S r = some c ∧ (s.oal h r = true ∨ s.apO h r = true)))

/-- "Where its stored share is of another key" (specs/moulin-majority.md, section 11); a damaged share cannot be read. -/
def otherKey (s : St H D K R) (h : H) (c : D) (k : K) : Prop :=
  ∃ r, s.share h c = some r ∧ s.dmg h c = false ∧ S.key r ≠ k

/-- Every new party reached step n of run r, or the adversary can speak for it. -/
def allNew (s : St H D K R) (r : R) (n : Nat) : Prop :=
  ∀ j ∈ S.mem (S.tgt r), n ≤ s.npc j r ∨ s.cap j (S.tgt r) = true

/-- W is a set of at least T old parties that reached step n, or for which the adversary can speak. -/
def oldOK (s : St H D K R) (r : R) (n : Nat) (W : List H) : Prop :=
  ∀ q, S.src r = some q → W.Nodup ∧ S.T (S.tgt q) ≤ W.length ∧
    ∀ i ∈ W, i ∈ S.mem (S.tgt q) ∧ (n ≤ s.opc i r ∨ s.cap i (S.tgt q) = true)

/-- The slot holds something secret: keys, a share, the rest of a cut write, a live run or batch. -/
def hasSecret (s : St H D K R) (h : H) (c : D) : Prop :=
  s.keys h c = true ∨ s.share h c ≠ none ∨ s.res h c ≠ none ∨ s.batch h c ≠ none ∨
    ∃ r, (S.tgt r = c ∧ s.nal h r = true) ∨ (sd S r = some c ∧ s.oal h r = true)

/-- specs/moulin-majority.md, section 11: the target counts for this key until at each of its parties it is retired, or keys and record
are so erased. -/
def cleared (s : St H D K R) (c : D) : Prop :=
  isRS S c ∧ ∀ j ∈ S.mem c, s.adv j c = true ∨ (s.keys j c = false ∧ s.recd j c = none ∧ s.share j c = none)

/-- A corruption does not count against a committee whose share the machine had erased before it
was corrupted (here: it made that retire step, whether a share stood or not), or the target is cleared, or (reading cntFile) the calling program has a higher key file. -/
def exempt (s : St H D K R) (h : H) (c : D) : Prop :=
  o.always = false ∧
  (s.erased h c = true ∨ cleared S s c ∨
    (o.cntFile = true ∧ ∃ r, S.tgt r = c ∧ below S s h (S.key r) c))

def writeOK (s : St H D K R) (h : H) (r : R) (W : List H) : Prop :=
  s.adv h (S.tgt r) = false ∧ s.nal h r = true ∧ s.npc h r = 2 ∧ allNew S s r 2 ∧ oldOK S s r 3 W ∧
  s.keys h (S.tgt r) = true ∧ s.share h (S.tgt r) = none ∧ ¬ below S s h (S.key r) (S.tgt r) ∧
  (S.src r = none → s.recd h (S.tgt r) = none ∨ s.recd h (S.tgt r) = some (S.key r) ∨ o.recGo = true)

def guard (s : St H D K R) : Act H D K R → Prop
  | .apprKG h r => h ∈ S.mem (S.tgt r) ∧ s.adv h (S.tgt r) = false ∧ S.src r = none ∧ s.keys h (S.tgt r) = true
  | .apprNew h r q => h ∈ S.mem (S.tgt r) ∧ s.adv h (S.tgt r) = false ∧ S.src r = some q ∧
      (s.kf q = true ∨ o.weakFile = true) ∧
      s.keys h (S.tgt r) = true ∧ ¬ below S s h (S.key r) (S.tgt r) ∧ S.ord (S.tgt q) < S.ord (S.tgt r) ∧
      (s.recd h (S.tgt r) = none ∨ s.recd h (S.tgt r) = some (S.key r) ∨ o.recGo = true)
  | .apprOld h r q => S.src r = some q ∧ s.adv h (S.tgt q) = false ∧ (s.share h (S.tgt q) = some q ∨ o.anyOld = true) ∧
      (S.prot (S.key r) = true → S.fit (S.tgt r) = true)
  | .admitN h r => s.adv h (S.tgt r) = false ∧ s.apN h r = true ∧ s.npc h r = 0 ∧ s.keys h (S.tgt r) = true ∧
      s.share h (S.tgt r) = none ∧ (S.src r ≠ none → ¬ below S s h (S.key r) (S.tgt r))
  | .admitO h r q => S.src r = some q ∧ s.adv h (S.tgt q) = false ∧ s.apO h r = true ∧ s.opc h r = 0 ∧
      s.share h (S.tgt q) = some q ∧ s.dmg h (S.tgt q) = false ∧ s.keys h (S.tgt q) = true ∧
      S.ord (S.tgt q) < S.ord (S.tgt r) ∧ ¬ below S s h (S.key r) (S.tgt q)
  | .echoN h r => s.adv h (S.tgt r) = false ∧ s.nal h r = true ∧ s.npc h r = 1
  | .echoO h r q => S.src r = some q ∧ s.adv h (S.tgt q) = false ∧ s.oal h r = true ∧ s.opc h r = 1
  | .deal h r q W => S.src r = some q ∧ s.adv h (S.tgt q) = false ∧ s.oal h r = true ∧ s.opc h r = 2 ∧
      allNew S s r 2 ∧ oldOK S s r 2 W
  | .store h r W => writeOK S o s h r W
  | .cut h r W => writeOK S o s h r W
  | .echoS h r => s.adv h (S.tgt r) = false ∧ s.nal h r = true ∧ s.npc h r = 3
  | .mark h r => s.adv h (S.tgt r) = false ∧ s.nal h r = true ∧ s.npc h r = 4 ∧ allNew S s r 4 ∧
      s.share h (S.tgt r) = some r ∧ ¬ below S s h (S.key r) (S.tgt r)
  | .report h r => s.adv h (S.tgt r) = false ∧ s.nal h r = true ∧ s.npc h r = 5
  | .reportOnly h r => s.adv h (S.tgt r) = false ∧ s.nal h r = true ∧ s.npc h r = 4 ∧ allNew S s r 4
  | .make r W => allNew S s r 2 ∧ oldOK S s r 3 W ∧ ∀ q, S.src r = some q → s.made q = true
  | .heal h c => s.adv h c = false
  | .revert h c => o.lazy = true ∧ s.adv h c = false
  | .timer h r => o.timer = true ∧ s.adv h (S.tgt r) = false ∧ s.share h (S.tgt r) = some r ∧ s.npc h r = 3
  | .admitB h q => s.adv h (S.tgt q) = false ∧ s.share h (S.tgt q) = some q ∧ s.dmg h (S.tgt q) = false ∧
      ¬ below S s h (S.key q) (S.tgt q)
  | .sign r W => S.prot (S.key r) = true → s.made r = true ∧ W.Nodup ∧ S.T (S.tgt r) ≤ W.length ∧
      ∀ w ∈ W, w ∈ S.mem (S.tgt r) ∧ (s.cap w (S.tgt r) = true ∨
      (s.adv w (S.tgt r) = false ∧ s.batch w (S.tgt r) = some r ∧ (o.noMark = true ∨ s.mark w (S.tgt r) = some r)))
  | .getFile _ r => s.kf r = true
  | .ret1 h c r => s.adv h c = false ∧ s.file h r = true ∧ S.ord c < S.ord (S.tgt r) ∧ holdsFor S s h c (S.key r) ∧
      s.rpc h c = 0 ∧ ¬ otherKey S s h c (S.key r)
  | .ret2 h c r => s.adv h c = false ∧ s.rf h c = some r ∧ s.rpc h c = 1 ∧ (o.noRetest = true ∨ ¬ otherKey S s h c (S.key r))
  | .ret3 h c r => s.adv h c = false ∧ s.rf h c = some r ∧ s.rpc h c = 2 ∧ (o.noRetest = true ∨ ¬ otherKey S s h c (S.key r))
  | .ret4 h c r => s.adv h c = false ∧ s.rf h c = some r ∧ s.rpc h c = 3 ∧ (o.noRetest = true ∨ ¬ otherKey S s h c (S.key r))
  | .endOnly h c r => s.adv h c = false ∧ s.file h r = true ∧ S.ord c < S.ord (S.tgt r) ∧ otherKey S s h c (S.key r)
  | .giveUp c => isRS S c
  | .gA h c => s.adv h c = false ∧ s.gu c = true ∧ s.gpc h c = 0
  | .gB h c => s.adv h c = false ∧ s.gpc h c = 1 ∧ s.share h c = none
  | .gC h c => s.adv h c = false ∧ s.gpc h c = 2
  | .crash _ => True
  | .damage h c => o.dmgOn = true ∧ s.adv h c = false ∧ s.share h c ≠ none
  | .lose h c => o.lose = true ∧ s.adv h c = false ∧ s.share h c ≠ none
  | .loseKey h c => s.adv h c = false
  | .corrupt h c b1 b2 => h ∈ S.mem c ∧ s.adv h c = false ∧ (b1 = true ↔ hasSecret S s h c) ∧
      (b2 = true ↔ ¬ exempt S o s h c) ∧ (b2 = true → S.fit c = true → (S.mem c).countP (fun j => s.cnt j c) < S.f c)

/-- End all approvals, runs, batches and phases on description c at host h, of any key. -/
def endOn (s : St H D K R) (h : H) (c : D) : St H D K R :=
  { s with batch := up2 s.batch h c none
           nal := fun h' r => if h' = h ∧ S.tgt r = c then false else s.nal h' r
           apN := fun h' r => if h' = h ∧ S.tgt r = c then false else s.apN h' r
           oal := fun h' r => if h' = h ∧ sd S r = some c then false else s.oal h' r
           apO := fun h' r => if h' = h ∧ sd S r = some c then false else s.apO h' r }

/-- Under the reading rEnd, end all on description c once more. -/
def endAgain (s : St H D K R) (h : H) (c : D) : St H D K R :=
  { s with batch := fun h' c' => if h' = h ∧ c' = c ∧ o.rEnd = true then none else s.batch h' c'
           nal := fun h' r => if h' = h ∧ S.tgt r = c ∧ o.rEnd = true then false else s.nal h' r
           apN := fun h' r => if h' = h ∧ S.tgt r = c ∧ o.rEnd = true then false else s.apN h' r
           oal := fun h' r => if h' = h ∧ sd S r = some c ∧ o.rEnd = true then false else s.oal h' r
           apO := fun h' r => if h' = h ∧ sd S r = some c ∧ o.rEnd = true then false else s.apO h' r }

/-- End the runs and approvals toward target c at host h, in both roles; with gEnd also all on c. -/
def endToward (s : St H D K R) (h : H) (c : D) : St H D K R :=
  { s with batch := fun h' c' => if h' = h ∧ c' = c ∧ o.gEnd = true then none else s.batch h' c'
           nal := fun h' r => if h' = h ∧ S.tgt r = c then false else s.nal h' r
           apN := fun h' r => if h' = h ∧ S.tgt r = c then false else s.apN h' r
           oal := fun h' r => if h' = h ∧ (S.tgt r = c ∨ (o.gEnd = true ∧ sd S r = some c)) then false else s.oal h' r
           apO := fun h' r => if h' = h ∧ (S.tgt r = c ∨ (o.gEnd = true ∧ sd S r = some c)) then false else s.apO h' r }

/-- The key of the sharing in an optional slot equals k. -/
def keyIs (x : Option R) (k : K) : Bool := match x with | some q => decide (S.key q = k) | none => false
/-- The optional description has an order below n. -/
def ordLt (x : Option D) (n : Nat) : Bool := match x with | some c => decide (S.ord c < n) | none => false

/-- Store the key file on sharing q, if a valid one exists; under the reading atomic, end the lower runs of its key at once. -/
def putFile (s : St H D K R) (h : H) (q : R) : St H D K R :=
  { s with file := up2 s.file h q (s.kf q)
           batch := fun h' c => if h' = h ∧ o.atomic = true ∧ keyIs S (s.batch h' c) (S.key q) = true ∧ S.ord c < S.ord (S.tgt q) then none else s.batch h' c
           nal := fun h' r => if h' = h ∧ o.atomic = true ∧ S.key r = S.key q ∧ S.ord (S.tgt r) < S.ord (S.tgt q) then false else s.nal h' r
           apN := fun h' r => if h' = h ∧ o.atomic = true ∧ S.key r = S.key q ∧ S.ord (S.tgt r) < S.ord (S.tgt q) then false else s.apN h' r
           oal := fun h' r => if h' = h ∧ o.atomic = true ∧ S.key r = S.key q ∧ ordLt S (sd S r) (S.ord (S.tgt q)) = true then false else s.oal h' r }

/-- A crash clears the memory of the host. -/
def crashH (s : St H D K R) (h : H) : St H D K R :=
  { s with batch := fun h' c => if h' = h then none else s.batch h' c
           rpc := fun h' c => if h' = h then 0 else s.rpc h' c
           gpc := fun h' c => if h' = h then 0 else s.gpc h' c
           nal := fun h' r => if h' = h then false else s.nal h' r
           apN := fun h' r => if h' = h then false else s.apN h' r
           oal := fun h' r => if h' = h then false else s.oal h' r
           apO := fun h' r => if h' = h then false else s.apO h' r }

def eraseKeys (s : St H D K R) (h : H) (c : D) : St H D K R := { s with keys := up2 s.keys h c false }
def eraseShare (s : St H D K R) (h : H) (c : D) : St H D K R :=
  { s with share := up2 s.share h c none, dmg := up2 s.dmg h c false, res := up2 s.res h c none, mark := up2 s.mark h c none,
           erased := up2 s.erased h c true }

def eff (s : St H D K R) : Act H D K R → St H D K R
  | .apprKG h r => { s with apN := up2 s.apN h r true }
  | .apprNew h r q =>
      putFile S o { s with
        apN := up2 s.apN h r true
        recd := fun h' c => if h' = h ∧ c = S.tgt r ∧ s.recd h' c = none then some (S.key r) else s.recd h' c } h q
  | .apprOld h r _ => { s with apO := up2 s.apO h r true }
  | .admitN h r => { s with apN := up2 s.apN h r false, npc := up2 s.npc h r 1, nal := up2 s.nal h r true }
  | .admitO h r _ => { s with apO := up2 s.apO h r false, opc := up2 s.opc h r 1, oal := up2 s.oal h r true }
  | .echoN h r => { s with npc := up2 s.npc h r 2 }
  | .echoO h r _ => { s with opc := up2 s.opc h r 2 }
  | .deal h r _ _ => { s with opc := up2 s.opc h r 3, oal := up2 s.oal h r false }
  | .store h r _ => { s with
      share := up2 s.share h (S.tgt r) (some r), dmg := up2 s.dmg h (S.tgt r) false
      npc := up2 s.npc h r 3
      recd := fun h' c => if h' = h ∧ c = S.tgt r ∧ S.src r = none ∧ s.recd h' c = none then some (S.key r) else s.recd h' c }
  | .cut h r _ => crashH { s with res := up2 s.res h (S.tgt r) (some r) } h
  | .echoS h r => { s with npc := up2 s.npc h r 4 }
  | .mark h r => { s with mark := up2 s.mark h (S.tgt r) (some r), npc := up2 s.npc h r 5 }
  | .report h r => { s with npc := up2 s.npc h r 6, nal := up2 s.nal h r false }
  | .reportOnly h r => { s with npc := up2 s.npc h r 6, nal := up2 s.nal h r false }
  | .make r _ => { s with made := fun r' => if r' = r then true else s.made r' }
  | .heal h c => { s with dmg := up2 s.dmg h c false }
  | .timer h r => eraseShare s h (S.tgt r)
  | .revert h c => crashH { s with keys := up2 s.keys h c true } h
  | .admitB h q => { s with batch := up2 s.batch h (S.tgt q) (some q) }
  | .sign r _ => { s with kf := fun r' => if r' = r then true else s.kf r' }
  | .getFile h r => putFile S o s h r
  | .ret1 h c r => { endOn S s h c with rpc := up2 s.rpc h c 1, rf := up2 s.rf h c (some r) }
  | .ret2 h c _ => { (if o.shareFirst = true then eraseShare s h c else eraseKeys (endAgain S o s h c) h c) with rpc := up2 s.rpc h c 2 }
  | .ret3 h c _ => { (if o.shareFirst = true then eraseKeys s h c else eraseShare s h c) with rpc := up2 s.rpc h c 3 }
  | .ret4 h c _ => { s with recd := up2 s.recd h c none, rpc := up2 s.rpc h c 0 }
  | .endOnly h c q => { s with
      rpc := up2 s.rpc h c 0
      batch := fun h' c' => if h' = h ∧ c' = c ∧ keyIs S (s.batch h' c') (S.key q) = true then none else s.batch h' c'
      nal := fun h' r => if h' = h ∧ S.tgt r = c ∧ S.key r = S.key q then false else s.nal h' r
      apN := fun h' r => if h' = h ∧ S.tgt r = c ∧ S.key r = S.key q then false else s.apN h' r
      oal := fun h' r => if h' = h ∧ sd S r = some c ∧ S.key r = S.key q then false else s.oal h' r
      apO := fun h' r => if h' = h ∧ sd S r = some c ∧ S.key r = S.key q then false else s.apO h' r }
  | .giveUp c => { s with gu := fun c' => if c' = c then true else s.gu c' }
  | .gA h c => { endToward S o s h c with gpc := up2 s.gpc h c 1 }
  | .gB h c => { endToward S o s h c with
      keys := up2 s.keys h c false, gpc := up2 s.gpc h c 2
      res := fun h' c' => if h' = h ∧ c' = c ∧ o.clearRes = true then none else s.res h' c' }
  | .gC h c => { s with recd := up2 s.recd h c none, gpc := up2 s.gpc h c 0 }
  | .crash h => crashH s h
  | .damage h c => { s with dmg := up2 s.dmg h c true }
  | .lose h c => { s with
      share := up2 s.share h c none, dmg := up2 s.dmg h c false
      lost := fun h' r => if h' = h ∧ s.share h c = some r then true else s.lost h' r }
  | .loseKey h c => eraseKeys s h c
  | .corrupt h c b1 b2 => { s with adv := up2 s.adv h c true, cap := up2 s.cap h c b1, cnt := up2 s.cnt h c b2 }

/-- At the start every slot has its keys and nothing else exists. -/
def init : St H D K R where
  keys := fun _ _ => true
  share := fun _ _ => none
  dmg := fun _ _ => false
  res := fun _ _ => none
  recd := fun _ _ => none
  mark := fun _ _ => none
  file := fun _ _ => false
  batch := fun _ _ => none
  rpc := fun _ _ => 0
  rf := fun _ _ => none
  gpc := fun _ _ => 0
  nal := fun _ _ => false
  apN := fun _ _ => false
  oal := fun _ _ => false
  apO := fun _ _ => false
  npc := fun _ _ => 0
  opc := fun _ _ => 0
  lost := fun _ _ => false
  erased := fun _ _ => false
  adv := fun _ _ => false
  cap := fun _ _ => false
  cnt := fun _ _ => false
  made := fun _ => false
  kf := fun _ => false
  gu := fun _ => false

inductive Reach : St H D K R → Prop
  | init : Reach init
  | step (s a) : Reach s → guard S o s a → Reach (eff S o s a)

theorem sd_some {r q : R} (h : S.src r = some q) : sd S r = some (S.tgt q) := by simp [sd, h]
theorem sd_none {r : R} (h : S.src r = none) : sd S r = none := by simp [sd, h]
theorem sd_inv {r : R} {c : D} (h : sd S r = some c) : ∃ q, S.src r = some q ∧ S.tgt q = c := by
  unfold sd at h; split at h
  · rename_i q hq; exact ⟨q, hq, by simpa using h⟩
  · cases h

end Lc
