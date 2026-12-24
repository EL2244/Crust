import Honest.Signs
import Prog.Asm
/-! The coordinator of a phase with false holders, as a function of the oracles. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- The polynomials of degree d that agree, in all n values, with need entries or more and with more than (|X| + d) / 2. -/
def Near {F : Type} [Lean.Grind.Field F] (pt : Place → F) (d need n : Nat) (X : List Place) (e : Place → List F) (g : Nat → F → F) : Prop :=
  let c := (X.filter fun i => e i = tab n (g · (pt i))).length
  (∀ t, IsPoly (d + 1) (g t)) ∧ X.length + d < 2 * c ∧ need ≤ c
def decode {F : Type} [Lean.Grind.Field F] (pt : Place → F) (d need n : Nat) (X : List Place) (e : Place → List F) : Option (F → List F) :=
  if h : ∃ g, Near pt d need n X e g then some fun y => tab n (choose h · y) else none
def readQ (n : Nat) (b : Bytes) : Option (List Fq) := if h : ∃ x : List Fq, x.length = n ∧ encQ x = b then some (choose h) else none
def zeros (n : Nat) : Bytes := List.replicate n 0
/-- n bytes from place o on, with zeros after the end. -/
def slab (b : Bytes) (o n : Nat) : Bytes := tab n fun t => b.getD (o + t) 0

/-- The key, the thresholds, the holders, the request, and by position the commitment and the public part of the nonce. -/
structure Sheet where
  k : Key
  (T f need : Nat)
  S : List Place
  (rid th : Y)
  ms : Bytes
  I : List Nat
  M : Bytes
  (w yp : Nat → Nat → Fq)
/-- What the coordinator keeps of a holder. Kinds of calls: 1 request, 2 unseal, 3 and 4 replies, 5 check, 6 free with bit 1, 7 with bit 0, 8
without a key. ent: 0 late coin, 1 values v, 2 + j part j. said: 0 view tags that were denied, 1 and 2 echo tags at an empty answer, 3 + j
terms with a ticket. -/
structure PartySlot where
  (opn out last lk chk : Nat := 0)
  (named late ended sent : Bool := false)
  (m1 sum : Option Bytes := none)
  ent : Nat → Option (List FP) := fun _ => none
  tags : Nat → Bytes := fun _ => []
  m3 : Bytes := []
  keys : List (List FP) := []
  z : Option (List Fq) := none
  gave : Place → Bool := fun _ => false
  (said pass : Nat → Place → Bool := fun _ _ => false)
  tick : Nat → Place → Bytes := fun _ _ => []
/-- The decoded lists, the challenges, the challenge (6 none, 7 no pair, 8 not known), and the number of deadlines. -/
structure PhaseCoord where
  partySlot : Place → PartySlot := fun _ => { opn := 1 }
  C : Nat → Option (FP → List FP) := fun _ => none
  picks : List (Sig.NP Int) := []
  chalIx : Nat := 8
  lates : Nat := 0
  (done void refused over : Bool := false)
  sig : Bytes := []
def PhaseCoord.put (D : PhaseCoord) (i : Place) (h : PartySlot) : PhaseCoord := { D with partySlot := upd D.partySlot i h }
def PartySlot.name (h : PartySlot) : PartySlot := { h with named := true }
def PartySlot.key (h : PartySlot) : List FP := tab 10 ((h.keys.getLastD []).getD · 0)
/-- The parties of X with the property p are named. -/
def PhaseCoord.brand (D : PhaseCoord) (X : List Place) (p : Place → Prop) : PhaseCoord :=
  { D with partySlot := fun i => if i ∈ X ∧ p i then (D.partySlot i).name else D.partySlot i }

variable (o : Ops) (s : Sheet)
namespace Sheet
def n : Nat := (nonces s.I).length
def peers (i : Place) : List Place := s.S.filter (· ≠ i)
def bound (i : Place) : List Place := (s.peers i).filter (· ∈ inMask s.ms 0)
/-- The place of i among the peers of j. -/
def slot (j i : Place) : Nat := (s.peers j).idxOf i
def Wide (i : Place) (L : Place → Prop) : Prop :=
  let X := s.S.filter fun j => j = i ∨ L j
  s.need ≤ X.length ∧ s.T ≤ (X.filter (· ∈ inMask s.ms 16)).length
def th1 : Y := pubH o (.sign s.th s.I (s.ms ++ s.M))
def mu : Y := evalH o.H (muProg s.k s.M)
def part : Nat := 11 + 30 * (s.S.length - 1 - s.f)
def len (k : Nat) : Nat := if k = 0 then 10 else if k = 1 then 2 * s.n else 1
/-- The places of part j > 0 and of the encrypted response of challenge g in message 3. -/
def partAt (j : Nat) : Nat := lenP s.part + (64 + lenP s.part) * (j - 1)
def encRespAt (lk g : Nat) : Nat := s.partAt s.n + ((List.range g).map fun u => if lk.testBit u then 5440 else 64).sum
end Sheet
/-- c under the stream of H at the points pt. -/
def under (pt : Nat → Bytes) (c : Bytes) : Bytes := xorB c ((tab ((c.length + 63) / 64) fun u => o.H (pt u)).flatMap bytesOf)

variable (D : PhaseCoord)
def keyed (h : PartySlot) : Prop := D.chalIx < 6 ∧ h.keys.length = D.chalIx / 2 + 1
def vtag (j i : Place) : Bytes := slab ((D.partySlot j).m1.getD []) (64 * s.slot j i) 64
def sumU (i : Place) : Bytes := sumOf ((s.bound i).map fun j => vtag s D j i)
/-- The seal of message 1 under the seal key x, if it opens. -/
def unlock (h : PartySlot) (i : Place) (x : Bytes) : Option PartySlot :=
  let c := (h.m1.getD []).drop (64 * (s.S.length - 1)); let t := xorB c ((o.ro (.key x (.stream (s.th1 o) i none))).take c.length)
  if t.take 64 ≠ zeros 64 then none else some (match valsRead 10 (cut t 64 45) with
    | some e => { h with sum := some x, ent := upd h.ent 0 (some e), tags := upd h.tags 0 (t.drop 109) }
    | none => { h with sum := some x, named := true })
def content (h : PartySlot) (c : Bytes) : PartySlot := match readQ 1792 ((under o (encRespPt D.chalIx h.key) c).drop 64) with
  | some z => { h with z := some z }
  | none => h.name
def unsealed (h : PartySlot) (i : Place) (a : Bytes) : PartySlot :=
  let V := inMask a 0; let x := a.drop 16; let h' := { h with said := upd h.said 0 fun j => h.said 0 j || (h.gave j && decide (j ∉ V)) }
  if ¬ ((a.length = 16 ∨ a.length = 80) ∧ V ⊆ s.peers i ∧ (a.length = 80 ↔ s.Wide i (· ∈ V))) then h.name
  else if a.length = 16 then h'
  else if (∀ j ∈ s.bound i, j ∈ V ∧ h.gave j = true) ∧ x ≠ sumU s D i then h.name
  else match h.sum with
    | some y => if x = y then h' else h.name
    | none => (unlock o s h' i x).getD h.name
/-- The answer a of i to a call of kind k. -/
def answer (h : PartySlot) (i : Place) (k : Nat) (a : Bytes) : PartySlot :=
  let g := s.S.length - 1
  if a = [] then (if k = 3 ∨ k = 4 then { h with said := upd h.said (k - 2) h.gave } else { h with late := true, ended := h.ended || decide (k = 1) })
  else if k = 1 then (if a.length = 96 * g + 109 then { h with m1 := some a } else h.name)
  else if k = 2 then unsealed o s D h i a
  else if k = 3 then (match valsRead (2 * s.n) (a.take (9 * s.n)) with
    | some e => if a.length = 9 * s.n + 32 * g then { h with ent := upd h.ent 1 (some e), tags := upd h.tags 1 (a.drop (9 * s.n)) } else h.name
    | none => h.name)
  else if k = 4 then (match valsRead s.part (a.take (lenP s.part)) with
    | some e => if a.length = s.encRespAt h.lk (2 * s.n) then { h with ent := upd h.ent 2 (some e), m3 := a } else h.name
    | none => h.name)
  else if k = 5 then (let t := fun u => cut a (32 * s.slot i u) 32
    if a.length ≠ 32 * g then h.name else { h with
      pass := upd h.pass h.chk fun u => h.pass h.chk u || (h.gave u && decide (t u = zeros 32))
      said := upd h.said (3 + h.chk) fun u => h.said (3 + h.chk) u || (h.gave u && decide (t u ≠ zeros 32))
      tick := upd h.tick h.chk fun u => if h.gave u then t u else h.tick h.chk u })
  else if a.length = 5440 ∧ a.take 64 = slab h.m3 (s.encRespAt h.lk D.chalIx) 64 then content o D h a else h.name
/-- **An answer comes.** -/
def take (i : Place) (a : Bytes) : PhaseCoord :=
  let h := D.partySlot i
  if D.over ∨ i ∉ s.S ∨ h.opn = 0 ∨ h.named then D else D.put i (answer o s D { h with opn := 0 } i h.opn a)

def peel (i : Place) : PhaseCoord :=
  let h := D.partySlot i
  if h.m1.isSome ∧ h.sum = none ∧ ¬ h.named ∧ ∀ j ∈ s.bound i, (D.partySlot j).m1.isSome then D.put i ((unlock o s h i (sumU s D i)).getD h) else D
def has (k : Nat) (i : Place) : Prop := ¬ (D.partySlot i).named ∧ ((D.partySlot i).ent k).isSome
def entry (k : Nat) (i : Place) : List FP := (((D.partySlot i).ent k).getD []).take (s.len k)
/-- List k is decoded on 2f + 1 entries, and senders off the list are named. -/
def sift (k : Nat) : PhaseCoord :=
  let X := s.S.filter (has D k ·)
  match (D.C k).or (decode ptP s.f (2 * s.f + 1) (s.len k) X (entry s D k)) with
  | some c => { D.brand X fun i => entry s D k i ≠ c (ptP i) with C := upd D.C k (some c) }
  | none => D
def val (k : Nat) (y : FP) : List FP := ((D.C k).map (· y)).getD []
def pick : PhaseCoord := match (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (val D 0 0) (tab s.n s.w).zipIdx)).mapM id with
  | some L => { D with picks := flatP L }
  | none => { D with chalIx := 7, done := true }
def gives (l : Place) (j : Nat) (u : Place) : Prop := u ≠ l ∧ has D (2 + j) u ∧ ¬ (D.partySlot l).said (3 + j) u
def term (l : Place) (j : Nat) (u : Place) : List FP := tab 10 fun e => (((D.partySlot u).ent (2 + j)).getD []).getD (1 + 10 * s.slot u l + e) 0
/-- The point of the key polynomials of place j of the owner l at place u. -/
def point (l : Place) (j : Nat) (u : Place) : List FP :=
  let π := (((D.partySlot l).ent (2 + j)).getD []).getD; let g := s.S.length - 1; let v := s.slot l u
  tab 10 fun e => if u = l then π (1 + 10 * g + e) 0 else (term s D l j u).getD e 0 +
    (if s.f ≤ v then π (11 + 10 * g + 10 * (v - s.f) + e) 0 else 0) * (val D (2 + j) (ptP u)).headD 0 +
    if 2 * s.f ≤ v then π (11 + 10 * g + 10 * (g - s.f) + 10 * (v - 2 * s.f) + e) 0 else 0
def points (l : Place) (j : Nat) : List Place := s.S.filter fun u => u = l ∨ (D.partySlot l).pass j u ∨ gives D l j u
/-- F as the step to the next key: tested on the zero bytes, then used. -/
def tryKey (h : PartySlot) (j : Nat) (F : List FP) : Option PartySlot :=
  let x := tab 10 fun e => (h.keys.getLastD []).getD e 0 + F.getD e 0; let h' := { h with keys := h.keys ++ [x] }
  if (val D (2 + j) 0).headD 0 = 0 then
    let t := under o (partPt (j + 1) x) (slab h.m3 (s.partAt (j + 1)) (64 + lenP s.part))
    if t.take 64 ≠ zeros 64 then none else some (match valsRead s.part (t.drop 64) with
      | some e => { h' with ent := upd h.ent (3 + j) (some e) }
      | none => h'.name)
  else if under o (encRespPt D.chalIx x) (slab h.m3 (s.encRespAt h.lk D.chalIx) 64) ≠ zeros 64 then none
  else some (if h.lk.testBit D.chalIx then content o D h' (slab h.m3 (s.encRespAt h.lk D.chalIx) 5440) else h')
def row (j : Nat) (l : Place) : PhaseCoord :=
  let h := D.partySlot l; let Z := s.S.filter fun u => u = l ∨ h.pass j u; let X := points s D l j
  let go := fun (X : List Place) (need : Nat) => (decode ptP (2 * s.f) need 10 X (point s D l j)).bind fun c => tryKey o s D h j (c 0)
  if ¬ (has D (2 + j) l ∧ h.keys.length = j) then D
  else if 2 * s.f < Z.length then D.put l ((go Z Z.length).getD h.name)
  else D.put l (((go (X.take (2 * s.f + 1)) 0).or (go X 0)).getD h)
/-- Place j: the verdict, and the key polynomials. -/
def level (j : Nat) : PhaseCoord :=
  if D.void ∨ ¬ (j < s.n ∧ (D.C (1 + j)).isSome ∧ (j = 0 ∨ val D (1 + j) 0 = [0])) then D else
  let D := sift s D (2 + j); let b := (val D (2 + j) 0).headD 0
  if D.C (2 + j) = none then D
  else if b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 then { D with void := true }
  else if b = 0 ∧ j + 1 = s.n then { D with chalIx := 6, done := true }
  else s.S.foldl (fun D l => row o s D j l) (if b = 0 then D else { D with chalIx := 2 * j + if b = 1 then 0 else 1 })
/-- Assemble on the value z at 0 of the shares. -/
def asm (z : List Fq) : Bytes :=
  let A := o.E.xa s.k.ρ; let j := D.chalIx / 2; let y := o.H (gPt (val D 0 0) j); let wt := wShift A (s.w j) y
  let κ := Hon.offsetOf o s.k s.M wt (D.picks.getD D.chalIx 0); let w1 := Sig.Assemble.w1Of A wt κ
  let ct := (bytesOf (o.H (bytesOf (s.mu o) ++ Sig.Encode.w1Encode w1))).take 64
  AsmCode.verdict A (Hon.high1 s.k) (o.E.sib ct)
    (Sig.Assemble.zOf (polyQ (fun m => z.getD m 0 + s.yp j m + ((offs y m : Int) : Fq)) 0) (fun _ => 0) κ) w1 ct
def gather : PhaseCoord :=
  let X := s.S.filter fun i => ¬ (D.partySlot i).named ∧ (D.partySlot i).z.isSome; let e := fun i => (D.partySlot i).z.getD []
  if 6 ≤ D.chalIx ∨ D.done ∨ D.void then D else
  match decode ptQ s.f (2 * s.f + 1) 1792 X e, decode ptQ s.f 0 1792 (X.take (s.f + 1)) e with
  | some c, _ => { D.brand X fun i => e i ≠ c (ptQ i) with sig := asm o s D (c 0), done := true }
  | none, some c => { D with sig := asm o s D (c 0), done := decide (asm o s D (c 0) ≠ []), refused := true }
  | none, none => D
/-- All that follows from what has come. The challenges wait for the wave after the late coin. -/
def think : PhaseCoord :=
  let D₀ := sift s (s.S.foldl (peel o s) D) 0
  if D.C 0 = none then D₀ else
  gather o s ((List.range 3).foldl (level o s) (sift s (if D₀.picks = [] then pick o s D₀ else D₀) 1))

def stage (h : PartySlot) : Nat := if h.sum = none then 2 else if h.ent 1 = none then 3 else if h.ent 2 = none then 4 else 5
def offer (i u : Place) : Bool :=
  let h := D.partySlot i; let k := stage h
  decide (u ∈ s.peers i ∧ if k = 2 then (D.partySlot u).m1.isSome else if k = 5 then gives D i h.keys.length u ∧ ¬ h.pass h.keys.length u else has D (k - 3) u)
def Due (i : Place) : Prop :=
  let h := D.partySlot i; let k := stage h; let c := (s.S.filter (offer s D i)).length
  h.opn = 0 ∧ ¬ h.named ∧ ¬ h.late ∧ ¬ h.ended ∧ ¬ keyed D h ∧
    if k = 5 then (D.C (2 + h.keys.length)).isSome ∧ 0 < c ∧ 2 * s.f < (points s D i h.keys.length).length
    else (h.last ≠ k ∨ ∃ u, offer s D i u ∧ ¬ h.gave u) ∧ if k = 2 then s.Wide i (offer s D i ·) else (D.C (k - 3)).isSome ∧ 2 * s.f ≤ c
def each (g : Place → PartySlot → PartySlot) : PhaseCoord := { D with partySlot := fun i => if i ∈ s.S then g i (D.partySlot i) else D.partySlot i }
def ring : PhaseCoord := each s D fun i h =>
  if Due s D i then { h with opn := stage h, out := stage h, last := stage h, chk := h.keys.length, gave := offer s D i } else h
def release : PhaseCoord := each s D fun _ h =>
  if keyed D h ∧ ¬ h.named ∧ ¬ h.late ∧ ¬ h.ended ∧ h.opn = 0 then
    (if D.done then { h with out := 7, ended := true, sent := true }
    else if h.z = none then { h with opn := 6, out := 6, ended := true, sent := true } else h) else h
def waits (h : PartySlot) : Prop := h.opn ≠ 0 ∧ ¬ h.named ∧ ¬ (D.done ∧ h.ended)
def close : PhaseCoord := { each s D fun _ h => if h.ended ∨ h.named then h else
  { h with out := if keyed D h then 7 else 8, ended := true, sent := decide (keyed D h) } with over := true }
def Busy : Prop := ∃ i ∈ s.S, 2 ≤ (D.partySlot i).out ∧ (D.partySlot i).out ≤ 6
def overdue : PhaseCoord := { each s D fun _ h => { h with late := h.late || decide (waits D h) } with lates := D.lates + 1 }
/-- **A wave.** late: the deadline has passed. -/
def next (late : Bool) : PhaseCoord :=
  if D.over then D else
  let D := think o s D
  if D.void ∨ D.done ∧ back s.I D.chalIx = [] then close s D else
  let D := if late then overdue s D else D
  if 9 ≤ D.lates then close s D else
  let D := ring s D
  let D := if D.done ∨ D.refused ∨ 2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length ∨ ¬ Busy s D then release s D else D
  if Busy s D ∨ ¬ late ∧ ∃ i ∈ s.S, waits D (D.partySlot i) then D else close s D
/-- Challenge, outcome, end, void, and by position names, lateness, calls and keys; then the signature. -/
def report : Bytes :=
  let by' := fun g : PartySlot → Nat => tab 128 fun k => (s.S[k]?.map fun i => g (D.partySlot i)).getD 0
  [D.chalIx, D.done.toNat, D.over.toNat, D.void.toNat] ++ by' (·.named.toNat) ++ by' (·.late.toNat) ++ by' (·.out) ++ by' (·.sent.toNat) ++ D.sig
def common (k : Nat) : Common := ⟨.nil, fun u => if u ∈ s.S then ⟨tab (s.len k) ((val D k (ptP u)).getD · 0), []⟩ else .nil, .none, []⟩
def etag (k : Nat) (u i : Place) : Bytes := slab ((D.partySlot u).tags k) (32 * s.slot u i) 32
def echo (k : Nat) (i : Place) (x : Bytes) : Bytes := ({ rc := 0 } : Plan).wire (⟨⟨common s D k, Hon.noPriv⟩, fun u =>
  if u ∈ s.peers i then (if (D.partySlot i).gave u then etag s D k u i else zeros 32) else []⟩, x, [])
/-- **The call for i**: the entry and its input. lk asks for whole encrypted shares of the response. -/
def dial (i : Place) (lk : Nat) : PhaseCoord × Bytes :=
  let h := D.partySlot i; let p := phNo s.I; let lk := lk % 4 ^ s.n
  (D.put i { h with out := 0, lk := if h.out = 4 then lk else h.lk }, match h.out with
    | 2 => 8 :: p :: 0 :: (s.peers i).flatMap fun u => if h.gave u then vtag s D u i else zeros 64
    | 3 => 8 :: p :: 1 :: echo s D 0 i (h.sum.getD (zeros 64))
    | 4 => 8 :: p :: 2 :: lk :: echo s D 1 i []
    | 5 => 8 :: p :: 3 :: h.chk :: encP ((s.peers i).flatMap fun u =>
        (val D (2 + h.chk) (ptP u)).headD 0 :: if h.gave u then term s D i h.chk u else List.replicate 10 0)
    | 6 => 11 :: p :: D.chalIx :: 1 :: encP h.key
    | 7 => 11 :: p :: D.chalIx :: 0 :: encP h.key
    | 8 => 11 :: p :: 6 :: 0 :: zeros 45
    | _ => [])
/-- **The claim of i on the value of kind k from u**: what the code of u reads for it, the value, and a ticket. -/
def claim (i u : Place) (k : Nat) : Bytes :=
  let th2 := pubH o (.view (s.th1 o) .nil); let e := (common s D (k - 1)).ents u
  if ¬ (i ∈ s.S ∧ u ∈ s.peers i ∧ k < 6 ∧ (D.partySlot i).said k u ∧ (k = 0 ∨ D.picks ≠ [])) then []
  else if k = 0 then encTy (.view (s.th1 o) none) ++ (o.ro (.key (vtag s D u i) (.thash (s.th1 o) u i))).take 64
  else if k = 1 then encTy (.echo th2 .wListed e) ++ etag s D 0 u i
  else if k = 2 then encTy (.echo (pubH o (.view th2 (common s D 0))) (.gv D.picks) e) ++ etag s D 1 u i
  else encTy (.term s.rid (phNo s.I) (k - 3) (e.p.headD 0)) ++ encP (term s D i (k - 3) u) ++ slab ((D.partySlot i).tick (k - 3) u) 0 32
end
end Threshold.Moulin.Out
