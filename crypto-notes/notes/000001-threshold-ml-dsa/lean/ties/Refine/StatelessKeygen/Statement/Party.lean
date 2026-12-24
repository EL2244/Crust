import Refine.StatelessKeygen.Statement.Engine
/-!
# The disk, the steps of a party and the published key (sections 14.4 and 14.6 to 14.8 of specs/nunatak-stateless.md; Algorithms 25 and 27 to 29, Table 18)

A step gives a reply or a refusal, and the state after it. A refusal may follow writes, which stay.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical
open Refine.Stateless (str8)
open nunatak_stateless (Abort)

/-! ## The disk -/

/-- The sets of key tags that a party holds, about W from g, each with its hash. -/
abbrev Sets := ℕ → ℕ → Option (Bytes × Bytes)
def Sets.put (s : Sets) (W g : ℕ) (x : Bytes × Bytes) : Sets := fun w i => if w = W ∧ i = g then some x else s w i
structure Last where (replies : List (List Fq)) (finals : Sigs) (sets : Sets) (ended : Bool)
structure Disk where
  (rules : ℕ) (π : Bytes) (me draw : ℕ) (lost : Bool) (σ : Bytes) (named : List Bytes) (parts : Parts)
  (mark : Option (Listed × Held × Certificate)) (commits : Option (Listed × Held × Sigs)) (last : Option Last)
def Disk.start (rules : ℕ) (π : Bytes) (me draw : ℕ) (lost : Bool) (σ : Bytes) : Disk :=
  ⟨rules, π, me, draw, lost, σ, [], fun _ => none, none, none, none⟩
def heldBytes (me : ℕ) (L : Listed) (b : Held) : Bytes := L.bytes ++ (needed L me).flatMap b.get
def readHeld (me : ℕ) : Reads (Listed × Held) := do
  let L ← Listed.read; let x ← take (32 * (needed L me).length); pure (L, Held.putAll (fun _ _ => none) (needed L me) x)
def Last.bytes (me : ℕ) (l : Last) : Bytes :=
  l.replies.flatMap valueBytes ++ l.finals.bytes ++ (others me me).flatMap (fun W =>
    let a := l.sets W (givers me W).1; let b := l.sets W (givers me W).2
    flagged (fun x => x.1 ++ x.2) a ++ if ∃ x ∈ a, ∃ y ∈ b, x.2 = y.2 then n1 2 else flagged (fun x => x.1 ++ x.2) b) ++ bit l.ended
def readSet (lower : Option (Bytes × Bytes)) : Reads (Option (Bytes × Bytes)) := do
  match ← byte with
  | 0 => pure none
  | 1 => do let x ← take 76032; must (IsSet x); let h ← take 64; pure (some (x, h))
  | 2 => do must lower.isSome; pure lower
  | _ => refuse
def Last.read (me : ℕ) : Reads Last := do
  let r ← times values 4; let s ← Sigs.read
  let sets ← (others me me).mapM fun W => do let a ← readSet none; let b ← readSet a; pure (W, a, b)
  let e ← flag
  pure ⟨r, s, fun W g => (sets.lookup W).bind fun x =>
    if g = (givers me W).1 then x.1 else if g = (givers me W).2 then x.2 else none, e⟩
def Disk.readBody (d : Disk) : Reads Disk := do
  let named ← upTo 64 (take 64)
  let parts ← (others d.me d.me).mapM fun j => (j, ·) <$> maybe (do let n ← byte; let p ← take 32; pure (Part.mk n p))
  let mark ← maybe (do let x ← readHeld d.me; let c ← Certificate.read; pure (x.1, x.2, c))
  let commits ← maybe (do let x ← readHeld d.me; let s ← Sigs.read; pure (x.1, x.2, s))
  let last ← maybe (Last.read d.me)
  pure { d with named, parts := fun j => (parts.lookup j).join, mark, commits, last }

namespace Calls
variable (C : Calls)
def diskBytes (d : Disk) : Bytes :=
  let fields := n4 d.rules ++ d.π ++ n1 d.me ++ n1 d.draw ++ bit d.lost ++ d.σ
  let x := fields ++ C.Gat d.rules "disk-head" fields ++ counted id d.named ++
    (others d.me d.me).flatMap (fun j => flagged (fun y => n1 y.draw ++ y.p) (d.parts j)) ++
    flagged (fun m => heldBytes d.me m.1 m.2.1 ++ m.2.2.bytes) d.mark ++
    flagged (fun m => heldBytes d.me m.1 m.2.1 ++ m.2.2.bytes) d.commits ++ flagged (Last.bytes d.me) d.last
  x ++ C.Gat d.rules "disk" x
/-- The head alone. -/
def readHead (x : Bytes) : Except Abort Disk :=
  let rules := number (x.take 4)
  if 199 ≤ x.length ∧ C.Gat rules "disk-head" (x.take 135) = (x.drop 135).take 64 ∧
      (x[68]!).val < 4 ∧ (x[69]!).val < 4 ∧ (x[70]!).val < 2 then
    .ok (.start rules ((x.drop 4).take 64) x[68]! x[69]! (x[70]! = 1) ((x.drop 71).take 64))
  else .error .Key
def readDisk (x : Bytes) : Except Abort Disk := do
  let d ← C.readHead x
  let n := x.length - 64
  if 263 ≤ x.length ∧ C.Gat d.rules "disk" (x.take n) = x.drop n then
    (d.readBody.all ((x.take n).drop 199)).elim (.error .Key) .ok
  else .error .Key
end Calls

/-! ## The state of a party -/

/-- The view: the list and its bytes, the replies o₁ (once round 1 is formed) and o₂, the views U₂ and U₃, ctx and the
windows of the check, the party's proof, the proofs that it read, its ends, the two vectors that it gave, and o₃. -/
structure View where
  (list : Listed) (bytes : Held) (o₁ : Option (List Fq)) (o₂ : List Fq) (U₂ ctx U₃ : Bytes) (ws : List Window)
  (proof : Option Proof) (proofs : List Proof) (ends cubes t o₃ : List Fq)
def View.forget (v : View) : View := { v with proof := none, proofs := [], ends := [], cubes := [], t := [], o₃ := [] }
/-- What a party derives on four replies: kd₀, kd, ρ, t, its pieces and the seeds k_l. -/
structure Final where (kd0 kd ρ : Bytes) (t : List Fq) (piece : ℕ → ℕ → Fq) (seed : ℕ → Bytes)
structure Party where (sk : Bytes) (disk : Disk) (served : ℕ → List Bytes) (view : Option View) (final : Option Final)
abbrev Out (α : Type) := Except Abort α × Party
def Party.Banned (p : Party) : Prop := (p.disk.lost ∨ 0 < p.disk.draw) ∧ p.disk.last = none
def Party.marks (p : Party) : Reply :=
  .marks (p.disk.mark.map fun m => (m.1, m.2.2)) (p.disk.commits.map fun m => (m.1, m.2.2))
    (p.disk.commits.bind fun m => p.disk.last.map fun l => (m.1, l.replies, l.finals))
/-- The bytes of the mark and of the commits. -/
def Party.prior (p : Party) : List Held := (p.disk.mark.map (·.2.1)).toList ++ (p.disk.commits.map (·.2.1)).toList
/-- Writes the parts noted. -/
def Party.keep (p : Party) (noted : Parts) : Party :=
  { p with disk.parts := (others p.disk.me p.disk.me).foldl (fun s i => (noted i).elim s (s.keep i)) p.disk.parts }
/-- The reply Complaint or Missing, if an item was false or a byte is lacking. -/
def Found.stop (f : Found) (L : Listed) (j : ℕ) : Option Reply :=
  (f.complaint.map .complaint).or (if lacking L j f.held = [] then none else some (.missing (lacking L j f.held)))
def RepliesFit (r : List (List Fq)) : Prop := r.map (·.length) = [5635, 5635, 5655, 1536]
def Reply.GoesOn : Reply → Prop
  | .accept .. | .commit .. | .proof .. | .ends .. | .vector .. => True
  | _ => False

namespace Setting
variable (E : Setting)

/-! ## What follows from a view or from four replies -/

def seeds (v : View) : ℕ → Bytes := E.setSeed (E.kd0 (E.lambda v.list)) v.list v.bytes
def U₀ (v : View) : Bytes := E.firstView (E.kd0 (E.lambda v.list))
def U₁ (v : View) : Bytes := v.o₁.elim (zeros 64) (E.nextView (E.U₀ v))
/-- The shares of both rounds at party j. -/
def rounds (j : ℕ) (v : View) (r : ℕ) : Round :=
  if r = 0 then E.squares (E.seeds v) j (E.U₀ v) else E.cubes (E.seeds v) j (E.U₀ v) (v.o₁.getD [])
def pair (p : Party) (v : View) : ℕ → Option Bytes := E.pairKey (E.kd0 (E.lambda v.list)) p.disk.σ p.disk.parts p.disk.me
def kd (Λ : Bytes) (r : List (List Fq)) : Bytes := E.G "kd" (E.kd0 Λ ++ r.foldl E.nextView (E.firstView (E.kd0 Λ)))
def body (f : Final) : Bytes := E.finalBody f.kd f.ρ f.t
def derive (L : Listed) (b : Held) (r : List (List Fq)) : Except Abort Final :=
  if ¬ RepliesFit r then .error .Malformed else
  let kd0 := E.kd0 (E.lambda L); let k := E.setSeed kd0 L b; let U := E.firstView kd0; let kd := E.kd (E.lambda L) r
  (factors (r[2]!.take 5635)).map fun f => ⟨kd0, kd, rhoOf (r[2]!.drop 5635), r[3]!,
    fun l => keyFrom f (E.stream (k l) (Calls.label "trit" U 0))
      fun s => E.stream (k l) (Calls.label "square-mask" U 0) s + if l = 0 then (r[0]!)[s]! else 0,
    fun l => E.key (k l) "signing-seed" kd⟩
/-- K_{j,i} and its name. -/
def signingPair (d : Disk) (f : Final) (i : ℕ) : Option Bytes :=
  (E.pairKey f.kd0 d.σ d.parts d.me i).map (E.key · "signing-pair" f.kd)
def pairName (d : Disk) (f : Final) (i : ℕ) : Bytes :=
  (E.partsOf d.σ d.parts d.me i).elim (zeros 64) fun x => E.G "pair-name" (f.kd0 ++ x)
/-- The set for (P, W), or its hash, if the party holds the pair key of P. -/
def gives (d : Disk) (f : Final) (P W : ℕ) (full : Bool) : Option Given :=
  (E.signingPair d f P).map fun key => E.give key f.kd d.me P W full (E.tagSet (f.seed P) f.kd W (f.piece W))
def addFinals (body : Bytes) (held shown : Sigs) : Sigs :=
  shown.foldl (fun s x => if x.1 ∉ s.map (·.1) ∧ E.Signed x.1 "final" body x.2 then s ++ [x] else s) held

/-! ## Part A (Algorithm 25) -/

variable (p : Party)
def Elsewhere (Λ : Bytes) : Prop := ∃ m ∈ p.disk.commits, E.lambda m.1 ≠ Λ
def serve (p : Party) (h : Hello) : Option Party :=
  if E.helloHash h ∈ p.served h.src then some p
  else if (p.served h.src).length < 4 then
    some { p with served := Function.update p.served h.src (p.served h.src ++ [E.helloHash h]) }
  else none
def onHellos (hs : List Hello) : Out Reply :=
  if ¬ (hs.map (·.src)).Nodup then (.error .Order, p) else
  let y := hs.foldl (fun (y : List Hello × Party) h =>
    if h.src ≠ p.disk.me ∧ E.ValidHello h then (E.serve y.2 h).elim y (y.1 ++ [h], ·) else y) ([], p)
  ((E.deal p.sk p.disk.σ p.disk.me p.disk.draw y.1).map fun x => .deal x.1 x.2, y.2)
def onList (L : Listed) (deals : List (Header × Item)) (fs : List Forward) (ws : List Window) : Out Reply :=
  let j := p.disk.me
  if ¬ E.ValidList L then (.error .Order, p) else
  if ¬ Fit 0 ws then (.error .Malformed, p) else
  if E.Elsewhere p (E.lambda L) then (.ok p.marks, p) else
  let f := E.gather p.disk.σ j p.disk.draw L deals fs p.prior
  if f.stop L j = none ∧ p.Banned then (.error .Order, p) else
  let p := p.keep f.parts
  match f.stop L j with
  | some r => (.ok r, p)
  | none =>
    let v := (p.view.filter fun v => E.lambda v.list = E.lambda L).getD
      ⟨L, f.held, none, [], zeros 64, zeros 64, zeros 64, [], none, [], [], [], [], []⟩
    ((E.sig p.sk j "accept" (E.lambda L)).map (.accept · ((E.rounds j v 0).points j ws)), { p with view := some v })
def onForward (L : Listed) (h : Hello) : Out Reply :=
  let j := p.disk.me
  if ¬ (E.ValidList L ∧ E.ValidHello h) then (.error .Order, p) else
  if E.Elsewhere p (E.lambda L) then (.ok p.marks, p) else
  let f := E.gather p.disk.σ j p.disk.draw L [] [] (p.prior ++ (p.view.map (·.bytes)).toList)
  if f.stop L j ≠ none ∨ h.src = j then (.error .Order, p) else
  match E.serve p h with
  | none => (.error .Order, p)
  | some p => ((E.forward p.sk p.disk.σ j L f.held h).map .forward, p)

/-! ## Part B (Algorithm 27) -/

/-- Runs a step on the view, or refuses if the party has none or is bound to another list. -/
def onView (f : View → Out Reply) : Out Reply :=
  match p.view with
  | some v => if E.Elsewhere p (E.lambda v.list) then (.error .Order, p) else f v
  | none => (.error .Order, p)
def onCommit (c : Option Certificate) (o : List Fq) (ws : List Window) : Out Reply := E.onView p fun v =>
  let j := p.disk.me; let Λ := E.lambda v.list
  if p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named Λ x then (.error .Order, p) else
  if o.length ≠ 5635 ∨ ¬ Fit 1 ws then (.error .Malformed, p) else
  let mark := p.disk.mark.or (c.map (v.list, v.bytes, ·))
  let v := if v.o₁ = some o then v else { v.forget with o₁ := some o }
  let sig := if ∃ m ∈ mark, E.lambda m.1 = Λ then (E.sig p.sk j "commit" Λ).map some else .ok none
  (sig.map (.commit · ((E.rounds j v 1).points j ws)), { p with disk.mark := mark, view := some v })
def onProve (o : List Fq) (ws : List Window) : Out Reply := E.onView p fun v =>
  let j := p.disk.me
  if o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none then (.error .Order, p) else
  let U₂ := E.nextView (E.U₁ v) o; let ctx := E.context U₂ ws
  let π := E.prove (E.seeds v) j (E.rounds j v) ctx ws
  (.ok (.proof π (tagsFor (E.pair p v) j fun key i => E.proofMac key ctx j i π)),
    { p with view := some { (if v.o₂ = o then v else v.forget) with
      o₂ := o, U₂, ctx, ws, proof := some π, proofs := [], ends := [] } })
def onEnds (shown : List Shown) : Out Reply := E.onView p fun v =>
  let j := p.disk.me
  if ¬ ∃ own ∈ v.proof, shown.map (·.1) = provers v.ws ∧ ∀ x ∈ shown, x.1 = j → x.2.1 = own then (.error .Order, p) else
  let bad := shown.filter fun x => x.1 ≠ j ∧ (¬ ∃ key ∈ E.pair p v x.1, E.proofMac key v.ctx x.1 j x.2.1 = x.2.2.1) ∧
    ¬ ∃ s ∈ x.2.2.2, E.Signed x.1 "proof" (v.ctx ++ str8 x.2.1.bytes) s
  if bad ≠ [] then (.ok (.complain (bad.map (·.1))), p) else
  match shown.mapM fun x => E.ends (E.seeds v) j (E.rounds j v) v.ctx v.ws x.1 x.2.1 with
  | .error a => (.error a, p)
  | .ok e =>
    let proofs := shown.map (·.2.1); let dp := E.proofsHash v.ctx (provers v.ws) proofs
    (.ok (.ends e.flatten (tagsFor (E.pair p v) j fun key i => E.endsMac key v.ctx dp j i e.flatten)),
      { p with view := some { v with proofs, ends := e.flatten } })
def onSignProof : Out Reply := E.onView p fun v =>
  (v.proof.elim (.error .Order) fun x => (E.sig p.sk p.disk.me "proof" (v.ctx ++ str8 x.bytes)).map .proofSig, p)
def onCubes (commits : Sigs) (ends : List (ℕ × List Fq × Bytes)) : Out Reply := E.onView p fun v =>
  let j := p.disk.me; let Λ := E.lambda v.list
  if ¬ E.Enough 3 "commit" Λ commits ∨ v.ends = [] then (.error .Order, p) else
  let dp := E.proofsHash v.ctx (provers v.ws) v.proofs
  let held (i : ℕ) := if i = j then some v.ends else (ends.reverse.find? fun x =>
    x.1 = i ∧ ∃ key ∈ E.pair p v i, E.endsMac key v.ctx dp i j x.2.1 = x.2.2).map (·.2.1)
  if ¬ Passes j (E.challenge v.ctx) v.ws v.proofs held fun r => if r = 0 then v.o₁.getD [] else v.o₂ then (.error .Proof, p) else
  let x := first 5635 (fun s => (E.rounds j v 1).m s + v.o₂[s]!) ++ first 20 (E.rand (E.seeds v) j (Calls.label "rho" (E.U₀ v) 0))
  (.ok (.vector x (tagsFor (E.pair p v) j fun key i => E.openMac key (E.kd0 Λ) 3 v.U₂ j i x)),
    { p with view := some { v with cubes := x }, disk.commits := p.disk.commits.or (some (v.list, v.bytes, commits)) })
def onKey (other : ℕ × List Fq) (tags : List Bytes) : Out Reply := E.onView p fun v =>
  let j := p.disk.me; let kd0 := E.kd0 (E.lambda v.list)
  if v.cubes = [] then (.error .Order, p) else
  match (do
    let o₃ ← E.opening j (E.pair p v) kd0 3 v.U₂ v.cubes other tags
    let f ← factors (o₃.take 5635)
    let t ← imageOf (rhoOf (o₃.drop 5635)) (keyFrom f (E.rounds j v 0).x (E.rounds j v 1).x)
    pure (o₃, t) : Except Abort _) with
  | .error a => (.error a, p)
  | .ok (o₃, t) =>
    let U₃ := E.nextView v.U₂ o₃
    (.ok (.vector t (tagsFor (E.pair p v) j fun key i => E.openMac key kd0 4 U₃ j i t)),
      { p with view := some { v with U₃, o₃, t } })
/-- To end on four replies, from which f is derived, with the final signatures shown. -/
def ending (f : Final) (r : List (List Fq)) (shown : Sigs) : Out Reply :=
  let j := p.disk.me
  if ∃ old ∈ p.final, old.kd ≠ f.kd then (.error .Order, p) else
  match E.sig p.sk j "final" (E.body f) with
  | .error a => (.error a, p)
  | .ok s =>
    let l := p.disk.last.getD ⟨r, [(j, s)], fun _ _ => none, false⟩
    (.ok (.final s ((others j j).flatMap fun P => (others j P).filterMap fun W =>
        E.gives p.disk f P W ((if P < W then (givers P W).1 else (givers P W).2) = j))),
      { p with disk.last := some { l with finals := E.addFinals (E.body f) l.finals shown }, final := some f })
def onFinal (other : ℕ × List Fq) (tags : List Bytes) : Out Reply := E.onView p fun v =>
  if v.t = [] then (.error .Order, p) else
  match (do
    let t ← E.opening p.disk.me (E.pair p v) (E.kd0 (E.lambda v.list)) 4 v.U₃ v.t other tags
    let r := [v.o₁.getD [], v.o₂, v.o₃, t]
    let f ← E.derive v.list v.bytes r
    pure (f, r) : Except Abort _) with
  | .error a => (.error a, p)
  | .ok (f, r) => E.ending p f r []

/-! ## The end, repair and pairing (Algorithm 28) -/

def onRepair (L : Listed) (deals : List (Header × Item)) (fs : List Forward) (r : List (List Fq)) (finals commits : Sigs) :
    Out Reply :=
  let j := p.disk.me; let Λ := E.lambda L
  if ¬ E.ValidList L then (.error .Order, p) else
  if ¬ RepliesFit r then (.error .Malformed, p) else
  if E.Elsewhere p Λ then (.ok p.marks, p) else
  if ¬ (E.Enough 3 "commit" Λ commits ∧
      E.Enough 2 "final" (E.finalBody (E.kd Λ r) (rhoOf (r[2]!.drop 5635)) r[3]!) finals) then (.error .Order, p) else
  let found := E.gather p.disk.σ j p.disk.draw L deals fs p.prior
  let p := p.keep found.parts
  match found.stop L j, E.derive L found.held r with
  | some x, _ => (.ok x, p)
  | none, .error a => (.error a, p)
  | none, .ok f => E.ending { p with disk.commits := p.disk.commits.or (some (L, found.held, commits)) } f r finals
def onPairWith (h : Header) (x : Item) : Out Reply :=
  let j := p.disk.me
  match p.final, (E.openDeal p.disk.σ j p.disk.draw h x).filter (·.length = 96) with
  | some f, some b =>
    let p : Party := { p with disk.parts := p.disk.parts.keep h.src ⟨h.draw, b.drop 64⟩ }
    ((E.sig p.sk j "final" (E.body f)).map
      (.final · ((others j h.src).filterMap fun W => E.gives p.disk f h.src W true)), p)
  | _, _ => (.error .Order, p)
def onTags (P W : ℕ) : Out Reply :=
  (match p.final with
    | none => .error .Order
    | some f => if P = p.disk.me ∨ W = p.disk.me ∨ P = W then .error .Order else
      (E.gives p.disk f P W true).elim (.error .Key) (.ok ∘ .given), p)
/-- Writes the set x about W from g, if none is held and its MAC, length and values hold. -/
def takeSet (d : Disk) (f : Final) (W g : ℕ) (s : Sets) (x : Given) : Sets :=
  match (E.signingPair d f g).bind (E.openGiven · f.kd d.me x) with
  | some b => if x.src = g ∧ x.about = W ∧ x.full ∧ s W g = none ∧ IsSet b then s.put W g (b, E.setHash f.kd d.me W b) else s
  | none => s
/-- Writes the set of the other giver for g too, if x is its hash. -/
def takeHash (d : Disk) (f : Final) (W g other : ℕ) (s : Sets) (x : Given) : Sets :=
  match (E.signingPair d f g).bind (E.openGiven · f.kd d.me x), s W other with
  | some b, some y => if x.src = g ∧ x.about = W ∧ ¬ x.full ∧ s W g = none ∧ b = y.2 then s.put W g y else s
  | _, _ => s
def takeTags (d : Disk) (f : Final) (given : List Given) (s : Sets) : Sets :=
  (others d.me d.me).foldl (fun s W => let g := givers d.me W
    given.foldl (fun s x => E.takeHash d f W g.2 g.1 (E.takeHash d f W g.1 g.2 s x) x)
      (given.foldl (fun s x => E.takeSet d f W g.2 (E.takeSet d f W g.1 s x) x) s)) s
/-- **The delivery.** -/
def finish (x : Bytes) : Out Unit :=
  match Delivery.read.all (unstamped x), p.final, p.disk.last with
  | none, _, _ => (.error .Malformed, p)
  | some y, some f, some l =>
    let j := p.disk.me
    let l := { l with finals := E.addFinals (E.body f) l.finals y.finals, sets := E.takeTags p.disk f y.given l.sets }
    if l.finals.length < 3 then (.error .Order, { p with disk.last := some l }) else
    if ¬ y.last ∧ ∃ W ∈ others j j, l.sets W (givers j W).1 = none ∨ l.sets W (givers j W).2 = none then
      (.error .Tag, { p with disk.last := some l })
    else (.ok (), { p with disk.last := some { l with ended := true } })
  | _, _, _ => (.error .Order, p)

/-! ## Requests -/

def step : Step → Out Reply
  | .start => ((E.hello p.sk p.disk.σ p.disk.me p.disk.draw).map .hello, p)
  | .hellos l => E.onHellos p l
  | .list L d f w => E.onList p L d f w
  | .forward L h => E.onForward p L h
  | .commit c o w => E.onCommit p c o w
  | .prove o w => E.onProve p o w
  | .ends l => E.onEnds p l
  | .signProof => E.onSignProof p
  | .cubes c e => E.onCubes p c e
  | .key v t => E.onKey p v t
  | .final v t => E.onFinal p v t
  | .tags P W => E.onTags p P W
  | .repair L d f r s c => E.onRepair p L d f r s c
  | .pairWith h x => E.onPairWith p h x
  | .marks => (.ok p.marks, p)
/-- The view that a request under At must name. -/
def viewFor (v : View) : Step → Option Bytes
  | .commit .. => some (E.U₀ v)
  | .prove .. => some (E.U₁ v)
  | .ends .. | .signProof | .cubes .. => some v.ctx
  | .key .. => some v.U₂
  | .final .. => some v.U₃
  | _ => none
def steps (p : Party) : List Step → Out Reply
  | [] => (.error .Malformed, p)
  | [s] => E.step p s
  | s :: l => match E.step p s with
    | (.ok r, p') => if r.GoesOn then steps p' l else (.ok r, p')
    | y => y
def request : Request → Out Reply
  | .one s => E.step p s
  | .on U s => E.onView p fun v => match E.viewFor v s with
    | none => (.error .Malformed, p)
    | some own => if own = U then E.step p s else (.error .Order, p)
  | .whole l => E.steps p l
/-- **An answer**: the digest of the party's number and the request with its stamp, then the reply. -/
def answer (x : Bytes) : Out Bytes :=
  match Request.read x with
  | none => (.error .Malformed, p)
  | some r => let y := E.request p r
    (y.1.map fun z => E.G "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 x) ++ z.bytes, y.2)
def nameCoordinator (key : Bytes) : Out Unit :=
  if key.length ≠ 1952 then (.error .Key, p) else
  if E.nameOf key ∈ p.disk.named then (.ok (), p) else
  if 64 ≤ p.disk.named.length then (.error .Key, p) else (.ok (), { p with disk.named := p.disk.named ++ [E.nameOf key] })

/-- The stored keys of Table 7 of specs/nunatak-stateless.md, with R_k = R. Names and marks are left out only if nothing is lacking and no key has a name. -/
def storedBytes (d : Disk) (f : Final) (l : Last) : Bytes :=
  let j := d.me
  let set (W g : ℕ) : Bytes := (l.sets W g).elim [] (·.1)
  let form (W : ℕ) : ℕ := let a := set W (givers j W).1; let b := set W (givers j W).2
    if a = [] then (if b = [] then 0 else 2) else if b = [] then 1 else if a = b then 4 else 3
  let marks := (∑ i ∈ Finset.range 4, if i ≠ j ∧ E.signingPair d f i = none then 2 ^ i else 0) :: (others j j).map form
  let names := four (E.pairName d f)
  let x := n1 j ++ f.kd ++ (four fun i => if i = j then zeros 32 else f.seed i).flatten ++
    (four fun i => (E.signingPair d f i).getD (zeros 32)).flatten ++ E.cookie d.σ f.kd ++ publicKey f.ρ f.t ++
    (List.ofFn (low fun i => f.t[i.val]!)).flatMap (fun v => le 2 (4096 - v).toNat) ++
    (others j j).flatMap (fun i => (first 2816 (f.piece i)).flatMap (le 3 ·.val)) ++
    (others j j).flatMap (fun W => set W (givers j W).1 ++ if form W = 4 then [] else set W (givers j W).2) ++
    (if marks = [0, 4, 4, 4] ∧ names = four fun _ => zeros 64 then [] else names.flatten ++ marks.flatMap n1) ++ n4 E.rules
  x ++ E.G "stored-keys" x
/-- The stored keys, once the end is noted and if ExpandA ends on ρ. -/
def stored : Option Bytes :=
  p.final.bind fun f => p.disk.last.bind fun l => if l.ended ∧ Expands f.ρ then some (E.storedBytes p.disk f l) else none

/-! ## A restart (Algorithm 29) -/

/-- Step 3. -/
def SoundDisk (d : Disk) : Prop :=
  let Holds (L : Listed) (b : Held) := E.ValidList L ∧ ∀ x ∈ needed L d.me, ∃ y ∈ b x.1 x.2, E.Meets L x y
  (d.last.isSome → d.commits.isSome) ∧ (∀ j, ∀ x ∈ d.parts j, x.draw < 4) ∧
  (∀ m ∈ d.mark, Holds m.1 m.2.1 ∧ E.Certifies d.named (E.lambda m.1) m.2.2) ∧
  ∀ m ∈ d.commits, Holds m.1 m.2.1 ∧ E.Enough 3 "commit" (E.lambda m.1) m.2.2
/-- Step 4. -/
def SoundLast (j : ℕ) (f : Final) (l : Last) : Prop :=
  l.finals.Distinct ∧ (∀ x ∈ l.finals, E.Signed x.1 "final" (E.body f) x.2) ∧ j ∈ l.finals.map (·.1) ∧
  (l.ended → 3 ≤ l.finals.length) ∧ ∀ W g, ∀ x ∈ l.sets W g, E.setHash f.kd j W x.1 = x.2
end Setting

namespace Calls
variable (C : Calls) (j : ℕ) (u : Purpose) (sk : Bytes)
/-- Step 2. -/
def on (d : Disk) : Except Abort Party :=
  if j < 4 ∧ C.Serves u ∧ C.secretName sk = some (C.nameOf u.ids[j]!) ∧ d.rules = u.rules ∧ d.π = C.digest u ∧ d.me = j then
    .ok ⟨sk, d, fun _ => [], none, none⟩ else .error .Key
def drawn (d : ℕ) (fresh : Bytes) : Except Abort Party :=
  C.on j u sk (.start u.rules (C.digest u) j d (0 < d) (C.purposeSeed sk (C.digest u) d fresh))
def redraw (d : ℕ) (fresh : Bytes) : Except Abort Party := if d = 0 ∨ 4 ≤ d then .error .Key else C.drawn j u sk d fresh
def afterLoss (x : Bytes) : Except Abort Party := do let d ← C.readHead x; C.on j u sk { d with lost := true }
def restore (x : Bytes) : Except Abort Party := do
  let p ← C.on j u sk (← C.readDisk x)
  if ¬ (C.env u).SoundDisk p.disk then .error .Key else
  match p.disk.commits, p.disk.last with
  | some m, some l => match (C.env u).derive m.1 m.2.1 l.replies with
    | .ok f => if (C.env u).SoundLast j f l then .ok { p with final := some f } else .error .Key
    | .error _ => .error .Key
  | _, _ => .ok p
end Calls

/-! ## The published key (section 14.8) -/

structure Published where (kd ρ : Bytes) (t : List Fq) (finals : Sigs)
def Published.bytes (x : Published) : Bytes := x.kd ++ x.ρ ++ valueBytes x.t ++ x.finals.bytes
def Published.read : Reads Published := do
  let kd ← take 64; let ρ ← take 32; let t ← values 1536; let s ← Sigs.read; pure ⟨kd, ρ, t, s⟩
/-- The public key, if n distinct parties of the purpose signed the values. -/
def Calls.shows (C : Calls) (u : Purpose) (n : ℕ) (x : Published) : Option Bytes :=
  if C.Serves u ∧ x.t.length = 1536 ∧ (C.env u).Enough n "final" (C.finalBody x.kd x.ρ x.t) x.finals then
    some (publicKey x.ρ x.t) else none
def Party.published (p : Party) : Option Published :=
  p.final.bind fun f => p.disk.last.map fun l => ⟨f.kd, rhoOf (l.replies[2]!.drop 5635), l.replies[3]!, l.finals⟩

end Refine.StatelessKeygen
