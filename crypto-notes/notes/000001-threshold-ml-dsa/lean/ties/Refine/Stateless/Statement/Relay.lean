import Refine.Stateless.Statement.Requests
/-!
# The reduction to the model's sessions

The moves of the game on the code (Statement.Game), and a program that answers them with the model's asks alone. It knows what
the adversary named, it holds the keys of cookies and directed MACs, and it notes a request whose facts all hold, one of them
under a cookie or MAC on a fact that its honest giver did not report. It reads each message as the crate does, asks how many of its tags hold, tests the claims of
a corrupt sender on the values that the model shows, and writes the model's replies as bytes.
-/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (cOf)
open Refine.Nunatak (H sigBytes)
open nunatak_stateless (Abort)

/-! ## The moves -/

/-- What a corrupt dealer adds to the tags that it gives each prover. -/
abbrev Errors := Party → Item → Poly → Tag
inductive Move
  /-- Steps 1 to 5 of a session for nonces, named by a request Start. -/
  | nonces (rq : Slice U8)
  /-- Steps 1 to 5 of a session for attempts, with the requests Start for E₁ and E₂. -/
  | attempts (rq₁ rq₂ : Slice U8) (err : Errors)
  /-- Steps 6 to 9 of the session for attempts k that passed, with the messages of a corrupt sender. -/
  | step6 (k : ℕ) | step7 (k : ℕ) (m6 : Slice U8) | step8 (k : ℕ) (m7 : Slice U8) | step9 (k : ℕ) (m6 m8 : Slice U8)
/-- A reply or an abort, or none if the move is not played. -/
abbrev Said (α : Type) := Option (Except Abort α)
/-- The replies: g with the evaluators' reports; w₁ with the tags that a corrupt evaluator gets; a message with its sender's
reports; and at step 9 the reports and the signature. -/
abbrev Move.Reply : Move → Type
  | .nonces _ => Said (List (Vec 5 (ZMod 8)) × List Bytes)
  | .attempts .. => Said (List (Vec 6 (ZMod 16) × (Poly → Tag)))
  | .step6 _ => Said Bytes
  | .step7 .. | .step8 .. => Said (Bytes × List Bytes)
  | .step9 .. => Said (List Bytes × Option Bytes)
/-- The session and the facts of a request Start of this kind. -/
def started (attempts : Bool) (rq : Slice U8) : Option (Listing × List Offered) := match readAsked (bytes rq.val) with
  | some (.start s l) => if s.attempts = attempts then some (s, l) else none
  | _ => none

/-! ## The relay -/

/-- A session for attempts that passed, with the dealer's errors and w₁. -/
structure Passed where (s : Listing) (err : Errors) (w1 : Item → Vec 6 (ZMod 16))
/-- The sessions that passed, the values of g that were shown, the facts that honest parties reported, and whether all facts of
a request held, one of them on another fact. -/
structure Notes where
  (passed : List Passed) (g : Bytes × Index → Vec 5 (ZMod 8)) (made : List (ℕ × Bytes × Told)) (forged : Bool)
abbrev Below := Prog Ask Ask.Reply
/-- A move, which keeps its notes when it aborts, or when it is not played (none). -/
abbrev Run := ExceptT (Option Abort) (StateT Notes Below)
def ask (x : Ask) : Run x.Reply := monadLift (call x : Below x.Reply)
/-- A step that the model answers, or else the abort e. -/
def need {α : Type} (e : Option Abort) (x : Run (Option α)) : Run α := do (← x).elim (throw e) pure

variable (a : Rho × Mat) (t : Vec 6 Fq) (J : Party) (n : Named) (Z : Seals)
abbrev muAt (s : Listing) : Bytes := muOf H (.of a t) s.msg
/-- The reports of e on these facts. -/
def reports (s : Listing) (e : Party) (fs : List Told) : Run (List Bytes) := do
  modify fun N => { N with made := fs.map (e.val, muAt a t s, ·) ++ N.made }
  pure (fs.map (Z.report (muAt a t s) e))
/-- The honest evaluator e takes the facts l. A forgery is noted only if all of them hold, since the crate refuses at the first
that does not: so a request is noted only if its first unreported fact holds. -/
def takes (s : Listing) (e : Party) (l : List Offered) : Run Unit := do
  let mu := muAt a t s
  let N ← get
  if (∀ x ∈ l, Z.Holds mu s e x) ∧
      ∃ x ∈ l, ∃ o ∈ (if x.proof.isLeft then [e.val] else s.others e), o ≠ J ∧ (o, mu, x.fact) ∉ N.made then
    set { N with forged := true }
  match Z.needed mu s e l with
  | .ok _ => pure ()
  | .error r => throw (some r)
section Session
variable (p : Passed)
abbrev chalAt (i : Item) : Fin 256 → ℤ := cOf H (muAt a t p.s) (p.w1 i)
/-- A value of the model on the polynomials ps, with the tag of the honest prover P for W and the dealer's errors. -/
def written (P W : Party) (i : Item) (ps : List Poly) (v : Polys) : Bytes := claimBytes ps v
  (expectedTag (n.tagKey P W) (label (muAt a t p.s)) i (chalAt a t p i) ps.toFinset v +
    if p.s.model.D = J then (ps.map fun r => p.err P (maskAt i r) r).sum else 0)
def bytes6 (m : Claims) : Bytes := p.s.listed.flatMap fun i =>
  (m i).elim [] fun cl => written a t J n p p.s.model.E₂ p.s.model.E₁ i lows cl.val
def bytes7 (m : Claims) : Bytes := p.s.listed.flatMap fun i => (m i).elim [] fun cl =>
  let w := written a t J n p p.s.model.E₁ p.s.model.E₂ i
  if cl.ps = univ then 2 :: (w lows cl.val ++ w highs cl.val) else if cl.ps = lowPolys then 1 :: w lows cl.val else
    ((List.finRange 6).find? (.inr · ∈ cl.ps)).elim [] fun r => 0 :: r.castLE (by norm_num) :: w [.inr r] cl.val
def bytes8 (m : Finals) : Bytes := (p.s.listed.map (·.1)).dedup.flatMap fun ν =>
  let w := written a t J n p p.s.model.E₂ p.s.model.E₁
  match (p.s.listed.filter (·.1 = ν)).findSome? fun i => (m i).map (i, ·) with
  | none => [0]
  | some (i, cl, none) => ((List.finRange 5).find? (.inl · ∈ cl.ps)).elim [] fun r =>
      1 :: (le 4 i.2 ++ r.castLE (by norm_num) :: w i [.inl r] cl.val)
  | some (i, cl, some (u, k)) => 2 :: (le 4 i.2 ++ w i highs cl.val ++ bitPack 3 (fun j => (u j).val) ++
      bitPack 8 fun j => (k j + 126).toNat)
/-- The claims of a reading by item: two entries on one item make one claim. -/
def claimsOf (es : List Entry) : Claims := fun i => match es.filter (·.i = i) with
  | [] => none
  | l => some ⟨l.foldr (·.claim.ps ∪ ·) ∅, (l.map (·.claim.val)).sum, (l.map (·.claim.tag)).sum⟩
def finalsOf (es : List Entry) : Finals := fun i => (es.find? (·.i = i)).map fun e =>
  (e.claim, match e.test with | .final u m => some (u, fun k => (m k : ℤ) - 126) | _ => none)
/-- The honest evaluator W takes the entries in order. If the sender is J, the claims are tested on the values that W finds,
where shown gives the part of piece J. last is the test of a release that remains. -/
def judge (W : Party) (r : Reading) (shown : Claims) (last : List Entry → Run Unit) : Run Unit := do
  let k ← need none (ask (.check p.s.model W (r.1.map fun e => (e.i, e.claim))))
  let g := (← get).g
  let found (e : Entry) : Polys := polys 0 (fun j => ((shiftOf a.2 (g (muAt a t p.s, e.i.1)) j).val : Fq)) + e.claim.val +
    ∑ j ∈ univ.erase W, if j = J then (shown e.i).elim 0 (·.val)
      else partOf a.2 n.key n.pieces (muAt a t p.s) (chalAt a t p e.i) j e.i
  r.1.zipIdx.forM fun (e, j) => do
    if k ≤ j then throw (some .Tag)
    if p.s.model.other W = J then (e.claims t (chalAt a t p e.i) (p.w1 e.i) (found e)).elim (pure ()) (throw <| some ·)
    if e.test matches .final .. then last (r.1.take (j + 1))
  r.2.elim (pure ()) (throw <| some ·)
/-- The message of step 6: the corrupt sender's, or the honest one's. -/
def heard6 (m6 : Bytes) : Run Bytes :=
  if p.s.model.E₂ = J then pure m6 else bytes6 a t J n p <$> need none (ask (.step6 p.s.model))
/-- Step 7 at the honest E₁: the entries that it took, and the model's reply. -/
def seven (m6 : Bytes) : Run (List Entry × Claims) := do
  let r := read6 p.s.listed (← heard6 a t J n p m6)
  judge a t J n p p.s.model.E₁ r (fun _ => none) fun _ => pure ()
  pure (r.1, ← need none (ask (.step7 p.s.model (claimsOf r.1))))
/-- Step 8 at the honest E₂, likewise. If E₁ is honest and stops, no message comes. -/
def eight (m7 : Bytes) : Run (List Entry × Finals) := do
  let x ← if p.s.model.E₁ = J then pure m7 else
    tryCatch ((bytes7 a t J n p ·.2) <$> seven a t J n p []) fun _ => throw none
  let r := read7 p.s.listed [] x
  judge a t J n p p.s.model.E₂ r (← need none (ask (.step6 p.s.model))) fun _ => pure ()
  pure (r.1, ← need none (ask (.step8 p.s.model (claimsOf r.1))))
/-- The facts of step 8, in the order in which E₂ meets them. -/
def facts8 (es : List Entry) (m : Finals) : List Told := (p.s.listed.map (·.1)).dedup.flatMap fun ν =>
  ((es.filter fun e => e.i.1 = ν ∧ (e.test matches .window | .low)).flatMap fun e => failed e.i) ++
    if ∃ i : Item, i.1 = ν ∧ ∃ x ∈ m i, x.2 = none then [.high ν] else []
end Session
/-- The session k, for a step of the honest evaluator that speaks. -/
def passedAt (k : ℕ) (speaks : Session → Party) : Run Passed := do
  let p ← need none (pure (← get).passed[k]?)
  if speaks p.s.model = J then throw none
  pure p
def answer : (m : Move) → Run (match m with
    | .nonces _ => List (Vec 5 (ZMod 8)) × List Bytes | .attempts .. => List (Vec 6 (ZMod 16) × (Poly → Tag))
    | .step6 _ => Bytes | .step7 .. | .step8 .. => Bytes × List Bytes | .step9 .. => List Bytes × Option Bytes)
  | .nonces rq => do
    let (s, _) ← need none (pure (started false rq))
    if ¬ s.Valid then throw (some .Order)
    let shown ← need none (ask (.nonces s.model))
    let g (i : Item) := (shown i.1).getD 0
    modify fun N => { N with g := fun x => if x.1 = muAt a t s then (shown x.2).getD (N.g x) else N.g x }
    let told := s.listed.map fun i => .rounding i.1 (g i)
    pure (s.listed.map g, (← ([s.model.E₁, s.model.E₂].filter (· ≠ J)).mapM (reports a t Z s · told)).flatten)
  | .attempts rq₁ rq₂ err => do
    let (s, l₁) ← need none (pure (started true rq₁))
    let (s', l₂) ← need none (pure (started true rq₂))
    if s' ≠ s then throw none
    if ¬ s.Valid then throw (some .Order)
    if s.model.E₁ ≠ J then takes a t J Z s s.model.E₁ l₁
    if s.model.E₂ ≠ J then takes a t J Z s s.model.E₂ l₂
    let shown ← need none (ask (.attempts s.model))
    modify fun N => { N with passed := N.passed ++ [⟨s, err, fun i => ((shown i).getD 0).1⟩] }
    pure (s.listed.map fun i => (shown i).getD 0)
  | .step6 k => do heard6 a t J n (← passedAt J k (·.E₂)) []
  | .step7 k m6 => do
    let p ← passedAt J k (·.E₁)
    let (_, m) ← seven a t J n p (bytes m6.val)
    pure (bytes7 a t J n p m, ← reports a t Z p.s p.s.model.E₁
      (p.s.listed.flatMap fun i => (m i).elim [] fun cl => if cl.ps = univ then [] else failed i))
  | .step8 k m7 => do
    let p ← passedAt J k (·.E₂)
    let (es, m) ← eight a t J n p (bytes m7.val)
    pure (bytes8 a t J n p m, ← reports a t Z p.s p.s.model.E₂ (facts8 p es m))
  | .step9 k m6 m8 => do
    let p ← passedAt J k (·.E₁)
    let (es, m) ← seven a t J n p (bytes m6.val)
    let x ← if p.s.model.E₂ = J then pure (bytes m8.val) else
      tryCatch ((bytes8 a t J n p ·.2) <$> eight a t J n p []) fun _ => throw none
    let r := read9 p.s.listed (p.s.listed.filter fun i => ∃ cl ∈ m i, cl.ps = univ) x
    let nine (l : List Entry) := need (some .Verify) (ask (.step9 p.s.model (claimsOf es) (finalsOf l)))
    judge a t J n p p.s.model.E₁ r m fun l => do let _ ← nine l
    let σ ← nine r.1
    pure (← reports a t Z p.s p.s.model.E₁ ((r.1.filter fun e => e.test matches .resp).map fun e => .high e.i.1),
      (p.s.listed.findSome? σ).map sigBytes)
/-- The result of a move as a reply. -/
def said {α : Type} : Except (Option Abort) α → Said α
  | .ok y => some (.ok y)
  | .error e => e.map .error
/-- The host of the reduction. No party exists if ExpandA passes its bound on ρ. -/
def relay (alive : Prop) (m : Move) (N : Notes) : Below (m.Reply × Notes) :=
  if alive then (fun r => (by cases m <;> exact said r.1, r.2)) <$> (answer a t J n Z m).run.run N
  else pure (by cases m <;> exact none, N)

end Refine.Stateless.Code
