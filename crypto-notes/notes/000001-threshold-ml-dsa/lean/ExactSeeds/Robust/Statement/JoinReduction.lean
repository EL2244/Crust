import ExactSeeds.Robust.Statement.JoinDesk
/-! # From batches in rounds to ideal batches: the reduction

The reduction runs the forger once, against the game of `Robust/Statement/Parties`. It simulates batches as `Robust/Statement/JoinDesk` says.
Asks on runs, audits and items pass on under other numbers, and calls of the oracle of runs pass on unchanged. It follows the views of
each party by the order of acts, on the answers that it gets. It simulates accounts and answers itself, with an oracle of its own: a
message is drawn from the shape of the statement, and an answer from the values on `C`, which read known streams only. It knows no key.

Its cost is that of the forger, of the simulators with their draws, of the walk along the table, of the tests on whole forms, and of the
public rules and programs of the set-up. No claim counts these costs. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common
open RobustTools (Extra Checks Accounting veil)
open Engine (front cells)
open Setup

section Reduction
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
/-- The preparation reads carried coefficients as residues in `[0, q)`. -/
def residues {N : ℕ} (r : BatchReq N) (m : Made) : Made :=
  { m with nonces := fun a t =>
      let p := r.attempts.getD a default
      if (if t.val < 768 then p.1.1 else p.2.1) = 0 then m.nonces a t else ((m.nonces a t : Fq).val : ℤ) }
/-- One rule for all matrices: the adversary's values name the matrix and the request. -/
def rule : Rule where
  Z := (A : Mat) × ((J A).ρ (h A)).Z × BatchReq Γ.N
  Coins := (A : Mat) × ((J A).ρ (h A)).Coins
  coins z m := (⟨z.1, ·⟩) <$> ((J z.1).ρ (h z.1)).coins z.2.1 (residues z.2.2 m)
  place ω := ((J ω.1).ρ (h ω.1)).place ω.2
  number ω := ((J ω.1).ρ (h ω.1)).number ω.2
variable (W : World) (A : Mat)
/-- The simulated batches, all that the forger has fixed, the inputs in the order in which the ideal game got their batches; for each party the
number of salts, its books with no true points, the batches on which it waits and its notes; the seats of tallies as far as they have shown,
the answers on summaries, and the table of the oracle of accounts. -/
structure Clerk where
  (inner : (J A).Inner' (h A)) (known : Option ((J A).Seeds × (G.H → G.Wires))) (names : List (J A).E.Name)
  (salts : G.H → ℕ) (books : G.H → List (J A).Book) (waits : G.H → ℕ → Bool) (notes : G.H → Notes (G := G))
  (tally : G.tallies.State) (said : G.accounts.veils.Said) (table : (z : (J A).Hash) → Option z.Ans)
/-- The answers of the game with ideal batches. -/
abbrev Heard : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Type := Two (Two W.R Engine.Hash.Ans) fun _ => G.Answer (rule J h)
def ask (x : G.Ask (rule J h)) : G.Caller (rule J h) W (G.Answer (rule J h)) := call (R := Heard J h W) (.inr x)
def hashes (z : G.Hash) : G.Caller (rule J h) W z.Ans := call (R := Heard J h W) (.inl (.inr z))
variable {J h A} (w : Clerk J h A)
/-- The known streams of runs. -/
def Clerk.streams : G.Streams := w.known.elim (Classical.arbitrary _) (·.1.2.2)
/-- The number in the ideal game of batch `n` of party `i`. -/
def Clerk.number (i : G.H) (n : ℕ) : ℕ := (w.books i)[n]?.elim 0 (w.names.idxOf ·.x)
/-- The values of batches come from the ideal game. An offer holds the known masks and blinds under the name of its batch. -/
def Clerk.back : (J A).Back (h A) _ (Heard J h W) :=
  let number (rid : (J A).E.Dg) : ℕ := (w.inner.desk.state.1.records rid).elim 0 (w.names.idxOf ·.x)
  let request (rid : (J A).E.Dg) : BatchReq Γ.N :=
    (w.inner.desk.state.1.records rid).elim ⟨∅, none, 0, 0, 0, []⟩ ((J A).π.reading.req ·.req.prog)
  let t := w.streams
  { offer y := do
      let label := (J A).digest y.rid
      match ← ask J h W (.offer ⟨number y.rid, ⟨A, y.z, request y.rid⟩, y.named, fun i => t.mask (label, i),
          fun i => t.blind ((label, i.1), i.2)⟩) with
      | .digest g => pure ((J A).digest.symm g)
      | _ => sample (unif _)
    go g _ _ := (fun _ => Held.empty _) <$> ask J h W (.go ((J A).digest g))
    spoil rid B held := do
      match ← ask J h W (.plain (.spoil (number rid))) with
      | .plain (.spoils (some (m, ζ, ω))) =>
        let coins := update (β := fun A => Option ((J A).ρ (h A)).Coins) (fun _ => none) ω.1 (some ω.2) A
        pure ({ held with spoils := fun _ => coins.map (residues ((J A).π.reading.req B.req.prog) m, ζ, ·) }, fun
          | .large, c => if (B.req.prog.reads .large c).isSome then (J A).D.toQ (m.nonces c.1 c.2) else 0
          | _, _ => 0)
      | _ => pure (held, B.car) }
/-- A call of the batches. -/
def Clerk.engine (c : (J A).extra.Call) : G.Caller (rule J h) W (Extra.Call.Ans (J A).extra c × Clerk J h A) :=
  (fun y => (y.1, { w with inner := y.2 })) <$> simulate (w.back W) c w.inner
/-- Party `i` ends its batch `n`. If it is ready, the ideal game gets the points of `C⁺`, and the asks on what gives no output. -/
def Clerk.ends (i : G.H) (n : ℕ) (B : (J A).Book) (out : Option (J A).E.Result) : G.Caller (rule J h) W (Clerk J h A) := do
  let y : (J A).E.Outs := ((w.inner.desk.state.1.records B.rid).bind (·.first)).elim 0 (·.2)
  let pass := ∃ o ∈ out, w.inner.desk.went B.rid = some o.digest
  let _ ← ask J h W (.verdict i (w.number i n) pass fun l => (J A).spread fun s x => y s x ((J A).holder l))
  let _ ← (out.elim [] fun o => unused i (w.number i n) B.req ((J A).gives B.x o.shown)).foldlM (fun _ x => ask J h W (.plain x)) .refused
  pure { w with books := update w.books i ((w.books i).set n { B with out := out }), waits := update w.waits i (update (w.waits i) n false) }
/-- What stands behind the order of acts for a party whose answer `y` is known. A seat gets its entry and salt as they show. -/
def relay (y : G.Answer (rule J h)) : G.Side noRule _ (Heard J h W) G.tallies.State where
  rules _ x := pure (match y with | .refused | .plain .refused => .refused | _ => .done, x)
  sends _ _ _ _ x := pure (match y with | .sent m _ => m | _ => 0, x)
  commits _ j u t x := pure (match y with
    | .sent _ (some d) => (some d, x.put u.g j ⟨u.frame t, 0, Classical.arbitrary _, none, False, False, False⟩)
    | _ => (none, x))
  reveals j g root x := pure (match y, x.seat g j with
    | .revealed z, some s => (some z, x.put g j { s with m := z.1, salt := z.2, root := some root })
    | _, _ => (none, x))
  passes j g E x := (x.test g False j E).via fun z => hashes J h W (.tally z)
  proves _ _ _ _ x := pure (none, x)
  answers _ _ _ _ x := pure (0, x)
/-- The ask `x` goes to the ideal game, and the notes of party `i` follow by the ask `x'` in its own numbers. -/
def Clerk.follows (pk : Online.Key) (i : G.H) (x : G.Ask (rule J h)) (x' : G.Ask noRule) : G.Caller (rule J h) W ((J A).Answer × Clerk J h A) := do
  let y ← ask J h W x
  let r ← front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (hashes J h W) (fun z => (W.hash z).via fun q => call (R := Heard J h W) (.inl (.inl q)))
    pk (relay W y) (.inr x') (mem (w.books i) (w.notes i), w.tally)
  pure (.of (J A) y, { w with notes := update w.notes i ((w.notes i).after i r.2.1), tally := r.2.2 })
/-- A program on the oracle of accounts, answered from the table. -/
def Clerk.counts {α : Type} (p : Prog (Empty ⊕ (J A).Hash) (Two (fun _ => Unit) Setup.Hash.Ans) α) : G.Caller (rule J h) W (α × Clerk J h A) :=
  (fun y => (y.1, { w with table := y.2 })) <$> (p.serve (keeps (J A).uniform) w.table).via (·.elim)
/-- The answers to the forger. The books hold requests in the party's own numbers. A start first runs on the simulated batches, and this step
is undone if the party refuses. The ideal game keeps the request of this batch. -/
def clerk (pk : Online.Key) : (x : (J A).Calls) → Clerk J h A → G.Caller (rule J h) W ((J A).Answers x × Clerk J h A)
  | .inl (.inl z), w => w.engine W (.inl z)
  | .inl (.inr (.inl z)), w => (·, w) <$> hashes J h W z
  | .inl (.inr (.inr z)), w => w.counts W (call (R := Two (fun _ : Empty => Unit) Setup.Hash.Ans) (.inr z))
  | .inr x, w =>
    let no : G.Caller (rule J h) W ((J A).Answer × Clerk J h A) := pure (.refused, w)
    let mine (z : (J A).Hash) := call (R := Two (fun _ : Empty => Unit) Setup.Hash.Ans) (.inr z)
    let pass (x : G.Ask (rule J h)) := (fun y => (Answer.of (J A) y, w)) <$> ask J h W x
    let book (i : G.H) (n : ℕ) (k : (J A).Book → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)) := (w.books i)[n]?.elim no k
    let waiting (i : G.H) (n : ℕ) (k : (J A).Book → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)) := if w.waits i n then book i n k else no
    let goes (i : G.H) (n : ℕ) (B : (J A).Book) (B' : (J A).extra.Answer → (J A).Book) :
        (J A).extra.Answer × Clerk J h A → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)
      | (.stop, w) => (.batch .stop, ·) <$> w.ends W i n B none
      | (y, w) => pure (.batch y, { w with books := update w.books i ((w.books i).set n (B' y)) })
    let name (i : G.H) (x : Name) : Name := (w.number i x.1, x.2)
    match x with
    | .fix table marks streams key => if w.known = none then do
        let _ ← ask J h W (.fix streams key)
        (fun y => (.done, { y.2 with known := some ((table, marks, streams), key) })) <$> w.engine W (.inr (.fix table marks))
      else no
    | .draw i => do
      match ← w.engine W (.inr (.draw ((J A).holder i))) with
      | (.salt (some g), w) => pure (.batch (.salt (some g)), { w with salts := update w.salts i (w.salts i + 1) })
      | (_, w) => pure (.refused, w)
    | .start i x =>
      let b := w.names.idxOf x
      ((J A).request x b fun rid => w.number i <$> byName (w.books i) rid).elim no fun r =>
      ((J A).request x (w.books i).length (byName (w.books i))).elim no fun r' => do
        match ← w.engine W (.inr (.start ((J A).holder i) x ())) with
        | (.started rid d, w') =>
          let names ← if x ∈ w.names then pure w.names else (fun _ => w.names ++ [x]) <$> ask J h W (.plain (.name r))
          match ← ask J h W (.plain (.join i b)) with
          | .plain .done => pure (.batch (.started rid d), { w' with
              names := names, books := update w.books i (w.books i ++ [⟨x, w.salts i, rid, r', [], none⟩])
              waits := update w.waits i (update (w.waits i) (w.books i).length true) })
          | _ => pure (.refused, { w with names := names })
        | _ => no
    | .root i n g => waiting i n fun B => w.engine W (.inr (.root ((J A).holder i) B.run g)) >>= goes i n B fun _ => B
    | .list i n l => waiting i n fun B => w.engine W (.inr (.list ((J A).holder i) B.run l)) >>= goes i n B fun _ => B
    | .round i n e => waiting i n fun B => w.engine W (.inr (.reply ((J A).holder i) B.run e)) >>= goes i n B (B.hears e)
    | .ready i n pre => waiting i n fun B => do
      match ← w.engine W (.inr (.ready ((J A).holder i) B.run pre)) with
      | (.done, w) => do
        match ← w.engine W (.inr (.result ((J A).holder i) B.run)) with
        | (.result out, w) => (if out.isSome then .done else .stopped, ·) <$> w.ends W i n B out
        | (_, w) => pure (.refused, w)
      | (_, w) => pure (.refused, w)
    | .opens i n => book i n fun B => do
      match ← w.engine W (.inr (.open ((J A).holder i) B.run)) with
      | (.opened o, w) => (.batch (.opened o), ·) <$> if w.waits i n then w.ends W i n B none else pure w
      | (_, w) => pure (.refused, w)
    | .pads i n r => book i n fun B => (fun y => (.batch y.1, y.2)) <$> w.engine W (.inr (.pads ((J A).holder i) B.run r))
    | .entry i n => book i n fun B => (fun y => (.batch y.1, y.2)) <$> w.engine W (.inr (.entry ((J A).holder i) B.run))
    | .fail i n => waiting i n fun B => (.stopped, ·) <$> w.ends W i n B none
    | .approve i msg => pass (.plain (.approve i msg))
    | .run i r => (own (w.books i) r).elim no fun x => if Admits (w.books i) x r.lays then
      w.follows W pk i (.start i { x with attempts := x.attempts.map (name i), gates := x.gates.map (name i) } r.lays) (.start i x r.lays) else no
    | .audit i l => (l.mapM (item (w.books i))).elim no fun l => w.follows W pk i (.audit i (l.map (name i))) (.audit i l)
    | .reply i au n e root list => w.follows W pk i (.reply i au n e root list) (.reply i au n e root list)
    | .account j l => (fun y => (y.1.1.elim .refused .proved, { y.2 with notes := update w.notes j y.1.2 })) <$>
        w.counts W (account mine pk (w.books j) (w.notes j) j l fun g S =>
          Checks.talk S (fun r g e => mine (.fold r g e)) (fun t => sample (Accounting.drawn S t)) (Checks.depth S + 2) g [])
    | .answer l y => w.known.elim no fun k => if l ∉ G.corrupt ∧ y.Admitted then do
        let (sm, w) : G.Dg × Clerk J h A ← w.counts W (mine (.summary y))
        if y.j ∈ G.corrupt ∨ (w.notes y.j).signed sm then do
          let v := w.said.next y.j sm l (fun l' c => y.Δ c (hold (fun c x => if Shares.Wire.batch c x = none then k.2 l' c x else 0) k.1 l',
            cells k.1.2.2 l' c) + veil (G.ptsK c) ((G.slotsK c).a 0) y.j (k.1.2.2.veil y.j sm c) l') (← sample (unif _))
          pure (.value v, { w with said := w.said.note y.j sm l v })
        else pure (.refused, w)
      else no
    | .closeRun i n => w.follows W pk i (.plain (.closeRun i n)) (.plain (.closeRun i n))
    | .closeAttempt i x => (item (w.books i) x).elim no fun x => pass (.plain (.closeAttempt i (name i x)))
    | .drop i k x => (item (w.books i) x).elim no fun x => pass (.plain (.drop i k (name i x)))
    | .restart i => Clerk.follows W { w with waits := update w.waits i fun _ => false } pk i (.plain (.restart i)) (.plain (.restart i))
variable (J h)
/-- A program against the parties, as a program against the game with ideal batches. -/
def through {α : Type} (pk : Online.Key) (B : (J pk.1.2).Caller α) : G.Caller (rule J h) W α :=
  Prod.fst <$> B.serve (clerk W pk)
    ⟨Inner'.start, none, [], 0, fun _ => [], fun _ _ => false, fun _ => Notes.start, .start _, fun _ _ _ => none, fun _ => none⟩
/-- The forger of the game with ideal batches. -/
def toPoints (B : Forger J) : G.Forger (rule J h) W := fun pk => through J h W pk (B pk)
end Reduction
end ExactSeeds.Robust.Join
