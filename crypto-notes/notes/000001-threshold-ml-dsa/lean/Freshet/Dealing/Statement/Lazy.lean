import Freshet.Dealing.Statement.Game
/-! # Freshet: the preparation with lazy honest values (range keys' game 2)

This game plays the preparation of `Dealing.Statement.Game` with one change: an honest dealer's secret values are drawn at
their first use, and what it sends at the deal does not depend on them. It is the step between the real preparation and
the views game: the first is forged at most as often as this one plus the bad event (`Proof.Plan`), and this one deals
as the reduction `toViews` does. That reduction takes its state and its rules for honest values from this file. The steps
(`lazyAct`), the flags `clash`, `pre` and `lateHit` and the game at the end of the file serve the proof alone.

* **At the deal** an honest dealer sends uniform lot digests, bodies and listed openings; uniform holdings and mask
  points at the corrupt parties (shares of seeds, openings and the master, row points and packed shares: `PackedFits`);
  roots that are the oracle's value on a corrupt receiver's holding and uniform at an honest receiver, whose link's salt
  is hidden; the header digest and the weights as in the game; and scores that are the corrupt parties' own, and at the
  honest parties the values of a uniform polynomial of the test's degree through the corrupt ones.
* **A lot** gets its bits and opening at the first step that reads it: a `spares` reply (which shows it with a seed
  drawn uniformly); for the lots at the places of the keys of the held
  plan, the first of `openKeys`, `key`, `openMasters`, `table` or a finalize vote; for those at the places of the nonces
  within the plan's supply, the first of `openMasters`, `table` or a finalize vote (the first honest place of each key
  and nonce first); and for the other nonce lots of a counted dealer, its first `openMasters`. These are the moves at
  which the reduction `toViews` takes the views game's lots. Then its commitment's pad is set to the
  body less the content, a nonce lot's `G(master, a)` to the listed opening less the opening, and the honest parties'
  packed shares are interpolated through the slots and the corrupt shares.
* **A master** is drawn at the first `openMasters` reply, and each honest share interpolated from it and the corrupt ones.
* **Rows.** At the first step of a session that may read a hidden value (spares, the opening of keys or masters, a key,
  the table, a column, a decoding or a vote), once a deal is held, each honest dealer's four rows of every view are
  drawn, uniformly among those with its points at the corrupt parties.
* **Hidden values** are read at oracle points of their own, at their first use alone (`hidRead`), so that a run never
  reads a hidden value that it does not use.
* **Clash.** A write of the own table over a value that was read before marks the state; there the real game and this
  one part.
* The commitment oracle, `G_draw`, `G(master, a)` and the roots of links between two honest parties are the game's own
  table, with these writes; the other oracles are those of the game. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}

/-! ## Interpolation through the corrupt parties -/
/-- The value at party `l` of the polynomial of degree `f` through `v` at 0 and the values `u` at the corrupt parties. -/
def throughC {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (u : G.C → M) (l : Party G) : M :=
  let pts : Finset Fq := insert 0 (G.C.image fun c => (((c : ℕ) + 1 : ℕ) : Fq))
  let lag (p : Fq) : Fq := ∏ p' ∈ pts.erase p, ((((l : ℕ) + 1 : ℕ) : Fq) - p') / (p - p')
  lag 0 • v + ∑ c : G.C, lag (((c.1 : ℕ) + 1 : ℕ) : Fq) • u c
/-- The row of degree `f` over the lock's field through `r0` at 0 and the values `u` at the corrupt points. -/
def rowThrough (r0 : G.F) (u : G.C → G.F) : Row G := fun τ =>
  (Lagrange.interpolate (insert (none : Option G.C) (univ.image some))
    (fun o => o.elim 0 fun c => G.x c.1) (fun o => o.elim r0 u)).coeff τ

/-! ## What the game keeps -/
/-- What an honest dealer sent at the deal, as this game draws it: lot digests, bodies, listed openings, roots, the
corrupt parties' holdings and mask points, the header digest, the weights and the scores. -/
structure Sent (G : Setting) where
  (cm : Lot G → Dig) (bodies : Lot G → RangeKeys.Cover G.toSetting) (listed : Lot G → Op) (roots : Party G → Dig)
  (held : G.C → Holding G) (masks : G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (hd : Dig) (w : Weights G)
  (scores : Scores G)
/-- The hidden values of honest dealers that this game draws at first use: a lot's bits and opening, a master, the values
at 0 of a dealer's rows, and a shown spare's seed. -/
inductive HidIdx (G : Setting)
  | lot (κ : Fin G.U) (i : Party G) (a : Lot G) | master (κ : Fin G.U) (i : Party G) | rows (κ : Fin G.U) (i : Party G)
  | seed (κ : Fin G.U) (i : Party G) (a : Lot G)
abbrev HidIdx.Val : HidIdx G → Type
  | .lot .. => G.Bits × Op | .master .. => Op | .rows .. => Fin G.V → Fin 4 → G.F | .seed .. => Op
/-- The distribution of each hidden value: uniform. -/
def HidIdx.law : (i : HidIdx G) → PMF i.Val
  | .lot .. => unif (G.Bits × Op) | .master .. => unif Op | .rows .. => unif (Fin G.V → Fin 4 → G.F) | .seed .. => unif Op
/-- The game's state: the preparation's state, its own table of the commitment oracle, `G_draw`, `G(master, a)` and the
roots of honest links, what each honest dealer sent, each honest dealer's lots, master, rows and shown spares' seeds once
drawn, whether a write of the own table met a value that was already there (a *clash*, where this game parts from the real
one), and hidden values given ahead (`pre`, which starts empty and which no game fills). It
also notes a *late hit*: a fresh commitment value at a corrupt dealer's label that gives the digest which an honest party
has already taken from that dealer for the lot (`lateAt`). -/
structure LState (G : Setting) where
  (s : State G) (own : (z : Point G) → Option z.Ans) (sent : Fin G.U → Party G → Option (Sent G))
  (lots : Fin G.U → Party G → Lot G → Option (G.Bits × Op)) (masters : Fin G.U → Party G → Option Op)
  (rows : Fin G.U → Party G → Option (Fin G.V → Fin 4 → Row G)) (seeds : Fin G.U → Party G → Lot G → Option Op)
  (clash : Bool) (pre : (i : HidIdx G) → Option i.Val) (lateHit : Bool)
def LState.empty : LState G := ⟨.empty, fun _ => none, fun _ _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ => none,
  fun _ _ _ => none, false, fun _ => none, false⟩
/-- Programs of this game, with its state, on the game's oracles. -/
abbrev LM (G : Setting) := StateT (LState G) (O G)
/-- The points that this game answers from its own table: the commitment oracle, `G_draw`, `G(master, a)` and the roots of
links between honest parties. -/
def Point.Own : Point G → Prop
  | .commit .. | .draw .. | .list .. => True | .root _ i l .. => i ∉ G.C ∧ l ∉ G.C | _ => False
/-- A fresh value `v` of the own table at `z` is a *late hit* if `z` is a commitment point at a label of a corrupt dealer,
and `v` gives the digest that an honest party has already taken from it for that lot. -/
def lateAt (st : LState G) : (z : Point G) → z.Ans → Bool
  | .commit (κ, i, b) _, v => decide (i ∈ G.C ∧ ∃ l, l ∉ G.C ∧ ∃ t, (st.s.proc κ l).got i = some t ∧ v.1 = t.2.1 b)
  | _, _ => false
/-- A value of the own table, drawn when first read. -/
def lRead (z : Point G) : LM G z.Ans := fun st =>
  if z.Own then match st.own z with
    | some v => pure (v, st)
    | none => do
      let v ← sample (Point.law z)
      pure (v, { st with own := update st.own z (some v), lateHit := st.lateHit || lateAt st z v })
  else (·, st) <$> read z
/-- Write a value in the own table, noting a clash if one was there. -/
def lWrite (z : Point G) (v : z.Ans) : LM G Unit :=
  modify fun st => { st with own := update st.own z (some v), clash := st.clash || (st.own z).isSome }
/-- The oracle point of each hidden value, read at its first use alone. This game never reads the base oracle at `G_draw`
or `G(master, a)` (its own table serves them), nor at the coins but here, so these points are fresh, one for each value,
and each has the value's uniform distribution: a lot at `G_draw` with seed 0, a spare's seed at `G(0, a)`, a master at
`G(1, 0)`, and the rows' values at 0 from the coins. -/
def hidRead : (i : HidIdx G) → O G i.Val
  | .lot κ i a => read (.draw (κ, i, a) 0)
  | .seed κ i a => read (.list κ i 0 a)
  | .master κ i => if h : 0 < G.Λ then read (.list κ i 1 ⟨0, h⟩) else pure 0
  | .rows κ i => do let c ← read (.coins κ i); pure fun v k => c.rows v k 0
/-- **The one draw of a hidden value**: the value given ahead in `pre` if there is one, and otherwise the value at its own
oracle point (`hidRead`). Every hidden value of an honest dealer is drawn here, at its first use. -/
def hid (i : HidIdx G) : LM G i.Val := fun st => match st.pre i with
  | some v => pure (v, st)
  | none => (·, st) <$> hidRead i
/-- A program of the preparation's game, run by this one: its reads of the honest dealers' coins give the drawn rows,
and the own points go to the own table. -/
def lRun {α : Type} (p : O G α) : LM G α := fun st => p.serve (fun z st => match z with
  | .coins κ i => pure (⟨fun _ => (0, 0), fun _ _ => 0, fun _ _ => 0, (0, 0), (st.rows κ i).getD fun _ _ _ => 0,
      fun _ => (0, 0), fun _ => (0, 0)⟩, st)
  | z => (lRead z).run st) st

/-! ## Draws at first use -/

/-- The holding that honest party `l` has from honest dealer `i`, from what the game has drawn: each share interpolated
through the value and the corrupt parties' shares, and 0 where nothing is drawn yet. Seeds are never read. -/
def holdingAt (κ : Fin G.U) (st : LState G) (i l : Party G) : Holding G := match st.sent κ i with
  | none => ⟨0, 0, 0, 0, 0, []⟩
  | some snt => ⟨0,
    fun a => if a.val < G.ks then ((st.lots κ i a).map fun y => throughC y.2 (fun c => (snt.held c).op a) l).getD 0 else 0,
    ((st.masters κ i).map fun m => throughC m (fun c => (snt.held c).master) l).getD 0,
    fun v k => ((st.rows κ i).map fun r => Locks.evalRow (r v k) (G.x l)).getD 0,
    fun a => ((st.lots κ i a).map fun y => Views.shareOf (St := G.views) (modq (G.shape a y.1).1)
      (fun c => (snt.held c).packed a) l).getD 0, []⟩
/-- Each honest process's record of each honest dealer that it took is brought up to date with the draws. -/
def sync (κ : Fin G.U) : LM G Unit := modify fun st =>
  { st with s := { st.s with proc := update st.s.proc κ fun l =>
    let p := st.s.proc κ l
    { p with got := fun i => if i ∉ G.C then (p.got i).map fun t => (t.1, t.2.1, holdingAt κ st i l, t.2.2.2) else p.got i } } }
/-- An honest dealer's rows of every view, drawn once, uniformly among those with its points at the corrupt parties. -/
def ensureRows (κ : Fin G.U) (i : Party G) : LM G Unit := do
  let st ← get
  match st.sent κ i, st.rows κ i with
  | some snt, none => do
    let r0 ← hid (.rows κ i)
    modify fun st => { st with rows := update st.rows κ (update (st.rows κ) i
      (some fun v k => rowThrough (r0 v k) fun c => (snt.held c).rows v k)) }
  | _, _ => pure ()
/-- An honest dealer's lot, drawn once: its bits and opening, with its commitment's pad set to the body less the content. -/
def ensureLot (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : LM G Unit := do
  let st ← get
  match st.sent κ i, st.lots κ i a with
  | some snt, none => do
    let y ← hid (.lot κ i a)
    modify fun st => { st with lots := update st.lots κ (update (st.lots κ) i (update (st.lots κ i) a (some y))) }
    lWrite (.commit (κ, i, a) y.2)
      (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a y.1))
  | _, _ => pure ()
/-- An honest dealer's master, drawn once with all its nonce lots, and `G(master, a)` set to the listed opening less the
opening. -/
def ensureMaster (κ : Fin G.U) (A : Mat) (i : Party G) : LM G Unit := do
  let st ← get
  match st.sent κ i, st.masters κ i with
  | some snt, none => do
    let m ← hid (.master κ i)
    modify fun st => { st with masters := update st.masters κ (update (st.masters κ) i (some m)) }
    (List.finRange G.Λ).forM fun a => if a.val < G.ks then pure () else do
      ensureLot κ A i a
      let st ← get
      match st.lots κ i a with
      | some y => lWrite (.list κ i m a) (snt.listed a - y.2)
      | none => pure ()
  | _, _ => pure ()
/-- All honest dealers' rows in a session. -/
def ensureAllRows (κ : Fin G.U) : LM G Unit := (List.finRange G.N).forM fun i => if i ∈ G.C then pure () else ensureRows κ i

/-- The value at party `l` of the packed polynomial of degree `e` through the values `slots` at the slots and `u` at the
corrupt parties. -/
def packedThroughC (slots : Fin G.ν → Fq) (u : G.C → Fq) (l : Party G) : Fq :=
  ∑ s : Fin G.ν, Views.lagq G.views (Views.slotq (St := G.views) s) (Views.ptq (St := G.views) l) * slots s +
    ∑ c : G.C, Views.lagq G.views (Views.ptq (St := G.views) c.1) (Views.ptq (St := G.views) l) * u c
/-- A holding at a corrupt party, drawn uniformly: shares of seeds, of key lots' openings (0 for nonce lots) and of the
master, row points and packed shares. -/
def drawHolding : LM G (Holding G) := do
  let y ← StateT.lift (sample (unif ((Lot G → Op) × (Lot G → Op) × Op × (Fin G.V → Fin 4 → G.F) × (Lot G → Share G))))
  pure ⟨y.1, fun a => if a.val < G.ks then y.2.1 a else 0, y.2.2.1, y.2.2.2.1, y.2.2.2.2, []⟩
/-- What honest dealer `l` sends at the deal, drawn with no reference to its secret values. -/
def drawSent (κ : Fin G.U) (l : Party G) : LM G (Sent G) := do
  let cm ← StateT.lift (sample (unif (Lot G → Dig)))
  let bodies ← StateT.lift (sample (unif (Lot G → RangeKeys.Cover G.toSetting)))
  let listed0 ← StateT.lift (sample (unif (Lot G → Op)))
  let listed := fun a => if a.val < G.ks then 0 else listed0 a
  let held ← (List.finRange G.N).foldlM (fun (acc : G.C → Holding G) j =>
    if h : j ∈ G.C then do let x ← drawHolding; pure (update acc ⟨j, h⟩ x) else pure acc) fun _ => ⟨0, 0, 0, 0, 0, []⟩
  let masks ← StateT.lift (sample (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq))))
  let hroots ← StateT.lift (sample (unif (Party G → Dig)))
  let roots ← (List.finRange G.N).foldlM (fun (acc : Party G → Dig) j =>
    if h : j ∈ G.C then do
      let salt ← lRead (.salt κ l j); let r ← lRead (.root κ l j salt (held ⟨j, h⟩) (masks ⟨j, h⟩))
      pure (update acc j r)
    else pure (update acc j (hroots j))) fun _ => 0
  let hd ← lRead (.header κ l cm bodies (listed, []) roots)
  let w ← lRead (.weights κ l hd)
  let atC := fun c : G.C => (held c).scores w (masks c)
  let u0 ← StateT.lift (sample (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))))
  let scores : Scores G := fun j => if h : j ∈ G.C then atC ⟨j, h⟩ else
    (fun r => throughC (u0.1 r) (fun c => (atC c).1 r) j, fun r => packedThroughC (u0.2 r) (fun c => (atC c).2 r) j)
  pure ⟨cm, bodies, listed, roots, held, masks, hd, w, scores⟩

/-! ## The steps -/
/-- A step of the preparation's game, run by this one after its records are brought up to date. -/
def lAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) : LM G (Option x.Value) := do
  sync κ
  let st ← get
  let r ← lRun (act st.s κ l a x)
  modify fun st => { st with s := r.2 }
  pure r.1
/-- The honest dealers' lots at the places of a key or nonce, drawn. -/
def ensurePlaces (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : LM G Unit :=
  (List.finRange G.D).forM fun i => let e := π.place w i
    if e.1 ∈ G.C then pure () else ensureLot κ a.2 e.1 e.2
/-- The plan that honest parties hold in a session, if any (by `Agree` there is at most one). -/
def heldPlan (s : State G) (κ : Fin G.U) : Option (Plan G) :=
  if h : ∃ π : Plan G, ∃ l, l ∉ G.C ∧ s.HoldsPlan κ l π then some (Classical.choose h) else none
/-- The held deal of a session, if any. -/
def heldDeal (s : State G) (κ : Fin G.U) : Option (Deal G) :=
  if h : ∃ d : Deal G, ∃ l, l ∉ G.C ∧ s.HoldsDeal κ l d then some (Classical.choose h) else none
/-- The first place of a key or nonce that holds an honest dealer's lot. -/
def firstHonest (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : Option (Fin G.D) :=
  let S := univ.filter fun i => (π.place w i).1 ∉ G.C
  if h : S.Nonempty then some (S.min' h) else none
/-- The honest lots at the places of a key or nonce, drawn: the first honest place's first, then the others in order. -/
def ensureWhole (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : LM G Unit := do
  match firstHonest π w with
  | some i0 => let e := π.place w i0; ensureLot κ a.2 e.1 e.2
  | none => pure ()
  ensurePlaces κ a π w
/-- The honest lots at the places of every key of the session's held plan, drawn: at the first step that needs a key. -/
def ensureKeysAll (κ : Fin G.U) (a : Rho × Mat) : LM G Unit := do
  match heldPlan (← get).s κ with
  | some π => (List.finRange G.K).forM fun k => ensureWhole κ a π (.inl k)
  | none => pure ()
/-- The honest lots at the places of every nonce within the held plan's supply, drawn: the first honest place of each
nonce first, in order of keys and slots, then the other places. -/
def ensureNoncesAll (κ : Fin G.U) (a : Rho × Mat) : LM G Unit := do
  match heldPlan (← get).s κ with
  | some π => do
    (List.finRange G.V).forM fun v => if v.val < π.size then
      (match firstHonest π (.inr v) with
        | some i0 => let e := π.place (.inr v) i0; ensureLot κ a.2 e.1 e.2
        | none => pure ())
      else pure ()
    (List.finRange G.V).forM fun v => if v.val < π.size then ensurePlaces κ a π (.inr v) else pure ()
  | none => pure ()
/-- The first step of a session that may read a hidden value, once a deal is held: the rows of every honest dealer that
dealt are drawn. (The reduction gives the views game the polynomials of every view at this move.) -/
def ensureSession (κ : Fin G.U) : LM G Unit := do
  let st ← get
  if (heldDeal st.s κ).isSome then ensureAllRows κ else pure ()
/-- A spare lot of an honest dealer, drawn and shown with a seed, drawn once, at which `G_draw` is set to give it. -/
def showSpare (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G) (acc : Party G → Lot G → Option (Pair × Op × Op)) :
    LM G (Party G → Lot G → Option (Pair × Op × Op)) := do
  ensureLot κ a.2 i b
  let st ← get
  match st.lots κ i b with
  | some y => do
    let σ ← match st.seeds κ i b with
      | some σ => pure σ
      | none => do
        let σ ← hid (.seed κ i b)
        modify fun st => { st with seeds := update st.seeds κ (update (st.seeds κ) i (update (st.seeds κ i) b (some σ))) }
        lWrite (.draw (κ, i, b) σ) y
        pure σ
    pure (update acc i (update (acc i) b (some (G.shape b y.1, y.2, σ))))
  | none => pure acc
/-- One step of honest party `l` in session `κ` in this game. -/
def lazyAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) : (x : Ask G) → LM G (Option x.Value)
  | .deal => do
    let st ← get
    if st.s.dealt κ l then pure none else do
      let snt ← drawSent κ l
      modify fun st =>
        let sent' := update st.sent κ (update (st.sent κ) l (some snt))
        let s' := { st.s with dealt := update st.s.dealt κ (update (st.s.dealt κ) l True) }
        { st with sent := sent', s := s' }
      pure (some ⟨snt.hd, snt.cm, snt.bodies, snt.listed, snt.roots,
        fun j => if h : j ∈ G.C then some (snt.held ⟨j, h⟩) else none,
        fun j => if h : j ∈ G.C then some (snt.masks ⟨j, h⟩) else none, snt.scores⟩)
  | .take i => do
    let st ← get
    let p := st.s.proc κ l
    if i ∈ G.C then lAct κ a l (.take i) else
    match st.sent κ i with
    | some snt =>
      if st.s.dealt κ i ∧ p.got i = none then do
        modify fun st =>
          let got' := update p.got i (some ((snt.hd, snt.scores), snt.cm, holdingAt κ st i l, true))
          { st with s := st.s.put κ l { p with got := got' } }
        pure (some ())
      else pure none
    | none => pure none
  | .spares => do
    ensureSession κ
    let st ← get
    match (st.s.proc κ l).deal with
    | some d =>
      if st.s.HoldsDeal κ l d then do
        let v ← (List.finRange G.N).foldlM (fun acc i => (List.finRange G.Λ).foldlM (fun acc b =>
          if i ∉ G.C ∧ d.Spare i b then showSpare κ a i b acc else pure acc) acc) fun _ _ => none
        pure (some v)
      else pure none
    | none => pure none
  | .openKeys => do ensureSession κ; ensureKeysAll κ a; lAct κ a l .openKeys
  | .key k ops => do ensureSession κ; ensureKeysAll κ a; lAct κ a l (.key k ops)
  | .openMasters => do
    ensureSession κ; ensureKeysAll κ a; ensureNoncesAll κ a
    let st ← get
    match (st.s.proc κ l).plan with
    | some π =>
      if st.s.HoldsPlan κ l π then
        (List.finRange G.N).forM fun i => if i ∈ π.deal.counted ∧ i ∉ G.C then ensureMaster κ a.2 i else pure ()
      else pure ()
    | none => pure ()
    lAct κ a l .openMasters
  | .table entries extra => do
    ensureSession κ; ensureKeysAll κ a; ensureNoncesAll κ a; lAct κ a l (.table entries extra)
  | .columns j => do ensureSession κ; lAct κ a l (.columns j)
  | .decode senders vals => do ensureSession κ; lAct κ a l (.decode senders vals)
  | .notarize v M => do ensureSession κ; lAct κ a l (.notarize v M)
  | .finalize v M φ listed chks => do
    ensureSession κ; ensureKeysAll κ a; ensureNoncesAll κ a
    lAct κ a l (.finalize v M φ listed chks)
  | x => lAct κ a l x

/-! ## The game -/
/-- This game's host for the adversary's moves. -/
def lHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G) → LState G → O G (x.Reply × LState G)
  | .call z, st => match z with
    | .coins .. => pure (none, st)
    | .salt κ i l => if i ∈ G.C ∨ l ∈ G.C then (fun r => (some r.1, r.2)) <$> (lRead (.salt κ i l)).run st
        else pure (none, st)
    | z => (fun r => (some r.1, r.2)) <$> (lRead z).run st
  | .submit κ i sub, st =>
    let sub' := update st.s.sub κ (update (st.s.sub κ) i (some sub))
    pure (if i ∈ G.C then (true, { st with s := { st.s with sub := sub' } }) else (false, st))
  | .ask κ l x, st => if l ∈ G.C then pure (none, st) else (lazyAct κ a l x).run st
  | .sign i m, st => if st.s.MaySign i m then (·, st) <$> (G.Γ.sign (sk i) m).via (fun x => read (.h x))
      else pure (none, st)
/-- A run of this game. -/
def lPlay (a : Rho × Mat) (𝒜 : Adversary G) : O G (Ending G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => read (.h x); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (lHost a fun i => (k i).2) .empty
  pure ⟨a, pub, r.1, ← passes a pub r.1, r.2.s⟩
/-- **The game with lazy honest values**, and the chance of an event at its end. -/
def lazyGame (𝒜 : Adversary G) : O G (Ending G) := do lPlay (← sample (unif (Rho × Mat))) 𝒜
def lazyChance (𝒜 : Adversary G) (E : Ending G → Prop) : ℝ :=
  (lazy Point.law (E <$> lazyGame 𝒜) (fun _ => none) True).toReal
end Freshet.Dealing
