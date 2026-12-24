import Freshet.Dealing.Statement.Lazy
import Freshet.Dealing.Statement.Claims
/-! # Freshet: the preparation played inside the views game

The reduction `toViews 𝒜` turns an adversary of the preparation's game (`Dealing.Statement.Game`) into an adversary of the
views game (`Freshet.Statement.Views`). One run of that game holds all sessions: session `κ` has the keys
`κ K, …, κ K + K - 1` and their views, and its blocks go there under its name (`Dealing.Statement.Names`). The reduction has two
layers. The first (`playing`) runs the adversary and plays each session. The second (`naming`) stands between the first and
the views game, and mends the difference that the first leaves: a vote of the preparation's game hashes `tab ‖ M`, and
one of the views game hashes `tab` with the named block.

**Names from `tab`.** The entries of a table are numbered by key, so they name its session, and a party votes in a view only
if its table has an entry there. The second layer sees each `tab`, since it calls the digest again after an `entry`, and
notes the session for it. At a call of a block's digest it puts `M` under the name noted for `tab`, or under the name `U`, which no session has. This
map of inputs is injective, so the adversary sees fresh values at fresh inputs. It sends the input of each honest vote to
the input that the views game hashes for that vote. It stays fixed on the inputs that were called, unless a fresh `tab`
meets an earlier `tab` or the first 64 bytes of an earlier input, which `lossDeal` pays. So a block's digest needs no name,
and the views game's claims apply as they stand. The step rests on the game's numbering of entries by session, which the
specification and the code lack (`Dealing.Statement.Game`, smaller changes). `Dealing.Statement.Unnumbered` adds a layer above
that supplies the numbers.

**The first layer** plays the preparation as the
game with lazy honest values does (`Dealing.Statement.Lazy`), and takes from the views game what that game holds as ideal:
one honest lot of each key and of each nonce, and the free part of each view's polynomials. The lot that it takes is the
*target lot*: the one at the first place of the key or nonce that holds an honest dealer's lot. Keys, nonces and locks go
to the views game at the first request of the kinds named below, a refused one too, once some honest party holds the
plan (keys and nonces) or the deal (locks).

* **Oracles.** `H` and every label of `G` go on to the second layer as they are, the table digest included (the
  preparation forms a session's `tab` with the views' own label). Every other oracle of the preparation is the reduction's
  own lazy table.
* **Dealing.** As in the lazy game: what an honest dealer sends at the deal does not depend on its secret values, and a
  lot, a master or a dealer's rows are drawn at their first use, with the pads of commitments and of listed openings set
  to fit.
* **Keys.** At the first step of a session that needs its keys (the opening of keys, a key vector, the masters, the table
  or a finalize vote), the move at which the lazy game draws the lots at the keys' places, for each key of the held plan
  it draws the opening of the key's first honest lot and then the other honest lots at its places, gives that lot
  to `Views.key` with no rotation and the offset `o` = the claimed sum less the other lots' pads (each read back from the
  commitment table at the lot's digest in the deal) less that lot's body, and sets the lot's pad to the body less
  `(t - o, 0)`.
* **Nonces.** At the first step that needs the nonces (the masters, the table or a finalize vote), for each key it gives
  the first honest lot of each nonce within the plan's supply to `Views.table` with its rotation in the plan, draws the
  lot's opening and sets its pad to the body less `(0, X^{-g} x)` for the views' public form `x`; then it draws the other
  honest lots at these nonces' places. An honest party's table names no nonce beyond the supply, so such a nonce gets no target lot from the views
  game.
* **Table.** After an honest party forms its table, it calls `Views.entry` for each key of the session, with the digest
  of the plan and keys and the request's further bytes as the extra input, and the session's entries, so that the views
  game forms the same `tab`.
* **Locks.** At the first step that may read a hidden value (spares, the opening of keys or masters, a key vector, the
  table, a column, a decoding or a vote), where the lazy game draws the rows, it gives `Views.deal` each view's polynomials
  that the deal defines from its own honest rows and the corrupt base dealers' points at the honest parties that echoed
  (their interpolation), as the known part, to which the views game adds its free part.
* **Votes.** A notarize or finalize vote is the views game's on the named block, with two repairs: a party outside the base shows the views'
  row plus the polynomial of the coordinator's shifts (its decoded row less the row that the reduction's polynomial
  gives), and a finalize vote's ciphertext adds the other honest lots' shares and the packed sharing of 0 whose corrupt
  values are the dealt corrupt shares less the views' ones, for the nonce's and the key's first honest lots. A party
  that has no row yet tests a notarization and refuses; the reduction asks the views game with an empty list of parties,
  which makes the same calls of `G` and refuses.
* **Forgery.** A finalization of `M` goes to the first session in which an honest party of the card holds the card's key,
  under that session's name for `M` and the key that serves the view of `M`. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The views game's moves and programs over them. -/
abbrev VMove (G : Setting) := Views.Move G.views
abbrev VP (G : Setting) := Prog (VMove G) Views.Move.Reply
def vcall (m : VMove G) : VP G m.Reply := call m
/-- The view of the views game for view `v` of session `κ`. -/
def Setting.index (G : Setting) (κ : Fin G.U) (v : Fin G.V) : ℕ := G.offset κ * G.L + v.val

/-- What the reduction keeps: the lazy game's state (its own table holds every oracle of the preparation but `H` and the
views' labels), whether each session's keys and nonces went to the views game, the views' corrupt shares of each key's
and nonce's lot, and the views whose polynomials went to the views game. -/
structure Sim (G : Setting) where
  (l : LState G) (keyed tabled : Fin G.U → Bool) (coinsK : Fin G.U → Fin G.K → G.C → Share G)
  (coinsN : Fin G.U → Fin G.V → G.C → Share G) (dealtV : Fin G.U → Fin G.V → Bool)
def Sim.empty : Sim G := ⟨.empty, fun _ => false, fun _ => false, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => false⟩
/-- Programs of the reduction, with its state. -/
abbrev SM (G : Setting) := StateT (Sim G) (VP G)
def liftV (m : VMove G) : SM G m.Reply := StateT.lift (vcall m)
def draw {α : Type} (p : PMF α) : SM G α := StateT.lift (sample p)
/-- The lazy game's state, inside the reduction's. -/
def getL : SM G (LState G) := (·.l) <$> get
def modifyL (f : LState G → LState G) : SM G Unit := modify fun sm => { sm with l := f sm.l }

/-! ## Oracles -/
/-- A value of the reduction's own table, drawn when first read. -/
def ownRead (z : Point G) : SM G z.Ans := fun sm => match sm.l.own z with
  | some v => pure (v, sm)
  | none => do let v ← sample (Point.law z); pure (v, { sm with l := { sm.l with own := update sm.l.own z (some v) } })
def ownWrite (z : Point G) (v : z.Ans) : SM G Unit :=
  modifyL fun st => { st with own := update st.own z (some v), clash := st.clash || (st.own z).isSome }
/-- A hidden value, drawn uniformly at its first use, where the lazy game reads its own oracle point (`Lazy.hidRead`). -/
def hidV (i : HidIdx G) : SM G i.Val := draw i.law
/-- How the reduction answers a call of the preparation's oracles; the honest dealers' coins give the drawn rows, as in the
lazy game. -/
def ask : (z : Point G) → SM G z.Ans
  | .h x => liftV (.hash x)
  | .g z => liftV (.oracle z)
  | .coins κ i => do
    let st ← getL
    pure ⟨fun _ => (0, 0), fun _ _ => 0, fun _ _ => 0, (0, 0), (st.rows κ i).getD fun _ _ _ => 0, fun _ => (0, 0),
      fun _ => (0, 0)⟩
  | z => ownRead z
/-- A program of the preparation's game, run by the reduction. -/
def runO {α : Type} (p : O G α) : SM G α := fun sm => p.serve (fun z sm => (ask z).run sm) sm

/-! ## Dealing, as the lazy game deals -/
/-- Each honest process's record of each honest dealer that it took is brought up to date with the draws. -/
def syncV (κ : Fin G.U) : SM G Unit := modifyL fun st =>
  { st with s := { st.s with proc := update st.s.proc κ fun l =>
    let p := st.s.proc κ l
    { p with got := fun i => if i ∉ G.C then (p.got i).map fun t => (t.1, t.2.1, holdingAt κ st i l, t.2.2.2) else p.got i } } }
/-- An honest dealer's rows of every view, drawn once, uniformly among those with its points at the corrupt parties. -/
def ensureRowsV (κ : Fin G.U) (i : Party G) : SM G Unit := do
  let st ← getL
  match st.sent κ i, st.rows κ i with
  | some snt, none => do
    let r0 ← hidV (.rows κ i)
    modifyL fun st => { st with rows := update st.rows κ (update (st.rows κ) i
      (some fun v k => rowThrough (r0 v k) fun c => (snt.held c).rows v k)) }
  | _, _ => pure ()
def ensureAllRowsV (κ : Fin G.U) : SM G Unit := (List.finRange G.N).forM fun i => if i ∈ G.C then pure () else ensureRowsV κ i
/-- A lot that is not a target lot, drawn once: its bits and opening, with its commitment's pad set to body less content. -/
def ensureLotV (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : SM G Unit := do
  let st ← getL
  match st.sent κ i, st.lots κ i a with
  | some snt, none => do
    let y ← hidV (.lot κ i a)
    modifyL fun st => { st with lots := update st.lots κ (update (st.lots κ) i (update (st.lots κ i) a (some y))) }
    ownWrite (.commit (κ, i, a) y.2) (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a y.1))
  | _, _ => pure ()
/-- A master, drawn once with all the dealer's nonce lots, and `G(master, a)` set to the listed opening less the opening. -/
def ensureMasterV (κ : Fin G.U) (A : Mat) (i : Party G) : SM G Unit := do
  let st ← getL
  match st.sent κ i, st.masters κ i with
  | some snt, none => do
    let m ← hidV (.master κ i)
    modifyL fun st => { st with masters := update st.masters κ (update (st.masters κ) i (some m)) }
    (List.finRange G.Λ).forM fun a => if a.val < G.ks then pure () else do
      ensureLotV κ A i a
      let st ← getL
      match st.lots κ i a with
      | some y => ownWrite (.list κ i m a) (snt.listed a - y.2)
      | none => pure ()
  | _, _ => pure ()
/-- A corrupt party's holding, drawn uniformly, as in the lazy game. -/
def drawHoldingV : SM G (Holding G) := do
  let y ← draw (unif ((Lot G → Op) × (Lot G → Op) × Op × (Fin G.V → Fin 4 → G.F) × (Lot G → Share G)))
  pure ⟨y.1, fun a => if a.val < G.ks then y.2.1 a else 0, y.2.2.1, y.2.2.2.1, y.2.2.2.2, []⟩
/-- What honest dealer `l` sends at the deal, as in the lazy game. -/
def drawSentV (κ : Fin G.U) (l : Party G) : SM G (Sent G) := do
  let cm ← draw (unif (Lot G → Dig))
  let bodies ← draw (unif (Lot G → RangeKeys.Cover G.toSetting))
  let listed0 ← draw (unif (Lot G → Op))
  let listed := fun a => if a.val < G.ks then 0 else listed0 a
  let held ← (List.finRange G.N).foldlM (fun (acc : G.C → Holding G) j =>
    if h : j ∈ G.C then do let x ← drawHoldingV; pure (update acc ⟨j, h⟩ x) else pure acc) fun _ => ⟨0, 0, 0, 0, 0, []⟩
  let masks ← draw (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)))
  let hroots ← draw (unif (Party G → Dig))
  let roots ← (List.finRange G.N).foldlM (fun (acc : Party G → Dig) j =>
    if h : j ∈ G.C then do
      let salt ← ask (.salt κ l j); let r ← ask (.root κ l j salt (held ⟨j, h⟩) (masks ⟨j, h⟩))
      pure (update acc j r)
    else pure (update acc j (hroots j))) fun _ => 0
  let hd ← ask (.header κ l cm bodies (listed, []) roots)
  let w ← ask (.weights κ l hd)
  let atC := fun c : G.C => (held c).scores w (masks c)
  let u0 ← draw (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq)))
  let scores : Scores G := fun j => if h : j ∈ G.C then atC ⟨j, h⟩ else
    (fun r => throughC (u0.1 r) (fun c => (atC c).1 r) j, fun r => packedThroughC (u0.2 r) (fun c => (atC c).2 r) j)
  pure ⟨cm, bodies, listed, roots, held, masks, hd, w, scores⟩
/-- A spare lot, drawn and shown with a seed, drawn once, at which `G_draw` is set to give it. -/
def showSpareV (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G) (acc : Party G → Lot G → Option (Pair × Op × Op)) :
    SM G (Party G → Lot G → Option (Pair × Op × Op)) := do
  ensureLotV κ a.2 i b
  let st ← getL
  match st.lots κ i b with
  | some y => do
    let σ ← match st.seeds κ i b with
      | some σ => pure σ
      | none => do
        let σ ← hidV (.seed κ i b)
        modifyL fun st => { st with seeds := update st.seeds κ (update (st.seeds κ) i (update (st.seeds κ i) b (some σ))) }
        ownWrite (.draw (κ, i, b) σ) y
        pure σ
    pure (update acc i (update (acc i) b (some (G.shape b y.1, y.2, σ))))
  | none => pure acc

/-! ## Keys and nonces -/
/-- Openings in the order of the numbers whose digits in base `q` they are. -/
def opAt (n : ℕ) : Op := fun i => ((n / Common.q ^ i.val : ℕ) : Fq)
/-- The pad of a lot at a place, read back from the commitment table: that of the first opening whose entry gives the lot's
digest in the deal, or 0 if there is none. The order only fixes which entry is meant. A program finds it in one pass over the
entries of the table, and does not count through the numbers. -/
def padAt (st : LState G) (κ : Fin G.U) (π : Plan G) (e : Party G × Lot G) : RangeKeys.Cover G.toSetting :=
  if h : ∃ n, (st.own (.commit (κ, e) (opAt n))).map Prod.fst = some (π.deal.cm e.1 e.2) then
    ((st.own (.commit (κ, e) (opAt (Nat.find h)))).map Prod.snd).getD 0
  else 0
/-- A target lot: its bits and opening are drawn as for any lot, but only the opening is used, since its vector is the
views game's own (the coupling of the proof takes the views' vector to be the one that the lazy game's bits give). -/
def markTarget (κ : Fin G.U) (e : Party G × Lot G) : SM G Op := do
  let y ← hidV (.lot κ e.1 e.2)
  modifyL fun st => { st with lots := update st.lots κ (update (st.lots κ) e.1 (update (st.lots κ e.1) e.2 (some y))) }
  pure y.2
/-- The honest lots at the places of a key or nonce that are not drawn yet, drawn. -/
def ensurePlacesV (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : SM G Unit :=
  (List.finRange G.D).forM fun i => let e := π.place w i
    if e.1 ∈ G.C then pure () else ensureLotV κ a.2 e.1 e.2
/-- Key `k` of session `κ` goes to the views game. -/
def keyOne (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : SM G Unit := do
  match firstHonest π (.inl k) with
  | none => pure ()
  | some i0 => do
    let e0 := π.place (.inl k) i0
    let op0 ← markTarget κ e0
    ensurePlacesV κ a π (.inl k)
    let st ← getL
    match st.sent κ e0.1 with
    | some snt => do
      let o := π.sum k - ∑ i ∈ univ.erase i0, (padAt st κ π (π.place (.inl k) i)).1 - (snt.bodies e0.2).1
      let rep ← liftV (.key (G.offset κ + k) 0 o)
      match rep with
      | some (t, coins) => do
        ownWrite (.commit (κ, e0) op0) (snt.cm e0.2, snt.bodies e0.2 - (t - o, 0))
        modify fun sm => { sm with coinsK := update sm.coinsK κ (update (sm.coinsK κ) k coins) }
      | none => pure ()
    | none => pure ()
/-- The keys of session `κ` go to the views game, once, from the held plan. -/
def ensureKeyed (a : Rho × Mat) (κ : Fin G.U) : SM G Unit := do
  let sm ← get
  if sm.keyed κ then pure () else match heldPlan sm.l.s κ with
    | none => pure ()
    | some π => do
      modify fun sm => { sm with keyed := update sm.keyed κ true }
      (List.finRange G.K).forM fun k => keyOne a κ π k
/-- The number `k L + n` in its session of nonce `n` of key `k`. -/
def slotView (k : Fin G.K) (n : Fin G.L) : Fin G.V := ⟨k * G.L + n, by
  have := k.isLt; have := n.isLt; simp only [Setting.V]; nlinarith⟩
/-- The rotation of the first honest lot of nonce number `v`, within the plan's supply. -/
def firstRot (π : Plan G) (v : Fin G.V) : ZMod 512 :=
  if v.val < π.size then ((firstHonest π (.inr v)).map fun i => π.rot v i).getD 0 else 0
/-- Nonce number `v` takes the views game's public form and corrupt shares `x`: within the plan's supply, its first
honest lot is the target lot, whose pad is the body less the form turned back. -/
def nonceOne (κ : Fin G.U) (π : Plan G) (v : Fin G.V) (x : Pad G.b × (G.C → Share G)) : SM G Unit := do
  modify fun sm => { sm with coinsN := update sm.coinsN κ (update (sm.coinsN κ) v x.2) }
  if v.val < π.size then
    match firstHonest π (.inr v) with
    | some i0 => do
      let e0 := π.place (.inr v) i0
      let op0 ← markTarget κ e0
      let st ← getL
      match st.sent κ e0.1 with
      | some snt => ownWrite (.commit (κ, e0) op0) (snt.cm e0.2, snt.bodies e0.2 - (0, rot (-(firstRot π v)) x.1))
      | none => pure ()
    | none => pure ()
  else pure ()
/-- The nonces of key `k` of session `κ` go to the views game. -/
def nonceKey (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : SM G Unit := do
  let rep ← liftV (.table (G.offset κ + k) fun n => firstRot π (slotView k n))
  match rep with
  | some xs => (List.finRange G.L).forM fun n => nonceOne κ π (slotView k n) (xs n)
  | none => pure ()
/-- The nonces of session `κ` within the plan's supply go to the views game, once, after its keys; then the other honest
lots at their places are drawn. -/
def ensureTabled (a : Rho × Mat) (κ : Fin G.U) : SM G Unit := do
  ensureKeyed a κ
  let sm ← get
  if sm.tabled κ then pure () else match heldPlan sm.l.s κ with
    | none => pure ()
    | some π => do
      modify fun sm => { sm with tabled := update sm.tabled κ true }
      (List.finRange G.K).forM fun k => nonceKey κ π k
      (List.finRange G.V).forM fun v => if v.val < π.size then ensurePlacesV κ a π (.inr v) else pure ()

/-! ## Locks -/
/-- The row of polynomial `k` of view `v` of base dealer `b`, as the reduction knows it: an honest dealer's from its draw,
and a corrupt one's as the interpolation of its points at the honest parties that echoed the deal. -/
def baseRow (st : LState G) (κ : Fin G.U) (d : Deal G) (v : Fin G.V) (k : Fin 4) (b : Party G) : Row G :=
  if b ∈ G.C then fun τ => (Lagrange.interpolate (st.s.echoers κ d) G.x fun j => (st.s.proc κ j).pt b v k).coeff τ
  else ((st.rows κ b).map fun r => r v k).getD 0
/-- The coefficients of polynomial `k` of view `v` that the deal defines, `∑_b L_b(X) r_b(Y)` over the base. -/
def dealtCoeffs (st : LState G) (κ : Fin G.U) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    Fin (G.N - G.f) → Fin (G.f + 1) → G.F :=
  fun l τ => ∑ b ∈ d.base, (Lagrange.basis d.base G.x b).coeff l * baseRow st κ d v k b τ
/-- The polynomials of view `v` of session `κ` go to the views game, once, as the known part. -/
def ensureDealtV (κ : Fin G.U) (v : Fin G.V) : SM G Unit := do
  let sm ← get
  if sm.dealtV κ v then pure () else match heldDeal sm.l.s κ with
    | none => pure ()
    | some d => do
      let _ ← liftV (.deal (G.index κ v) (dealtCoeffs sm.l κ d v))
      modify fun sm => { sm with dealtV := update sm.dealtV κ (update (sm.dealtV κ) v true) }
/-- The first step of a session that may read a hidden value, once a deal is held, as in the lazy game
(`Lazy.ensureSession`): the rows of every honest dealer that dealt are drawn, and the views game gets every view's
polynomials. -/
def ensureSessionV (κ : Fin G.U) : SM G Unit := do
  let st ← getL
  if (heldDeal st.s κ).isSome then do
    ensureAllRowsV κ
    (List.finRange G.V).forM fun v => ensureDealtV κ v
  else pure ()
/-- The shift of party `l`'s row of polynomial `k`: its decoded row less the row that the deal defines at `x_l`, or 0 for
a party of the base. -/
def rowShift (st : LState G) (κ : Fin G.U) (d : Deal G) (v : Fin G.V) (k : Fin 4) (l : Party G) : Row G :=
  if l ∈ d.base then 0 else match (st.s.proc κ l).rows with
    | none => 0
    | some r => fun τ => r v k τ - ∑ b ∈ d.base, Locks.lag G.x d.base b (G.x l) * baseRow st κ d v k b τ

/-! ## Votes -/
/-- A notarize vote of honest party `l`: the views game's, with the party's shift on its row. -/
def simNotarize (κ : Fin G.U) (l : Party G) (v : Fin G.V) (M : Bytes) : SM G (Option (Views.Vote1 G.views)) := do
  ensureSessionV κ
  syncV κ
  let st ← getL
  let p := st.s.proc κ l
  match p.deal, p.table with
  | some d, some (tabF, entries) =>
    if st.s.HoldsDeal κ l d ∧ (entries v).isSome ∧ G.view M = G.global κ v ∧ p.v1 v = none ∧
        (l ∈ d.base ∨ p.rows.isSome) then do
      let rep ← liftV (.notarize l (G.index κ v) (Names.named κ M))
      match rep with
      | some vote => do
        let dig ← ask (.g (.digest (List.ofFn tabF ++ M)))
        let α ← ask (.g (.mult dig))
        let shift : G.F → G.F := fun y => mix α fun k => Locks.evalRow (rowShift st κ d v k l) y
        modifyL fun st =>
          let p' := { (st.s.proc κ l) with v1 := update (st.s.proc κ l).v1 v (some (M, dig, vote.chk)) }
          { st with s := st.s.put κ l p' }
        pure (some ⟨fun y => (show G.F from vote.row y) + shift y, vote.tags, vote.chk⟩)
      | none => pure none
    else pure none
  | _, _ => pure none
/-- The repair of a finalize vote's ciphertext for a key or nonce `w`: the other honest lots' shares at `l` as drawn, and at
the first honest place the packed sharing of 0 with the dealt corrupt shares less the views' ones. -/
def repair (st : LState G) (κ : Fin G.U) (π : Plan G) (l : Party G) (w : Fin G.K ⊕ Fin G.V)
    (viewsCoins : G.C → Share G) (turn : Fin G.D → ZMod 512) : Share G :=
  ∑ i, let e := π.place w i
    if firstHonest π w = some i then
      rot (turn i) (Views.shareOf (St := G.views) 0
        (fun c => ((st.sent κ e.1).map fun snt => (snt.held c).packed e.2).getD 0 - viewsCoins c) l)
    else rot (turn i) ((st.s.proc κ l).packed e.1 e.2)
/-- A finalize vote of honest party `l`: the views game's, with the party's shift on its row and the repaired ciphertext. -/
def simFinalize (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (v : Fin G.V) (M : Bytes) (φ : Row G)
    (listed : Finset (Party G)) (chks : Party G → Fin 32 → Fin 256) : SM G (Option (Views.Vote3 G.views)) := do
  ensureSessionV κ
  ensureTabled a κ
  syncV κ
  let sm ← get
  let st := sm.l
  let p := st.s.proc κ l
  match p.deal, p.table, p.plan, p.keys (keyOf v) with
  | some d, some (tabF, entries), some π, some t =>
    match entries v with
    | none => pure none
    | some (n, w1) =>
    if st.s.HoldsDeal κ l d ∧ G.view M = G.global κ v ∧ p.v3 v = none then do
      let rep ← liftV (.finalize l (G.index κ v) (Names.named κ M) φ (if l ∈ d.base ∨ p.rows.isSome then listed else ∅) chks)
      match rep with
      | some vote => do
        let dig ← ask (.g (.digest (List.ofFn tabF ++ M)))
        let salt ← ask (.g (.salt dig φ))
        let mu ← digest (fun x => ask (.h x)) (PK.of a t) (Core.formatted salt M)
        let (_, c) ← challengeOf (fun x => ask (.h x)) mu w1
        let rn := repair st κ π l (.inr n) (sm.coinsN κ n) (π.rot n)
        let rk := repair st κ π l (.inl (keyOf v)) (sm.coinsK κ (keyOf v)) (fun _ => 0)
        modifyL fun st =>
          let p' := { (st.s.proc κ l) with v3 := update (st.s.proc κ l).v3 v (some M) }
          { st with s := st.s.put κ l p' }
        pure (some ⟨fun y => (show G.F from vote.row y) + Locks.evalRow (rowShift st κ d v 3 l) y, vote.tags, vote.check,
          vote.ct + rn + scale c rk⟩)
      | none => pure none
    else pure none
  | _, _, _, _ => pure none

/-! ## The host and the reduction -/
/-- A step of the preparation's game, run by the reduction on its own state after its records are brought up to date. -/
def runAct (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (x : Ask G) : SM G (Option x.Value) := do
  syncV κ
  let st ← getL
  let r ← runO (act st.s κ l a x)
  modifyL fun st => { st with s := r.2 }
  pure r.1
/-- After an honest party forms its table, the views game gets it for each key of the session. -/
def afterTable (κ : Fin G.U) (l : Party G) (extra : Bytes) : SM G Unit := do
  let st ← getL
  let p := st.s.proc κ l
  match p.table, p.plan with
  | some (_, entries), some π => do
    let pd ← ask (.tab κ π fun k => (p.keys k).getD 0)
    (List.finRange G.K).forM fun k => do
      let _ ← liftV (.entry l (G.offset κ + k) (List.ofFn pd ++ extra) (G.ents κ entries)); pure ()
  | _, _ => pure ()
/-- How the reduction answers a request to an honest process. -/
def simAct (a : Rho × Mat) (κ : Fin G.U) (l : Party G) : (x : Ask G) → SM G (Option x.Value)
  | .deal => do
    let st ← getL
    if st.s.dealt κ l then pure none else do
      let snt ← drawSentV κ l
      modifyL fun st =>
        let sent' := update st.sent κ (update (st.sent κ) l (some snt))
        let s' := { st.s with dealt := update st.s.dealt κ (update (st.s.dealt κ) l True) }
        { st with sent := sent', s := s' }
      pure (some ⟨snt.hd, snt.cm, snt.bodies, snt.listed, snt.roots,
        fun j => if h : j ∈ G.C then some (snt.held ⟨j, h⟩) else none,
        fun j => if h : j ∈ G.C then some (snt.masks ⟨j, h⟩) else none, snt.scores⟩)
  | .take i => do
    let st ← getL
    let p := st.s.proc κ l
    if i ∈ G.C then runAct a κ l (.take i) else
    match st.sent κ i with
    | some snt =>
      if st.s.dealt κ i ∧ p.got i = none then do
        modifyL fun st =>
          let got' := update p.got i (some ((snt.hd, snt.scores), snt.cm, holdingAt κ st i l, true))
          { st with s := st.s.put κ l { p with got := got' } }
        pure (some ())
      else pure none
    | none => pure none
  | .spares => do
    ensureSessionV κ
    let st ← getL
    match (st.s.proc κ l).deal with
    | some d =>
      if st.s.HoldsDeal κ l d then do
        let v ← (List.finRange G.N).foldlM (fun acc i => (List.finRange G.Λ).foldlM (fun acc b =>
          if i ∉ G.C ∧ d.Spare i b then showSpareV κ a i b acc else pure acc) acc) fun _ _ => none
        pure (some v)
      else pure none
    | none => pure none
  | .openKeys => do ensureSessionV κ; ensureKeyed a κ; runAct a κ l .openKeys
  | .key k ops => do ensureSessionV κ; ensureKeyed a κ; runAct a κ l (.key k ops)
  | .openMasters => do
    ensureSessionV κ
    ensureTabled a κ
    let st ← getL
    match (st.s.proc κ l).plan with
    | some π =>
      if st.s.HoldsPlan κ l π then
        (List.finRange G.N).forM fun i => if i ∈ π.deal.counted ∧ i ∉ G.C then ensureMasterV κ a.2 i else pure ()
      else pure ()
    | none => pure ()
    runAct a κ l .openMasters
  | .table entries extra => do
    ensureSessionV κ
    ensureTabled a κ
    let had := ((← getL).s.proc κ l).table.isSome
    let r ← runAct a κ l (.table entries extra)
    if had then pure r else do afterTable κ l extra; pure r
  | .columns j => do ensureSessionV κ; runAct a κ l (.columns j)
  | .decode senders vals => do ensureSessionV κ; runAct a κ l (.decode senders vals)
  | .notarize v M => simNotarize κ l v M
  | .finalize v M φ listed chks => simFinalize a κ l v M φ listed chks
  | x => runAct a κ l x
/-- The reduction's host for the adversary's moves. -/
def simHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G) → Sim G → VP G (x.Reply × Sim G)
  | .call z, sm => match z with
    | .coins .. => pure (none, sm)
    | .salt κ i l => if i ∈ G.C ∨ l ∈ G.C then (fun r => (some r.1, r.2)) <$> (ask (.salt κ i l)).run sm
        else pure (none, sm)
    | z => (fun r => (some r.1, r.2)) <$> (ask z).run sm
  | .submit κ i sub, sm =>
    let sub' := update sm.l.s.sub κ (update (sm.l.s.sub κ) i (some sub))
    pure (if i ∈ G.C then (true, { sm with l := { sm.l with s := { sm.l.s with sub := sub' } } })
      else (false, sm))
  | .ask κ l x, sm => if l ∈ G.C then pure (none, sm) else (simAct a κ l x).run sm
  | .sign i m, sm => if sm.l.s.MaySign i m then
      (·, sm) <$> (G.Γ.sign (sk i) m).via fun x => vcall (.hash x)
    else pure (none, sm)
/-- The finalization as one of the views game in session `κ`: the block under the session's name, and the key whose views
hold it. -/
def forgeryAt (κ : Fin G.U) (F : Forgery G) : Views.Forgery :=
  ⟨G.views.view (Names.named κ F.M) / G.L, Names.named κ F.M, F.salt, F.sig⟩
/-- An honest party of the card holds the card's key in session `κ`, for the card's terms. Under `Setting.Fit`, `tab` is the
first 64 bytes of these terms, so this is a search over the keys that honest parties hold. It does not read the party's own
`tab`, so two sessions that hold one key under equal terms both serve. -/
def Serves (a : Rho × Mat) (s : State G) (F : Forgery G) (κ : Fin G.U) : Prop := ∃ n, F.who n ∉ G.C ∧ ∃ k t, ∃ tab : Dig,
  (s.proc κ (F.who n)).keys k = some t ∧ G.str F.pk F.terms = G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)
/-- The first such session. A card with an honest vouch has one. -/
def served (a : Rho × Mat) (s : State G) (F : Forgery G) : Option (Fin G.U) :=
  (List.finRange G.U).find? fun κ => decide (Serves a s F κ)
/-- The finalization goes to this session. -/
def forgeryOf (a : Rho × Mat) (s : State G) (F : Forgery G) : Views.Forgery :=
  (served a s F).elim ⟨0, F.M, F.salt, F.sig⟩ fun κ => forgeryAt κ F
/-- **The first layer.** It makes the identity keys, runs the adversary on its host, and passes on the finalization. -/
def playing (𝒜 : Adversary G) : Views.Adversary G.views := fun a => do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => vcall (.hash x)
  let r ← (𝒜 (a, fun i => (k i).1)).serve (simHost a fun i => (k i).2) .empty
  pure (forgeryOf a r.2.l.s r.1)

/-! ## Names from `tab` -/
/-- The entries of a table, by key number. -/
abbrev Ents (G : Setting) := ℕ → Fin G.L → Option (Fin G.L × Vec 6 (ZMod 16))
/-- The number `j / K` for the least key `j` at which the table has an entry, or `U` if it has none. For an honest party's table
with an entry it is the session. For a table given as a finite list it takes one pass over the list, and so does `Within`. -/
def Setting.owner (G : Setting) (ents : Ents G) : ℕ := if h : ∃ j n, ents j n ≠ none then Nat.find h / G.K else G.U
/-- All entries of the table lie in the session of key `j`. This holds at each `entry` of the first layer. -/
def Setting.Within (G : Setting) (j : ℕ) (ents : Ents G) : Prop := ∀ j' n, ents j' n ≠ none → j' / G.K = j / G.K
/-- The input `tab ‖ M` of a block's digest, with `M` under the name noted for `tab`. -/
def namedInput (names : Bytes → ℕ) (x : Bytes) : Bytes :=
  if x.length < 64 then x else x.take 64 ++ Names.named (names (x.take 64)) (x.drop 64)
/-- It calls the digest of a table, and notes the table's session for the answer. -/
def noted (extra : Bytes) (ents : Ents G) (names : Bytes → ℕ) : VP G (Dig × (Bytes → ℕ)) :=
  (fun tab => (tab, update names (List.ofFn tab) (G.owner ents))) <$> vcall (.oracle (.table extra ents))
/-- **The second layer.** It notes the session of each `tab`, with one more call after an `entry`. It refuses an `entry` whose
table leaves the key's session, renames the digests of blocks, and passes all else on. -/
def naming : (m : VMove G) → (Bytes → ℕ) → VP G (m.Reply × (Bytes → ℕ))
  | .oracle (.table extra ents), names => noted extra ents names
  | .oracle (.digest x), names => (·, names) <$> vcall (.oracle (.digest (namedInput names x)))
  | .entry i j extra ents, names => if G.Within j ents then do
      if ← vcall (.entry i j extra ents) then (fun r => (true, r.2)) <$> noted extra ents names else pure (false, names)
    else pure (false, names)
  | m, names => (·, names) <$> vcall m
/-- An adversary of the views game behind the second layer. -/
def behind (𝔅 : Views.Adversary G.views) : Views.Adversary G.views := fun a => Prod.fst <$> (𝔅 a).serve naming fun _ => G.U
/-- **The reduction.** -/
def toViews (𝒜 : Adversary G) : Views.Adversary G.views := behind (playing 𝒜)
end Freshet.Dealing
