import KeyMoves.Statement.Setup

/-! # Moves of a key on rows: resharing and repair

Sections 5 and 6 of specs/moulin-majority-ahead.md, on the rings of the profile. A list that must fit a degree travels as the coefficients of its polynomial, so Fit
is a test of length. Other lists are read at the senders of their round only. Round 9 holds no value, and the rule of one confirmation for each ticket
is left out, since it only refuses more. This is a reason for safety alone, and the claims on progress assume an unspent ticket. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (st : State T)

/-- A run of a resharing at the given step, with both committees. -/
def State.rowsRun (p : Place) (n step : ℕ) : Code T (Run T × Com T × Com T) := do
  let r ← st.run D p n step
  match r.invite with
  | .rows old _ _ new .. => pure (r, old, new)
  | _ => failure
/-- What the seed of a dealer gives to `l`: the coefficients of the row `M(j, Y)`, or the point of `m` with the share of the coin. -/
def dealt (R : Rings T) (seed : Key T) (f f' : ℕ) (l : Role) : Code T (List (Cell T) × T.B) :=
  let x := R.pt l.index; let coef (a b : ℕ) := (·.1) <$> read D seed (.coef (min a b) (max a b))
  if l.new then do pure (← (List.range (f' + 1)).mapM fun b => (poly · x) <$> (List.range (f' + 1)).mapM (coef · b), 0) else do
    let m := (← coef 0 0) :: (← (List.range f).mapM fun a => (·.1) <$> read D seed (.low a))
    pure ([poly m x], poly (← (List.range (f + 1)).mapM fun a => (·.1.2) <$> read D seed (.coin a)) x)
/-- The pads for `c` cells and one coin from `i` to `j`, under the run key toward `l`. -/
def Run.pads (r : Run T) (l i j : Role) (c : ℕ) : Code T (List (Cell T) × T.B) := do
  pure (← (List.range c).mapM fun h => (·.1) <$> read D (r.key D l) (.deal r.rid i j h), (← read D (r.key D l) (.coinPad r.rid i j)).1.2)

/-- Round 2. -/
def deal (p : Place) (n : ℕ) : Step T := do
  let (r, old, new) ← st.rowsRun D p n 2
  guard (r.me.new = false)
  let out ← (r.others ++ roles ∅ r.sets.2).mapM fun l => do
    let x ← dealt D (D.at p) (.seed p n) old.f new.f l; let y ← r.pads D l r.me l x.1.length
    pure ((List.zipWith (· + ·) x.1 y.1).map ofCell ++ if l.new then [] else [ofCheck (x.2 + y.2)])
  pure (out.flatten, st.putRun p n (some { r with step := 3 }))

/-- The reply on the deal and round 3. `seeds` are the listed hashes of seeds, and `got i` came from dealer `i`. A new party binds its cells. -/
def bind (p : Place) (n : ℕ) (seeds : ℕ → Key T) (got : ℕ → List (Cell T) × T.B) : Step T := do
  let (r, old, new) ← st.rowsRun D p n 2 <|> st.rowsRun D p n 3
  let R := D.at p; let S := r.sets.1; let w := #S - old.f; let c := if r.me.new then new.f + 1 else 1
  guard (if r.me.new then r.step = 2 else r.step = 3 ∧ seeds r.me.index = .seed p n)
  guard (∀ i ∈ S, (⟨false, i⟩ : Role) ≠ r.me → (got i).1.length = c)
  let clear ← (rising S).mapM fun i => if (⟨false, i⟩ : Role) = r.me then (i, ·) <$> dealt D R (.seed p n) old.f new.f r.me else do
    let y ← r.pads D ⟨false, i⟩ ⟨false, i⟩ r.me c; pure (i, List.zipWith (· - ·) (got i).1 y.1, (got i).2 - y.2)
  let from_ (i : ℕ) := (clear.lookup i).getD ([], 0)
  let row := (List.range c).map fun h => R.joinCell w (R.outputs S w fun i => (from_ i).1.getD h 0)
  let r := { r with step := 4, th := D.H (.seeds r.th (listed S seeds)) }
  if r.me.new then
    let cells := (rising (new.all.erase r.me.index)).map fun u => (u, saltOf D p r.rid new u, poly row (R.pt u))
    let mine := cells.map fun y => (y.1, Seal.honest y.2.1)
    pure ([], { (st.putRun p n (some { r with row, seals := [(r.me.index, mine)] })).tag D (r.tags 3 ((roles S ∅).map (·, .seals mine))) with
      bound := st.bound ++ cells.map (·.2) })
  else
    let r := { r with mask := row.headD 0, share := R.joinCoin w (R.outputs S w fun i => (from_ i).2) }
    pure ([], (st.putRun p n (some r)).tag D (r.tags 3 (r.others.map (·, .empty))))

/-- The reply to round 3 lists the hashes of cells. An honest hash can be listed only after it was sent. An old party sends its share of the coin
after all tags have passed. -/
def openCoin (p : Place) (n : ℕ) (hash : ℕ → ℕ → Seal T) : Step T := do
  let (r, _, new) ← st.rowsRun D p n 4
  let seals := listed r.sets.2 fun j => listed (new.all.erase j) (hash j)
  guard (∀ y ∈ seals, ∀ z ∈ y.2, ∀ s ∈ (match z.2 with | .honest s => some s | _ => none), s ∈ st.bound.map Prod.fst)
  guard (if r.me.new then ∀ y ∈ r.seals, y ∈ seals else
    (∀ l ∈ r.others, r.Hears D st 3 l .empty) ∧ ∀ y ∈ seals, r.Hears D st 3 ⟨true, y.1⟩ (.seals y.2))
  pure (if r.me.new then [] else [ofCheck r.share], st.putRun p n (some { r with step := 5, seals, th := D.H (.seals r.th seals) }))

/-- The reply to round 4, and round 5. -/
def combine (p : Place) (n : ℕ) (c : List T.B) : Step T := do
  let (r, old, _) ← st.rowsRun D p n 5
  let R := D.at p; let γ := c.headD 0
  guard (c.length = old.f + 1 ∧ (r.me.new = false → poly c (R.pt r.me.index) = r.share))
  pure (((if r.me.new then r.row else [r.mask]).map (R.Comb γ)).map ofCheck,
    st.putRun p n (some { r with step := 6, coin := γ, th := D.H (.coins r.th c) }))

/-- The row test, and the echo of the commit point. The run keeps its seed, halves and run keys, which the specification erases here, and `disclose` is shut from here on. -/
def commit (p : Place) (n : ℕ) (c : List T.B) (row : ℕ → List T.B) : Step T := do
  let (r, old, new) ← st.rowsRun D p n 6
  let R := D.at p; let S' := r.sets.2
  guard (c.length = old.f + 1 ∧ (∀ j ∈ S', (row j).length = new.f + 1) ∧ (∀ j ∈ S', ∀ u ∈ S', poly (row j) (R.pt u) = poly (row u) (R.pt j)) ∧
    R.through (least (new.f + 1) S') (fun j => (row j).headD 0) 0 = c.headD 0)
  guard (if r.me.new then row r.me.index = r.row.map (R.Comb r.coin) else poly c (R.pt r.me.index) = R.Comb r.coin r.mask)
  let r := { r with step := 7, rows := listed (least (new.f + 1) S') row, th := D.H (.combs r.th c (listed S' row)) }
  pure ([], (st.putRun p n (some r)).tag D (r.tags 6 (r.others.map (·, .empty))))

/-- An old party passes the commit point, and sends round 7: its share of the key less `m(i)`, with tags on its shares of the values `Q(j)`. -/
def openShare (p : Place) (n : ℕ) : Step T := do
  let (r, old, _) ← st.rowsRun D p n 7
  guard (r.me.new = false ∧ ∀ l ∈ r.others ++ roles ∅ r.sets.2, r.Hears D st 6 l .empty)
  let d := r.point - r.mask.1
  pure ([ofVec d], (st.putRun p n (some { r with step := 8 })).tag D
    (r.tags 7 (r.others.map fun l => (l, .vec ((D.at p).spread (old.f + 1) d l.index)))))

/-- The shares of `Q(j)`, and round 8. -/
def echoShare (p : Place) (n : ℕ) (c : List T.V) : Step T := do
  let (r, old, _) ← st.rowsRun D p n 8
  let R := D.at p; let j := r.me.index
  guard (c.length = old.f + 1 ∧ poly c (R.pt j) = R.spread (old.f + 1) (r.point - r.mask.1) j ∧
    ∀ l ∈ r.others, r.Hears D st 7 l (.vec (poly c (R.pt l.index))))
  pure ([ofVec (c.headD 0)], (st.putRun p n (some { r with step := 9, opening := c.headD 0 })).tag D
    (r.tags 8 (r.others.map (·, .vec (c.headD 0)))))

/-- The values `Q(j)` give the offset. -/
def passOffset (p : Place) (n : ℕ) (c : List T.V) : Step T := do
  let (r, old, _) ← st.rowsRun D p n 9
  let R := D.at p
  guard (c.length = old.f + 1 ∧ poly c (R.pt r.me.index) = r.opening ∧ ∀ l ∈ r.others, r.Hears D st 8 l (.vec (poly c (R.pt l.index))))
  pure ([], st.putRun p n (some { r with step := 10, offset := R.glue (old.f + 1) fun h => c.getD h 0 }))

/-- Round 10. -/
def confirm (p : Place) (n : ℕ) : Step T := do
  let (r, _, _) ← st.rowsRun D p n 10
  pure ([], (st.putRun p n none).tag D (r.tags 10 ((roles ∅ r.sets.2).map (·, .vec r.offset))))

/-- The place stores a row with its sheet under the name of the sheet, and never replaces it. -/
def State.keepRow (p : Place) (K : Com T) (j : ℕ) (row : ℕ → Cell T) (s : Sheet T) : Step T := do
  let x := st.place p; let name := D.H (.sheet s)
  guard (x.rows.lookup name).isNone
  pure ([], { st.put p { x with rows := x.rows ++ [(name, ⟨s.offset + (row 0).1, some (row, s)⟩)] } with
    past.stored := (p, K, j, name, s.key) :: st.past.stored })
/-- A new party stores on confirmations from `T` distinct old parties. -/
def store (p : Place) (n : ℕ) (offset : T.V) (Q : Finset ℕ) : Step T := do
  let (r, old, new) ← st.rowsRun D p n 7; let G ← some? (st.place p).gen
  guard (r.me.new = true ∧ Q ⊆ r.sets.1 ∧ old.threshold ≤ #Q ∧ ∀ i ∈ Q, r.Hears D st 10 ⟨false, i⟩ (.vec offset))
  (st.putRun p n none).keepRow D p new r.me.index (fun u => poly r.row ((D.at p).pt u))
    ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩

/-! ## Repair -/
/-- A request to line `j` of any committee. It names the own line if this is the own committee. -/
def ask (p : Place) (K : Com T) (j : ℕ) (names : List T.Name) : Step T := do
  let (own, u, _) ← st.member D p; let x := st.place p
  guard (K.Ok D ∧ (K.line j).isSome)
  let y := x.keep [(K, j)]
  pure ([], st.put p { y with asked := update x.asked x.count (some (⟨K, if K = own then u else 0, names, (p, x.count), x.toward p K j⟩, j)) })

/-- The answer to any request on the own committee. Cells go to the line that the request names, under the key of that line. -/
def answer (p : Place) (q : Request T) : Step T := do
  let (K, j, G) ← st.member D p; let x := st.place p
  guard (q.K = K)
  let sends := q.asker ≠ j ∧ (K.line q.asker).isSome; let ct := x.toward p K q.asker
  let cells ← (if sends then x.rows.filter (·.1 ∈ q.names) else []).filterMap (fun y => y.2.row.map (y.1, ·)) |>.mapM fun y => do
    let pad ← read D ct.secret (.cellPad q p y.1 ct)
    pure (y.1, y.2.1 q.asker + pad.1, (⟨.prf ct.secret (D.H (.saltPad q p y.1 ct)), [saltOf D p y.2.2.rid K q.asker]⟩ : Wrap T))
  let a : Answer T := ⟨x.rows.map fun y => (K, y.1, G.key), if sends then some ct else none, cells⟩
  pure (cells.map fun y => ofCell y.2.1, ((st.put p (x.keep (if sends then [(K, q.asker)] else []))).wrap (cells.map (·.2.2))).tag D
    [(q.ct.open p, .answer q (if sends then some ct.target else none) a)])

/-- The asker takes one answer for its request, and files claims and cells under the line that it asked. -/
def file (p : Place) (n : ℕ) (a : Answer T) : Step T := do
  let (K, _, _) ← st.member D p; let x := st.place p; let (q, j) ← some? (x.asked n)
  guard (st.Tagged D q.ct.secret (.answer q (a.ct.map fun _ => p) a) ∧ (a.claims.map (·.2.1)).Nodup ∧ (∀ y ∈ a.claims, y.1 = q.K) ∧
    ∀ y ∈ a.cells, st.Wrapped D y.2.2)
  let cells ← match a.ct with
    | some ct => (if q.K = K then a.cells.filter (·.1 ∈ q.names) else []).mapM fun y => do
      let pad ← read D (ct.open p) (.cellPad q q.ct.target y.1 ct)
      pure (y.1, y.2.1 - pad.1, if y.2.2.stream = .prf (ct.open p) (D.H (.saltPad q q.ct.target y.1 ct)) then y.2.2.keys.head? else none)
    | none => pure []
  pure ([], st.put p { x with
    asked := update x.asked n none, claims := x.claims ++ a.claims.map fun y => (y.1, j, y.2)
    cells := fun name => update (x.cells name) j ((cells.lookup name).or (x.cells name j)) })

/-- The cell `c` with the salt `salt` meets the hash that `j` listed for `u` on the sheet `s`. -/
def Sheet.meets (s : Sheet T) (j u : ℕ) (salt : Key T) (c : Cell T) : Bool :=
  ∃ h ∈ (s.seals.lookup j).bind (·.lookup u), (h = .honest salt ∧ (salt, c) ∈ st.bound) ∨ h = .named salt c
/-- The public polynomial of the sheet at `(j, u)`. -/
def Sheet.hat (s : Sheet T) (R : Rings T) (j u : ℕ) : T.B :=
  R.through (s.rows.map Prod.fst).toFinset (fun l => poly ((s.rows.lookup l).getD []) (R.pt u)) (R.pt j)
/-- The test of one cell, for a sharing that the place wants. -/
def testCell (p : Place) (s : Sheet T) (C : Finset ℕ) (j : ℕ) : Step T := do
  let (K, u, G) ← st.member D p; let x := st.place p; let R := D.at p; let name := D.H (.sheet s)
  guard (s.key = G.key ∧ K.f + 1 ≤ #C ∧ ∀ j ∈ C, (K, j, name, G.key) ∈ x.claims)
  guard (∃ c ∈ x.cells name j,
    ((∃ salt ∈ c.2, s.meets st j u salt c.1) ∨ s.meets st u j (saltOf D p s.rid K j) c.1) ∧ R.Comb s.coin c.1 = s.hat R j u)
  pure ([], st)
/-- The place wants a sharing on `f + 1` claims under its key, and `f + 1` passing cells give its row. -/
def mend (p : Place) (s : Sheet T) (C Q : Finset ℕ) : Step T := do
  let (K, u, G) ← st.member D p; let x := st.place p; let R := D.at p; let name := D.H (.sheet s)
  guard (s.key = G.key ∧ K.f + 1 ≤ #C ∧ ∀ j ∈ C, (K, j, name, G.key) ∈ x.claims)
  guard (#Q = K.f + 1 ∧ ∀ j ∈ Q, ∃ c ∈ x.cells name j,
    ((∃ salt ∈ c.2, s.meets st j u salt c.1) ∨ s.meets st u j (saltOf D p s.rid K j) c.1) ∧ R.Comb s.coin c.1 = s.hat R j u)
  st.keepRow D p K u (fun y => R.through Q (fun j => ((x.cells name j).map (·.1)).getD 0) (R.pt y)) s

end KeyMoves
