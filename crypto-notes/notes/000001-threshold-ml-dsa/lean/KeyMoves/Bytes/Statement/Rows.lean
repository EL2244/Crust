import KeyMoves.Bytes.Statement.Runs

/-! # Moves of a key on bytes: resharing and repair

Step by step as in `Statement.Rows`. The hash of a cell is `Seal.honest (own d)` for the digest `d`. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (P : Public) (st : State (On T)) (ev : Proofs)

def Frame.at (F : Frame T) (p : Place) : Rings (On T) := F.design.at p
def rowsRun (p n step : ℕ) : Code F (Run (On T) × Com (On T) × Com (On T)) := do
  let r ← run st p n step
  match r.invite with
  | .rows old _ _ new .. => pure (r, old, new)
  | _ => failure
def dealt (R : Rings (On T)) (seed : Key (On T)) (f f' : ℕ) (l : Role) : Code F (List (Cell (On T)) × T.B) :=
  let x := R.pt l.index; let coef (a b : ℕ) := (·.1) <$> value seed (.coef (min a b) (max a b))
  if l.new then do pure (← (List.range (f' + 1)).mapM fun b => (poly · x) <$> (List.range (f' + 1)).mapM (coef · b), 0) else do
    let m := (← coef 0 0) :: (← (List.range f).mapM fun a => (·.1) <$> value seed (.low a))
    pure ([poly m x], poly (← (List.range (f + 1)).mapM fun a => (·.1.2) <$> value seed (.coin a)) x)
def pads (r : Run (On T)) (l i j : Role) (c : ℕ) : Code F (List (Cell (On T)) × T.B) := do
  let k ← runKey r l
  pure (← (List.range c).mapM fun h => (·.1) <$> value k (.deal r.rid i j h), (← value k (.coinPad r.rid i j)).1.2)
def seedHash (p n : ℕ) (me : Role) : Code F (Key (On T)) := do .own <$> str (.seed (bits (← fresh 1 p n)) (← nonce p n) me)
def sealOf (salt : Key (On T)) (c : Cell (On T)) : Code F (Seal (On T)) := (fun d => .honest (.own d)) <$> str (.cell (bits salt) c)

def deal (p n : ℕ) : Step F := do
  let (r, old, new) ← rowsRun st p n 2
  guard (r.me.new = false)
  let out ← (r.others ++ roles ∅ r.sets.2).mapM fun l => do
    let x ← dealt (F.at p) (← fresh 1 p n) old.f new.f l; let y ← pads r l r.me l x.1.length
    pure ((List.zipWith (· + ·) x.1 y.1).map ofCell ++ if l.new then [] else [ofCheck (x.2 + y.2)])
  pure (out.flatten, [bits (← seedHash p n r.me)], st.putRun p n (some { r with step := 3 }))
def bind (p n : ℕ) (seeds : ℕ → Key (On T)) (got : ℕ → List (Cell (On T)) × T.B) : Step F := do
  let (r, old, new) ← rowsRun st p n 2 <|> rowsRun st p n 3
  let R := F.at p; let S := r.sets.1; let w := #S - old.f; let c := if r.me.new then new.f + 1 else 1
  if r.me.new then guard (r.step = 2) else guard (r.step = 3 ∧ seeds r.me.index = (← seedHash p n r.me))
  guard (∀ i ∈ S, (⟨false, i⟩ : Role) ≠ r.me → (got i).1.length = c)
  let clear ← (rising S).mapM fun i => if (⟨false, i⟩ : Role) = r.me then do (i, ·) <$> dealt R (← fresh 1 p n) old.f new.f r.me else do
    let y ← pads r ⟨false, i⟩ ⟨false, i⟩ r.me c; pure (i, List.zipWith (· - ·) (got i).1 y.1, (got i).2 - y.2)
  let from_ (i : ℕ) := (clear.lookup i).getD ([], 0)
  let row := (List.range c).map fun h => R.joinCell w (R.outputs S w fun i => (from_ i).1.getD h 0)
  let r := { r with step := 4, th := ← hash (.seeds r.th (listed S seeds)) }
  if r.me.new then
    let cells ← (rising (new.all.erase r.me.index)).mapM fun u => do pure (u, ← saltOf p r.rid new u, poly row (R.pt u))
    let mine ← cells.mapM fun y => (y.1, ·) <$> sealOf y.2.1 y.2.2
    pure ([], (mine.map fun y => match y.2 with | .honest d => bits d | _ => 0) ++ (← tags r 3 ((roles S ∅).map (·, .seals mine))),
      { st.putRun p n (some { r with row, seals := [(r.me.index, mine)] }) with bound := st.bound ++ cells.map (·.2) })
  else
    let r := { r with mask := row.headD 0, share := R.joinCoin w (R.outputs S w fun i => (from_ i).2) }
    pure ([], ← tags r 3 (r.others.map (·, .empty)), st.putRun p n (some r))
def openCoin (p n : ℕ) (h : ℕ → ℕ → Seal (On T)) : Step F := do
  let (r, _, new) ← rowsRun st p n 4
  let seals := listed r.sets.2 fun j => listed (new.all.erase j) (h j)
  if r.me.new then guard (∀ y ∈ r.seals, y ∈ seals) else do
    all r.others fun l => hears ev r 3 l .empty; all seals fun y => hears ev r 3 ⟨true, y.1⟩ (.seals y.2)
  pure (if r.me.new then [] else [ofCheck r.share], [], st.putRun p n (some { r with step := 5, seals, th := ← hash (.seals r.th seals) }))
def combine (p n : ℕ) (c : List T.B) : Step F := do
  let (r, old, _) ← rowsRun st p n 5
  let R := F.at p; let γ := c.headD 0
  guard (c.length = old.f + 1 ∧ (r.me.new = false → poly c (R.pt r.me.index) = r.share))
  pure (((if r.me.new then r.row else [r.mask]).map (R.Comb γ)).map ofCheck, [],
    st.putRun p n (some { r with step := 6, coin := γ, th := ← hash (.coins r.th c) }))
def commit (p n : ℕ) (c : List T.B) (row : ℕ → List T.B) : Step F := do
  let (r, old, new) ← rowsRun st p n 6
  let R := F.at p; let S' := r.sets.2
  guard (c.length = old.f + 1 ∧ (∀ j ∈ S', (row j).length = new.f + 1) ∧ (∀ j ∈ S', ∀ u ∈ S', poly (row j) (R.pt u) = poly (row u) (R.pt j)) ∧
    R.through (least (new.f + 1) S') (fun j => (row j).headD 0) 0 = c.headD 0)
  guard (if r.me.new then row r.me.index = r.row.map (R.Comb r.coin) else poly c (R.pt r.me.index) = R.Comb r.coin r.mask)
  let r := { r with step := 7, rows := listed (least (new.f + 1) S') row, th := ← hash (.combs r.th c (listed S' row)) }
  pure ([], ← tags r 6 (r.others.map (·, .empty)), st.putRun p n (some r))
def openShare (p n : ℕ) : Step F := do
  let (r, old, _) ← rowsRun st p n 7
  guard (r.me.new = false); all (r.others ++ roles ∅ r.sets.2) fun l => hears ev r 6 l .empty
  let d := r.point - r.mask.1
  pure ([ofVec d], ← tags r 7 (r.others.map fun l => (l, .vec ((F.at p).spread (old.f + 1) d l.index))), st.putRun p n (some { r with step := 8 }))
def echoShare (p n : ℕ) (c : List T.V) : Step F := do
  let (r, old, _) ← rowsRun st p n 8
  let R := F.at p; let j := r.me.index
  guard (c.length = old.f + 1 ∧ poly c (R.pt j) = R.spread (old.f + 1) (r.point - r.mask.1) j)
  all r.others fun l => hears ev r 7 l (.vec (poly c (R.pt l.index)))
  pure ([ofVec (c.headD 0)], ← tags r 8 (r.others.map (·, .vec (c.headD 0))), st.putRun p n (some { r with step := 9, opening := c.headD 0 }))
def passOffset (p n : ℕ) (c : List T.V) : Step F := do
  let (r, old, _) ← rowsRun st p n 9
  let R := F.at p
  guard (c.length = old.f + 1 ∧ poly c (R.pt r.me.index) = r.opening)
  all r.others fun l => hears ev r 8 l (.vec (poly c (R.pt l.index)))
  pure ([], [], st.putRun p n (some { r with step := 10, offset := R.glue (old.f + 1) fun h => c.getD h 0 }))
def confirm (p n : ℕ) : Step F := do
  let (r, _, _) ← rowsRun st p n 10
  pure ([], ← tags r 10 ((roles ∅ r.sets.2).map (·, .vec r.offset)), st.putRun p n none)
def keepRow (p : Place) (K : Com (On T)) (j : ℕ) (row : ℕ → Cell (On T)) (s : Sheet (On T)) : Step F := do
  let x := st.place p; let name ← hash (.sheet s)
  guard (x.rows.lookup name).isNone
  pure ([], [], { st.put p { x with rows := x.rows ++ [(name, ⟨s.offset + (row 0).1, some (row, s)⟩)] } with
    past.stored := (p, K, j, name, s.key) :: st.past.stored })
def store (p n : ℕ) (offset : T.V) (Q : Finset ℕ) : Step F := do
  let (r, old, new) ← rowsRun st p n 7; let G ← need (st.place p).gen
  guard (r.me.new = true ∧ Q ⊆ r.sets.1 ∧ old.threshold ≤ #Q); all (rising Q) fun i => hears ev r 10 ⟨false, i⟩ (.vec offset)
  keepRow (st.putRun p n none) p new r.me.index (fun u => poly r.row ((F.at p).pt u)) ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩

/-! ## Repair. An open request is kept with `256 m + j` for the line `j` and the encapsulation number `m`. -/
def askLine (p : Place) (K : Com (On T)) (j : ℕ) (names : List ℕ) : Step F := do
  let (own, u, _) ← member st p; let x := st.place p
  guard (K.Ok F.design ∧ (K.line j).isSome)
  let m := (x.kept K j).getD x.count; let (ct, _) ← encaps P p own K j m; let nc ← nonce p x.count
  pure ([], [nc.2, bits ct.secret],
    st.put p { x.keep [(K, j)] with asked := update x.asked x.count (some (⟨K, if K = own then u else 0, names, nc, ct⟩, 256 * m + j)) })
def answer (p : Place) (q : Request (On T)) : Step F := do
  let (K, j, G) ← member st p; let x := st.place p
  guard (q.K = K)
  let claims := x.rows.map fun y => (K, y.1, G.key)
  if q.asker ≠ j ∧ (K.line q.asker).isSome then
    let (ct, s) ← encaps P p K K q.asker ((x.kept K q.asker).getD x.count)
    let cells ← (x.rows.filter (·.1 ∈ q.names)).filterMap (fun y => y.2.row.map (y.1, ·)) |>.mapM fun y => do
      let pad ← value s (.cellPad q (P.ek p) y.1 ct)
      pure (y.1, y.2.1 q.asker + pad.1, (⟨.own 0, ← cover (← prf s (.saltPad q (P.ek p) y.1 ct)) [← saltOf p y.2.2.rid K q.asker]⟩ : Wrap (On T)))
    let tag ← mac (← decaps p q.ct) (.answer q ((K.line q.asker).map (·.1)) ⟨claims, some ct, cells⟩)
    pure (cells.map fun y => ofCell y.2.1, tag :: bits ct.secret :: cells.flatMap (·.2.2.keys.map bits), st.put p (x.keep [(K, q.asker)]))
  else pure ([], [← mac (← decaps p q.ct) (.answer q none ⟨claims, none, []⟩)], st.put p (x.keep []))
def file (p n : ℕ) (a : Answer (On T)) : Step F := do
  let (K, _, _) ← member st p; let x := st.place p; let (q, z) ← need (x.asked n); let j := z % 256
  let (_, s) ← encaps P p K q.K j (z / 256); let holder := ((q.K.line j).getD (0, 0)).1
  guard ((← tagged ev s (.answer q (a.ct.map fun _ => P.ek p) a)) = true ∧ (a.claims.map (·.2.1)).Nodup ∧ ∀ y ∈ a.claims, y.1 = q.K)
  let cells ← match a.ct with
    | some ct => do
      let s ← decaps p ct
      (if q.K = K then a.cells.filter (·.1 ∈ q.names) else []).mapM fun y => do
        let pad ← value s (.cellPad q holder y.1 ct)
        pure (y.1, y.2.1 - pad.1, (← cover (← prf s (.saltPad q holder y.1 ct)) y.2.2.keys).head?)
    | none => pure []
  pure ([], [], st.put p { x with
    asked := update x.asked n none, claims := x.claims ++ a.claims.map fun y => (y.1, j, y.2)
    cells := fun name => update (x.cells name) j ((cells.lookup name).or (x.cells name j)) })
def meets (s : Sheet (On T)) (j u : ℕ) (salt : Key (On T)) (c : Cell (On T)) : Code F Bool := do
  pure ((s.seals.lookup j).bind (·.lookup u) = some (← sealOf salt c))
/-- The place wants this sharing, and the cells of the lines in `Q` pass. -/
def passing (p : Place) (s : Sheet (On T)) (C Q : Finset ℕ) : Code F (Com (On T) × ℕ × ℕ) := do
  let (K, u, G) ← member st p; let x := st.place p; let R := F.at p; let name ← hash (.sheet s)
  guard (s.key = G.key ∧ K.f + 1 ≤ #C ∧ ∀ j ∈ C, (K, j, name, G.key) ∈ x.claims)
  all (rising Q) fun j => do
    let c ← need (x.cells name j)
    pure (((← c.2.elim (pure false) (meets s j u · c.1)) || (← meets s u j (← saltOf p s.rid K j) c.1)) && R.Comb s.coin c.1 = s.hat R j u)
  pure (K, u, name)
def testCell (p : Place) (s : Sheet (On T)) (C : Finset ℕ) (j : ℕ) : Step F := do let _ ← passing st p s C {j}; pure ([], [], st)
def mend (p : Place) (s : Sheet (On T)) (C Q : Finset ℕ) : Step F := do
  let (K, u, name) ← passing st p s C Q; guard (#Q = K.f + 1)
  keepRow st p K u (fun y => (F.at p).through Q (fun j => (((st.place p).cells name j).map (·.1)).getD 0) ((F.at p).pt y)) s

end KeyMoves.Bytes
