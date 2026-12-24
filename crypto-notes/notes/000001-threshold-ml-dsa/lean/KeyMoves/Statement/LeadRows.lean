import KeyMoves.Statement.Lead

/-! # Moves of a key on rows: an honest coordinator of a resharing

Sections 3 and 5 of the specification (specs/moulin-majority-ahead.md), from the side of the coordinator. It makes each public test before its reply leaves. A failure up to the row test
brings disclosure and replay, and the first false message names its sender. The setting is that of the file `Lead`.

**Against the specification.** After the commit point the decoder takes the polynomial that meets `N - f` shares, and it names nobody if there is none.
Algorithm 11 of specs/moulin-majority.md asks for `2f + 1` shares less the parties that were identified and the pairs that were set aside, and it keeps findings
across runs. That rule has no claim here.
In round 9 only good roles are awaited. In round 10 new parties send nothing, so the result notes what happened for the claims: a good new role that is late
counts as silent, and a refusal to store gives no name and no finding. Old roles get no finding in round 10, where the specification judges silence, false forms and complaints if too few confirmations come in form. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {X : Type} (D : Design T) (C : Picks T) (A : Cheats T X)

/-- The coefficients of the polynomial through the values `y` at the listed lines, by divided differences. -/
def Rings.fit {M : Type} [AddCommGroup M] [Module T.A M] (R : Rings T) : List ℕ → (ℕ → M) → List M
  | [], _ => []
  | j :: Q, y => let c := R.fit Q fun i => R.inv (R.pt i - R.pt j) • (y i - y j); List.zipWith (· - ·) (y j :: c) (c.map (R.pt j • ·) ++ [0])
/-- The decoder tries the polynomial through each `f + 1` of the listed values, and takes the first one that meets `n` of them. -/
def decode {M : Type} [AddCommGroup M] [Module T.A M] [DecidableEq M] (R : Rings T) (f n : ℕ) (S : Finset ℕ) (y : ℕ → M) : Option (List M) :=
  (((rising S).sublistsLen (f + 1)).map (R.fit · y)).find? fun c => n ≤ #(S.filter fun j => y j = poly c (R.pt j))
/-- The salt of an honest hash. -/
def Seal.salt? : Seal T → Option (Key T) | .honest s => some s | .named .. => none
/-- Code that only reads the table. The replay reads under seeds and halves that have passed the test that they were shown. -/
def reading {α : Type} (c : Code T α) (d : α) : Led T X α := fun z => (fun r => (r.getD d, z)) <$> c.run
/-- The values that a good role sent, as a message. -/
def sentBy (r : List (Role × Option (List (Val T)))) (j : Role) : Option (List (Val T)) := (r.lookup j).join
/-- The part of the deal of an old party for the receiver `l`, cut from all that it sent. -/
def dealTo (ls : List Role) (f' : ℕ) (out : List (Val T)) (l : Role) : List (Cell T) × T.B :=
  let x := out.drop (((ls.takeWhile (· ≠ l)).map fun i => if i.new then f' + 1 else 2).sum)
  if l.new then ((x.take (f' + 1)).map (·.1), 0) else ((x.take 1).map (·.1), (x.getD 1 0).1.2)

/-- One resharing of the sharing `source` of key number `g`, on the invited lines `I` and `I'` beside the good lines `G` and `G'`. It gives the roles that are
out, and the name of the new sharing if the run comes to its end and no good new role refuses to store. -/
def leadRows (K K' : Com T) (source : T.Name) (g ticket : ℕ) (G G' I I' : Finset ℕ) : Led T X (Found × Option T.Name) := do
  let v : Invite T := .rows K I source K' I' ticket; let good (j : Role) : Bool := j.index ∈ (if j.new then G' else G); let own := v.owner
  let R := D.rings K.setting.profile; let f := K.f; let f' := K'.f
  let y ← talk D C A v good
  let S := ((y.cast.filter (!·.new)).map (·.index)).toFinset; let S' := ((y.cast.filter (·.new)).map (·.index)).toFinset
  let t : Task T := .rows S S' g K.setting.profile; let num (j : Role) := some (y.num j); let olds := roles S ∅; let w := #S - f
  let stop (out : Found) : Led T X (Found × Option T.Name) := pure (y.found ++ out, none)
  let turn (r : List (Role × Option (List (Val T)))) := do gap D C A v good num r; pure (← now, ← memory)
  let size (l : Role) := if l.new then f' + 1 else 1
  if #S < K.threshold ∨ #S' < K'.threshold then stop [] else
  -- Round 2.
  let no := refused (← doAll D C A good y.cast fun j => .takeTask (own j) (y.num j) t)
  let r ← doAll D C A good olds fun i => .deal (own i) (y.num i); let (_, m) ← turn r
  let deals (i : ℕ) := if i ∈ G then (sentBy r (old i)).map fun out => (Key.seed (own (old i)) (y.num (old i)),
    dealTo (olds.filter (· ≠ old i) ++ roles ∅ S') f' out) else A.deals m i
  let out := no ++ judge olds (deals ·.index) fun i z => ∀ l ∈ y.cast, l ≠ i → (z.2 l).1.length = size l
  if out ≠ [] then stop out else
  let seed (i : ℕ) := ((deals i).map (·.1)).getD (.own 0); let dealOf (i : ℕ) (l : Role) := ((deals i).map (·.2 l)).getD ([], 0)
  -- Round 3.
  let r ← doAll D C A good y.cast fun j => .bind (own j) (y.num j) seed (dealOf · j); let (st, m) ← turn r
  let seals (j : ℕ) := if j ∈ G' then some fun u => Seal.honest (saltOf D (K'.owner j) (y.replay D v t ⟨true, j⟩).rid K' u) else A.seals m j
  let out := refused r ++ ((roles ∅ S').filter fun j : Role => ¬ ∃ h ∈ seals j.index, ∀ u ∈ K'.all.erase j.index, ∀ s ∈ (h u).salt?,
    s ∈ st.bound.map Prod.fst).map (·, false)
  if out ≠ [] then stop out else
  let hash (j u : ℕ) := ((seals j).map (· u)).getD (.honest (.own 0)); let th₂ := D.H (.seeds (y.replay D v t (old 0)).rid (listed S seed))
  let blamed ← complaints D C A v good y olds fun l i => i ≠ l ∧
    y.valid D A good st m 3 th₂ i l (if i.new then .seals (listed (K'.all.erase i.index) (hash i.index)) else .empty) = false
  if blamed ≠ [] then stop blamed else
  -- The replay, on the shares of the coin, and on the coin with the lists of round 5 if these were sent.
  let replay (shares : ℕ → T.B) (lists : Option (T.B × (Role → List T.B))) : Led T X (Found × Option T.Name) := do
    let shut ← disclosure D C A v good y
    let st ← now; let m ← memory
    if shut ≠ [] then stop shut else
    let early (j : Role) := if good j then some (if j.new then saltOf D (own j) (y.replay D v t j).rid K' else fun _ => seed j.index) else A.early m j
    let shut := judge y.cast early fun j e => if j.new then ∀ u ∈ K'.all.erase j.index, st.Knows D (e u) else st.Knows D (e 0) ∧ e 0 = seed j.index
    if shut ≠ [] then stop shut else
    let clear ← (olds.flatMap fun i => y.cast.map (i, ·)).mapM fun z => (z, ·) <$> reading (dealt D R (seed z.1.index) f f' z.2) ([], 0)
    let pads ← (olds.flatMap fun i => (y.cast.filter (· ≠ i)).map (i, ·)).mapM fun z => (z, ·) <$> reading ((y.replay D v t z.1).pads D z.2 z.1 z.2 (size z.2)) ([], 0)
    let c (i : ℕ) (l : Role) := (clear.lookup (old i, l)).getD ([], 0); let p (i : ℕ) (l : Role) := (pads.lookup (old i, l)).getD ([], 0)
    let row (l : Role) := (List.range (size l)).map fun h => R.joinCell w (R.outputs S w fun i => (c i l).1.getD h 0)
    let dealers := olds.filter fun i => ∃ l ∈ y.cast, l ≠ i ∧ ((dealOf i.index l).1 ≠ List.zipWith (· + ·) (c i.index l).1 (p i.index l).1 ∨
      l.new = false ∧ (dealOf i.index l).2 ≠ (c i.index l).2 + (p i.index l).2)
    let binders := (roles ∅ S').filter fun j : Role => ∃ u ∈ K'.all.erase j.index, ∀ e ∈ early j,
      ¬ ((hash j.index u = .honest (e u) ∧ (e u, poly (row j) (R.pt u)) ∈ st.bound) ∨ hash j.index u = .named (e u) (poly (row j) (R.pt u)))
    let openers := olds.filter fun i => shares i.index ≠ R.joinCoin w (R.outputs S w fun d => (c d i).2)
    let listers := y.cast.filter fun j => ∃ z ∈ lists, z.2 j ≠ (row j).map (R.Comb z.1)
    stop ((([dealers, binders, openers, listers].find? (· ≠ [])).getD []).map (·, true))
  -- Rounds 4 and 5.
  let checks (r : List (Role × Option (List (Val T)))) (m : X) (j : Role) := if good j then (sentBy r j).map (·.map (·.1.2)) else A.checks m j
  let r ← doAll D C A good y.cast fun j => .openCoin (own j) (y.num j) hash; let (_, m) ← turn r
  let out := refused r ++ judge olds (checks r m) fun _ z => z.length = 1
  if out ≠ [] then stop out else
  let shares (i : ℕ) := ((checks r m (old i)).getD []).headD 0
  let some c₄ := decode R f #S S shares | replay shares none
  let r ← doAll D C A good y.cast fun j => .combine (own j) (y.num j) c₄; let (_, m) ← turn r
  let out := judge y.cast (checks r m) fun j z => z.length = size j
  if out ≠ [] then stop out else
  let lists (j : Role) := (checks r m j).getD []; let rows (j : ℕ) := lists ⟨true, j⟩
  let some c₅ := decode R f #S S fun i => (lists (old i)).headD 0 | replay shares (some (c₄.headD 0, lists))
  if ¬ ((∀ j ∈ S', ∀ u ∈ S', poly (rows j) (R.pt u) = poly (rows u) (R.pt j)) ∧ R.through (least (f' + 1) S') (fun j => (rows j).headD 0) 0 = c₅.headD 0) then
    replay shares (some (c₄.headD 0, lists)) else
  -- The commit point.
  let th := D.H (.combs (D.H (.coins (D.H (.seals th₂ (listed S' fun j => listed (K'.all.erase j) (hash j)))) c₄)) c₅ (listed S' rows))
  let r ← doAll D C A good y.cast fun j => .commit (own j) (y.num j) c₅ rows; let (st, m) ← turn r
  if refused r ≠ [] then stop (refused r) else
  let blamed ← complaints D C A v good y olds fun l i => i ≠ l ∧ y.valid D A good st m 6 th i l .empty = false
  if blamed ≠ [] then stop blamed else
  -- Rounds 7 and 8.
  let vector (r : List (Role × Option (List (Val T)))) (m : X) (i : ℕ) := if i ∈ G then (sentBy r (old i)).bind (·.head?.map (·.1.1)) else A.vector m i
  let r ← doAll D C A good olds fun i => .openShare (own i) (y.num i); let (st, m) ← turn r
  let out := judge olds (vector r m ·.index) fun _ _ => true
  if out ≠ [] then stop out else
  let d (i : ℕ) := (vector r m i).getD 0
  let some c := (decode R f #S S d).or (decode R f (K.N - f) S d) | stop []
  let out := judge olds (vector r m ·.index) fun i x => x = poly c (R.pt i.index)
  if out ≠ [] then stop out else
  let blamed ← complaints D C A v good y olds fun l i => i.new = false ∧ i ≠ l ∧
    y.valid D A good st m 7 th i l (.vec (R.spread (f + 1) (d i.index) l.index)) = false
  if blamed ≠ [] then stop blamed else
  let r ← doAll D C A good olds fun j => .echoShare (own j) (y.num j) (c.map (R.spread (f + 1) · j.index)); let (st, m) ← turn r
  let q (j : ℕ) := R.spread (f + 1) (c.headD 0) j
  let out := judge olds (vector r m ·.index) fun i x => x = q i.index
  if out ≠ [] then stop out else
  let blamed ← complaints D C A v good y olds fun l i => i.new = false ∧ i ≠ l ∧ y.valid D A good st m 8 th i l (.vec (q i.index)) = false
  if blamed ≠ [] then stop blamed else
  -- Round 9.
  let no := refused (← doAll D C A good olds fun i => .passOffset (own i) (y.num i) (List.ofFn (R.cut (f + 1) (c.headD 0))))
  if no ≠ [] then stop no else
  let _ ← turn []
  -- Round 10. Each new role gets all valid confirmations. A missing one and a refusal to store leave no finding.
  let _ ← doAll D C A good olds fun i => .confirm (own i) (y.num i); let (st, m) ← turn []
  let no := refused (← doAll D C A good (roles ∅ S') fun j => .store (own j) (y.num j) (c.headD 0)
    (S.filter fun i => y.valid D A good st m 10 th (old i) j (.vec (c.headD 0))))
  pure (y.found ++ no.filter (A.late m ·.1), if no.all (A.late m ·.1) then some (D.H (.sheet ⟨(y.replay D v t (old 0)).rid, K, K', S',
    listed S' fun j => listed (K'.all.erase j) (hash j), c₄.headD 0, listed (least (f' + 1) S') rows, c.headD 0, g⟩)) else none)

/-- Runs until one gives a name, each without the roles that were out, and all under one ticket. A silent role is not invited again. -/
def leadRowsOn (K K' : Com T) (source : T.Name) (g ticket : ℕ) (G G' : Finset ℕ) : ℕ → Finset ℕ → Finset ℕ → Led T X (Option T.Name)
  | 0, _, _ => pure none
  | m + 1, I, I' => do
    match ← leadRows D C A K K' source g ticket G G' I I' with
    | (_, some R) => pure (some R)
    | (out, none) => leadRowsOn K K' source g ticket G G' m (I.filter (old · ∉ out.map (·.1))) (I'.filter (⟨true, ·⟩ ∉ out.map (·.1)))

end KeyMoves
