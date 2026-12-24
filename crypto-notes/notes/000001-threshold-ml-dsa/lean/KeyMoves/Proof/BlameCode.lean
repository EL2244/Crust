import KeyMoves.Statement.Progress

/-! # The coordinator of a resharing, in stages -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} (D : Design T) (C : Picks T) (A : Cheats T X) (z : Move T) (y : Talk T)

abbrev Move.invite : Invite T := .rows z.K z.I z.source z.K' z.I' z.ticket
abbrev Move.good (j : Role) : Bool := j.index ∈ (if j.new then z.G' else z.G)
abbrev Move.ring : Rings T := D.rings z.K.setting.profile
abbrev Move.size (l : Role) : ℕ := if l.new then z.K'.f + 1 else 1
abbrev Talk.S : Finset ℕ := ((y.cast.filter (!·.new)).map (·.index)).toFinset
abbrev Talk.S' : Finset ℕ := ((y.cast.filter (·.new)).map (·.index)).toFinset
abbrev Talk.olds : List Role := roles y.S ∅
abbrev Move.task : Task T := .rows y.S y.S' z.g z.K.setting.profile
abbrev Move.form (j : Role) : Run T := y.replay D z.invite (z.task y) j
abbrev Outcome (T : Sorts) := Found × Option T.Name
def Talk.stop (out : Found) : Led T X (Outcome T) := pure (y.found ++ out, none)
def Move.turn (r : List (Role × Option (List (Val T)))) : Led T X (State T × X) := do
  gap D C A z.invite z.good (fun j => some (y.num j)) r; pure (← now, ← memory)
/-- The seeds and deals of round 2 and the hashes of round 3, as the coordinator holds them. -/
structure Board (T : Sorts) where (seed : ℕ → Key T) (dealOf : ℕ → Role → List (Cell T) × T.B) (hash : ℕ → ℕ → Seal T)
variable (b : Board T)
abbrev Move.seals : List (ℕ × List (ℕ × Seal T)) := listed y.S' fun j => listed (z.K'.all.erase j) (b.hash j)
abbrev Move.th₂ (seed : ℕ → Key T) : T.Name := D.H (.seeds (z.form D y (old 0)).rid (listed y.S seed))
abbrev Move.th (c₄ c₅ : List T.B) (rows : ℕ → List T.B) : T.Name :=
  D.H (.combs (D.H (.coins (D.H (.seals (z.th₂ D y b.seed) (z.seals y b))) c₄)) c₅ (listed y.S' rows))
abbrev Move.checks (r : List (Role × Option (List (Val T)))) (m : X) (j : Role) : Option (List T.B) :=
  if z.good j then (sentBy r j).map (·.map (·.1.2)) else A.checks m j
abbrev Move.vector (r : List (Role × Option (List (Val T)))) (m : X) (i : ℕ) : Option T.V :=
  if i ∈ z.G then (sentBy r (old i)).bind (·.head?.map (·.1.1)) else A.vector m i
abbrev Move.sheet (γ : T.B) (rows : ℕ → List T.B) (o : T.V) : Sheet T :=
  ⟨(z.form D y (old 0)).rid, z.K, z.K', y.S', z.seals y b, γ, listed (least (z.K'.f + 1) y.S') rows, o, z.g⟩
abbrev Move.early (m : X) (j : Role) : Option (ℕ → Key T) :=
  if z.good j then some (if j.new then saltOf D (z.invite.owner j) (z.form D y j).rid z.K' else fun _ => b.seed j.index) else A.early m j
/-- What the replay finds from the values `c` of the seeds and the pads `p`. -/
def Move.finds (shares : ℕ → T.B) (lists : Option (T.B × (Role → List T.B))) (early : Role → Option (ℕ → Key T)) (bound : Key T → Cell T → Prop)
    [∀ k c, Decidable (bound k c)] (c p : ℕ → Role → List (Cell T) × T.B) : Found :=
  let R := z.ring D; let w := #y.S - z.K.f
  let row (l : Role) := (List.range (z.size l)).map fun h => R.joinCell w (R.outputs y.S w fun i => (c i l).1.getD h 0)
  let dealers := y.olds.filter fun i => ∃ l ∈ y.cast, l ≠ i ∧ ((b.dealOf i.index l).1 ≠ List.zipWith (· + ·) (c i.index l).1 (p i.index l).1 ∨
    l.new = false ∧ (b.dealOf i.index l).2 ≠ (c i.index l).2 + (p i.index l).2)
  let binders := (roles ∅ y.S').filter fun j : Role => ∃ u ∈ z.K'.all.erase j.index, ∀ e ∈ early j,
    ¬ ((b.hash j.index u = .honest (e u) ∧ bound (e u) (poly (row j) (R.pt u))) ∨ b.hash j.index u = .named (e u) (poly (row j) (R.pt u)))
  let openers := y.olds.filter fun i => shares i.index ≠ R.joinCoin w (R.outputs y.S w fun d => (c d i).2)
  let listers := y.cast.filter fun j => ∃ z ∈ lists, z.2 j ≠ (row j).map (R.Comb z.1)
  (([dealers, binders, openers, listers].find? (· ≠ [])).getD []).map (·, true)

namespace Move
def replay (shares : ℕ → T.B) (lists : Option (T.B × (Role → List T.B))) : Led T X (Outcome T) := do
  let shut ← disclosure D C A z.invite z.good y
  let st ← now; let m ← memory
  if shut ≠ [] then y.stop shut else
  let shut := judge y.cast (z.early D A y b m) fun j e => if j.new then ∀ u ∈ z.K'.all.erase j.index, st.Knows D (e u) else st.Knows D (e 0) ∧ e 0 = b.seed j.index
  if shut ≠ [] then y.stop shut else
  let clear ← (y.olds.flatMap fun i => y.cast.map (i, ·)).mapM fun x => (x, ·) <$> reading (dealt D (z.ring D) (b.seed x.1.index) z.K.f z.K'.f x.2) ([], 0)
  let pads ← (y.olds.flatMap fun i => (y.cast.filter (· ≠ i)).map (i, ·)).mapM fun x => (x, ·) <$> reading ((z.form D y x.1).pads D x.2 x.1 x.2 (z.size x.2)) ([], 0)
  y.stop (z.finds D y b shares lists (z.early D A y b m) (fun k c => (k, c) ∈ st.bound) (fun i l => (clear.lookup (old i, l)).getD ([], 0))
    fun i l => (pads.lookup (old i, l)).getD ([], 0))
/-- The old lines with a valid confirmation for the role `j`. -/
abbrev came (st : State T) (m : X) (th : T.Name) (o : T.V) (j : Role) : Finset ℕ := y.S.filter fun i => y.valid D A z.good st m 10 th (old i) j (.vec o)
def atStore (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (c : List T.V) : Led T X (Outcome T) := do
  let _ ← doAll D C A z.good y.olds fun i => .confirm (z.invite.owner i) (y.num i); let (st, m) ← z.turn D C A y []
  let no := refused (← doAll D C A z.good (roles ∅ y.S') fun j => .store (z.invite.owner j) (y.num j) (c.headD 0) (z.came D A y st m th (c.headD 0) j))
  pure (y.found ++ no.filter (A.late m ·.1), if no.all (A.late m ·.1) then some (D.H (.sheet (z.sheet D y b γ rows (c.headD 0)))) else none)
def atPass (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (c : List T.V) : Led T X (Outcome T) := do
  let no := refused (← doAll D C A z.good y.olds fun i => .passOffset (z.invite.owner i) (y.num i) (List.ofFn ((z.ring D).cut (z.K.f + 1) (c.headD 0))))
  if no ≠ [] then y.stop no else
  let _ ← z.turn D C A y []
  z.atStore D C A y b th γ rows c
def atEcho (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (c : List T.V) : Led T X (Outcome T) := do
  let r ← doAll D C A z.good y.olds fun j => .echoShare (z.invite.owner j) (y.num j) (c.map ((z.ring D).spread (z.K.f + 1) · j.index))
  let (st, m) ← z.turn D C A y r
  let q (j : ℕ) := (z.ring D).spread (z.K.f + 1) (c.headD 0) j
  let out := judge y.olds (z.vector A r m ·.index) fun i x => x = q i.index
  if out ≠ [] then y.stop out else
  let blamed ← complaints D C A z.invite z.good y y.olds fun l i => i.new = false ∧ i ≠ l ∧ y.valid D A z.good st m 8 th i l (.vec (q i.index)) = false
  if blamed ≠ [] then y.stop blamed else z.atPass D C A y b th γ rows c
def atShare (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) : Led T X (Outcome T) := do
  let r ← doAll D C A z.good y.olds fun i => .openShare (z.invite.owner i) (y.num i); let (st, m) ← z.turn D C A y r
  let out := judge y.olds (z.vector A r m ·.index) fun _ _ => true
  if out ≠ [] then y.stop out else
  let d (i : ℕ) := (z.vector A r m i).getD 0
  let some c := (decode (z.ring D) z.K.f #y.S y.S d).or (decode (z.ring D) z.K.f (z.K.N - z.K.f) y.S d) | y.stop []
  let out := judge y.olds (z.vector A r m ·.index) fun i x => x = poly c ((z.ring D).pt i.index)
  if out ≠ [] then y.stop out else
  let blamed ← complaints D C A z.invite z.good y y.olds fun l i => i.new = false ∧ i ≠ l ∧
    y.valid D A z.good st m 7 th i l (.vec ((z.ring D).spread (z.K.f + 1) (d i.index) l.index)) = false
  if blamed ≠ [] then y.stop blamed else z.atEcho D C A y b th γ rows c
def atCommit (c₄ c₅ : List T.B) (rows : ℕ → List T.B) : Led T X (Outcome T) := do
  let r ← doAll D C A z.good y.cast fun j => .commit (z.invite.owner j) (y.num j) c₅ rows; let (st, m) ← z.turn D C A y r
  if refused r ≠ [] then y.stop (refused r) else
  let blamed ← complaints D C A z.invite z.good y y.olds fun l i => i ≠ l ∧ y.valid D A z.good st m 6 (z.th D y b c₄ c₅ rows) i l .empty = false
  if blamed ≠ [] then y.stop blamed else z.atShare D C A y b (z.th D y b c₄ c₅ rows) (c₄.headD 0) rows
def atComb (shares : ℕ → T.B) (c₄ : List T.B) : Led T X (Outcome T) := do
  let R := z.ring D
  let r ← doAll D C A z.good y.cast fun j => .combine (z.invite.owner j) (y.num j) c₄; let (_, m) ← z.turn D C A y r
  let out := judge y.cast (z.checks A r m) fun j x => x.length = z.size j
  if out ≠ [] then y.stop out else
  let lists (j : Role) := (z.checks A r m j).getD []; let rows (j : ℕ) := lists ⟨true, j⟩
  let some c₅ := decode R z.K.f #y.S y.S fun i => (lists (old i)).headD 0 | z.replay D C A y b shares (some (c₄.headD 0, lists))
  if ¬ ((∀ j ∈ y.S', ∀ u ∈ y.S', poly (rows j) (R.pt u) = poly (rows u) (R.pt j)) ∧
      R.through (least (z.K'.f + 1) y.S') (fun j => (rows j).headD 0) 0 = c₅.headD 0) then
    z.replay D C A y b shares (some (c₄.headD 0, lists)) else z.atCommit D C A y b c₄ c₅ rows
def atCoin : Led T X (Outcome T) := do
  let r ← doAll D C A z.good y.cast fun j => .openCoin (z.invite.owner j) (y.num j) b.hash; let (_, m) ← z.turn D C A y r
  let out := refused r ++ judge y.olds (z.checks A r m) fun _ x => x.length = 1
  if out ≠ [] then y.stop out else
  let shares (i : ℕ) := ((z.checks A r m (old i)).getD []).headD 0
  let some c₄ := decode (z.ring D) z.K.f #y.S y.S shares | z.replay D C A y b shares none
  z.atComb D C A y b shares c₄
def atBind (seed : ℕ → Key T) (dealOf : ℕ → Role → List (Cell T) × T.B) : Led T X (Outcome T) := do
  let r ← doAll D C A z.good y.cast fun j => .bind (z.invite.owner j) (y.num j) seed (dealOf · j); let (st, m) ← z.turn D C A y r
  let seals (j : ℕ) := if j ∈ z.G' then some fun u => Seal.honest (saltOf D (z.K'.owner j) (z.form D y ⟨true, j⟩).rid z.K' u) else A.seals m j
  let out := refused r ++ ((roles ∅ y.S').filter fun j : Role => ¬ ∃ h ∈ seals j.index, ∀ u ∈ z.K'.all.erase j.index, ∀ s ∈ (h u).salt?,
    s ∈ st.bound.map Prod.fst).map (·, false)
  if out ≠ [] then y.stop out else
  let hash (j u : ℕ) := ((seals j).map (· u)).getD (.honest (.own 0))
  let blamed ← complaints D C A z.invite z.good y y.olds fun l i => i ≠ l ∧
    y.valid D A z.good st m 3 (z.th₂ D y seed) i l (if i.new then .seals (listed (z.K'.all.erase i.index) (hash i.index)) else .empty) = false
  if blamed ≠ [] then y.stop blamed else z.atCoin D C A y ⟨seed, dealOf, hash⟩
def atDeal : Led T X (Outcome T) := do
  let no := refused (← doAll D C A z.good y.cast fun j => .takeTask (z.invite.owner j) (y.num j) (z.task y))
  let r ← doAll D C A z.good y.olds fun i => .deal (z.invite.owner i) (y.num i); let (_, m) ← z.turn D C A y r
  let deals (i : ℕ) := if i ∈ z.G then (sentBy r (old i)).map fun out => (Key.seed (z.invite.owner (old i)) (y.num (old i)),
    dealTo (y.olds.filter (· ≠ old i) ++ roles ∅ y.S') z.K'.f out) else A.deals m i
  let out := no ++ judge y.olds (deals ·.index) fun i x => ∀ l ∈ y.cast, l ≠ i → (x.2 l).1.length = z.size l
  if out ≠ [] then y.stop out else
  z.atBind D C A y (fun i => ((deals i).map (·.1)).getD (.own 0)) fun i l => ((deals i).map (·.2 l)).getD ([], 0)
end Move
theorem leadRows_eq : z.run D C A = talk D C A z.invite z.good >>= fun y =>
    if #y.S < z.K.threshold ∨ #y.S' < z.K'.threshold then y.stop [] else z.atDeal D C A y := rfl

end KeyMoves
