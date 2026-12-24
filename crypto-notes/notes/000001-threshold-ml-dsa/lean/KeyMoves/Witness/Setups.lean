import KeyMoves.Witness.Script
import KeyMoves.Statement.Progress

/-! # Scripts for key runs, set-ups and the first key

Honest places take all their steps. Named lines send what an honest line would send, from strings of their own. -/
namespace KeyMoves.Witness
open Finset Function Common
variable {T : Sorts} (D : Design T)

/-- The lines in `S` whose places are not named. -/
def good (K : Com T) (S : Finset ℕ) : List ℕ := (rising S).filter fun j => !D.named (K.owner j)
def honest (list : List (Role × Nonce)) : List (Role × Nonce) := list.filter fun y => !D.named y.2.1
def runOf (y : Role × Nonce) : Script T (Run T) := do need (((← look).place y.2.1).runs y.2.2)
def enterAll (K : Com T) : Script T Unit := each (good D K K.all) fun j => .enter (K.owner j) K j
/-- Round 0. -/
def inviteAll (v : Invite T) : Script T (List (Role × Nonce)) := v.invited.mapM fun l => do
  let p := v.owner l; let n := ((← look).place p).count
  if D.named p then pure (l, p, 0) else do let _ ← pass (.invite p v l.new); pure (l, p, n)
theorem inviteAll_count (v : Invite T) : inviteAll D v = v.invited.mapM fun l => countOf (v.owner l) >>= fun n =>
    if D.named (v.owner l) then pure (l, v.owner l, 0) else pass (.invite (v.owner l) v l.new) >>= fun _ => pure (l, v.owner l, n) := rfl
/-- The leaf from `s` to the place `p` in the role `me`. -/
def leafTo (st : State T) (v : Invite T) (list : List (Role × Nonce)) (p : Place) (me s : Role) : Leaf T :=
  let nc := (list.lookup s).getD (0, 0); let ct : Ct T := ⟨p, .own 0⟩; let h := halves D (.own 0) v nc s me ct
  (((st.place nc.1).runs nc.2).bind (·.out me)).getD ⟨s, me, p, ct, h.1, h.2⟩
/-- Rounds 0 and 1 and the task. -/
def keyRun (v : Invite T) (t : Task T) : Script T (List (Role × Nonce)) := do
  let list ← inviteAll D v
  let st ← look
  each (honest D list) fun y => .hear y.2.1 y.2.2 list (leafTo D st v list y.2.1 y.1)
  each ((honest D list).filter (·.1 ∈ roles t.sets.1 t.sets.2)) fun y => .takeTask y.2.1 y.2.2 t
  pure list

/-- What names a set-up. -/
structure Record (T : Sorts) where (K : Com T) (kind : Kind) (L : Finset ℕ) (heard : T.Name) (list : List ((ℕ × ℕ) × T.Name))
def Record.su (z : Record T) : T.Name := suOf D z.K z.kind z.L z.heard z.list
/-- A set-up up to Roots, with the members and the entries that they form. With `lie` a named giver sends strings of its own. -/
def toRoots (K : Com T) (kind : Kind) (I L : Finset ℕ) (lie := false) : Script T (List (Role × Nonce) × Record T) := do
  let v := Invite.setup K kind I; let y := D.forest K kind L
  let list ← keyRun D v (.setup K kind L)
  let mem := (honest D list).filter (·.1.index ∈ L)
  each mem fun z => .send z.2.1 z.2.2
  let st ← look
  let run (j : ℕ) := (mem.lookup (old j)).bind fun nc => (st.place nc.1).runs nc.2
  let node (W : Finset ℕ) := (((y.makers L W).findSome? run).map fun r => r.nodeKey D y (fun _ => .own 0) 1 W).getD (.own 0)
  each mem fun z => .roots z.2.1 z.2.2 fun g =>
    ⟨((run z.1.index).map fun r => r.stream D g g z.1.index).getD (.own 0), (y.part L g z.1.index).map (if lie ∧ (run g).isNone then fun _ => .own 9 else node)⟩
  let st ← look
  let run (j : ℕ) := (mem.lookup (old j)).bind fun nc => (st.place nc.1).runs nc.2
  pure (mem, ⟨K, kind, L, D.H (.heard v list), (pairs L).map fun z =>
    (((run z.1).map (·.entry D y z.2)).or ((run z.2).map (·.entry D y z.1))).getD (z, D.H .none)⟩)
/-- A whole set-up on a forest of tops. -/
def setUp (K : Com T) (kind : Kind) (I L : Finset ℕ) (lie := false) : Script T (Record T) := do
  let (mem, z) ← toRoots D K kind I L lie
  each mem fun y => .accept y.2.1 y.2.2 z.list
  each mem fun y => .admit y.2.1 kind L z.heard z.list
  pure z
/-- The birth of key number `g`, and genesis at the first committee. -/
def firstKey (b : Birth T) (g : ℕ) (key : T.V) : Script T (Genesis T) := do
  let K := b.K; let G : Genesis T := ⟨g, K.setting.profile, K, b.kid D g⟩
  let _ ← pass (.bear g b key)
  each (good D K K.all) fun j => .keepFirst (K.owner j) g
  let _ ← pass (.publish K.setting G)
  each (good D K K.all) fun j => .takeGenesis (K.owner j)
  pure G
/-- A later committee takes its list and genesis. -/
def join (K : Com T) : Script T Unit := do
  enterAll D K
  each (good D K K.all) fun j => .takeGenesis (K.owner j)

def padd {X : Type} [Add X] : List X → List X → List X
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: padd as bs
/-- The coefficients of the polynomial through these values. -/
def coeffs {M : Type} [AddCommGroup M] [Module T.A M] (R : Rings T) (pts : List (ℕ × M)) : List M :=
  pts.foldr (fun y c => padd c ((((pts.map (·.1)).filter (· ≠ y.1)).foldr (fun l b => let w := R.inv (R.pt y.1 - R.pt l)
    padd (0 :: b.map (· * w)) (b.map (· * (-R.pt l * w)))) [1]).map (· • y.2))) []
def vec (o : List (Val T)) : T.V := (o.headD 0).1.1
def check (o : List (Val T)) : T.B := (o.headD 0).1.2
/-- The points of the lines `Q` on a sharing, as the signer reads them. -/
def points (K : Com T) (R : T.Name) (Q : List ℕ) : Script T (List (ℕ × T.V)) := Q.mapM fun j => (j, vec ·) <$> pass (.point (K.owner j) R)

end KeyMoves.Witness
