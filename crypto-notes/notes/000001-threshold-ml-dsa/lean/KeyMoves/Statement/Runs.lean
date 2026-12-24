import KeyMoves.Statement.State

/-! # Moves of a key on rows: signed key runs with kept encapsulations

Sections 2, 3 and 10 of specs/moulin-majority-ahead.md: rounds 0 and 1, disputes, the task, disclosure and complaints. The adversary gives all admissions, within
premise (B), so ranks, tickets, the pace and views play no part here, and no place tests that the other committee of a resharing names its own setting. These rules only refuse more, on public values. To leave them out is safe for the
claims on safety, and it favours the claims on progress, which assume that these rules pass. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (st : State T)

def roles (S S' : Finset ℕ) : List Role := (rising S).map (⟨false, ·⟩) ++ (rising S').map (⟨true, ·⟩)
namespace Invite
def side : Invite T → Bool → Com T
  | setup K .., _ => K
  | rows old _ _ new .., b => if b then new else old
def invited : Invite T → List Role | setup _ _ I => roles I ∅ | rows _ S _ _ S' _ => roles S S'
/-- Two new parties exchange nothing. -/
def peers (v : Invite T) (me : Role) : List Role := v.invited.filter fun l => l ≠ me ∧ ¬ (l.new ∧ me.new)
end Invite
def Task.sets : Task T → Finset ℕ × Finset ℕ | .setup _ _ L => (L, ∅) | .rows S S' .. => (S, S')
/-- The half and the tag key under the secret `s`. -/
def halves (s : Key T) (v : Invite T) (nc : Nonce) (i j : Role) (ct : Ct T) : Key T × Key T :=
  (.prf s (D.H (.half v nc i j ct)), .prf s (D.H (.tagKey v nc i j ct)))
/-- The ciphertext of `p` toward line `j` of `K`: the kept one, or a new one. -/
def Local.toward (x : Local T) (p : Place) (K : Com T) (j : ℕ) : Ct T := ⟨((K.line j).getD (0, 0)).1, .kept p K j ((x.kept K j).getD x.count)⟩
/-- The place keeps its ciphertexts toward the places in `l`, and its count moves on. -/
def Local.keep (x : Local T) (l : List (Com T × ℕ)) : Local T :=
  { x with count := x.count + 1, kept := fun K j => if (K, j) ∈ l then some ((x.kept K j).getD x.count) else x.kept K j }
/-- The salt of `p` for line `u`. -/
def saltOf (p : Place) (rid : T.Name) (K : Com T) (u : ℕ) : Key T := .prf (.salts p) (D.H (.salt rid K u))

namespace Run
variable (r : Run T)
def sets : Finset ℕ × Finset ℕ := (r.task.map Task.sets).getD (∅, ∅)
/-- The run key toward `l`. Both ends list the two terms in one order. -/
def key (l : Role) : Key T := match r.out l, r.got l with
  | some a, some b =>
    let x := Key.prf a.half (D.H (.pair r.me l r.rid b.ct)); let y := Key.prf b.half (D.H (.pair l r.me r.rid a.ct))
    if (r.me.new = false ∧ l.new = true) ∨ (r.me.new = l.new ∧ r.me.index < l.index) then .both x y else .both y x
  | _, _ => .own 0
/-- Tags under the label `s`, each toward a party and on an entry. A tag takes the key that its receiver made, and covers the sender's ciphertext. -/
def tags (s : ℕ) (x : List (Role × Entry T)) : List (Key T × Word T) :=
  x.filterMap fun y => do let a ← r.out y.1; let b ← r.got y.1; pure (b.tagKey, .tag s r.me y.1 r.th a.ct y.2)
/-- A valid tag from `l` on the entry `x`, on the own transcript. -/
abbrev Hears (s : ℕ) (l : Role) (x : Entry T) : Prop := ∃ a ∈ r.out l, ∃ b ∈ r.got l, st.Tagged D a.tagKey (.tag s l r.me r.th b.ct x)
/-- The other old parties of the task. -/
def others : List Role := (roles r.sets.1 ∅).filter (· ≠ r.me)
end Run

/-! ## The forest of a set-up. `top` climbs as many steps as there are nodes, which takes each node of a forest that passes its tests to its top (`Wood.iterate`). -/
namespace Layout
variable (y : Layout) (L : Finset ℕ)
def makers (W : Finset ℕ) : List ℕ := ((y.order W).filter (· ∈ L)).take 2
def top (W : Finset ℕ) : Finset ℕ := (fun W => (y.parent W).getD W)^[y.nodes.length] W
abbrev Adds (x : ℕ) (W : Finset ℕ) : Prop := x ∈ L ∧ x ∉ W ∧ (y.parent W = none → x ∉ y.makers L W) ∧ ∀ W' ∈ y.parent W, x ∈ W'
/-- The nodes whose keys `g` sends to `x`. -/
def part (g x : ℕ) : List (Finset ℕ) :=
  y.nodes.filter fun W => y.Adds L x W ∧ (y.makers L (y.top W))[if y.second (y.top W) x then 1 else 0]? = some g
def members : List (Finset ℕ) := y.nodes.filter (· ∈ y.family)
/-- The sizes and the tests of the forest in section 3 of proofs/key-moves-by-rows.md. The model also has set-ups that are not whole: on pairs for large groups, and on a family of its own, where the further sizes of the signer are left out. -/
abbrev Fits (K : Com T) (kind : Kind) : Prop :=
  (D.large K.setting.profile = true ↔ kind = .pairs) ∧
  (kind = .whole → y.family = powersetCard K.f K.all ∧ y.degree = K.f ∧ K.N - K.f ≤ #L) ∧
  (kind = .own → K.f ≤ y.degree ∧ (∀ U ∈ y.family, U ⊆ K.all ∧ #U = y.degree) ∧ (∀ X ∈ powersetCard K.f L, ∃ U ∈ y.family, X ⊆ U) ∧
    2 * y.degree + 1 ≤ #L) ∧
  (kind = .pairs → y.family = ∅) ∧
  y.nodes.Nodup ∧ (∀ U ∈ y.family, U ∈ y.nodes) ∧ ∀ W ∈ y.nodes, (∀ W' ∈ y.parent W, W' ∈ y.nodes ∧ W ⊂ W') ∧
    (y.parent W = none → (y.order W).Nodup ∧ (y.order W).toFinset = K.all \ W ∧ 2 ≤ #(L \ W))
end Layout
def Design.forest (K : Com T) (kind : Kind) (L : Finset ℕ) : Layout := D.layout K.setting.profile K kind L

/-! ## The steps -/
/-- The invitation and round 0. The number of the run is the count in its nonce. -/
def invite (p : Place) (v : Invite T) (new : Bool) : Step T := do
  let (K, j) ← st.seat D p
  let x := st.place p; let me : Role := ⟨new, j⟩; let nc := (p, x.count)
  guard (v.side new = K ∧ me ∈ v.invited ∧ (v.side false).Admissible D ∧ (v.side true).Admissible D ∧
    ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome)
  let point ← match v with
    | .setup .. => pure 0
    | .rows _ _ R .. => do let _ ← some? x.gen; if new then pure 0 else (·.point) <$> some? (x.rows.lookup R)
  let leaf (l : Role) : Leaf T := let ct := x.toward p (v.side l.new) l.index; let h := halves D ct.secret v nc me l ct
    ⟨me, l, ct.target, ct, h.1, h.2⟩
  let r : Run T := { invite := v, me, point, rid := D.H .none, th := D.H .none, got := fun _ => none
                     out := fun l => if l ∈ v.peers me then some (leaf l) else none }
  pure ([], ((st.put p (x.keep ((v.peers me).map fun l => (v.side l.new, l.index)))).putRun p x.count r).sign D p
    ((v.peers me).map fun l => .leaf v nc (leaf l)))

/-- Round 1. The reply lists senders with their nonces and hands on a leaf from each listed peer. -/
def hear (p : Place) (n : ℕ) (list : List (Role × Nonce)) (leaf : Role → Leaf T) : Step T := do
  let r ← st.run D p n 0
  let v := r.invite; let from_ := list.filter (·.1 ∈ v.peers r.me)
  guard ((list.map Prod.fst).Nodup ∧ (∀ y ∈ list, y.1 ∈ v.invited) ∧ (r.me, (p, n)) ∈ list ∧ ∀ y ∈ from_,
    (leaf y.1).src = y.1 ∧ (leaf y.1).dst = r.me ∧ (leaf y.1).ek = p ∧ st.Signed D (v.side y.1.new) y.1.index (.leaf v y.2 (leaf y.1)))
  let fails := from_.filter fun y => let x := leaf y.1; (x.half, x.tagKey) ≠ halves D (x.ct.open p) v y.2 y.1 r.me x.ct
  let got (l : Role) := if l ∈ from_.map Prod.fst ∧ l ∉ fails.map Prod.fst then some (leaf l) else none
  pure ([], (st.putRun p n (some { r with step := 1, list, got, disputed := fails.map Prod.fst })).sign D p
    (fails.map fun y => .dispute v y.2 (leaf y.1)))

/-- A signed dispute on the own leaf opens the coins of this ciphertext, until the task. A later run draws anew. -/
def openCoins (p : Place) (n : ℕ) (l : Role) : Step T := do
  let r ← st.run D p n 0 <|> st.run D p n 1
  let a ← some? (r.out l); let K := r.invite.side l.new; let x := st.place p
  guard (st.Signed D K l.index (.dispute r.invite (p, n) a))
  let kept (K' : Com T) (j : ℕ) := (x.kept K' j).filter fun m => Key.kept p K' j m ≠ a.ct.secret
  pure ([], ((st.put p { x with kept }).putRun p n (some { r with opened := (K, l.index) :: r.opened })).show [a.ct.secret])

/-- The task. -/
def takeTask (p : Place) (n : ℕ) (t : Task T) : Step T := do
  let r ← st.run D p n 1
  match r.invite, t with
  | .setup K kind _, .setup K' kind' L => guard (K' = K ∧ kind' = kind ∧ (D.forest K kind L).Fits D L K kind)
  | .rows old _ _ new .., .rows S S' key profile => do
    let G ← some? (st.place p).gen
    guard (G.key = key ∧ G.profile = profile ∧ old.threshold ≤ #S ∧ new.threshold ≤ #S')
  | _, _ => failure
  guard (r.me ∈ roles t.sets.1 t.sets.2 ∧ ∀ l ∈ roles t.sets.1 t.sets.2,
    l ∈ r.list.map Prod.fst ∧ l ∉ r.disputed ∧ (r.invite.side l.new, l.index) ∉ r.opened)
  let rid := D.H (.rid t (D.H (.heard r.invite r.list)))
  pure ([], st.putRun p n (some { r with step := 2, task := some t, rid, th := rid }))

/-- The run ends at this place, which shows the keys `ks`. -/
def State.quit (p : Place) (n : ℕ) (r : Run T) (ks : List (Key T)) : State T :=
  { (st.putRun p n none).show ks with past.opened := r.rid :: st.past.opened }
/-- Disclosure, from the memory of the run. It is open from the task until Accept, which drops the run, or until the place, old or new, has
sent its echo of round 6. -/
def disclose (p : Place) (n : ℕ) : Step T := do
  let (K, j) ← st.seat D p; let r ← some? ((st.place p).runs n)
  guard (2 ≤ r.step ∧ r.step < 7)
  let early := match r.invite with
    | .setup .. => []
    | .rows .. => if r.me.new then (rising (K.all.erase j)).map (saltOf D p r.rid K) else [.seed p n]
  pure ([], st.quit p n r (early ++ (roles r.sets.1 r.sets.2).filterMap fun l => (r.out l).map (·.half)))
/-- A complaint on a tag of `l`, where the place waits for tags. A new party never complains. -/
def complain (p : Place) (n : ℕ) (l : Role) : Step T := do
  let _ ← st.seat D p; let r ← some? ((st.place p).runs n); let a ← some? (r.out l)
  guard (r.me.new = false ∧ l ∈ roles r.sets.1 r.sets.2)
  match r.invite with
  | .setup .. => guard (r.step = 3)
  | .rows .. => guard (r.step = 4 ∨ r.step = 7 ∨ r.step = 8 ∨ r.step = 9)
  pure ([], st.quit p n r [a.tagKey])

end KeyMoves
