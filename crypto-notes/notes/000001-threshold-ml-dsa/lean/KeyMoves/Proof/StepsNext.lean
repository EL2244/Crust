import KeyMoves.Proof.StepsBase

/-! # What a step does to a run: the tests that passed and the new form -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T)

/-- The leaf of round 0 from `me` toward `l`. -/
def Local.leaf (x : Local T) (p : Place) (v : Invite T) (me l : Role) : Leaf T :=
  let ct := x.toward p (v.side l.new) l.index; let h := halves D ct.secret v (p, x.count) me l ct
  ⟨me, l, ct.target, ct, h.1, h.2⟩
/-- The run that an invitation starts. -/
def Local.fresh (x : Local T) (p : Place) (v : Invite T) (me : Role) (point : T.V) : Run T :=
  { invite := v, me, point, rid := D.H .none, th := D.H .none, got := fun _ => none
    out := fun l => if l ∈ v.peers me then some (x.leaf D p v me l) else none }
/-- The point that an invitation loads. -/
def Local.Loads (x : Local T) (v : Invite T) (new : Bool) (point : T.V) : Prop := match v with
  | .setup .. => point = 0
  | .rows _ _ R .. => x.gen.isSome ∧ if new then point = 0 else ∃ row ∈ x.rows.lookup R, row.point = point
/-- The task fits the invitation. -/
def Invite.Takes (v : Invite T) (gen : Option (Genesis T)) (t : Task T) : Prop := match v, t with
  | .setup K kind _, .setup K' kind' L => K' = K ∧ kind' = kind ∧ (D.forest K kind L).Fits D L K kind
  | .rows old _ _ new .., .rows S S' key profile => ∃ G ∈ gen, G.key = key ∧ G.profile = profile ∧ old.threshold ≤ #S ∧ new.threshold ≤ #S'
  | _, _ => False

namespace Run
variable (r : Run T)
def cast : List Role := roles r.sets.1 r.sets.2
/-- The listed peers whose leaves do not open at `p`. -/
def fails (p : Place) (list : List (Role × Nonce)) (leaf : Role → Leaf T) : List (Role × Nonce) :=
  (list.filter (·.1 ∈ r.invite.peers r.me)).filter fun y => let x := leaf y.1; (x.half, x.tagKey) ≠ halves D (x.ct.open p) r.invite y.2 y.1 r.me x.ct
def gets (p : Place) (list : List (Role × Nonce)) (leaf : Role → Leaf T) (l : Role) : Option (Leaf T) :=
  if l ∈ (list.filter (·.1 ∈ r.invite.peers r.me)).map Prod.fst ∧ l ∉ (r.fails D p list leaf).map Prod.fst then some (leaf l) else none
/-- The part of a set-up for `x`. -/
def partFor (y : Layout) (x : ℕ) : Wrap T :=
  ⟨r.stream D x r.me.index x, (y.part r.sets.1 r.me.index x).map (r.nodeKey D y (fun _ => .own 0) (y.nodes.length + 1))⟩
def takers (y : Layout) : List ℕ := (rising r.sets.1).filter fun x => y.part r.sets.1 r.me.index x ≠ []
def givers (y : Layout) : List ℕ := (rising r.sets.1).filter fun g => y.part r.sets.1 g r.me.index ≠ []
/-- The key of a node as it came in a part. -/
def came (y : Layout) (part : ℕ → Wrap T) (W : Finset ℕ) : Key T :=
  (((r.givers y).flatMap fun g => (y.part r.sets.1 g r.me.index).zip (part g).keys).lookup W).getD (.own 0)
/-- The cells that a new party binds, each with its line and salt. -/
def binds (p : Place) (new : Com T) (row : List (Cell T)) : List (ℕ × Key T × Cell T) :=
  (rising (new.all.erase r.me.index)).map fun u => (u, saltOf D p r.rid new u, poly row ((D.at p).pt u))
/-- What Accept writes. -/
def written (K : Com T) (kind : Kind) : Setup T := { K, kind, L := r.sets.1, rid := r.rid, pair := r.pairKey D, node := r.node }
/-- The keys beside halves that a disclosure shows. -/
def early (p : Place) (n : ℕ) (K : Com T) (j : ℕ) : List (Key T) := match r.invite with
  | .setup .. => []
  | .rows .. => if r.me.new then (rising (K.all.erase j)).map (saltOf D p r.rid K) else [.seed p n]
/-- The steps at which a complaint is open. -/
def Waits : Prop := match r.invite with
  | .setup .. => r.step = 3
  | .rows .. => r.step = 4 ∨ r.step = 7 ∨ r.step = 8 ∨ r.step = 9

/-- An act takes run number `n` of `p` from the form `r` to a new form. -/
inductive Next (st : State T) (p n : ℕ) : Act T → Run T → Prop
  | hear {list leaf} (step : r.step = 0) (nodup : (list.map Prod.fst).Nodup) (invited : ∀ y ∈ list, y.1 ∈ r.invite.invited) (me : (r.me, (p, n)) ∈ list)
      (leaves : ∀ y ∈ list, y.1 ∈ r.invite.peers r.me → (leaf y.1).src = y.1 ∧ (leaf y.1).dst = r.me ∧ (leaf y.1).ek = p ∧
        st.Signed D (r.invite.side y.1.new) y.1.index (.leaf r.invite y.2 (leaf y.1))) :
      Next st p n (.hear p n list leaf) { r with step := 1, list, got := r.gets D p list leaf, disputed := (r.fails D p list leaf).map Prod.fst }
  | openCoins {l a} (step : r.step ≤ 1) (out : r.out l = some a) (signed : st.Signed D (r.invite.side l.new) l.index (.dispute r.invite (p, n) a)) :
      Next st p n (.openCoins p n l) { r with opened := (r.invite.side l.new, l.index) :: r.opened }
  | takeTask {t rid} (step : r.step = 1) (takes : r.invite.Takes D (st.place p).gen t) (me : r.me ∈ roles t.sets.1 t.sets.2)
      (cast : ∀ l ∈ roles t.sets.1 t.sets.2, l ∈ r.list.map Prod.fst ∧ l ∉ r.disputed ∧ (r.invite.side l.new, l.index) ∉ r.opened)
      (name : rid = D.H (.rid t (D.H (.heard r.invite r.list)))) :
      Next st p n (.takeTask p n t) { r with step := 2, task := some t, rid, th := rid }
  | send {K kind I} (step : r.step = 2) (invite : r.invite = .setup K kind I) : Next st p n (.send p n) { r with step := 3 }
  | roots {K kind I part y} (step : r.step = 3) (invite : r.invite = .setup K kind I) (forest : y = D.forest K kind r.sets.1)
      (parts : ∀ g ∈ r.givers y, (part g).stream = r.stream D g g r.me.index ∧ (part g).keys.length = (y.part r.sets.1 g r.me.index).length ∧
        st.Wrapped D (part g) ∧ r.Hears D st 2 ⟨false, g⟩ (.part (part g))) :
      Next st p n (.roots p n part) { r with step := 4, node := r.nodeKey D y (r.came y part) (y.nodes.length + 1) }
  | deal {old new} (step : r.step = 2) (rows : r.Rows old new) (me : r.me.new = false) : Next st p n (.deal p n) { r with step := 3 }
  | bindNew {old new seeds got row} (step : r.step = 2) (rows : r.Rows old new) (me : r.me.new = true) (len : row.length = new.f + 1) :
      Next st p n (.bind p n seeds got) { r with
        step := 4, th := D.H (.seeds r.th (listed r.sets.1 seeds)), row, seals := [(r.me.index, (r.binds D p new row).map fun y => (y.1, .honest y.2.1))] }
  | bindOld {old new seeds got mask share} (step : r.step = 3) (rows : r.Rows old new) (me : r.me.new = false) (seed : seeds r.me.index = .seed p n) :
      Next st p n (.bind p n seeds got) { r with step := 4, th := D.H (.seeds r.th (listed r.sets.1 seeds)), mask, share }
  | openCoin {old new hash seals} (step : r.step = 4) (rows : r.Rows old new)
      (list : seals = listed r.sets.2 fun j => listed (new.all.erase j) (hash j))
      (sent : ∀ y ∈ seals, ∀ z ∈ y.2, ∀ s, z.2 = .honest s → s ∈ st.bound.map Prod.fst) (own : r.me.new = true → ∀ y ∈ r.seals, y ∈ seals)
      (heard : r.me.new = false → (∀ l ∈ r.others, r.Hears D st 3 l .empty) ∧ ∀ y ∈ seals, r.Hears D st 3 ⟨true, y.1⟩ (.seals y.2)) :
      Next st p n (.openCoin p n hash) { r with step := 5, seals, th := D.H (.seals r.th seals) }
  | combine {old new c} (step : r.step = 5) (rows : r.Rows old new) (len : c.length = old.f + 1)
      (own : r.me.new = false → poly c ((D.at p).pt r.me.index) = r.share) :
      Next st p n (.combine p n c) { r with step := 6, coin := c.headD 0, th := D.H (.coins r.th c) }
  | commit {old new c row} (step : r.step = 6) (rows : r.Rows old new) (len : c.length = old.f + 1) (lens : ∀ j ∈ r.sets.2, (row j).length = new.f + 1)
      (sym : ∀ j ∈ r.sets.2, ∀ u ∈ r.sets.2, poly (row j) ((D.at p).pt u) = poly (row u) ((D.at p).pt j))
      (zero : (D.at p).through (least (new.f + 1) r.sets.2) (fun j => (row j).headD 0) 0 = c.headD 0)
      (own : if r.me.new then row r.me.index = r.row.map ((D.at p).Comb r.coin) else poly c ((D.at p).pt r.me.index) = (D.at p).Comb r.coin r.mask) :
      Next st p n (.commit p n c row) { r with
        step := 7, rows := listed (least (new.f + 1) r.sets.2) row, th := D.H (.combs r.th c (listed r.sets.2 row)) }
  | openShare {old new} (step : r.step = 7) (rows : r.Rows old new) (me : r.me.new = false)
      (heard : ∀ l ∈ r.others ++ roles ∅ r.sets.2, r.Hears D st 6 l .empty) : Next st p n (.openShare p n) { r with step := 8 }
  | echoShare {old new c} (step : r.step = 8) (rows : r.Rows old new) (len : c.length = old.f + 1)
      (own : poly c ((D.at p).pt r.me.index) = (D.at p).spread (old.f + 1) (r.point - r.mask.1) r.me.index)
      (heard : ∀ l ∈ r.others, r.Hears D st 7 l (.vec (poly c ((D.at p).pt l.index)))) :
      Next st p n (.echoShare p n c) { r with step := 9, opening := c.headD 0 }
  | passOffset {old new c} (step : r.step = 9) (rows : r.Rows old new) (len : c.length = old.f + 1) (own : poly c ((D.at p).pt r.me.index) = r.opening)
      (heard : ∀ l ∈ r.others, r.Hears D st 8 l (.vec (poly c ((D.at p).pt l.index)))) :
      Next st p n (.passOffset p n c) { r with step := 10, offset := (D.at p).glue (old.f + 1) fun h => c.getD h 0 }
end Run

/-- The place has stored a row with its sheet, and `x` is what else it holds. -/
def State.withRow (st : State T) (p : Place) (x : Local T) (K : Com T) (j : ℕ) (row : ℕ → Cell T) (s : Sheet T) : State T :=
  { st.put p { x with rows := x.rows ++ [(D.H (.sheet s), ⟨s.offset + (row 0).1, some (row, s)⟩)] } with
    past.stored := (p, K, j, D.H (.sheet s), s.key) :: st.past.stored }
/-- An answer of line `j` holds cells. -/
abbrev Request.Sends (q : Request T) (K : Com T) (j : ℕ) : Prop := q.asker ≠ j ∧ (K.line q.asker).isSome

end KeyMoves
