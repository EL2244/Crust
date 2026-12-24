import KeyMoves.Proof.Hops

/-! # The move of the keys: its sign, the amounts on the table and the shift of the secrets -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} (D : Design T) (C : Picks T) (κ : ℕ → T.V)

/-! ## Names read back -/
namespace Design
def word (n : T.Name) : Word T := if h : ∃ w, D.H w = n then h.choose else .none
theorem word_H {D : Design T} (hH : Injective D.H) (w : Word T) : D.word (D.H w) = w :=
  have h : ∃ w', D.H w' = D.H w := ⟨w, rfl⟩; (dif_pos h).trans (hH h.choose_spec)
theorem H_word {D : Design T} {n w} (h : D.word n = w) (hw : w ≠ .none) : D.H w = n := by
  unfold word at h
  split_ifs at h with e
  exacts [h ▸ e.choose_spec, absurd h.symm hw]
def noCom : Com T := ⟨(D.home 0).1, 0, []⟩
/-- The task and the two committees under the name of a run. -/
def taskOf (rid : T.Name) : Task T := match D.word rid with | .rid t _ => t | _ => .setup D.noCom .whole ∅
def sideOf (rid : T.Name) (b : Bool) : Com T := match D.word rid with
  | .rid _ h => (match D.word h with | .heard v _ => v.side b | _ => D.noCom)
  | _ => D.noCom
/-- Committee, kind and members under the name of a set-up. -/
def frame (su : T.Name) : Setup T :=
  let y : Com T × Kind × Finset ℕ := match D.word su with
    | .su rid _ => (match D.taskOf rid with | .setup K kind L => (K, kind, L) | _ => (D.noCom, .whole, ∅))
    | _ => (D.noCom, .whole, ∅)
  { K := y.1, kind := y.2.1, L := y.2.2, rid := su, pair := fun _ => .own 0, node := fun _ => .own 0 }
def ring (K : Com T) : Rings T := D.rings K.setting.profile
end Design
def Task.key : Task T → ℕ | .rows _ _ g _ => g | _ => 0
/-- The line that shows the KEM key of `p`. -/
def Com.index (K : Com T) (p : Place) : ℕ := if h : ∃ j x, K.line j = some x ∧ x.1 = p then h.choose else 0
/-- The polynomial with the value 1 at 0 and zeros on `C_K⁺`, at a line, and its coefficients. -/
def hid (K : Com T) (j : ℕ) : T.A := (D.ring K).off (C.plus K) j
def hidCoef (K : Com T) (h : ℕ) : T.A := (D.ring K).offCoef (C.plus K) h
def starOf (su : T.Name) : Finset ℕ := C.star D (D.frame su).K (D.frame su).kind (D.frame su).L
/-- Pads among `H` that take up the amounts `z`. -/
def absorb {M : Type} [AddCommGroup M] (H : Finset ℕ) (z : ℕ → M) (a b : ℕ) : M := if a ∈ H ∧ b ∈ H then (pads_absorb H).choose z a b else 0

/-! ## The sign of a course -/
variable (T) in
/-- What the move reads of a course. No secret that moves is part of it. -/
structure Sign where
  last : State T
  ran : Place → ℕ → T.Name × Role → Prop
  loaded : Place → ℕ → Prop
  pass : T.Name → T.B → Prop
def State.blank (st : State T) : State T := { logs := st.logs, gens := st.gens, past := st.past, place := fun p => { seat := (st.place p).seat } }
def signOf (tr : List (State T)) : Sign T where
  last := (tr.headD {}).blank
  ran p n y := ∃ r, Was tr p n r ∧ 2 ≤ r.step ∧ (r.rid, r.me) = y
  loaded p n := ∃ r old new, Was tr p n r ∧ r.Rows old new ∧ r.me.new = false
  pass rid γ := ∃ p n r old new, Was tr p n r ∧ r.Rows old new ∧ r.rid = rid ∧ 8 ≤ r.step ∧ r.coin = γ

namespace Sign
variable (sg : Sign T)
def seat (p : Place) : Com T × ℕ := ((sg.last.place p).seat).getD (D.noCom, 0)
def role (p n : ℕ) : T.Name × Role := if h : ∃ y, sg.ran p n y then h.choose else (D.H .none, ⟨false, 0⟩)
/-- The move of the key of a setting. -/
def kappa (K : Com T) : T.V := κ (((sg.last.gens K.setting).map (·.key)).getD 0)
/-- The move of `M(0, 0)` in a run that has passed. Its check under the coin is zero. -/
def cell (rid : T.Name) : Cell T := let v := κ (D.taskOf rid).key
  if h : ∃ γ, sg.pass rid γ then (v, - (D.ring (D.sideOf rid false)).comb h.choose v) else 0
/-- Moves of dealers outside `C⁺` that join to the move of the cell. -/
def Splits (rid : T.Name) (c : ℕ → Cell T) : Prop := let old := D.sideOf rid false; let S := (D.taskOf rid).sets.1; let R := D.ring old
  (∀ i, i ∉ S \ C.plus old → c i = 0) ∧ R.joinCell (#S - old.f) (R.outputs S (#S - old.f) c) = sg.cell D κ rid
def dealer (rid : T.Name) : ℕ → Cell T := if h : sg.cell D κ rid ≠ 0 ∧ ∃ c, sg.Splits D C κ rid c then h.2.choose else 0
end Sign
/-- The factor of coefficient `h` of what role `l` gets. -/
def scale (rid : T.Name) (l : Role) (h : ℕ) : T.A :=
  if l.new then hid D C (D.sideOf rid true) l.index * hidCoef D C (D.sideOf rid true) h else hid D C (D.sideOf rid false) l.index
namespace Sign
variable (sg : Sign T)
def cellMove (name : T.Name) (K : Com T) (j u : ℕ) : Cell T := match D.word name with
  | .sheet s => (hid D C K j * hid D C K u) • sg.cell D κ s.rid
  | _ => 0
/-- The move of `S - ϱ` in a padded load, as a polynomial with the value 0 at 0. -/
def gap (o : Order T) (x : T.A) : T.V := ((D.ring o.K).offAt (C.plus o.K) x - (D.ring o.K).offAt (starOf D C o.su) x) • sg.kappa κ o.K
def padMove (name : T.Name) (a b : ℕ) : T.V := match D.word name with
  | .order o => let R := D.ring o.K; let P := o.preparers.toFinset
    absorb (P \ o.K.bad D) (fun j => R.weight P j 0 • sg.gap D C κ o (R.pt j)) a b
  | _ => 0
variable (t : Pos T → Val T)
/-- The blind of Verdict toward `v`, as a polynomial. -/
def blind (o : Order T) (v : ℕ) (x : T.A) : T.B := let s := D.frame o.su
  ((D.forest s.K s.kind s.L).members.map fun U => (D.ring o.K).offAt U x •
    (t (some (namedSeeds D sg.last o.su s U), D.H (.seed o.su U (.blind (D.H (.order o)) v)))).1.2).sum
def verdictMove (g : T.Name) (v a b : ℕ) : T.B := match D.word g with
  | .chain name _ => (match D.word name with
    | .order o => let R := D.ring o.K; let P := o.preparers.toFinset
      absorb (P \ o.K.bad D) (fun j => R.weight P j 0 •
        (sg.blind D t o v (R.pt j) * R.weigh (t (some .common, D.H (.weights g))).2 (sg.gap D C κ o (R.pt j)))) a b
    | _ => 0)
  | _ => 0
/-- The amount under a key that the adversary never knows. -/
def amount (key : Key T) : Word T → Val T
  | .coef a b => match key with
    | .seed p n => let y := sg.role D p n; let new := D.sideOf y.1 true
      ofCell ((hidCoef D C new a * hidCoef D C new b) • sg.dealer D C κ y.1 y.2.index)
    | _ => 0
  | .low a => match key with
    | .seed p n => let y := sg.role D p n; ofCell (hidCoef D C (D.sideOf y.1 false) (a + 1) • sg.dealer D C κ y.1 y.2.index)
    | _ => 0
  | .deal rid i l h => ofCell (- (scale D C rid l h • sg.dealer D C κ rid i.index))
  | .cellPad q holder name _ => ofCell (- sg.cellMove D C κ name q.K (q.K.index holder) q.asker)
  | .seed su U (.shift _) | .seed su U (.mask _) => if U = starOf D C su then ofVec (sg.kappa κ (D.frame su).K) else 0
  | .link _ a b (.pad name) => ofVec (sg.padMove D C κ name a b)
  | .link _ a b (.verdict g v) => ofCheck (sg.verdictMove D C κ t g v a b)
  | _ => 0
def delta (z : Pos T) : Val T := match z.1 with
  | none => 0
  | some key => if sg.last.Knows D key then 0 else sg.amount D C κ t key (D.word z.2)
/-- The move of each point of a place after genesis. -/
def own (p : Place) : T.V := hid D C (sg.seat D p).1 (sg.seat D p).2 • sg.kappa κ (sg.seat D p).1
def plan : Shift T where
  key := κ
  point p n := if sg.loaded p n then sg.own D C κ p else 0
  mask p n := let y := sg.role D p n; if y.2.new then 0 else scale D C y.1 y.2 0 • sg.cell D κ y.1
  row p n h := let y := sg.role D p n; scale D C y.1 y.2 h • sg.cell D κ y.1
  first p name := match D.word name with | .first g _ => hid D C (sg.seat D p).1 (sg.seat D p).2 • κ g | _ => 0
  stored p _ := sg.own D C κ p
  cells p name u := sg.cellMove D C κ name (sg.seat D p).1 (sg.seat D p).2 u
  filed p name j := sg.cellMove D C κ name (sg.seat D p).1 j (sg.seat D p).2
  bound key := match key with
    | .prf (.salts p) label => (match D.word label with
      | .salt rid K u => if D.named p = false ∧ K.Admissible D then (hid D C K (K.index p) * hid D C K u) • sg.cell D κ rid else 0
      | _ => 0)
    | _ => 0
  wire p name := match D.word name with | .order o => sg.gap D C κ o ((D.ring o.K).pt (sg.seat D p).2) | _ => 0
end Sign

/-- An act of a course on one table, with the state `s` before it and the last state `st`. -/
structure At (k : ℕ → T.V) (t : Pos T → Val T) (st : State T) (tr : List (State T)) (s : State T) (pre : List (State T)) (x : Act T) : Prop where
  course : TraceOn D C k t (st :: tr)
  suffix : s :: pre <:+ st :: tr
  next : ∀ o s', val t (step D C k x s) = some (o, s') → s' ∈ st :: tr
/-- The condition of the act holds for the planned move. -/
abbrev Planned (k : ℕ → T.V) (t : Pos T → Val T) (st : State T) (tr : List (State T)) (s : State T) (x : Act T) : Prop :=
  CompatMid D C ((signOf (st :: tr)).plan D C κ) k t ((signOf (st :: tr)).delta D C κ t) s x

end KeyMoves
