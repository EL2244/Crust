import Shamir.Protocol.CoupleBasic
import Shamir.Protocol.CoupleShape
import Shamir.Protocol.Paths
import Shamir.Protocol.Basic
/-! The hidden values under the offsets theta. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {R : Full G} {hw : Wire → K} {C : Choice n} {P : Program} {D : Nat}
  {x : Party → Nat → Bool} {c : Nat → Bool} {θ : Offsets n}

theorem find_none {op : Op n} {it} (h : ¬ op.Draws it) : op.draws.zipIdx.find? (·.1.1 = it) = none := by
  cases e : op.draws.zipIdx.find? (·.1.1 = it) with
  | none => rfl
  | some y =>
    have a := List.find?_some e
    have b := List.mem_of_getElem? (Tw.found e)
    exact absurd ⟨y.1.2, by rw [← of_decide_eq_true a]; exact b⟩ h

theorem find_some {l : Items} (nd : (l.map (·.1)).Nodup) {t e} (h : l[t]? = some e) : l.zipIdx.find? (·.1.1 = e.1) = some (e, t) := by
  cases f : l.zipIdx.find? (·.1.1 = e.1) with
  | none =>
    have := List.find?_eq_none.1 f (e, t) (List.mk_mem_zipIdx_iff_getElem?.2 h)
    simp at this
  | some y =>
    have a : y.1.1 = e.1 := by simpa using List.find?_some f
    have b := Tw.found f
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 b
    have : y.2 = t := (List.Nodup.getElem?_inj (by simpa using l2) nd).1 (by simp [h, b, a])
    obtain ⟨y1, y2⟩ := y
    subst this
    rw [h] at b
    cases b; rfl

/-- The step does not set the hidden value of the item in a special way. -/
def Usual (op : Op n) (it : Item) : Prop :=
  (∀ bits u, op ≠ .input bits u) ∧ (∀ l, op = .take l → l.lookup it = none) ∧
    ∀ ps k v u m, op = .layer ps k v u → it = .wire (.result m) → named (Three.maskedOf ps) m = none

theorem hid_usual {path : List (Op n)} {r it} (u : Usual (opAt path r) it) : θ.hid path (r + 1) it = Tw.hidDrawn θ path r it := by
  obtain ⟨u1, u2, u3⟩ := u
  unfold Offsets.hid
  split
  · next h => simp only [u2 _ h, Tw.hidDrawn, h, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim]
  · next h => exact absurd h (u1 _ _)
  · next h => simp only [u3 _ _ _ _ _ h rfl]; rfl
  · rfl

theorem plus_usual {path : List (Op n)} {r it} (u : ∀ l, opAt path r = .take l → l.lookup it = none) :
    θ.hidPlus path (r + 1) it = Tw.plusDrawn θ path r it := by
  unfold Offsets.hidPlus
  split
  · next h => simp only [u _ h, Tw.plusDrawn, h, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim]
  · rfl

theorem hid_keep {path : List (Op n)} {it r r'} (l : r ≤ r') (h : ∀ s, r ≤ s → s < r' → Usual (opAt path s) it ∧ ¬ (opAt path s).Draws it) :
    θ.hid path r' it = θ.hid path r it := by
  induction l with
  | refl => rfl
  | step l ih =>
    have := h _ l (Nat.lt_succ_self _)
    rw [hid_usual this.1, Tw.hidDrawn, find_none this.2]
    exact ih fun s a b => h s a (Nat.lt_succ_of_lt b)

theorem plus_keep {path : List (Op n)} {it r r'} (l : r ≤ r')
    (h : ∀ s, r ≤ s → s < r' → (∀ l, opAt path s = .take l → l.lookup it = none) ∧ ¬ (opAt path s).Draws it) :
    θ.hidPlus path r' it = θ.hidPlus path r it := by
  induction l with
  | refl => rfl
  | step l ih =>
    have := h _ l (Nat.lt_succ_self _)
    rw [plus_usual this.1, Tw.plusDrawn, find_none this.2]
    exact ih fun s a b => h s a (Nat.lt_succ_of_lt b)

theorem lookup_none {l : List (Item × Nat)} {it} (h : ∀ id, (it, id) ∉ l) : l.lookup it = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have : it ≠ a := fun z => h b (by simp [z])
    rw [List.lookup_cons, beq_false_of_ne this]
    exact ih fun id m => h id (List.mem_cons_of_mem _ m)

theorem lookup_some {l : List (Item × Nat)} (nd : (l.map (·.1)).Nodup) {it id} (h : (it, id) ∈ l) : l.lookup it = some id := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with z | z
    · cases z; simp
    · have : it ≠ a := fun y => nd.1 (y ▸ List.mem_map_of_mem (f := (·.1)) z)
      rw [List.lookup_cons, beq_false_of_ne this]
      exact ih nd.2 z

theorem drawn_not_role (g : R.Good C P D) {r it} (d : (R.op r).Draws it) : ¬ Item.IsRole it := by
  obtain ⟨A, d⟩ := d
  generalize e : R.op r = op at d
  cases op with
  | draw l u =>
    rcases (shapeStep n G R C P D g).draw r l u _ e d with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨-, ⟨_, z⟩ | ⟨_, z⟩ | ⟨_, _, z⟩⟩
    · cases List.mem_singleton.1 d; exact id
    · cases List.mem_singleton.1 d; exact id
    all_goals cases z; exact id
  | layer ps k v u =>
    obtain ⟨p, -, z⟩ := List.mem_map.1 d
    cases z; exact id
  | _ => cases d

theorem not_taken (g : R.Good C P D) {it} (h : ¬ Item.IsRole it) (s l) (e : opAt R.path s = .take l) : l.lookup it = none :=
  lookup_none fun _ m => h (((shapeStep n G R C P D g).take s l e).2 _ m)

theorem named_masked {ps : List Product} {m p} (h : named (Three.maskedOf ps) m = some p) : p ∈ ps ∧ p.masked = true ∧ p.name = m :=
  have a := List.mem_filter.1 (Tw.named_mem h)
  ⟨a.1, a.2, by unfold named at h; simpa using List.find?_some h⟩

/-- An item that step b draws keeps the sum of its offsets. -/
theorem hid_drawn (g : R.Good C P D) {b t e r} (h : (R.op b).draws[t]? = some e) (l : b < r)
    (u : ∀ s ps k v w m, R.op s = .layer ps k v w → e.1 = .wire (.result m) → named (Three.maskedOf ps) m = none) :
    θ.hid R.path r e.1 = sum (θ.o b t) := by
  have d : (R.op b).Draws e.1 := ⟨e.2, List.mem_of_getElem? h⟩
  have nt := not_taken g (drawn_not_role g d)
  rw [hid_keep l fun s a _ => ⟨⟨fun bits _ z => by have := Tw.input_zero g z; omega, nt s, u s⟩, fun y => by have := g.drawn_unique d y; omega⟩,
    hid_usual ⟨fun bits _ z => by rw [show R.op b = _ from z] at h; simp [Op.draws] at h, nt b, u b⟩, Tw.hidDrawn, find_some (g.draws_nodup b) h]
  rfl

theorem plus_drawn (g : R.Good C P D) {b t e r} (h : (R.op b).draws[t]? = some e) (l : b < r) : θ.hidPlus R.path r e.1 = θ.o b t := by
  have d : (R.op b).Draws e.1 := ⟨e.2, List.mem_of_getElem? h⟩
  have nt := not_taken g (drawn_not_role g d)
  rw [plus_keep l fun s a _ => ⟨nt s, fun y => by have := g.drawn_unique d y; omega⟩, plus_usual (nt b), Tw.plusDrawn,
    find_some (g.draws_nodup b) h]
  rfl

theorem maskOp (g : R.Good C P D) {m A} (h : .mask m A ∈ R.branch C) : ∃ r u, R.op r = .draw [(.wire (.mask m), A)] u := by
  obtain ⟨a, b, e⟩ := List.append_of_mem h
  exact ⟨_, _, by rw [Full.op, g.path_eq, e]; exact maskAt ..⟩

theorem mask_mem (g : R.Good C P D) (s : Solves R hw x c) {b m A u} (e : R.op b = .draw [(.wire (.mask m), A)] u) :
    A.proj (hw (.mask m)) = hw (.mask m) := by
  by_cases h : ∃ r p, p ∈ (R.op r).products ∧ Wire.mask m = outWire p
  · obtain ⟨r, p, hp, o⟩ := h
    have pm : p.masked = true ∧ p.name = m := by
      unfold outWire at o; split at o <;> simp_all
    obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.1 (g.products_mem hp)
    obtain ⟨a, a', z⟩ := List.append_of_mem hi
    have al := g.wellFormed.allowed a i a' z
    cases i with
    | layer ps =>
      obtain ⟨r', u', e'⟩ := maskOp g (z ▸ List.mem_append_left _ ((al p hp').2 pm.1))
      rw [pm.2] at e'
      have : b = r' := g.drawn_unique (it := .wire (.mask m)) ⟨A, by simp [e, Op.draws]⟩ ⟨p.field, by simp [e', Op.draws]⟩
      subst this
      rw [e] at e'
      cases e'
      rw [o, s.made r p hp, proj_sum_diff]
    | _ => cases hp'
  · rw [s.rest _ fun r p hp o => h ⟨r, p, hp, o⟩]
    simp [base]

theorem not_out (p : Product) : (∀ a b, Wire.input a b ≠ outWire p) ∧ ∀ j, Wire.coin j ≠ outWire p := by
  unfold outWire; split <;> simp

/-- The items of a draw. -/
theorem item_cases (g : R.Good C P D) (s : Solves R hw x c) {b l u e} (h : R.op b = .draw l u) (m : e ∈ l) :
    (∀ k, e.1 ≠ .wire (.result k)) ∧ (e.2 = .big ∨ ∃ w, e.1 = .wire w ∧ e.2.proj (hw w) = hw w) := by
  rcases (shapeStep n G R C P D g).draw b l u e h m with ⟨j, rfl⟩ | ⟨k, A, rfl⟩ | ⟨big, z⟩
  · obtain rfl := List.mem_singleton.1 m
    refine ⟨nofun, .inr ⟨_, rfl, ?_⟩⟩
    rw [s.rest _ fun _ p _ => (not_out p).2 j]
    cases e : c j <;> simp only [base, e] <;> decide +kernel
  · obtain rfl := List.mem_singleton.1 m
    exact ⟨nofun, .inr ⟨_, rfl, mask_mem g s h⟩⟩
  · refine ⟨?_, .inl big⟩
    rcases z with ⟨_, z⟩ | ⟨_, z⟩ | ⟨_, _, z⟩ <;> simp [z]

theorem theta_draw {b l u t e} (h : R.op b = .draw l u) (z : l[t]? = some e) (i) : (theta R hw x).o b t i = e.2.proj (oall R hw i e.1) := by
  simp only [theta, h, z, Option.elim]

theorem sum_orole (g : R.Good C P D) (it) : (sum fun i => orole R hw i it) = hrole R hw it := by
  cases it with
  | reshared => rfl
  | _ => exact sum_spread g.lawsH _

theorem sum_oall (g : R.Good C P D) (it) : (sum fun i => oall R hw i it) = hall R hw it := by
  cases it with
  | stock id =>
    simp only [oall, hall, hstock]
    cases role R.path id with
    | none => exact total_eq_zero fun _ _ => rfl
    | some j => exact sum_orole g j
  | _ => exact sum_spread g.lawsH _

theorem drawn (g : R.Good C P D) (s : Solves R hw x c) {b l u e r} (h : R.op b = .draw l u) (m : e ∈ l) (lt : b < r) :
    (theta R hw x).hid R.path r e.1 = hall R hw e.1 := by
  obtain ⟨t, z⟩ := List.getElem?_of_mem m
  obtain ⟨nr, f⟩ := item_cases g s h m
  rw [hid_drawn g (t := t) (by rw [h]; exact z) lt fun _ _ _ _ _ k _ y => absurd y (nr k), funext (theta_draw h z)]
  obtain ⟨it, A⟩ := e
  rcases f with rfl | ⟨w, rfl, f⟩
  · simp only [Subfield.proj_big]; exact sum_oall g it
  · show (sum fun i => A.proj (spread R (hw w) i)) = hw w
    simp only [proj_spread, show A.proj (hw w) = hw w from f]; exact sum_spread g.lawsH _

theorem fitsPath (g : R.Good C P D) : G.Fits D R.path := by rw [g.path_eq]; exact g.valid.fits _ g.isBranch

theorem mem_path {path : List (Op n)} {b} {l : List (Item × Nat)} {e} (h : opAt path b = .take l) (m : e ∈ l) : Op.take l ∈ path := by
  by_cases lt : b < path.length
  · rw [← h]; simp [opAt, lt]
  · simp [opAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt lt)] at h
    subst h; cases m

theorem find_snd {l : List (Item × Nat)} (nd : (l.map (·.2)).Nodup) {it id} (h : (it, id) ∈ l) : l.find? (·.2 = id) = some (it, id) := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with z | z
    · subst z; simp
    · have : e.2 ≠ id := fun y => nd.1 (y ▸ List.mem_map_of_mem (f := (·.2)) z)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih nd.2 z

theorem role_eq (g : R.Good C P D) {b l it id} (h : R.op b = .take l) (m : (it, id) ∈ l) : role R.path id = some it := by
  have nd := (fitsPath g).taken
  have e : R.path.flatMap Op.taken = (R.path.flatMap takes).map (·.2) := by
    rw [List.map_flatMap]; congr 1; funext op; cases op <;> rfl
  rw [role, find_snd (e ▸ nd) (List.mem_flatMap.2 ⟨_, mem_path h m, m⟩)]; rfl

theorem stock_drawn (g : R.Good C P D) {b l it id} (h : R.op b = .take l) (m : (it, id) ∈ l) :
    ∃ s l' u, s < b ∧ R.op s = .draw l' u ∧ (Item.stock id, Subfield.big) ∈ l' := by
  have := (fitsPath g).inStock b id (by rw [show opAt R.path b = _ from h]; exact List.mem_map_of_mem (f := (·.2)) m)
  obtain ⟨op, mo, d⟩ := List.mem_flatMap.1 this
  obtain ⟨s, ls, rfl⟩ := List.getElem_of_mem mo
  have l1 : s < b ∧ s < R.path.length := by simp only [List.length_take] at ls; omega
  have o : R.op s = (R.path.take b)[s] := by simp [Full.op, opAt, l1.2]
  rw [← o] at d
  obtain ⟨⟨j, A⟩, me, z⟩ := List.mem_filterMap.1 d
  obtain rfl : j = .stock id := by cases j <;> simp_all
  generalize e : R.op s = op at me
  cases op with
  | draw l' u =>
    refine ⟨s, l', u, l1.1, e, ?_⟩
    rcases (shapeStep n G R C P D g).draw s l' u _ e me with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨big, -⟩
    · cases List.mem_singleton.1 me
    · cases List.mem_singleton.1 me
    · cases big; exact me
  | layer ps k v u => obtain ⟨p, -, z⟩ := List.mem_map.1 me; cases z
  | _ => cases me

theorem after_take (g : R.Good C P D) {b l it id} (h : R.op b = .take l) (m : (it, id) ∈ l) {s} (a : b + 1 ≤ s) :
    (∀ l', opAt R.path s = .take l' → l'.lookup it = none) ∧ ¬ (opAt R.path s).Draws it :=
  have sh := shapeStep n G R C P D g
  ⟨fun l' e => lookup_none fun id' m' => by have := sh.takeUnique b s l l' it id id' h e m m'; omega,
    fun d => drawn_not_role g d ((sh.take b l h).2 _ m)⟩

theorem taken (g : R.Good C P D) (s : Solves R hw x c) {b l it id r} (h : R.op b = .take l) (m : (it, id) ∈ l) (lt : b < r) :
    (theta R hw x).hid R.path r it = hrole R hw it := by
  have sh := (shapeStep n G R C P D g).take b l h
  obtain ⟨t, l', u, tl, e, me⟩ := stock_drawn g h m
  rw [hid_keep lt fun v a _ => ⟨⟨fun _ _ z => by have := Tw.input_zero g z; omega, (after_take g h m a).1,
    fun _ _ _ _ _ _ y => False.elim (by have := sh.2 _ m; rw [show (it, id).1 = _ from y] at this; exact this)⟩, (after_take g h m a).2⟩]
  have := drawn g s e me tl
  simp only [hall, hstock, role_eq g h m, Option.elim] at this
  rw [← this]
  simp only [Offsets.hid, show opAt R.path b = _ from h, lookup_some sh.1 m, Option.elim]

theorem takenPlus (g : R.Good C P D) {b l q k slot id r} (i) (h : R.op b = .take l) (m : (Item.reshared q k slot, id) ∈ l) (lt : b < r) :
    (theta R hw x).hidPlus R.path r (.reshared q k slot) i = rediff R hw q k slot i := by
  have sh := (shapeStep n G R C P D g).take b l h
  obtain ⟨t, l', u, tl, e, me⟩ := stock_drawn g h m
  obtain ⟨j, z⟩ := List.getElem?_of_mem me
  have := plus_drawn (θ := theta R hw x) g (b := t) (t := j) (e := (.stock id, .big)) (by rw [e]; exact z) tl
  rw [plus_keep lt fun v a _ => after_take g h m a]
  simp only [Offsets.hidPlus, show opAt R.path b = _ from h, lookup_some sh.1 m, Option.elim]
  rw [this, theta_draw e z]
  simp only [Subfield.proj_big, oall, role_eq g h m, Option.elim, orole]

theorem hidStep : HidStep := by
  intro n G R C P D hw x c g s
  refine ⟨fun a b r w e l d => ?_, fun b l u e r h m lt => drawn g s h m lt, fun b l it id r h m lt => taken g s h m lt,
    fun b l q k slot id r i h m lt => takenPlus g i h m lt⟩
  · have single {i : Instr} {A} (mi : i ∈ a) (o : ∀ a₁ a₂, opAt (C.settings.path P.inputs (a₁ ++ i :: a₂)) (pos C.settings P.inputs a₁) =
        .draw [(.wire w, A)] (C.settings.supply a₁ 0)) : (theta R hw x).hid R.path r (.wire w) = hw w := by
      obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem mi
      have h : R.op (pos C.settings P.inputs a₁) = .draw [(.wire w, A)] (C.settings.supply a₁ 0) := by
        rw [Full.op, g.path_eq, show R.branch C = _ from e, List.append_assoc]; exact o ..
      have := pos_lt C.settings P.inputs a₁ i a₂
      have := ops_pos C.settings P.inputs a₁ i
      exact drawn g s h (List.mem_singleton.2 rfl) (by unfold pos at *; omega)
    cases w with
    | input i j =>
      have one : 1 ≤ r := Nat.le_trans (pos_pos ..) l
      rw [hid_keep one fun t a _ => ⟨⟨fun bits _ z => by have := Tw.input_zero g z; omega, not_taken g id t, fun _ _ _ _ _ _ y => by cases y⟩,
        fun y => g.not_writes (a := []) (w := .input i j) rfl (.inl d) a (.inl y)⟩, s.rest _ fun _ p _ => (not_out p).1 i j]
      have z : opAt R.path 0 = _ := g.op_zero
      simp only [Offsets.hid, z, mem_inputBits.2 d, ite_true]; rfl
    | coin j => exact single d fun _ _ => coinAt ..
    | mask m => obtain ⟨A, d⟩ := d; exact single d fun _ _ => maskAt ..
    | result m =>
      obtain ⟨p, hp, rfl, om⟩ := d
      obtain ⟨r₀, ps, k, v, u, h, -, mp, lt⟩ := g.layer_of e hp
      have mp' : p ∈ (R.op r₀).products := by rw [h]; exact mp
      obtain ⟨t, z⟩ := List.getElem?_of_mem (show p ∈ ordinary ps from List.mem_filter.2 ⟨mp, by simp [om]⟩)
      have := hid_drawn (θ := theta R hw x) g (b := r₀) (t := t) (e := (.wire (.result p.name), p.field)) (r := r)
        (by simp [h, Op.draws, results, z]) (by unfold pos at lt; omega) fun s' ps' k' v' u' m h' y => by
          cases y
          cases f : named (Three.maskedOf ps') p.name with
          | none => rfl
          | some q =>
            obtain ⟨q1, q2, q3⟩ := named_masked f
            obtain ⟨-, rfl⟩ := g.product_unique (show q ∈ (R.op s').products by rw [h']; exact q1) mp' q3
            simp [om] at q2
      rw [this]
      have o := s.made r₀ p mp'
      rw [outWire, ite_eq_right (by simp [om])] at o
      rw [o]
      exact sum_congr fun i => by simp only [theta, h, z, Option.elim]

end Faest.Shamir.Cpl
