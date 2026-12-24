import Shamir.Protocol.Place
import Rep3.Protocol.PrivacyOrder
/-! What a step writes, and what stays as it is. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan)
open List (finRange range)
open Paths
variable {n : Nat}

def Op.Draws (op : Op n) (it : Item) : Prop := ∃ A, (it, A) ∈ op.draws

def Op.Takes (op : Op n) (it : Item) (id : Nat) : Prop := ∃ l, op = .take l ∧ (it, id) ∈ l
/-- The step may change the additive share of the item. -/
def Op.Sets (op : Op n) (it : Item) : Prop := op.Draws it ∨ ∃ id, op.Takes it id

/-- The step may change the share of the item. -/
def Op.Writes (op : Op n) (it : Item) : Prop := op.Draws it ∨ match op with
  | .take l => ∃ id, (it, id) ∈ l
  | .input .. => ∃ a b, it = .wire (.input a b)
  | .layer ps .. | .settle ps .. => ∃ p ∈ ps, it = .wire (.result p.name)
  | .reshare q p _ s => ∃ slot ∈ p.slots s, it = .reshared q s slot
  | _ => False

/-- The number of the instruction to which a value of a certification or check belongs. -/
def Item.tag : Item → Option Nat
  | .wire _ | .stock _ => none
  | .toss q .. | .reshared q .. | .part q _ => some q
  | .gamma c _ | .pad c => some c.1

/-- A random value of a check, which is taken from the stock. -/
def Item.isRole : Item → Bool | .toss .. | .reshared .. | .part .. => true | _ => false

theorem Op.Sets.writes {op : Op n} {it} (h : op.Sets it) : op.Writes it := h.imp id fun ⟨id, _, e, m⟩ => e ▸ ⟨id, m⟩

theorem lookup_none {l : List (Item × Nat)} {it} (h : ∀ id, (it, id) ∉ l) : l.lookup it = none :=
  List.lookup_eq_none_iff.2 fun p m => by simpa using fun e : it = p.1 => h p.2 (e ▸ m)
theorem lookup_of_mem {l : List (Item × Nat)} (nd : (l.map (·.1)).Nodup) {it id} (h : (it, id) ∈ l) : l.lookup it = some id := by
  induction l with
  | nil => cases h
  | cons t l ih =>
    obtain ⟨x, y⟩ := t
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at nd h
    rw [List.lookup_cons]; split <;> grind

/-- The wire exists after a, or is the result of a masked product. -/
def Made (inputs : Party → Nat) (a : List Instr) (w : Wire) : Prop := Defined inputs a w ∨ ∃ p ∈ products a, w = .result p.name

namespace Me
variable {G : Committee n} (me : Me G) (op : Op n) (inbox : Inbox n G.ν)

theorem find_none {it} (h : ¬ op.Draws it) : op.draws.zipIdx.find? (·.1.1 = it) = none := by
  refine List.find?_eq_none.2 fun e m x => h ⟨e.1.2, ?_⟩
  have := List.fst_mem_of_mem_zipIdx m
  rwa [← (by simpa using x : e.1.1 = it)]

theorem drawn_share {it} (h : ¬ op.Draws it) : (me.drawn op inbox).share it = me.share it := by simp only [drawn, find_none op h]; rfl
theorem drawn_plus {it} (h : ¬ op.Draws it) : (me.drawn op inbox).plus it = me.plus it := by simp only [drawn, find_none op h]; rfl

theorem named_none {ps : List Product} {m} (h : ∀ p ∈ ps, p.name ≠ m) : named ps m = none :=
  List.find?_eq_none.2 fun p x => by simpa using h p x

theorem update_share {it} (h : ¬ op.Writes it) : (me.update op inbox).share it = me.share it := by
  have d := me.drawn_share op inbox fun x => h (.inl x)
  replace h := fun x => h (.inr x)
  rw [← d]
  cases op with
  | take l => simp only [update]; rw [lookup_none fun id m => h ⟨id, m⟩]; rfl
  | input bits u =>
    simp only [update]; split
    · exact absurd ⟨_, _, rfl⟩ h
    · rfl
  | layer ps k v u =>
    simp only [update]; split
    · rw [named_none (ps := Three.maskedOf ps) fun p x e => h ⟨p, (List.mem_filter.1 x).1, by rw [e]⟩]; rfl
    · rfl
  | settle ps k v =>
    simp only [update]; split
    · rw [named_none (ps := ordinary ps) fun p x e => h ⟨p, (List.mem_filter.1 x).1, by rw [e]⟩]; rfl
    · rfl
  | reshare q p ps s =>
    simp only [update]; split
    · funext k
      rw [ite_eq_right fun ⟨a, b, c⟩ => h ⟨_, c, by rw [a, b]⟩]; grind
    · rfl
  | _ => rfl
theorem update_plus {it} (h : ¬ op.Sets it) : (me.update op inbox).plus it = me.plus it := by
  rw [← me.drawn_plus op inbox fun x => h (.inl x)]
  cases op with
  | take l => simp only [update]; rw [lookup_none fun id m => h (.inr ⟨id, l, rfl, m⟩)]; rfl
  | _ => rfl
theorem update_pub {m} (h : ¬ Publishes op.products m) : (me.update op inbox).pub m = me.pub m := by
  cases op with
  | layer ps k v u =>
    simp only [update]
    rw [named_none (ps := Three.maskedOf ps) fun p x e => h ⟨p, (List.mem_filter.1 x).1, e, (List.mem_filter.1 x).2⟩]; rfl
  | _ => rfl
theorem update_tosses {q s} (h : ∀ p b, op ≠ .toss q p s b) : (me.update op inbox).tosses q s = me.tosses q s := by
  cases op with
  | toss q' p s' c => simp only [update]; rw [ite_eq_right fun ⟨a, b⟩ => h p c (by rw [a, b])]; rfl
  | _ => rfl

end Me

namespace Full
variable {G : Committee n} (F : Full G)

theorem state_raw (r i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl

theorem keep {α : Type} (f : Nat → α) {r r'} (l : r ≤ r') (h : ∀ s, r ≤ s → s < r' → f (s + 1) = f s) : f r' = f r := by
  induction l with
  | refl => rfl
  | step l ih => exact (h _ l (Nat.lt_succ_self _)).trans (ih fun s a b => h s a (Nat.lt_succ_of_lt b))

theorem share_keep {it r r'} (l : r ≤ r') (h : ∀ s, r ≤ s → s < r' → ¬ (F.op s).Writes it) (i) :
    (F.state r' i).share it = (F.state r i).share it := keep (fun r => (F.state r i).share it) l fun s a b => (F.me s i).update_share _ _ (h s a b)
theorem plus_keep {it r r'} (l : r ≤ r') (h : ∀ s, r ≤ s → s < r' → ¬ (F.op s).Sets it) (i) :
    (F.state r' i).plus it = (F.state r i).plus it := keep (fun r => (F.state r i).plus it) l fun s a b => (F.me s i).update_plus _ _ (h s a b)
theorem pub_keep {m r r'} (l : r ≤ r') (h : ∀ s, r ≤ s → s < r' → ¬ Publishes (F.op s).products m) (i) :
    (F.state r' i).pub m = (F.state r i).pub m := keep (fun r => (F.state r i).pub m) l fun s a b => (F.me s i).update_pub _ _ (h s a b)

variable {F} {C : Choice n} {P : Program} {D : Nat}
local notation "at'" => pos C.settings P.inputs

theorem Good.layer_place (h : F.Good C P D) {r p} (x : p ∈ (F.op r).products) :
    ∃ a ps b, F.branch C = a ++ .layer ps :: b ∧ r = at' a ∧ p ∈ ps ∧ F.op r = .layer ps (C.settings.king a) (C.settings.via a) (C.settings.supply a 0) := by
  generalize e : F.op r = op at x
  cases op <;> try exact (List.not_mem_nil x).elim
  obtain ⟨a, b, y, z, rfl, rfl, rfl⟩ := h.place e
  exact ⟨a, _, b, y, z, x, rfl⟩

theorem products_split (a b : List Instr) (i) : products (a ++ i :: b) = products a ++ (i.products ++ products b) := by simp [products]

theorem Good.names_ne (h : F.Good C P D) {a ps b p q} (e : F.branch C = a ++ .layer ps :: b) (x : p ∈ products a) (y : q ∈ ps) :
    p.name ≠ q.name := by
  have := h.wellFormed.names
  rw [e, products_split, List.map_append, List.nodup_append] at this
  exact this.2.2 _ (List.mem_map_of_mem x) _ (List.mem_map_of_mem (List.mem_append_left _ y))

theorem prefix_of_le {S : Settings n} {inputs} {a b a' b' : List Instr} {i k} (e : a ++ b = a' ++ i :: b') (l : pos S inputs a ≤ pos S inputs a' + k)
    (y : k < (S.ops inputs a' i).length) : ∃ c, a' = a ++ c := by
  rcases List.append_eq_append_iff.1 e with ⟨c, x, -⟩ | ⟨c, x, z⟩
  · exact ⟨c, x⟩
  · cases c with
    | nil => exact ⟨[], by simpa using x.symm⟩
    | cons j c => obtain ⟨rfl, -⟩ := List.cons.inj z; have := pos_lt S inputs a' i c; rw [← x] at this; omega

theorem nodup_slots (p : Plan) (s) : (p.slots s).Nodup := by
  have sq (l : List Nat) (h : l.Nodup) : (Three.square l).Nodup :=
    nodup_flatMap_of h (fun a => nodup_map_of_inj h fun _ _ e => (Prod.mk.inj e).2) (by grind)
  cases s with
  | zero => exact (sq _ List.nodup_range).filter _
  | succ j => exact (sq _ (List.nodup_range' ..)).filter _

theorem mem_needs {q : Nat} {p : Plan} {m it} : it ∈ needs q p m ↔ (∃ s k, m = 2 * s ∧ k < p.tossed s ∧ it = .toss q s k) ∨
    (∃ s slot, m = 2 * s + 1 ∧ slot ∈ p.slots s ∧ it = .reshared q s slot) ∨
    ∃ l, m = 2 * p.folds.length + 1 ∧ l < 2 * p.length ∧ it = .part q l := by
  unfold needs
  rcases Nat.mod_two_eq_zero_or_one m with x | x
  · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
    rw [ite_eq_left x, show 2 * s / 2 = s by omega]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, a, rfl⟩; exact .inl ⟨s, k, rfl, a, rfl⟩
    · rintro (⟨s', k, e, a, rfl⟩ | ⟨_, _, e, -⟩ | ⟨_, e, -⟩)
      · obtain rfl : s = s' := by omega
        exact ⟨k, a, rfl⟩
      all_goals omega
  · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
    rw [ite_eq_right (by omega), show (2 * s + 1) / 2 = s by omega]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨k, a, rfl⟩ | a)
      · exact .inr (.inl ⟨s, k, rfl, a, rfl⟩)
      · split at a
        · obtain ⟨l, b, rfl⟩ := List.mem_map.1 a
          exact .inr (.inr ⟨l, by omega, List.mem_range.1 b, rfl⟩)
        · cases a
    · rintro (⟨s', k, e, -⟩ | ⟨s', k, e, a, rfl⟩ | ⟨l, e, a, rfl⟩)
      · omega
      · obtain rfl : s = s' := by omega
        exact .inl ⟨k, a, rfl⟩
      · rw [ite_eq_left (by omega)]; exact .inr (List.mem_map_of_mem (List.mem_range.2 a))

theorem needs_role {q p m it} (h : it ∈ needs q p m) : it.isRole = true ∧ it.tag = some q := by
  rcases mem_needs.1 h with ⟨_, _, -, -, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
theorem needs_unique {q p m m' it} (h : it ∈ needs q p m) (h' : it ∈ needs q p m') : m = m' := by
  have := mem_needs.1 h; have := mem_needs.1 h'; grind
theorem nodup_needs (q) (p : Plan) (m) : (needs q p m).Nodup := by
  unfold needs; split
  · exact nodup_map_of_inj List.nodup_range (by grind)
  · refine List.nodup_append.2 ⟨nodup_map_of_inj (nodup_slots ..) (by grind), ?_, ?_⟩
    · split
      · exact nodup_map_of_inj List.nodup_range (by grind)
      · exact List.nodup_nil
    · split <;> simp only [List.mem_map] <;> grind
theorem mem_takenAt {S : Settings n} {a m it id} : (it, id) ∈ takenAt S a m ↔ it ∈ needs a.length (S.plan a) m ∧ id = S.taken a it := by
  simp only [takenAt, List.mem_map, Prod.mk.injEq]; grind
theorem nodup_takenAt (S : Settings n) (a m) : ((takenAt S a m).map (·.1)).Nodup := by
  simpa [takenAt, Function.comp_def] using nodup_needs ..

theorem mem_certDraw {c s extra e} : e ∈ certDraw c s extra ↔ e ∈ extra ∨ e = (.pad c, .big) ∨ ∃ k, k < s ∧ e = (.gamma c k, .big) := by
  simp only [certDraw, List.mem_append, List.mem_map, List.mem_cons, List.mem_range]; grind

theorem nodup_certDraw (c s) {extra : Items} (nd : (extra.map (·.1)).Nodup) (st : ∀ e ∈ extra, ∃ id, e.1 = .stock id) :
    ((certDraw c s extra).map (·.1)).Nodup := by
  have d : ((range s).map (Item.gamma c)).Nodup := nodup_map_of_inj List.nodup_range (by grind)
  simp only [certDraw, List.map_append, List.map_map, Function.comp_def, List.map_id']
  simp only [List.nodup_append, List.nodup_cons, nd, d, List.mem_cons, List.mem_map]
  grind

theorem unique_of_nodup {path : List (Op n)} {f : Op n → List Nat} (f0 : f (.take []) = []) (nd : (path.flatMap f).Nodup) {r s x}
    (a : x ∈ f (opAt path r)) (b : x ∈ f (opAt path s)) : r = s := by
  have lt {r} (a : x ∈ f (opAt path r)) : r < path.length := Nat.lt_of_not_le fun l => by rw [opAt_ge l, f0] at a; cases a
  have pw := List.pairwise_iff_getElem.1 (List.pairwise_flatMap.1 nd).2
  have g {r} (l : r < path.length) : opAt path r = path[r] := by simp [opAt, l]
  rw [g (lt a)] at a; rw [g (lt b)] at b
  rcases Nat.lt_trichotomy r s with c | c | c
  · exact absurd rfl (pw r s _ _ c x a x b)
  · exact c
  · exact absurd rfl (pw s r _ _ c x b x a)
theorem nodup_at {path : List (Op n)} {f : Op n → List Nat} (f0 : f (.take []) = []) (nd : (path.flatMap f).Nodup) (r) : (f (opAt path r)).Nodup := by
  by_cases l : r < path.length
  · exact (List.pairwise_flatMap.1 nd).1 _ (opAt_mem l)
  · rw [opAt_ge (by omega), f0]; exact List.nodup_nil

theorem mem_stocked {op : Op n} {id} : id ∈ op.stocked ↔ op.Draws (.stock id) := by
  simp only [Op.stocked, List.mem_filterMap, Op.Draws]
  constructor
  · rintro ⟨⟨it, A⟩, m, e⟩
    cases it <;> simp at e
    exact ⟨A, e ▸ m⟩
  · rintro ⟨A, m⟩; exact ⟨_, m, rfl⟩
theorem mem_taken {op : Op n} {id} : id ∈ op.taken ↔ ∃ it, op.Takes it id := by
  cases op <;> simp [Op.taken, Op.Takes]

/-- Where an item is drawn. -/
theorem Good.draws_place (h : F.Good C P D) {r it} (x : (F.op r).Draws it) : ∃ a i b m, F.branch C = a ++ i :: b ∧
    r = start C.settings P.inputs a m ∧
    ((∃ j, i = .coin j ∧ m = 0 ∧ it = .wire (.coin j)) ∨ (∃ y A, i = .mask y A ∧ m = 0 ∧ it = .wire (.mask y)) ∨
      (∃ ps p, i = .layer ps ∧ m = 0 ∧ p ∈ ps ∧ p.masked = false ∧ it = .wire (.result p.name)) ∨
      ∃ extra, Certifies C.settings P.inputs a i m extra ∧
        (it = .pad (a.length, m) ∨ (∃ k, k < C.settings.vars a m ∧ it = .gamma (a.length, m) k) ∨ ∃ id, it = .stock id ∧ (it, .big) ∈ extra)) := by
  obtain ⟨A, x⟩ := x
  generalize e : F.op r = op at x
  cases op <;> try exact (List.not_mem_nil x).elim
  case draw l u =>
    obtain ⟨a, i, b, m, y, z, -, w⟩ := h.place e
    refine ⟨a, i, b, m, y, z, ?_⟩
    rcases w with ⟨j, u, v, rfl⟩ | ⟨m, B, u, v, rfl⟩ | ⟨extra, c, rfl⟩
    · exact .inl ⟨j, u, v, by simpa using (show _ ∧ _ by simpa [Op.draws] using x).1⟩
    · exact .inr (.inl ⟨m, B, u, v, by simpa using (show _ ∧ _ by simpa [Op.draws] using x).1⟩)
    · refine .inr (.inr (.inr ⟨extra, c, ?_⟩))
      rcases mem_certDraw.1 x with x | x | ⟨k, l, x⟩
      · obtain ⟨id, -, w⟩ := c.stock x
        cases w; exact .inr (.inr ⟨id, rfl, x⟩)
      · cases x; exact .inl rfl
      · cases x; exact .inr (.inl ⟨k, l, rfl⟩)
  case layer ps k v u =>
    obtain ⟨a, b, y, z, -⟩ := h.place e
    obtain ⟨p, m, u⟩ := List.mem_map.1 x
    obtain ⟨m, o⟩ := List.mem_filter.1 m
    exact ⟨a, _, b, 0, y, z, .inr (.inr (.inl ⟨ps, p, rfl, rfl, m, by simpa using o, (Prod.mk.inj u).1.symm⟩))⟩

theorem Good.draws_wire (h : F.Good C P D) {r w} (x : (F.op r).Draws (.wire w)) : ∃ a i b, F.branch C = a ++ i :: b ∧ r = at' a ∧
    ((∃ j, i = .coin j ∧ w = .coin j) ∨ (∃ y A, i = .mask y A ∧ w = .mask y) ∨
      ∃ ps p, i = .layer ps ∧ p ∈ ps ∧ p.masked = false ∧ w = .result p.name) := by
  obtain ⟨a, i, b, m, e, z, ⟨j, u, rfl, v⟩ | ⟨y, A, u, rfl, v⟩ | ⟨ps, p, u, rfl, x', y, v⟩ | ⟨_, -, v | ⟨_, -, v⟩ | ⟨_, v, -⟩⟩⟩ := h.draws_place x <;> cases v
  · exact ⟨a, i, b, e, z, .inl ⟨j, u, rfl⟩⟩
  · exact ⟨a, i, b, e, z, .inr (.inl ⟨y, A, u, rfl⟩)⟩
  · exact ⟨a, i, b, e, z, .inr (.inr ⟨ps, p, u, x', y, rfl⟩)⟩

theorem Good.draws_role (h : F.Good C P D) {r it} (x : (F.op r).Draws it) : it.isRole = false := by
  obtain ⟨_, _, _, _, -, -, ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩ | ⟨_, -, rfl | ⟨_, -, rfl⟩ | ⟨_, rfl, -⟩⟩⟩ := h.draws_place x <;> rfl

/-- Where an item is taken from the stock. -/
theorem Good.takes_place (h : F.Good C P D) {r it id} (x : (F.op r).Takes it id) : ∃ a b m, F.branch C = a ++ .check :: b ∧
    m < last C.settings a ∧ r = takeAt C.settings P.inputs a m ∧ F.op r = .take (takenAt C.settings a m) ∧
    it ∈ needs a.length (C.settings.plan a) m ∧ id = C.settings.taken a it := by
  obtain ⟨l, e, x⟩ := x
  obtain ⟨a, b, m, y, z, w, rfl⟩ := h.place e fun y => by cases y; cases x
  exact ⟨a, b, m, y, z, w, e, mem_takenAt.1 x⟩
theorem Good.takes_at (h : F.Good C P D) {a b m it} (e : F.branch C = a ++ .check :: b) (l : m < last C.settings a)
    (x : it ∈ needs a.length (C.settings.plan a) m) : (F.op (takeAt C.settings P.inputs a m)).Takes it (C.settings.taken a it) :=
  ⟨_, (h.checkAt e).take m l, mem_takenAt.2 ⟨x, rfl⟩⟩
theorem Good.takes_role (h : F.Good C P D) {r it id} (x : (F.op r).Takes it id) : it.isRole = true := by
  obtain ⟨_, _, _, -, -, -, -, y, -⟩ := h.takes_place x; exact (needs_role y).1
theorem Good.take_nodup (h : F.Good C P D) {r l} (e : F.op r = .take l) : (l.map (·.1)).Nodup := by
  by_cases z : l = []
  · subst z; exact List.nodup_nil
  obtain ⟨a, b, m, -, -, -, rfl⟩ := h.place e fun y => by cases y; exact z rfl
  exact nodup_takenAt ..
/-- An item is taken once. -/
theorem Good.take_unique (h : F.Good C P D) {r s it id id'} (x : (F.op r).Takes it id) (y : (F.op s).Takes it id') : r = s ∧ id = id' := by
  obtain ⟨a, b, m, e, -, rfl, -, u, rfl⟩ := h.takes_place x
  obtain ⟨a', b', m', e', -, rfl, -, u', rfl⟩ := h.takes_place y
  obtain rfl := (split_unique (e.symm.trans e') (Option.some.inj ((needs_role u).2.symm.trans (needs_role u').2))).1
  rw [needs_unique u u']; exact ⟨rfl, rfl⟩
/-- What is taken was drawn and certified before. -/
theorem Good.taken_source (h : F.Good C P D) {r it id} (x : (F.op r).Takes it id) : ∃ a i b m extra, F.branch C = a ++ i :: b ∧
    Certifies C.settings P.inputs a i m extra ∧ (Item.stock id, Subfield.big) ∈ extra ∧ start C.settings P.inputs a m + 3 < r ∧
    (F.op (start C.settings P.inputs a m)).Draws (.stock id) := by
  obtain ⟨op, m, y⟩ := List.mem_flatMap.1 (h.fits.inStock r id (mem_taken.2 ⟨_, x⟩))
  obtain ⟨s, l, e⟩ := List.getElem_of_mem m
  have lt : s < r ∧ s < F.path.length := by simp at l; omega
  have d : (F.op s).Draws (.stock id) := by
    rw [show F.op s = op by simpa [Full.op, opAt, lt.2] using e]; exact mem_stocked.1 y
  obtain ⟨a, i, b, m, e', rfl, ⟨_, -, -, v⟩ | ⟨_, _, -, -, v⟩ | ⟨_, _, -, -, -, -, v⟩ | ⟨extra, c, v | ⟨_, -, v⟩ | ⟨_, v, w⟩⟩⟩ := h.draws_place d <;>
    try cases v
  refine ⟨a, i, b, m, extra, e', c, w, ?_, d⟩
  have k := h.certAt e' c
  obtain ⟨l, z, -⟩ := x
  have ne {t op} (u : opAt F.path t = op) (v : ∀ l, op ≠ .take l) : r ≠ t := fun w => v l (by rw [← u, ← w]; exact z)
  have := ne k.compare nofun; have := ne k.gamma nofun; have := ne k.certify nofun
  omega

theorem Good.layer_nodup' (h : F.Good C P D) {a ps b} (e : F.branch C = a ++ .layer ps :: b) : (ps.map (·.name)).Nodup := by
  have := h.wellFormed.names
  rw [e, products_split, List.map_append, List.map_append] at this
  exact (List.nodup_append.1 (List.nodup_append.1 this).2.1).1

theorem Good.draws_nodup (h : F.Good C P D) (r) : ((F.op r).draws.map (·.1)).Nodup := by
  generalize e : F.op r = op
  cases op <;> try exact List.nodup_nil
  case draw l u =>
    have nd := nodup_at (f := Op.stocked) rfl h.fits.stocked r
    rw [show opAt F.path r = _ from e] at nd
    obtain ⟨a, i, b, m, -, -, -, w⟩ := h.place e
    rcases w with ⟨j, u, -, rfl⟩ | ⟨m, B, u, -, rfl⟩ | ⟨extra, c, rfl⟩
    · simp [Op.draws]
    · simp [Op.draws]
    refine nodup_certDraw _ _ ?_ fun e x => by obtain ⟨id, -, rfl⟩ := c.stock x; exact ⟨id, rfl⟩
    rcases c with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · simp only [Op.stocked, Op.draws, certDraw, List.filterMap_append, stocked, List.filterMap_map, Function.comp_def, List.filterMap_some] at nd
      simpa [stocked, Function.comp_def] using nodup_map_of_inj (f := Item.stock) (List.nodup_append.1 nd).1 (by grind)
    · exact List.nodup_nil
  case layer ps k v u =>
    obtain ⟨a, b, y, -⟩ := h.place e
    have := (List.filter_sublist (p := fun p : Product => !p.masked).map (·.name)).nodup (h.layer_nodup' y)
    have := nodup_map_of_inj (f := fun m => Item.wire (.result m)) this (by grind)
    simpa [Op.draws, results, ordinary, Function.comp_def] using this
theorem Good.layer_nodup (h : F.Good C P D) (r) : ((F.op r).products.map (·.name)).Nodup := by
  generalize e : F.op r = op
  cases op <;> try exact List.nodup_nil
  obtain ⟨a, b, y, -⟩ := h.place e
  exact h.layer_nodup' y
theorem Good.drawn_unique (h : F.Good C P D) {r s it} (x : (F.op r).Draws it) (y : (F.op s).Draws it) : r = s := by
  cases it with
  | stock id => exact unique_of_nodup rfl h.fits.stocked (mem_stocked.2 x) (mem_stocked.2 y)
  | wire w =>
    obtain ⟨a, i, b, e, rfl, u⟩ := h.draws_wire x
    obtain ⟨a', i', b', e', rfl, u'⟩ := h.draws_wire y
    have key {a i b a' i' c} (e : F.branch C = a ++ i :: b) (e' : F.branch C = a' ++ i' :: c) (l : ∃ c, a' = a ++ i :: c)
        (u : (∃ j, i = .coin j ∧ w = .coin j) ∨ (∃ y A, i = .mask y A ∧ w = .mask y) ∨
          ∃ ps p, i = .layer ps ∧ p ∈ ps ∧ p.masked = false ∧ w = .result p.name)
        (u' : (∃ j, i' = .coin j ∧ w = .coin j) ∨ (∃ y A, i' = .mask y A ∧ w = .mask y) ∨
          ∃ ps p, i' = .layer ps ∧ p ∈ ps ∧ p.masked = false ∧ w = .result p.name) : False := by
      obtain ⟨d, rfl⟩ := l
      have al := h.wellFormed.allowed _ _ _ e'
      rcases u with ⟨j, rfl, rfl⟩ | ⟨m, A, rfl, rfl⟩ | ⟨ps, p, rfl, m, -, rfl⟩ <;>
        rcases u' with ⟨j', rfl, z⟩ | ⟨m', A', rfl, z⟩ | ⟨ps', p', rfl, m', -, z⟩ <;> try (cases z; done)
      · cases z; exact al.2 (by simp [Defined])
      · cases z; exact al ⟨A, by simp⟩
      · exact h.names_ne e' (p := p) (by rw [products_split]; simp [Instr.products, m]) m' (by injection z)
    rcases split_cases (e.symm.trans e') with ⟨rfl, -⟩ | ⟨c, z, -⟩ | ⟨c, z, -⟩
    · rfl
    · exact (key e e' ⟨c, z⟩ u u').elim
    · exact (key e' e ⟨c, z⟩ u' u).elim
  | pad c | gamma c k =>
    obtain ⟨a, i, b, m, e, rfl, ⟨_, -, -, v⟩ | ⟨_, _, -, -, v⟩ | ⟨_, _, -, -, -, -, v⟩ | ⟨_, -, v | ⟨_, -, v⟩ | ⟨_, v, -⟩⟩⟩ := h.draws_place x <;>
      cases v
    obtain ⟨a', i', b', m', e', rfl, ⟨_, -, -, v⟩ | ⟨_, _, -, -, v⟩ | ⟨_, _, -, -, -, -, v⟩ | ⟨_, -, v | ⟨_, -, v⟩ | ⟨_, v, -⟩⟩⟩ := h.draws_place y <;>
      try (cases v; done)
    have : a.length = a'.length ∧ m = m' := by grind
    rw [(split_unique (e.symm.trans e') this.1).1, this.2]
  | _ => cases h.draws_role x
/-- A product belongs to one layer. -/
theorem Good.product_unique (h : F.Good C P D) {r s p q} (x : p ∈ (F.op r).products) (y : q ∈ (F.op s).products) (e : p.name = q.name) :
    r = s ∧ p = q := by
  obtain ⟨a, ps, b, u, rfl, m, -⟩ := h.layer_place x
  obtain ⟨a', ps', b', u', rfl, m', -⟩ := h.layer_place y
  rcases split_cases (u.symm.trans u') with ⟨rfl, z, -⟩ | ⟨c, rfl, -⟩ | ⟨c, rfl, -⟩
  · cases z
    refine ⟨rfl, ?_⟩
    have nd := h.layer_nodup' u
    clear u u' x y
    induction ps with
    | nil => cases m
    | cons t ps ih => simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at nd m m'; grind
  · exact absurd e (h.names_ne u' (by rw [products_split]; simp [Instr.products, m]) m')
  · exact absurd e.symm (h.names_ne u (by rw [products_split]; simp [Instr.products, m']) m)
theorem Good.products_mem (h : F.Good C P D) {r p} (x : p ∈ (F.op r).products) : p ∈ products (F.branch C) := by
  obtain ⟨a, ps, b, u, -, m, -⟩ := h.layer_place x
  rw [u, products_split]; simp [Instr.products, m]
theorem Good.layer_of (h : F.Good C P D) {a b p} (e : F.branch C = a ++ b) (x : p ∈ products a) :
    ∃ r ps k v u, F.op r = .layer ps k v u ∧ F.op (r + 1) = .settle ps k v ∧ p ∈ ps ∧ r + 1 < at' a := by
  obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 x
  obtain ⟨c, d, rfl⟩ := List.append_of_mem hi
  cases i <;> try exact (List.not_mem_nil m).elim
  rename_i ps
  have e' : F.branch C = c ++ .layer ps :: (d ++ b) := by simp [e]
  have := pos_lt C.settings P.inputs c (.layer ps) d
  exact ⟨at' c, ps, _, _, _, h.op_pos e' (k := 0) (Nat.succ_pos 1), h.op_pos e' (k := 1) (Nat.lt_succ_self 1), m,
    by simp only [Settings.ops, List.length_cons, List.length_nil] at this; omega⟩

/-- Only a draw writes γ, e₀ and the stock, and only its take and its reshare write a random value of a check. -/
theorem Good.writes_cases (h : F.Good C P D) {r it} (w : (F.op r).Writes it) (t : ∀ x, it ≠ .wire x) :
    (it.isRole = false ∧ (F.op r).Draws it) ∨ (∃ id, (F.op r).Takes it id) ∨
      ∃ q p ps s slot, F.op r = .reshare q p ps s ∧ slot ∈ p.slots s ∧ it = .reshared q s slot := by
  rcases w with w | w
  · exact .inl ⟨h.draws_role w, w⟩
  · generalize e : F.op r = op at w
    cases op <;> simp only at w
    case input => obtain ⟨_, _, rfl⟩ := w; exact absurd rfl (t _)
    case layer => obtain ⟨_, _, rfl⟩ := w; exact absurd rfl (t _)
    case settle => obtain ⟨_, _, rfl⟩ := w; exact absurd rfl (t _)
    case take l => obtain ⟨id, w⟩ := w; exact .inr (.inl ⟨id, l, rfl, w⟩)
    obtain ⟨slot, m, rfl⟩ := w
    exact .inr (.inr ⟨_, _, _, _, slot, rfl, m, rfl⟩)

theorem Good.not_takes_wire (h : F.Good C P D) {r l w id} (e : F.op r = .take l) : (Item.wire w, id) ∉ l := fun m => by
  cases h.takes_role ⟨l, e, m⟩

/-- A wire that is made is not written again. -/
theorem Good.not_writes (h : F.Good C P D) {a b w r} (e : F.branch C = a ++ b) (m : Made P.inputs a w) (l : at' a ≤ r) :
    ¬ (F.op r).Writes (.wire w) := by
  have res {a' ps b' k} {p : Product} (e' : F.branch C = a' ++ .layer ps :: b') (x : p ∈ ps) (z : r = at' a' + k) (y : k < 2)
      (u : w = .result p.name) : False := by
    obtain ⟨c, rfl⟩ := prefix_of_le (e.symm.trans e') (z ▸ l) y
    subst u
    have sub {q} (m : q ∈ products a) : q ∈ products (a ++ c) := by simp only [products, List.flatMap_append] at m ⊢; simp [m]
    rcases m with ⟨q, m, u, -⟩ | ⟨q, m, u⟩
    · exact h.names_ne e' (sub m) x u
    · exact h.names_ne e' (sub m) x (by injection u with u; exact u.symm)
  have def' {c} (n : ∀ m, w ≠ .result m) : Defined P.inputs (a ++ c) w :=
    Three.Val.defined_mono (m.resolve_right fun ⟨p, _, u⟩ => n _ u)
  rintro (x | x)
  · obtain ⟨a', i, b', e', z, u⟩ := h.draws_wire x
    obtain ⟨c, rfl⟩ := prefix_of_le (k := 0) (e.symm.trans e') (z ▸ l) (ops_pos ..)
    have al := h.wellFormed.allowed _ _ _ e'
    rcases u with ⟨j, rfl, u⟩ | ⟨_, _, rfl, u⟩ | ⟨ps, p, rfl, x, -, u⟩
    · cases u; exact al.2 (def' nofun)
    · cases u; exact al (def' nofun)
    · exact res e' x (k := 0) z (by omega) u
  · generalize e' : F.op r = op at x
    cases op <;> simp only at x
    case input => have := (h.place e').1; have := pos_pos C.settings P.inputs a; omega
    case layer => obtain ⟨p, x, u⟩ := x; obtain ⟨a', b', y, z, -⟩ := h.place e'; exact res y x (k := 0) z (by omega) (by injection u)
    case settle => obtain ⟨p, x, u⟩ := x; obtain ⟨a', b', y, z, -⟩ := h.place e'; exact res y x (k := 1) z (by omega) (by injection u)
    case take => obtain ⟨_, u⟩ := x; exact h.not_takes_wire e' u
    obtain ⟨_, _, u⟩ := x; cases u

theorem Good.wire_stable (h : F.Good C P D) {a b w r} (e : F.branch C = a ++ b) (m : Made P.inputs a w) (l : at' a ≤ r) (i) :
    (F.state r i).share (.wire w) = (F.state (at' a) i).share (.wire w) := F.share_keep l (fun _ x _ => h.not_writes e m x) i
theorem Good.pub_stable (h : F.Good C P D) {a b m r} (e : F.branch C = a ++ b) (x : Publishes (products a) m) (l : at' a ≤ r) (i) :
    (F.state r i).pub m = (F.state (at' a) i).pub m := F.pub_keep l (fun s y _ ⟨p, mp, u, _⟩ => by
    obtain ⟨q, mq, v, -⟩ := x
    obtain ⟨t, ps, k, w, _, z, -, mq', lt⟩ := h.layer_of e mq
    have := (h.product_unique (r := t) (s := s) (by rw [z]; exact mq') mp (v.trans u.symm)).1
    omega) i
theorem Good.get_stable (h : F.Good C P D) {a b r} {l : Lin} (e : F.branch C = a ++ b) (x : l.Available P.inputs a) (y : at' a ≤ r) (i) :
    (F.me r i).get l = (F.me (at' a) i).get l := by
  funext p
  simp only [Me.get]
  rw [x.2 ⟨fun w => (F.me r i).share (.wire w) p, (F.me r i).pub⟩ ⟨fun w => (F.me (at' a) i).share (.wire w) p, (F.me (at' a) i).pub⟩
      (fun w d => congrFun (h.wire_stable e (.inl d) y i) p) (fun m d => h.pub_stable e d y i),
    x.2 ⟨fun _ => 0, (F.me r i).pub⟩ ⟨fun _ => 0, (F.me (at' a) i).pub⟩ (fun _ _ => rfl) (fun m d => h.pub_stable e d y i)]
  rfl

/-- A check or an opening changes no wire and no published value. -/
theorem Good.quiet_instr (h : F.Good C P D) {a i b k} (e : F.branch C = a ++ i :: b) (x : i = .check ∨ i.isOpening = true)
    (l : k ≤ (C.settings.ops P.inputs a i).length) (j) :
    (∀ w, (F.state (at' a + k) j).share (.wire w) = (F.state (at' a) j).share (.wire w)) ∧ (F.state (at' a + k) j).pub = (F.state (at' a) j).pub := by
  have same {s a' i' b' k'} (y : at' a ≤ s) (z : s < at' a + k) (e' : F.branch C = a' ++ i' :: b') (u : s = at' a' + k')
      (v : k' < (C.settings.ops P.inputs a' i').length) : i = i' :=
    (pos_unique C.settings P.inputs (k := s - at' a) (e.symm.trans e') (by omega) v (by omega)).2.1
  have no {i' : Instr} (e : i = i') (c : i' ≠ .check) (o : i'.isOpening = false) : False := by
    subst e; rcases x with x | x
    · exact c x
    · rw [x] at o; cases o
  refine ⟨fun w => F.share_keep (Nat.le_add_right ..) (fun s y z => ?_) j,
    funext fun m => F.pub_keep (Nat.le_add_right ..) (fun s y z ⟨p, mp, _⟩ => ?_) j⟩
  · rintro (d | d)
    · obtain ⟨a', i', b', e', u, v⟩ := h.draws_wire d
      have := same (k' := 0) y z e' u (ops_pos ..)
      rcases v with ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
      iterate 3 exact no this nofun rfl
    · generalize e' : F.op s = op at d
      cases op <;> simp only at d
      case input => have := (h.place e').1; have := pos_pos C.settings P.inputs a; omega
      case layer => obtain ⟨a', b', v, u, -⟩ := h.place e'; exact no (same (k' := 0) y z v u (ops_pos ..)) nofun rfl
      case settle => obtain ⟨a', b', v, u, -⟩ := h.place e'; exact no (same (k' := 1) y z v u (Nat.lt_succ_self 1)) nofun rfl
      case take => obtain ⟨_, u⟩ := d; exact h.not_takes_wire e' u
      obtain ⟨_, _, u⟩ := d; cases u
  · obtain ⟨a', ps, b', v, u, -⟩ := h.layer_place mp
    exact no (same (k' := 0) y z v u (ops_pos ..)) nofun rfl

/-- A mask, coin or input keeps the share that it gets when it is drawn. -/
theorem Good.drawn_wire (h : F.Good C P D) {l v r r' w} (e : F.op r = .draw l v) (x : (F.op r).Draws (.wire w)) (y : r < r') (i) :
    (F.state r' i).share (.wire w) = (F.state (r + 1) i).share (.wire w) := by
  obtain ⟨a, j, b, e', rfl, u⟩ := h.draws_wire x
  have e'' : F.branch C = (a ++ [j]) ++ b := by simp [e']
  rcases u with ⟨k, rfl, u⟩ | ⟨m, A, rfl, u⟩ | ⟨ps, p, rfl, -⟩
  · cases u
    have := h.wire_stable e'' (.inl (show Defined _ _ (.coin k) by simp [Defined])) (r := r') (by rw [pos_snoc]; exact y) i
    rwa [pos_snoc] at this
  · cases u
    have := h.wire_stable e'' (.inl (show Defined _ _ (.mask m) from ⟨A, by simp⟩)) (r := r') (by rw [pos_snoc]; exact y) i
    rwa [pos_snoc] at this
  · have := h.op_pos e' (k := 0) (ops_pos ..)
    rw [Nat.add_zero, e] at this; cases this
theorem Good.input_stable (h : F.Good C P D) {r} (y : 0 < r) (a b i) :
    (F.state r i).share (.wire (.input a b)) = (F.state 1 i).share (.wire (.input a b)) := by
  refine F.share_keep y (fun s z _ => ?_) i
  rintro (d | d)
  · obtain ⟨_, _, _, -, -, ⟨_, -, u⟩ | ⟨_, _, -, u⟩ | ⟨_, _, -, -, -, u⟩⟩ := h.draws_wire d <;> cases u
  · generalize e' : F.op s = op at d
    cases op <;> simp only at d
    case input => have := (h.place e').1; omega
    case take => obtain ⟨_, u⟩ := d; exact h.not_takes_wire e' u
    all_goals obtain ⟨_, _, u⟩ := d; cases u

/-- γ, e₀ and the stock keep the shares with which they are drawn, and are zero before. -/
theorem Good.drawn_stable (h : F.Good C P D) {r r' it} (x : (F.op r).Draws it) (t : ∀ w, it ≠ .wire w) (l : r < r') (i) :
    (F.state r' i).share it = (F.state (r + 1) i).share it := F.share_keep l (fun s y _ w => by
  have role := h.draws_role x
  rcases h.writes_cases w t with ⟨-, d⟩ | ⟨_, d⟩ | ⟨_, _, _, _, _, -, -, rfl⟩
  · have := h.drawn_unique x d; omega
  · rw [h.takes_role d] at role; cases role
  · cases role) i
theorem Good.plus_stable (h : F.Good C P D) {r r' it} (x : (F.op r).Draws it) (l : r < r') (i) :
    (F.state r' i).plus it = (F.state (r + 1) i).plus it := F.plus_keep l (fun s y _ d => by
  rcases d with d | ⟨_, d⟩
  · have := h.drawn_unique x d; omega
  · have := h.draws_role x; rw [h.takes_role d] at this; cases this) i

/-- A reshared value is taken in the step before its reshare. -/
theorem Good.reshare_takes (h : F.Good C P D) {r q p ps s slot} (e : F.op r = .reshare q p ps s) (m : slot ∈ p.slots s) :
    ∃ t id, r = t + 1 ∧ (F.op t).Takes (.reshared q s slot) id := by
  obtain ⟨a, b, y, rfl, rfl, rfl, -, l⟩ := h.place e
  exact ⟨_, _, main_odd _ _ _ (by omega), h.takes_at y (by unfold last; omega) (mem_needs.2 (.inr (.inl ⟨s, slot, rfl, m, rfl⟩)))⟩
theorem Good.writes_role (h : F.Good C P D) {r t it id} (x : (F.op t).Takes it id) (w : (F.op r).Writes it) :
    r = t ∨ (r = t + 1 ∧ ∃ q s slot, it = .reshared q s slot) := by
  have role := h.takes_role x
  rcases h.writes_cases w (fun _ e => by subst e; cases role) with ⟨d, -⟩ | ⟨_, d⟩ | ⟨_, _, _, _, _, e, m, rfl⟩
  · rw [role] at d; cases d
  · exact .inl (h.take_unique d x).1
  · obtain ⟨t', _, rfl, d⟩ := h.reshare_takes e m
    exact .inr ⟨by rw [(h.take_unique d x).1], _, _, _, rfl⟩
theorem Good.taken_share (h : F.Good C P D) {t it id} (x : (F.op t).Takes it id) (i) :
    (F.state (t + 1) i).share it = (F.state t i).share (.stock id) ∧ (F.state (t + 1) i).plus it = (F.state t i).plus (.stock id) := by
  obtain ⟨l, e, m⟩ := x
  rw [state_raw, e]
  simp only [Me.update, lookup_of_mem (h.take_nodup e) m]
  exact ⟨rfl, rfl⟩
/-- Tosses and parts keep their shares. -/
theorem Good.taken_stable (h : F.Good C P D) {t r it id} (x : (F.op t).Takes it id) (l : t < r)
    (y : ∀ q s slot, it = .reshared q s slot → r = t + 1) (i) : (F.state r i).share it = (F.state (t + 1) i).share it :=
  F.share_keep l (fun s a b w => by
    rcases h.writes_role x w with z | ⟨z, _, _, _, u⟩
    · omega
    · have := y _ _ _ u; omega) i
theorem Good.reshared_stable (h : F.Good C P D) {t r it id} (x : (F.op t).Takes it id) (l : t + 1 < r) (i) :
    (F.state r i).share it = (F.state (t + 2) i).share it := F.share_keep l (fun s a b w => by have := h.writes_role x w; omega) i
theorem Good.taken_plus (h : F.Good C P D) {t r it id} (x : (F.op t).Takes it id) (l : t < r) (i) :
    (F.state r i).plus it = (F.state (t + 1) i).plus it := F.plus_keep l (fun s y _ d => by
  rcases d with d | ⟨_, d⟩
  · have := h.draws_role d; rw [h.takes_role x] at this; cases this
  · have := (h.take_unique x d).1; omega) i
theorem Good.untaken (h : F.Good C P D) {r it} (role : it.isRole = true) (x : ∀ s id, s < r → ¬ (F.op s).Takes it id) (i) :
    (F.state r i).share it = (fun _ => 0) ∧ (F.state r i).plus it = 0 := by
  have no (s) (y : s < r) : ¬ (F.op s).Writes it := fun w => by
    rcases h.writes_cases w (fun _ e => by subst e; cases role) with ⟨d, -⟩ | ⟨_, d⟩ | ⟨_, _, _, _, _, e, m, rfl⟩
    · rw [role] at d; cases d
    · exact x s _ y d
    · obtain ⟨t, _, rfl, d⟩ := h.reshare_takes e m
      exact x t _ (by omega) d
  exact ⟨F.share_keep (Nat.zero_le r) (fun s _ y => no s y) i, F.plus_keep (Nat.zero_le r) (fun s _ y d => no s y d.writes) i⟩

theorem Good.toss_unique (h : F.Good C P D) {r r' q p p' s c c'} (x : F.op r = .toss q p s c) (y : F.op r' = .toss q p' s c') : r = r' := by
  obtain ⟨a, b, e, rfl, l, -⟩ := h.place x
  obtain ⟨a', b', e', rfl, l', -⟩ := h.place y
  rw [(split_unique (e.symm.trans e') (l.symm.trans l')).1]
theorem Good.tosses_stable (h : F.Good C P D) {r r' q p s c} (x : F.op r = .toss q p s c) (l : r < r') (i) :
    (F.state r' i).tosses q s = (F.state (r + 1) i).tosses q s := keep (fun r => (F.state r i).tosses q s) l fun t y _ =>
    (F.me t i).update_tosses _ _ fun _ _ z => by have := h.toss_unique x z; omega

theorem Good.verify_place (h : F.Good C P D) {r q p ps c} (e : (F.op r).core = .verify q p ps c) : ∃ a b, F.branch C = a ++ .check :: b ∧
    q = a.length ∧ p = C.settings.plan a ∧ ps = unchecked a ∧ start C.settings P.inputs a (last C.settings a) < r ∧
    r ≤ verifyAt C.settings P.inputs a ∧ (F.op r = .verify q p ps c ∨ F.op r = .spread (.verify q p ps c)) := by
  generalize x : F.op r = op at e
  cases op <;> simp only [Op.core] at e <;> try (cases e; done)
  · subst e
    obtain ⟨a, i, b, y, ⟨_, -, -, -, -, z⟩ | ⟨rfl, w, rfl, z⟩ | ⟨_, -, -, -, z⟩⟩ := h.place x <;> cases z
    exact ⟨a, b, y, rfl, rfl, rfl, by omega, by unfold verifyAt; omega, .inr rfl⟩
  · cases e
    obtain ⟨a, b, y, rfl, rfl, rfl, rfl, -⟩ := h.place x
    exact ⟨a, b, y, rfl, rfl, rfl, by unfold verifyAt; omega, Nat.le_refl _, .inl rfl⟩

/-- What a reshare reads does not change after it. -/
theorem Good.reshare_reads (h : F.Good C P D) {u r q p ps k} (e : F.op u = .reshare q p ps k) (l : u ≤ r) (i) :
    (∀ t, t ≤ k → (F.state r i).tosses q t = (F.state u i).tosses q t) ∧
    (k = p.folds.length → ∀ x, (F.state r i).share (.part q x) = (F.state u i).share (.part q x)) ∧
    ∀ slot ∈ p.slots k, (F.state r i).plus (.reshared q k slot) = (F.state u i).plus (.reshared q k slot) := by
  obtain ⟨a, b, y, z, rfl, rfl, -, w⟩ := h.place e
  refine ⟨fun t x => ?_, fun x j => ?_, fun slot m => ?_⟩
  · have c := (h.checkAt y).toss t (by omega)
    have := main_lt_start C.settings P.inputs a (show 2 * t < 2 * k + 1 by omega)
    have := start_le_take C.settings P.inputs a (2 * k + 1)
    have := take_lt_main C.settings P.inputs a (2 * k + 1)
    rw [h.tosses_stable c (by omega), h.tosses_stable (r' := u) c (by omega)]
  · by_cases m : j < 2 * (C.settings.plan a).length
    · have c := h.takes_at y (m := 2 * k + 1) (by unfold last; omega) (mem_needs.2 (.inr (.inr ⟨j, by omega, m, rfl⟩)))
      have := take_lt_main C.settings P.inputs a (2 * k + 1)
      rw [h.taken_stable c (by omega) nofun, h.taken_stable (r := u) c (by omega) nofun]
    · have no (s id) : ¬ (F.op s).Takes (.part a.length j) id := fun d => by
        obtain ⟨a', b', _, y', -, -, -, v, -⟩ := h.takes_place d
        obtain rfl := (split_unique (y.symm.trans y') (Option.some.inj (needs_role v).2)).1
        have := mem_needs.1 v; grind
      rw [(h.untaken rfl (fun s id _ => no s id) i).1, (h.untaken rfl (fun s id _ => no s id) i).1]
  · obtain ⟨t, id, rfl, c⟩ := h.reshare_takes e m
    exact h.taken_plus c l i
theorem tosses_zero (F : Full G) {r q s} (x : ∀ t p c, t < r → F.op t ≠ .toss q p s c) (i) : (F.state r i).tosses q s = fun _ => 0 := keep (fun r => (F.state r i).tosses q s) (Nat.zero_le r) fun t _ y => (F.me t i).update_tosses _ _ fun p c => x t p c y

end Full
end Faest.Shamir
