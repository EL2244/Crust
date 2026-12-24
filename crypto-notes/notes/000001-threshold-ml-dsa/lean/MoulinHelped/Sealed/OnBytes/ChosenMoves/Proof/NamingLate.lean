import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.NamingBase
/-! # Names: world false is the late game

Private cells under numbers stand for the cells under identifiers and draws. With unequal names a call meets one released name at most. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Naming
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ} {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Two tables along a one-to-one relation -/
structure Paired (P : Z → Z' → Prop) (T : Tab V) (T' : Tab V') : Prop where
  both : ∀ z z', P z z' → HEq (T z) (T' z')
  left : ∀ z, (∀ z', ¬ P z z') → T z = none
  right : ∀ z', (∀ z, ¬ P z z') → T' z' = none
structure Once (V : Z → Type) (V' : Z' → Type) (P : Z → Z' → Prop) : Prop where
  (left : ∀ z a b, P z a → P z b → a = b) (right : ∀ a b z', P a z' → P b z' → a = b) (type : ∀ z z', P z z' → V z = V' z')
variable {P P' : Z → Z' → Prop} {T : Tab V} {T' : Tab V'}
theorem heq_none {A B : Type} (e : A = B) : HEq (none : Option A) (none : Option B) := by subst e; rfl
theorem heq_some {A B : Type} (e : A = B) (a : A) : HEq (some a) (some (cast e a)) := by subst e; rfl
theorem eq_cast {A B : Type} (e : A = B) {a : Option A} {b : Option B} (h : HEq a b) : b = a.map (cast e) := by
  subst e; cases h; cases a <;> rfl
theorem Paired.grow (h : Paired P T T') (sub : ∀ z z', P z z' → P' z z') (o : Once V V' P') : Paired P' T T' := by
  refine ⟨fun z z' p => ?_, fun z n => h.left z fun z' p => n z' (sub _ _ p), fun z' n => h.right z' fun z p => n z (sub _ _ p)⟩
  by_cases old : P z z'
  · exact h.both z z' old
  rw [h.left z fun w q => old (o.left z _ _ (sub _ _ q) p ▸ q), h.right z' fun w q => old (o.right _ _ z' (sub _ _ q) p ▸ q)]
  exact heq_none (o.type _ _ p)
theorem Paired.put (h : Paired P T T') (o : Once V V' P) {z z'} (p : P z z') (v : V z) :
    Paired P (update T z (some v)) (update T' z' (some (cast (o.type _ _ p) v))) := by
  refine ⟨fun w w' q => ?_, fun w n => ?_, fun w' n => ?_⟩
  · by_cases e : w = z
    · subst e; obtain rfl := o.left _ _ _ p q; rw [update_self, update_self]; exact heq_some _ v
    · rw [update_of_ne e, update_of_ne fun u : w' = z' => e (o.right _ _ _ q (u ▸ p))]; exact h.both _ _ q
  · rw [update_of_ne fun u : w = z => n z' (u ▸ p)]; exact h.left w n
  · rw [update_of_ne fun u : w' = z' => n z (u ▸ p)]; exact h.right w' n
theorem Paired.cell (h : Paired P T T') (o : Once V V' P) {μ : (z : Z) → PMF (V z)} {μ' : (z : Z') → PMF (V' z)} {z z'} (p : P z z')
    (law : (μ z).map (cast (o.type _ _ p)) = μ' z') {F : V z → Tab V → ℝ≥0∞} {F' : V' z' → Tab V' → ℝ≥0∞}
    (u : ∀ v T T', Paired P T T' → F v T ≤ F' (cast (o.type _ _ p) v) T') : Key.cell μ z T F ≤ Key.cell μ' z' T' F' := by
  unfold Key.cell
  rw [eq_cast (o.type _ _ p) (h.both _ _ p)]
  cases T z with
  | some v => exact u v T T' h
  | none =>
    show avg _ _ ≤ avg _ _
    rw [← law, Key.avg_map]
    exact Key.avg_mono _ fun v => u v _ _ (h.put o p v)

/-! ## Numbers -/
theorem num_get {l : List β} {x : β} {k : Fin M} (h : num M l x = some k) : l[k.1]? = some x := by
  unfold num at h; split at h
  · next u => cases h; exact List.getElem?_idxOf u.1
  · cases h
theorem get_inj {l : List β} (nd : l.Nodup) {x : β} {k k' : Fin M} (h : l[k.1]? = some x) (h' : l[k'.1]? = some x) : k = k' :=
  Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 nd).1 (h.trans h'.symm))
theorem num_of_get {l : List β} (nd : l.Nodup) {x : β} {k : Fin M} (h : l[k.1]? = some x) : num M l x = some k := by
  have m : x ∈ l := List.mem_of_getElem? h
  have e : l.idxOf x = k.1 := (List.getElem?_inj (List.idxOf_lt_length_of_mem m) nd).1 ((List.getElem?_idxOf m).trans h.symm)
  unfold num; rw [dif_pos ⟨m, e ▸ k.2⟩]; exact congrArg _ (Fin.ext e)
theorem enter_get {l : List β} {x y : β} {k : ℕ} (h : l[k]? = some y) : (enter M l x)[k]? = some y := by
  unfold enter; split
  · exact h
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem enter_nodup {l : List β} (nd : l.Nodup) (x : β) : (enter M l x).Nodup := by
  unfold enter; split
  · exact nd
  · next u => exact List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun a m b m' e => u (.inl (List.mem_singleton.1 m' ▸ e ▸ m))⟩
theorem mem_enter {l : List β} {x y : β} (h : y ∈ enter M l x) : y ∈ l ∨ y = x := by
  unfold enter at h; split at h
  · exact .inl h
  · simpa using h
theorem lookup_mem {l : List (α × β)} {x : α} {y : β} (h : l.lookup x = some y) : (x, y) ∈ l := by
  induction l with
  | nil => cases h
  | cons z l ih =>
    obtain ⟨a, b⟩ := z
    by_cases e : x = a
    · subst e; simp at h; subst h; exact .head _
    · rw [List.lookup_cons, beq_false_of_ne e] at h; exact .tail _ (ih h)
theorem lookup_none {l : List (α × β)} {x : α} (h : l.lookup x = none) (y : β) : (x, y) ∉ l := fun m => by
  induction l with
  | nil => cases m
  | cons z l ih =>
    obtain ⟨a, b⟩ := z
    by_cases e : x = a
    · subst e; simp at h
    · rw [List.lookup_cons, beq_false_of_ne e] at h
      exact ih h ((List.mem_cons.1 m).resolve_left fun u => e (Prod.mk.inj u).1)

/-! ## The cells that stand for each other -/
def Owned : Cell G → Prop | .streams _ a b => Shut (pairOf a b) | .bindKey .. | .bindSeed .. | .dither .. => True | _ => False
inductive Mate (G : Setup) (M : ℕ)
  | ora (z : Ora) | other (c : Cell G) | streams (k : Fin M) (rid : Dig) (a b : Party G) | bindKey (k : Fin M) (o rid : Dig) (p : Party G × Party G)
  | bindSeed (k : Fin M) (x : Sown G) (n : Dig) (c : Fin 64) | dither (k : Fin M) (x : Sown G) (rid salt : Dig) (c : Fin 64)
def Mate.left : Mate G M → (Cell G ⊕ Ora) ⊕ Handle G M × Rest G
  | ora z => .inl (.inr z) | other c => .inl (.inl c) | streams k _ a b => .inr (.inl (k, pairOf a b), .streams (nums none ∅ a b))
  | bindKey k _ rid p => .inr (.inl (k, p), .bindKey rid (nums none ∅ p.1 p.2))
  | bindSeed k x n c => .inr (.inr (k, x.i, c), .bindSeed n (G.point x.i) c)
  | dither k x rid salt c => .inr (.inr (k, x.i, c), .dither rid salt (G.point x.i) c)
def Mate.right : Mate G M → Cell G ⊕ Ora
  | ora z => .inr z | other c => .inl c | streams _ rid a b => .inl (.streams rid a b) | bindKey _ o rid p => .inl (.bindKey o rid p)
  | bindSeed _ x n c => .inl (.bindSeed { x with nonce := n } c) | dither _ x rid salt c => .inl (.dither { x with rid := rid } salt c)
def Mate.Holds (u : Pub G) : Mate G M → Prop
  | ora _ => True | other c => ¬ Owned c | streams k rid a b => u.rids[k.1]? = some rid ∧ Shut (pairOf a b)
  | bindKey k o .. => u.rids[k.1]? = some o | bindSeed k x .. | dither k x .. => u.sown[k.1]? = some x
def Mates (M : ℕ) (u : Pub G) (z : (Cell G ⊕ Ora) ⊕ Handle G M × Rest G) (z' : Cell G ⊕ Ora) : Prop :=
  ∃ j : Mate G M, j.Holds u ∧ j.left = z ∧ j.right = z'
structure Pub.Sound (u : Pub G) : Prop where
  (rids : u.rids.Nodup) (sown : u.sown.Nodup) (apart : ∀ x ∈ u.sown, ∀ y ∈ u.sown, (x.i, x.s, x.th) = (y.i, y.s, y.th) → x = y)
theorem mates_once {u : Pub G} (h : u.Sound) : Once (Wide G M) (Below₀ G) (Mates M u) := by
  have same {k k' : Fin M} {x y : Sown G} (a : u.sown[k.1]? = some x) (b : u.sown[k'.1]? = some y) (e : (x.i, x.s, x.th) = (y.i, y.s, y.th)) :
      x = y ∧ k = k' := by
    obtain rfl := h.apart x (List.mem_of_getElem? a) y (List.mem_of_getElem? b) e
    exact ⟨rfl, get_inj h.sown a b⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ ⟨j, a, rfl, rfl⟩ ⟨j', b, e, rfl⟩
    cases j <;> cases j' <;> simp only [Mate.left, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Rest.streams.injEq, Rest.bindKey.injEq,
      Rest.bindSeed.injEq, Rest.dither.injEq, reduceCtorEq, false_and, and_false] at e
    · rw [e]
    · rw [e]
    · rename_i a₁ b₁ _ _ a₂ b₂
      obtain ⟨⟨rfl, e₁⟩, e₂⟩ := e; cases a.1.symm.trans b.1
      have := (way_pair a₂ b₂).symm.trans ((congrArg₂ way e₁ e₂).trans (way_pair a₁ b₁))
      cases this; rfl
    · obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := e; cases a.symm.trans b; rfl
    · obtain ⟨⟨rfl, -⟩, rfl, -, rfl⟩ := e; cases a.symm.trans b; rfl
    · obtain ⟨⟨rfl, -⟩, rfl, rfl, -, rfl⟩ := e; cases a.symm.trans b; rfl
  · rintro _ _ _ ⟨j, a, rfl, rfl⟩ ⟨j', b, rfl, e⟩
    cases j <;> cases j' <;> simp only [Mate.right, Sum.inl.injEq, Sum.inr.injEq, Cell.streams.injEq, Cell.bindKey.injEq,
      Cell.bindSeed.injEq, Cell.dither.injEq, Sown.mk.injEq, reduceCtorEq] at e
    all_goals first
      | (subst e; first | rfl | exact absurd b.2 a | exact absurd trivial a | exact absurd a.2 b | exact absurd trivial b)
      | skip
    · obtain ⟨rfl, rfl, rfl⟩ := e; rw [get_inj h.rids a.1 b.1]
    · obtain ⟨rfl, rfl, rfl⟩ := e; rw [get_inj h.rids a b]
    · obtain ⟨⟨e₁, e₂, e₃, -, rfl⟩, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := same a b (by rw [e₁, e₂, e₃]); rfl
    · obtain ⟨⟨e₁, e₂, e₃, rfl, -⟩, rfl, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := same a b (by rw [e₁, e₂, e₃]); rfl
  · rintro _ _ ⟨j, -, rfl, rfl⟩; cases j <;> rfl
theorem mates_mono {u u' : Pub G} (a : ∀ (k : ℕ) x, u.rids[k]? = some x → u'.rids[k]? = some x)
    (b : ∀ (k : ℕ) x, u.sown[k]? = some x → u'.sown[k]? = some x) (z z') : Mates M u z z' → Mates M u' z z' := by
  rintro ⟨j, h, e⟩
  refine ⟨j, ?_, e⟩
  cases j
  exacts [h, h, ⟨a _ _ h.1, h.2⟩, a _ _ h, b _ _ h, b _ _ h]
theorem map_cast {A : Type} {p q : PMF A} (e : A = A) (h : p = q) : p.map (cast e) = q := (PMF.map_id p).trans h
theorem rest_streams (a : Labels G) : (Rest.streams a).law = unif PairStreams := map_cast (A := PairStreams) rfl (by simp only [Rest.point, Spot.law])
theorem rest_key (r : Dig) (p : Labels G) : (Rest.bindKey r p).law = unif Bind := map_cast (A := Bind) rfl (by simp only [Rest.point, Spot.law])
theorem rest_seed (r : Dig) (i : ℕ) (c) : (Rest.bindSeed (G := G) r i c).law = unif Bind := map_cast (A := Bind) rfl (by simp only [Rest.point, Spot.law])
theorem rest_dither (r s : Dig) (i : ℕ) (c) : (Rest.dither (G := G) r s i c).law = unif Eight :=
  map_cast (A := Eight) rfl (by simp only [Rest.point, Spot.law])
theorem cell_dither (x : Sown G) (s c) : (Cell.dither x s c).law = unif Eight := by simp only [Cell.law]
theorem wide_own (z : Handle G M × Rest G) : wideLaw G M (.inr z) = z.2.law := rfl
theorem wide_low (z : Cell G ⊕ Ora) : wideLaw G M (.inl z) = law₀ G z := rfl
theorem below_cell (c : Cell G) : law₀ G (.inl c) = c.law := rfl
theorem mate_law (j : Mate G M) (e : Wide G M j.left = Below₀ G j.right) : (wideLaw G M j.left).map (cast e) = law₀ G j.right := by
  cases j with
  | ora z => exact map_cast (A := z.Ans) e (wide_low (M := M) (.inr z))
  | other c => exact map_cast (A := c.Ans) e (wide_low (M := M) (.inl c))
  | streams k rid a b => exact map_cast (A := PairStreams) e (((wide_own (_, _)).trans (rest_streams _)).trans (by simp only [Mate.right, below_cell, Cell.law]))
  | bindKey k o rid p => exact map_cast (A := Bind) e (((wide_own (_, _)).trans (rest_key rid _)).trans (by simp only [Mate.right, below_cell, Cell.law]))
  | bindSeed k x n c => exact map_cast (A := Bind) e (((wide_own (_, _)).trans (rest_seed n _ c)).trans (by simp only [Mate.right, below_cell, Cell.law]))
  | dither k x rid salt c =>
    have a := (wide_own (M := M) (.inr (k, x.i, c), .dither rid salt (G.point x.i) c)).trans (rest_dither rid salt _ c)
    have b := (below_cell (.dither { x with rid := rid } salt c)).trans (cell_dither { x with rid := rid } salt c)
    exact map_cast (A := Eight) e (a.trans b.symm)

/-! ## The lists of the two hosts -/
structure Late (f : Names G M) (u : Pub G) (w : Shelf G) : Prop where
  (released : w.released = u.released) (sound : u.Sound)
  keys : ∀ z ∈ w.keys, (z.1, z.2.1) ∈ u.shown ∧ Shut z.2.1 ∧ ∃ k : Fin M, u.rids[k.1]? = some z.1 ∧ z.2.2 = f (.inl (k, z.2.1))
  shown : ∀ y ∈ u.shown, ∃ n, (y.1, y.2, n) ∈ w.keys
  seeds : ∀ z ∈ w.sown, ∃ k : Fin M, u.sown[k.1]? = some z.1 ∧ z.2 = fun c => f (.inr (k, z.1.i, c))
  held : ∀ x ∈ u.sown, ∃ y, (x, y) ∈ w.sown
variable {f : Names G M} {u : Pub G} {w : Shelf G} (h : Late f u w)
include h
theorem Late.lookup (x : Sown G) : w.sown.lookup x = (num M u.sown x).map fun k c => f (.inr (k, x.i, c)) := by
  cases e : w.sown.lookup x with
  | some y => obtain ⟨k, a, b⟩ := h.seeds _ (lookup_mem e); rw [num_of_get h.sound.sown a]; exact congrArg _ b
  | none =>
    cases e' : num M u.sown x with
    | none => rfl
    | some k => obtain ⟨y, m⟩ := h.held x (List.mem_of_getElem? (num_get e')); exact absurd m (lookup_none e y)
theorem Late.free (x : Sown G) : w.Free x ↔ u.Free x :=
  ⟨fun a z m => let ⟨_, m'⟩ := h.held z m; a _ m', fun a z m => let ⟨_, m', _⟩ := h.seeds z m; a _ (List.mem_of_getElem? m')⟩
theorem Late.rid (rid : Dig) : Late f { u with rids := enter M u.rids rid } w :=
  ⟨h.released, ⟨enter_nodup h.sound.rids _, h.sound.sown, h.sound.apart⟩,
    fun z m => let ⟨a, b, k, c, d⟩ := h.keys z m; ⟨a, b, k, enter_get c, d⟩, h.shown, h.seeds, h.held⟩
theorem Late.show {rid p} {k : Fin M} (s : Shut p) (e : num M u.rids rid = some k) :
    Late f { u with shown := (rid, p) :: u.shown } { w with keys := w.keys ++ [(rid, p, f (.inl (k, p)))] } := by
  refine ⟨h.released, ⟨h.sound.rids, h.sound.sown, h.sound.apart⟩, fun z m => ?_, fun y m => ?_, h.seeds, h.held⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨a, b⟩ := h.keys z m; exact ⟨.tail _ a, b⟩
    · cases List.mem_singleton.1 m; exact ⟨.head _, s, k, num_get e, rfl⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_append_right _ (.head _)⟩
    · obtain ⟨n, a⟩ := h.shown y m; exact ⟨n, List.mem_append_left _ a⟩
theorem Late.sow {x} {k : Fin M} (s : u.Free x) (e : num M (enter M u.sown x) x = some k) :
    Late f { u with sown := enter M u.sown x } { w with sown := w.sown ++ [(x, fun c => f (.inr (k, x.i, c)))] } := by
  refine ⟨h.released, ⟨h.sound.rids, enter_nodup h.sound.sown _, fun a m b m' t => ?_⟩, h.keys, h.shown, fun z m => ?_, fun y m => ?_⟩
  · rcases mem_enter m with v | v <;> rcases mem_enter m' with v' | v'
    exacts [h.sound.apart a v b v' t, (s a v (v' ▸ t)).trans v'.symm, v.trans (s b v' (v ▸ t.symm)).symm, v.trans v'.symm]
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, a, b⟩ := h.seeds z m; exact ⟨k, enter_get a, b⟩
    · cases List.mem_singleton.1 m; exact ⟨k, num_get e, rfl⟩
  · rcases mem_enter m with m | rfl
    · obtain ⟨n, a⟩ := h.held y m; exact ⟨n, List.mem_append_left _ a⟩
    · exact ⟨_, List.mem_append_right _ (.head _)⟩
theorem Late.release (y) : Late f { u with released := y :: u.released } { w with released := y :: w.released } :=
  ⟨congrArg _ h.released, ⟨h.sound.rids, h.sound.sown, h.sound.apart⟩, h.keys, h.shown, h.seeds, h.held⟩
theorem Late.key (inj : Injective f) (P : Party G × Party G → Prop) (n : Dig) (r : Rest G) (hr : ∀ g : Handle G M, may g r ↔ ∃ k p, g = .inl (k, p) ∧ P p ∧ Shut p)
    (q : Dig × (Party G × Party G) × Dig → Bool) (hq : ∀ z, q z ↔ z.2.2 = n ∧ P z.2.1) :
    reader false (f, u) n r = none ∧ w.keys.find? q = none ∨
    ∃ k z, reader false (f, u) n r = some (.inl (k, z.2.1)) ∧ w.keys.find? q = some z ∧ u.rids[k.1]? = some z.1 ∧ P z.2.1 ∧ Shut z.2.1 := by
  unfold reader
  by_cases e : ∃ g, u.Out g ∧ f g = n ∧ may g r
  · obtain ⟨o, a, m⟩ := e.choose_spec
    obtain ⟨k, p, b, t, s⟩ := (hr _).1 m
    rw [dif_pos e, b]; rw [b] at o a
    obtain ⟨rid, c, d⟩ := o
    obtain ⟨n', m'⟩ := h.shown _ d
    obtain ⟨-, -, k', c', d'⟩ := h.keys _ m'
    cases get_inj h.sound.rids c c'
    obtain rfl : n' = n := d'.trans a
    cases o : w.keys.find? q with
    | none => exact absurd ((hq _).2 ⟨rfl, t⟩) (List.find?_eq_none.1 o _ m')
    | some z =>
      obtain ⟨-, s', k', c₁, d₁⟩ := h.keys _ (List.mem_of_find?_eq_some o)
      obtain ⟨v, v'⟩ := (hq _).1 (List.find?_some o)
      have := inj (a.trans (v.symm.trans d₁))
      exact .inr ⟨k', z, congrArg some this, rfl, c₁, v', s'⟩
  · refine .inl ⟨by rw [dif_neg e, dif_neg fun v => by cases v.1], List.find?_eq_none.2 fun z m v => e ?_⟩
    obtain ⟨a, b, k, c, d⟩ := h.keys z m
    obtain ⟨v, v'⟩ := (hq _).1 v
    exact ⟨.inl (k, z.2.1), ⟨_, c, a⟩, d.symm.trans v, (hr _).2 ⟨k, _, rfl, v', b⟩⟩
theorem Late.seed (inj : Injective f) (i c) (n : Dig) (r : Rest G) (hr : ∀ g : Handle G M, may g r ↔ ∃ k j, g = .inr (k, j, c) ∧ G.point j = i) :
    reader false (f, u) n r = none ∧ w.seed n i c = none ∨
    ∃ k x, reader false (f, u) n r = some (.inr (k, x.i, c)) ∧ w.seed n i c = some x ∧ u.sown[k.1]? = some x ∧ G.point x.i = i := by
  unfold reader Shelf.seed
  rw [h.released]
  by_cases e : ∃ g, u.Out g ∧ f g = n ∧ may g r
  · obtain ⟨o, a, m⟩ := e.choose_spec
    obtain ⟨k, j, b, t⟩ := (hr _).1 m
    rw [dif_pos e, b]; rw [b] at o a
    obtain ⟨x, c', d, d'⟩ := o
    obtain ⟨y, m'⟩ := h.held x (List.mem_of_getElem? c')
    obtain ⟨k', c'', e'⟩ := h.seeds _ m'
    cases get_inj h.sound.sown c' c''
    obtain rfl : x.i = j := d
    cases o : w.sown.find? (fun z => G.point z.1.i = i ∧ z.2 c = n ∧ (z.1.i, z.1.rid, c) ∈ u.released) with
    | none => exact absurd (decide_eq_true ⟨t, (congrFun e' c).trans a, d'⟩) (List.find?_eq_none.1 o _ m')
    | some z =>
      obtain ⟨k', c'', e''⟩ := h.seeds _ (List.mem_of_find?_eq_some o)
      have v₀ := List.find?_some o
      obtain ⟨v, v', -⟩ := of_decide_eq_true v₀
      have := inj (a.trans (v'.symm.trans (congrFun e'' c)))
      obtain ⟨rfl, v''⟩ := Prod.mk.inj (Sum.inr.inj this)
      exact .inr ⟨k, z.1, by rw [(Prod.mk.inj v'').1], rfl, c'', v⟩
  · refine .inl ⟨by rw [dif_neg e, dif_neg fun v => by cases v.1], congrArg _ (List.find?_eq_none.2 fun z m v => e ?_)⟩
    obtain ⟨k, a, b⟩ := h.seeds z m
    obtain ⟨t, v, v'⟩ := of_decide_eq_true v
    exact ⟨.inr (k, z.1.i, c), ⟨_, a, rfl, v'⟩, (congrFun b c).symm.trans v, (hr _).2 ⟨k, _, rfl, t⟩⟩
omit h
theorem may_streams (n : Labels G) (g : Handle G M) : may g (.streams n) ↔ ∃ k p, g = .inl (k, p) ∧
    (p = pairOf p.1 p.2 ∧ (n = nums none ∅ p.1 p.2 ∨ n = nums none ∅ p.2 p.1)) ∧ Shut p := by
  rcases g with ⟨k, p⟩ | _
  · exact ⟨fun e => ⟨k, p, rfl, e⟩, fun ⟨_, _, e, s⟩ => by cases e; exact s⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
theorem may_key (rid) (n : Labels G) (g : Handle G M) : may g (.bindKey rid n) ↔ ∃ k p, g = .inl (k, p) ∧ n = nums none ∅ p.1 p.2 ∧ Shut p := by
  rcases g with ⟨k, p⟩ | _
  · exact ⟨fun e => ⟨k, p, rfl, e⟩, fun ⟨_, _, e, s⟩ => by cases e; exact s⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
theorem may_seed (n i c) (g : Handle G M) : may g (.bindSeed n i c) ↔ ∃ k j, g = .inr (k, j, c) ∧ G.point j = i := by
  rcases g with _ | ⟨k, j, d⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
  · exact ⟨fun ⟨e, e'⟩ => by cases e'; exact ⟨k, j, rfl, e⟩, fun ⟨_, _, e, t⟩ => by cases e; exact ⟨t, rfl⟩⟩
theorem may_dither (r s i c) (g : Handle G M) : may g (.dither r s i c) ↔ ∃ k j, g = .inr (k, j, c) ∧ G.point j = i := by
  rcases g with _ | ⟨k, j, d⟩
  · exact ⟨False.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
  · exact ⟨fun ⟨e, e'⟩ => by cases e'; exact ⟨k, j, rfl, e⟩, fun ⟨_, _, e, t⟩ => by cases e; exact ⟨t, rfl⟩⟩

theorem owned_barred (c : Cell G) : Owned c → Barred c := by cases c <;> first | exact False.elim | exact fun _ => trivial
theorem late_le (inj : Injective f) (p : Prog (Ser G) Ser.Ans Bool) : ∀ u w T T', Late f u w → Paired (Mates M u) T T' →
    Law.Calls Ser.barred p 0 → worth (wideLaw G M) (veiled false) (fun a _ => indB a) p (f, u) T ≤
      worth (law₀ G) (numbered true) (fun a _ => indB a) p ⟨f, w, u.rids, u.sown⟩ T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => by rw [worth_ret, worth_ret]
  | draw q k ih => exact fun u w T T' L t c => by rw [worth_draw, worth_draw]; exact avg_le_avg fun b m => ih b u w T T' L t (c b m)
  | ask x k ih =>
    intro u w T T' L t hc
    have bar : x.barred = false := by simpa using hc.1
    have c' (r) : Law.Calls Ser.barred (k r) 0 := by simpa using hc.2 r
    clear hc
    rw [worth_ask, worth_ask]
    have now (r) {u' w'} (L' : Late f u' w') (t' : Paired (Mates M u') T T') := ih r u' w' T T' L' t' (c' r)
    have read {u' w'} (L' : Late f u' w') (t' : Paired (Mates M u') T T') (j : Mate G M) (hj : j.Holds u') (g : Wide G M j.left → x.Ans)
        (g' : Below₀ G j.right → x.Ans) (e : ∀ v a, g v = g' (cast a v)) :
        (Op.one j.left fun y => (g y, f, u')).val (wideLaw G M) T (fun r T => worth (wideLaw G M) (veiled false) (fun a _ => indB a) (k r.1) r.2 T) ≤
        (Op.one j.right fun y => (g' y, (⟨f, w', u'.rids, u'.sown⟩ : Held G M))).val (law₀ G) T'
          fun r T => worth (law₀ G) (numbered true) (fun a _ => indB a) (k r.1) r.2 T :=
      t'.cell (mates_once L'.sound) ⟨j, hj, rfl, rfl⟩ (mate_law j _) fun v T T' t => by
        show worth _ _ _ (k (g v)) _ _ ≤ worth _ _ _ (k (g' _)) _ _
        rw [← e]; exact ih _ u' w' T T' L' t (c' _)
    have more (rid) := t.grow (mates_mono (u' := { u with rids := enter M u.rids rid }) (fun _ _ => enter_get) fun _ _ => id) (mates_once (L.rid rid).sound)
    have same {u'} (a : u'.rids = u.rids) (b : u'.sown = u.sown) : Paired (Mates M u') T T' :=
      t.grow (mates_mono (fun _ _ => a ▸ id) fun _ _ => b ▸ id) (mates_once ⟨a ▸ L.sound.rids, b ▸ L.sound.sown, b ▸ L.sound.apart⟩)
    rcases x with x | ⟨rid, a, b⟩ | x | z | z | ⟨rid, p⟩
    · cases x with
      | cell c => exact read L t (.other c) (fun o => of_decide_eq_false bar (owned_barred c o)) id id fun _ _ => rfl
      | ask x =>
        cases x with
        | streams n m =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, ⟨r, p, y⟩, e, e', v, o, s⟩ := L.key inj _ n _ (may_streams m) _ (fun _ => decide_eq_true_iff) <;> rw [e, e']
          · exact read L t (.other (.base (.streams n m))) id _ id fun _ _ => rfl
          obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, p = pairOf a b ∧ m = nums none ∅ a b :=
            o.2.elim (fun c => ⟨_, _, o.1, c⟩) fun c => ⟨_, _, o.1.trans (pair_turn ..), c⟩
          simp only [Option.elim]; rw [way_pair]
          exact read L t (.streams k₁ r a b) ⟨v, s⟩ id id fun _ _ => rfl
        | bindKey n rid p =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, z, e, e', v, rfl, s⟩ := L.key inj _ n _ (may_key rid p) _ (fun _ => decide_eq_true_iff) <;> rw [e, e']
          exacts [read L t (.other (.base (.bindKey n rid p))) id _ id fun _ _ => rfl, read L t (.bindKey k₁ z.1 rid z.2.1) v id id fun _ _ => rfl]
        | bindSeed n y i c =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, x, e, e', v, rfl⟩ := L.seed inj i c n _ (may_seed y i c) <;> rw [e, e']
          exacts [read L t (.other (.base (.bindSeed n y i c))) id _ id fun _ _ => rfl, read L t (.bindSeed k₁ x y c) v id id fun _ _ => rfl]
        | dither n rid salt i c =>
          simp only [veiled, numbered, Shelf.meets, if_true]
          obtain ⟨e, e'⟩ | ⟨k₁, x, e, e', v, rfl⟩ := L.seed inj i c n _ (may_dither rid salt i c) <;> rw [e, e']
          exacts [read L t (.other (.base (.dither n rid salt i c))) id _ id fun _ _ => rfl, read L t (.dither k₁ x rid salt c) v id id fun _ _ => rfl]
        | hash a => exact read L t (.other (.base (.hash a))) id id id fun _ _ => rfl
        | audit a b => exact read L t (.other (.base (.audit a b))) id id id fun _ _ => rfl
        | keyed a b => exact read L t (.other (.base (.keyed a b))) id id id fun _ _ => rfl
        | draw a b => exact read L t (.other (.base (.draw a b))) id id id fun _ _ => rfl
        | nonce a b c => exact read L t (.other (.base (.nonce a b c))) id id id fun _ _ => rfl
        | secret a b c => exact read L t (.other (.base (.secret a b c))) id id id fun _ _ => rfl
        | seeds a b c => exact read L t (.other (.base (.seeds a b c))) id id id fun _ _ => rfl
        | markHash a b c d => exact read L t (.other (.base (.markHash a b c d))) id id id fun _ _ => rfl
        | cover a b c d => exact read L t (.other (.base (.cover a b c d))) id id id fun _ _ => rfl
      | bindKey rid p =>
        simp only [veiled, numbered, if_true]
        split_ifs
        swap; · exact now _ L t
        cases e : num M (enter M u.rids rid) rid with
        | none => exact now _ (L.rid rid) (more rid)
        | some k => exact read (L.rid rid) (more rid) (.bindKey k rid rid p) (num_get e) id id fun _ _ => rfl
      | showKey rid p =>
        simp only [veiled, numbered]
        split_ifs with s
        swap; · exact now _ L t
        cases e : num M (enter M u.rids rid) rid with
        | none => exact now _ (L.rid rid) (more rid)
        | some k => exact now _ ((L.rid rid).show s e) ((more rid).grow (fun _ _ => id) (mates_once ((L.rid rid).show s e).sound))
      | bindSeed x c =>
        simp only [veiled, numbered, L.free, if_true]
        split_ifs with s
        swap; · exact now _ L t
        cases e : num M (enter M u.sown x) x with
        | none => exact now _ L t
        | some k =>
          exact read (L.sow s e) (t.grow (mates_mono (fun _ _ => id) fun _ _ => enter_get) (mates_once (L.sow s e).sound)) (.bindSeed k x x.nonce c)
            (num_get e) id id fun _ _ => rfl
      | showSeed x c =>
        simp only [veiled, numbered, L.lookup]
        cases num M u.sown x with
        | none => exact now _ L t
        | some k => exact now _ (L.release _) (same rfl rfl)
      | addSeeds x y c =>
        simp only [veiled, numbered, L.lookup]
        cases num M u.sown x <;> cases num M u.sown y <;> exact now _ L t
      | dither x salt c =>
        simp only [veiled, numbered, L.lookup, if_true]
        cases e : num M u.sown x with
        | none => exact now _ L t
        | some k => exact read L t (.dither k x x.rid salt c) (num_get e) id id fun _ _ => rfl
      | setStreams => exact now _ L t
      | setDither => exact now _ L t
    · simp only [veiled, numbered, if_true]
      split_ifs with s
      swap; · exact read L t (.other (.streams rid a b)) s id id fun _ _ => rfl
      cases e : num M (enter M u.rids rid) rid with
      | none => exact now _ (L.rid rid) (more rid)
      | some k => exact read (L.rid rid) (more rid) (.streams k rid a b) ⟨num_get e, s⟩ id id fun _ _ => rfl
    · simp only [veiled, numbered, L.lookup, Option.isSome_map]
      exact now _ L t
    · exact read L t (.ora z) trivial id id fun _ _ => rfl
    · exact read L t (.ora z) trivial id id fun _ _ => rfl
    · exact read L t (.other (.lane rid p)) id id id fun _ _ => rfl
theorem sound_nil : ({} : Pub G).Sound := ⟨.nil, .nil, fun _ m => by cases m⟩
theorem late_nil (f : Names G M) : Late f {} {} :=
  ⟨rfl, sound_nil, fun _ m => (by cases m), fun _ m => (by cases m), fun _ m => (by cases m), fun _ m => by cases m⟩
theorem lateIs : LateIs := fun G M B f inj c => late_le inj (B ()) {} {} _ _ (late_nil f)
  ⟨fun _ _ p => heq_none ((mates_once (M := M) (sound_nil (G := G))).type _ _ p), fun _ _ => rfl, fun _ _ => rfl⟩ c
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Naming
