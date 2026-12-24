import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRep
/-! # What new statements change -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {l P : List Fact} {m m' : Memo} {x : Place}

abbrev View := (Place → Option (Stream ⊕ Bytes)) × (Place → Option (Option Drawn))
def Facts.view (F : Facts) : View := (F.known, told F.l)
/-- A point is written only if nothing is stated there. -/
def mark (x : Place) (y : Stream ⊕ Bytes) (d : Option Drawn) (t : View) : View :=
  if t.2 x = none then (update t.1 x (some y), update t.2 x (some d)) else t
theorem stated_iff : l.lookup x ≠ none ↔ x ∈ l.map (·.1) := by
  simp only [ne_eq, List.lookup_eq_none_iff, List.mem_map, bne_iff_ne, not_forall, not_not, exists_prop]
  exact exists_congr fun _ => and_congr_right' eq_comm
theorem told_none : told l x = none ↔ l.lookup x = none := Option.map_eq_none_iff
theorem view_congr {l' : List Fact} (h : ∀ z, l'.lookup z = l.lookup z) : Facts.view ⟨l', m⟩ = Facts.view ⟨l, m⟩ :=
  Prod.ext (funext fun z => by simp only [Facts.view, Facts.known, h]) (funext fun z => by simp only [Facts.view, told, h])
theorem view_old (h : ∀ e ∈ P, l.lookup e.1 ≠ none) : Facts.view ⟨l ++ P, m⟩ = Facts.view ⟨l, m⟩ := view_congr fun z => by
  rw [List.lookup_append]
  cases e : l.lookup z with
  | some _ => rfl
  | none => by_contra q; obtain ⟨y, g, rfl⟩ := List.mem_map.1 (stated_iff.1 q); exact h y g e
theorem view_snoc {y d} {e : Stated × ℕ} (h : Facts.known ⟨[(x, e)], m⟩ x = some y) (h' : told [(x, e)] x = some d) :
    Facts.view ⟨l ++ [(x, e)], m⟩ = mark x y d (Facts.view ⟨l, m⟩) := by
  unfold mark; split_ifs with q
  · have q : l.lookup x = none := told_none.1 q
    have a : (l ++ [(x, e)]).lookup x = [(x, e)].lookup x := by rw [List.lookup_append, q]; rfl
    have b (z) (n : z ≠ x) : (l ++ [(x, e)]).lookup z = l.lookup z := by
      rw [List.lookup_append, List.lookup_cons, beq_false_of_ne n]; exact Option.or_none
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_) <;> dsimp only <;> by_cases n : z = x
    · subst n; rw [update_self, ← h]; simp only [Facts.view, Facts.known, a]
    · rw [update_of_ne n]; simp only [Facts.view, Facts.known, b z n]
    · subst n; rw [update_self, ← h']; simp only [Facts.view, told, a]
    · rw [update_of_ne n]; simp only [Facts.view, told, b z n]
  · exact view_old fun _ g => List.mem_singleton.1 g ▸ fun n => q (told_none.2 n)
theorem lookup_mem {e} (h : l.lookup x = some e) : (x, e) ∈ l := by obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem not_both (h : Headish x) (h' : Drawish x) : False := by
  have : label "run" ≠ label "pad" := by decide +kernel
  rcases h with g | g | ⟨g, e⟩ <;> rcases h' with ⟨g', -⟩ | ⟨g', e'⟩ <;> first | exact this (e.symm.trans e') | cases g.symm.trans g'

/-! ## The four kinds -/
theorem view_head (h : Neat ⟨l, m⟩) (g : Headish x) (y : Bytes) :
    Facts.view ⟨l ++ [(x, .head y, 0)], m⟩ = mark x (.inr y) none (Facts.view ⟨l, m⟩) :=
  view_snoc (by simp [Facts.known, show m.raw x = none from not_not.1 fun n => not_both g (h.raw x n)]) (by simp [told])
theorem view_draws (h : Neat ⟨l, m⟩) (g : Drawish x) {u : Stream} (e : ∀ u' ∈ m.raw x, u' = u) (n : ℕ) (d : Drawn) :
    Facts.view ⟨l ++ [(x, .draws n d, 0)], { m with raw := update m.raw x (some u) }⟩ =
      mark x (.inl (u.fill n d)) (some d) (Facts.view ⟨l, m⟩) := by
  rw [view_snoc (y := .inl (u.fill n d)) (d := some d) (by simp [Facts.known]) (by simp [told])]
  have a (z) (q : z ≠ x) : Facts.known ⟨l, { m with raw := update m.raw x (some u) }⟩ z = Facts.known ⟨l, m⟩ z := by
    simp only [Facts.known, update_of_ne q]
  unfold mark; split_ifs with q q' q'
  · exact Prod.ext (funext fun z => by by_cases n : z = x; exacts [by subst n; simp, by simp [n, Facts.view, a z n]]) rfl
  · exact absurd q q'
  · exact absurd q' q
  · refine Prod.ext (funext fun z => ?_) rfl
    by_cases n : z = x; swap; · exact a z n
    subst n
    simp only [Facts.view, Facts.known, update_self]
    rcases o : l.lookup z with _ | ⟨_ | _ | _ | y, j⟩
    · exact absurd (told_none.2 o) q
    · obtain ⟨u', r⟩ := Option.ne_none_iff_exists'.1 (h.filled _ (lookup_mem o))
      rw [show m.raw z = some u' from r, e u' r]
    · rfl
    · rfl
    · exact (not_both (h.head _ _ _ (lookup_mem o)) g).elim
/-- The streams drawn before stay. -/
def Keeps (m : Memo) (H : Circuits.DrawnStreams) : Prop := ∀ c, m.drawn.dlookup c ≠ none → H.dlookup c = m.drawn.dlookup c
theorem view_drawn (h : Neat ⟨l, m⟩) {H} (g : Keeps m H) : Facts.view ⟨l, { m with drawn := H }⟩ = Facts.view ⟨l, m⟩ := by
  refine Prod.ext (funext fun z => ?_) rfl
  simp only [Facts.view, Facts.known]
  rcases o : l.lookup z with _ | ⟨_ | _ | _ | _, j⟩ <;> try rfl
  all_goals simp only [g _ (h.filled _ (lookup_mem o))]
theorem view_block {p : ℕ → Place} {e : Stated} {u : ℕ → Stream} (h : ∀ j, Facts.known ⟨[(p j, e, j)], m⟩ (p j) = some (.inl (u j)))
    (h' : ∀ j, told [(p j, e, j)] (p j) = some none) : ∀ n, Facts.view ⟨l ++ (List.range n).map fun j => (p j, e, j), m⟩ =
      (List.range n).foldl (fun t j => mark (p j) (.inl (u j)) none t) (Facts.view ⟨l, m⟩)
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, ← List.append_assoc, List.foldl_append, ← view_block h h' n]; exact view_snoc (h n) (h' n)

/-! ## Neat stays -/
theorem Neat.add (h : Neat ⟨l, m⟩) (g : Twin.Grows m m') (fill : ∀ e ∈ P, Twin.Got m' e) (raw : ∀ x, m'.raw x ≠ none → Drawish x)
    (head : ∀ x y j, (x, .head y, j) ∈ P → Headish x)
    (new : ∀ c y r d, m'.drawn.dlookup (.dither (c, y) r d) ≠ none → m.drawn.dlookup (.dither (c, y) r d) ≠ none ∨ ditherAt c y 0 ∈ P.map (·.1))
    (all : ∀ c y, ditherAt c y 0 ∈ P.map (·.1) → ∀ j < 8, ditherAt c y j ∈ P.map (·.1))
    (new' : ∀ c v, m'.drawn.dlookup (.wide c v) ≠ none → m.drawn.dlookup (.wide c v) ≠ none ∨ wideAt c 0 ∈ P.map (·.1))
    (all' : ∀ c, wideAt c 0 ∈ P.map (·.1) → ∀ j < 4, wideAt c j ∈ P.map (·.1)) : Neat ⟨l ++ P, m'⟩ := by
  have e {x} : (l ++ P).lookup x ≠ none ↔ l.lookup x ≠ none ∨ x ∈ P.map (·.1) := by simp only [stated_iff, List.map_append, List.mem_append]
  exact ⟨fun y q => (List.mem_append.1 q).elim (fun q => g y (h.filled y q)) (fill y), raw,
    fun x y j q => (List.mem_append.1 q).elim (h.head x y j) (head x y j), fun c y r d q => e.2 ((new c y r d q).imp_left (h.dither c y r d)),
    fun c y q j u => e.2 ((e.1 q).imp (h.dithers c y · j u) (all c y · j u)), fun c v q => e.2 ((new' c v q).imp_left (h.wide c v)),
    fun c q j u => e.2 ((e.1 q).imp (h.wides c · j u) (all' c · j u))⟩
theorem apart {c y j} (h : Drawish x ∨ Headish x) : ditherAt c y j ≠ x ∧ wideAt c j ≠ x := by
  constructor <;> rintro rfl <;> rcases h with (⟨-, g, g'⟩ | ⟨g, -⟩) | g | g | ⟨g, -⟩ <;>
    first | exact g rfl | exact g' rfl | cases g
theorem Neat.one {e : Stated × ℕ} (h : Neat ⟨l, m⟩) (g : Twin.Grows m m') (d : m'.drawn = m.drawn) (fill : Twin.Got m' (x, e))
    (raw : ∀ x, m'.raw x ≠ none → Drawish x) (k : Drawish x ∨ Headish x) (head : ∀ y, e.1 = .head y → Headish x) : Neat ⟨l ++ [(x, e)], m'⟩ :=
  h.add g (by simpa using fill) raw (fun _ y _ q => by cases List.mem_singleton.1 q; exact head y rfl) (fun _ _ _ _ q => .inl (d ▸ q))
    (fun _ _ q => absurd (List.mem_singleton.1 q) (apart k).1) (fun _ _ q => .inl (d ▸ q))
    fun c q => absurd (List.mem_singleton.1 q) (apart (y := []) k).2
theorem neat_head (h : Neat ⟨l, m⟩) (g : Headish x) (y : Bytes) : Neat ⟨l ++ [(x, .head y, 0)], m⟩ :=
  h.one (fun _ => id) rfl trivial h.raw (.inr g) fun _ _ => g
theorem neat_draws (h : Neat ⟨l, m⟩) (g : Drawish x) (u : Stream) (n : ℕ) (d : Drawn) :
    Neat ⟨l ++ [(x, .draws n d, 0)], { m with raw := update m.raw x (some u) }⟩ := by
  refine h.one (fun ⟨z, y, _⟩ => ?_) rfl (by simp [Twin.Got]) (fun z q => ?_) (.inl g) nofun
  · cases y; exacts [fun q => by by_cases n : z = x <;> simp_all [Twin.Got], id, id, id]
  · by_cases n : z = x; exacts [n ▸ g, h.raw z (by simpa [n] using q)]
theorem Keeps.grows {H} (g : Keeps m H) : Twin.Grows m { m with drawn := H } := fun ⟨_, y, _⟩ => by
  cases y; exacts [id, fun q => (g _ q).trans_ne q, fun q => (g _ q).trans_ne q, id]
/-- The streams after a statement on the cell c. -/
def After (c : Cell) (m : Memo) (H : Circuits.DrawnStreams) : Prop :=
  Keeps m H ∧ H.dlookup c ≠ none ∧ ∀ c', H.dlookup c' ≠ none → m.drawn.dlookup c' ≠ none ∨ c' = c
theorem dither_wide {c y j c' j'} : ditherAt c y j ≠ wideAt c' j' := fun e =>
  absurd (congrArg (·.2.2.1) e) (show label "dither" ≠ label "draw" by decide +kernel)
theorem neat_dither {c y r d H} (h : Neat ⟨l, m⟩) (g : After (.dither (c, y) r d) m H) :
    Neat ⟨l ++ (Group.dither c y r d).points, { m with drawn := H }⟩ := by
  have key {z} : z ∈ (Group.dither c y r d).points.map (·.1) ↔ ∃ j < 8, ditherAt c y j = z := by simp [Group.points]
  refine h.add g.1.grows (fun e q => ?_) h.raw (fun _ _ _ q => by simp [Group.points] at q)
    (fun _ _ _ _ q => (g.2.2 _ q).imp_right fun e => by cases e; exact key.2 ⟨0, by decide, rfl⟩) (fun c' y' q j u => ?_)
    (fun _ _ q => (g.2.2 _ q).imp_right nofun) fun _ q => let ⟨_, _, e⟩ := key.1 q; absurd e dither_wide
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 q; exact g.2.1
  · obtain ⟨i, -, e⟩ := key.1 q
    simp only [ditherAt, Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := (List.append_inj' e (by simp [encode_form, le])).1
    exact key.2 ⟨j, u, rfl⟩
theorem neat_wide {c v H} (h : Neat ⟨l, m⟩) (g : After (.wide c v) m H) : Neat ⟨l ++ (Group.wide c v).points, { m with drawn := H }⟩ := by
  have key {z} : z ∈ (Group.wide c v).points.map (·.1) ↔ ∃ j < 4, wideAt c j = z := by simp [Group.points]
  refine h.add g.1.grows (fun e q => ?_) h.raw (fun _ _ _ q => by simp [Group.points] at q) (fun _ _ _ _ q => (g.2.2 _ q).imp_right nofun)
    (fun _ _ q => let ⟨_, _, e⟩ := key.1 q; absurd e.symm dither_wide)
    (fun _ _ q => (g.2.2 _ q).imp_right fun e => by cases e; exact key.2 ⟨0, by decide, rfl⟩) fun c' q j u => ?_
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 q; exact g.2.1
  · obtain ⟨i, -, e⟩ := key.1 q
    obtain rfl : c = c' := congrArg (·.2.1) e
    exact key.2 ⟨j, u, rfl⟩
theorem after_new {c : Cell} (h : m.drawn.dlookup c = none) (u : c.Ans) : After c m (⟨c, u⟩ :: m.drawn) :=
  ⟨fun y q => List.dlookup_cons_ne _ ⟨c, u⟩ fun e => q (by cases e; exact h), by simp, fun y q => by
    by_cases e : y = c; exacts [.inr e, .inl (by rwa [List.dlookup_cons_ne _ ⟨c, u⟩ e] at q)]⟩
/-- The statements of one block draw at most once. -/
theorem keep_block {c : Cell} {e : Stated} {p : ℕ → Place} {n : ℕ}
    (k : ∀ x j m, Stored.keep m (x, e, j) = (fun y => { m with drawn := y.2 }) <$> Circuits.streams c m.drawn) :
    ((List.range (n + 1)).map fun j => (p j, e, j)).foldlM Stored.keep m =
      (m.drawn.dlookup c).elim ((fun u => { m with drawn := ⟨c, u⟩ :: m.drawn }) <$> sample c.law) fun _ => pure m := by
  have old (m : Memo) (q : m.drawn.dlookup c ≠ none) (L : List ℕ) : (L.map fun j => (p j, e, j)).foldlM Stored.keep m = pure m := by
    obtain ⟨u, q⟩ := Option.ne_none_iff_exists'.1 q
    induction L with
    | nil => rfl
    | cons j L ih => rw [List.map_cons, List.foldlM_cons, k, Circuits.streams, q]; exact ih
  cases q : m.drawn.dlookup c with
  | some u => exact old m (by simp [q]) _
  | none =>
    rw [List.range_succ_eq_map, List.map_cons, List.foldlM_cons, k, Circuits.streams, q]
    exact congrArg (Prog.draw c.law) (funext fun u => old { m with drawn := ⟨c, u⟩ :: m.drawn } (by simp) _)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
