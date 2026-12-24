import Glaze.Counted.Proof.Steps
import Glaze.Counted.Proof.Ledger
/-! # What holds of the honest parties and the pools at all times -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {i : Party Γ.ρ}

/-- What the rules read of one party: the blocks that it has bound, its pools and its tally. -/
structure Side (Γ : Setting) where (bound : Sid → ℕ → Prop) (books : Books Γ) (tally : Tally Γ)
def Side.Open (s : Side Γ) (id : Sid) (b : ℕ) : Prop := ∃ p, s.books id = some p ∧ Pending (p.stage b)
def Side.Spent (s : Side Γ) (id : Sid) (b : ℕ) : Prop := ∃ p, s.books id = some p ∧ p.stage b = .used
/-- One honest party. -/
structure Own (κ : Count) (i : Party Γ.ρ) (s : Side Γ) : Prop where
  pool : ∀ id p, s.books id = some p → i ∈ p.set ∧ #p.set = Γ.ρ.T ∧ p.order.size ≤ κ.most ∧ (κ.early → id ∈ s.tally.flags) ∧
    ∀ b, Sound p.order b (p.stage b) ∧ (Pending (p.stage b) → s.bound id b)
  flagged : ∀ id ∈ s.tally.flags, s.books id ≠ none
  count : ∀ S, #{id ∈ s.tally.flags | ∃ p, s.books id = some p ∧ p.set = S} ≤ s.tally.marks S ∧ (κ.limits → s.tally.marks S ≤ κ.pools)
  bound : ∀ id b, s.bound id b → id ∈ s.tally.flags ∧ (s.Open id b ∨ s.Spent id b) ∧ ∃ p, s.books id = some p ∧ b < p.order.blocks
  answered : ∀ id b y, s.tally.answered id b = some y → s.bound id b ∧ Fit y.2 ∧ s.Spent id b
  sums : ∀ id (F : Finset ℕ) (c : ℕ → Chal), (∀ b ∈ F, ∃ y, s.tally.answered id b = some (y, c b)) → ∀ z,
    ∑ b ∈ F, charge (c b) z ≤ s.tally.sums id z ∧ (κ.tests → ∑ b ∈ F, charge (c b) z ≤ 2 ^ 16 * κ.bound)
  lane : κ.drops → ∀ id b b', s.Open id b → s.Open id b' → b % κ.lanes = b' % κ.lanes → b = b'
/-- All honest parties and the pools of the check. -/
structure Inv (κ : Count) (bad : Party Γ.ρ → Prop) (w : Party Γ.ρ → Side Γ) (z : Pools Γ) : Prop where
  own : ∀ i, ¬ bad i → Own κ i (w i)
  tie : ∀ i, ¬ bad i → ∀ id p, (w i).books id = some p → ∃ q, z id = some q ∧ q.set = p.set ∧ q.order = p.order
  entered : ∀ i, ¬ bad i → ∀ id q, z id = some q → q.entries i ≠ none → (w i).books id ≠ none
  full : Full z
  proved : ∀ id q y, z id = some q → q.proved y ≠ none → ¬ bad y.who → (w y.who).bound id (y.n / q.order.K)
  follows : ∀ i, ¬ bad i → ∀ id b q, z id = some q → (w i).tally.answered id b ≠ none → ∀ j ∈ q.set, ¬ bad j → (w j).bound id b
  cross : κ.drops → ∀ x y, ¬ bad x → ¬ bad y → ∀ id b b', b ≠ b' → b % κ.lanes = b' % κ.lanes → (w x).Open id b → (w x).tally.answered id b' ≠ none → (w y).Open id b' →
    (w y).tally.answered id b ≠ none → False
theorem ne_none {α : Type} {o : Option α} {a} (h : o = some a) : o ≠ none := h ▸ Option.some_ne_none a
variable {bad : Party Γ.ρ → Prop} {w : Party Γ.ρ → Side Γ} {z z' : Pools Γ} {s s' : Side Γ}

theorem charge_nonneg {c : Chal} (h : Fit c) (z) : 0 ≤ charge c z := by
  have := (charge_mem (τ := 49) (θ := 4476) h (by norm_num) (by norm_num) z).1
  have := power_nonneg c (z.castLE (by norm_num))
  exact_mod_cast (show (0 : ℝ) ≤ charge c z by linarith)
theorem Soft.pending {B : Order Γ} {b x y} (h : Soft B b x y) (p : Pending y) : Pending x := by
  rcases h with rfl | rfl | ⟨⟨-, rfl⟩ | h, -⟩
  exacts [p, p.elim, p.elim, h.1]
theorem Soft.used {B : Order Γ} {b y} (h : Soft B b .used y) : y = .used := by
  rcases h with rfl | rfl | ⟨⟨⟨⟩, -⟩ | h, -⟩
  exacts [rfl, rfl, h.1.elim]
theorem Soft.closing {B : Order Γ} {b x y} (h : Soft B b x y) (p : Pending x) : Pending y ∨ y = .used := by
  rcases h with rfl | rfl | ⟨⟨rfl, -⟩ | h, -⟩
  exacts [.inl p, .inr rfl, p.elim, .inl h.2]
theorem Soft.sound {B : Order Γ} {b x y} (h : Soft B b x y) (p : Sound B b x) : Sound B b y := by
  rcases h with rfl | rfl | ⟨-, h⟩
  exacts [p, trivial, h p]
theorem Softly.back {l l' : Books Γ} (h : Softly l l') {id p'} (e : l' id = some p') : ∃ p, l id = some p ∧ p'.set = p.set ∧ p'.order = p.order ∧ ∀ b, Soft p.order b (p.stage b) (p'.stage b) := by
  cases c : l id
  · rw [(h id).1 c] at e; cases e
  · obtain ⟨q, f, g⟩ := (h id).2 _ c
    cases e.symm.trans f; exact ⟨_, rfl, g⟩
/-- A step that binds, marks and answers nothing. -/
structure Eases (s s' : Side Γ) : Prop where
  bound : s'.bound = s.bound
  books : Softly s.books s'.books
  tally : s'.tally.marks = s.tally.marks ∧ s'.tally.flags = s.tally.flags ∧ s'.tally.answered = s.tally.answered ∧ s.tally.sums ≤ s'.tally.sums
theorem Eases.open (h : Eases s s') {id b} : s'.Open id b → s.Open id b := fun ⟨_, e, p⟩ => have ⟨q, f, _, _, g⟩ := h.books.back e; ⟨q, f, (g b).pending p⟩
theorem Softly.spent (h : Softly s.books s'.books) {id b} : s.Spent id b → s'.Spent id b := fun ⟨_, e, p⟩ => have ⟨q, f, _, _, g⟩ := (h id).2 _ e; ⟨q, f, (p ▸ g b).used⟩
theorem Own.eases (o : Own κ i s) (h : Eases s s') : Own κ i s' := by
  obtain ⟨m, f, a, u⟩ := h.tally
  refine ⟨fun id p' e => ?_, fun id c e => ?_, fun S => ?_, fun id b c => ?_, fun id b y c => ?_, fun id F c d x => ?_, fun d id b b' x y => o.lane d id b b' (h.open x) (h.open y)⟩
  · obtain ⟨p, g, s, r, t⟩ := h.books.back e
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := o.pool id p g
    rw [s, r, f, h.bound]
    exact ⟨a₁, a₂, a₃, a₄, fun b => ⟨(t b).sound (a₅ b).1, fun c => (a₅ b).2 ((t b).pending c)⟩⟩
  · obtain ⟨p, g⟩ := Option.ne_none_iff_exists'.1 (o.flagged id (f ▸ c))
    obtain ⟨q, g, -⟩ := (h.books id).2 p g
    rw [g] at e; cases e
  · rw [m, f]
    refine ⟨le_trans (card_le_card (monotone_filter_right _ fun id _ ⟨p', e, c⟩ => ?_)) (o.count S).1, (o.count S).2⟩
    obtain ⟨p, g, s, -⟩ := h.books.back e
    exact ⟨p, g, s ▸ c⟩
  · obtain ⟨a₁, a₂, p, e, a₃⟩ := o.bound id b (h.bound ▸ c)
    obtain ⟨q, g, -, r, t⟩ := (h.books id).2 p e
    refine ⟨f ▸ a₁, a₂.elim (fun ⟨p', e', c⟩ => ?_) fun c => .inr (h.books.spent c), q, g, r ▸ a₃⟩
    cases e.symm.trans e'
    exact ((t b).closing c).imp (⟨q, g, ·⟩) (⟨q, g, ·⟩)
  · obtain ⟨a₁, a₂, a₃⟩ := o.answered id b y (a ▸ c)
    exact ⟨h.bound ▸ a₁, a₂, h.books.spent a₃⟩
  · exact (o.sums id F c (a ▸ d) x).imp_left (·.trans (u id x))

/-- The check changes, with new entries and proofs that fit what the caller holds. -/
theorem Inv.change (h : Inv κ bad w z) {c en pr} (e : Change c en pr z z') (hen : ∀ i, ¬ bad i → c = some i → ∀ id, en id → (w i).books id ≠ none)
    (hpr : ∀ i, ¬ bad i → c = some i → ∀ id n, pr id n → Provable (w i).books id n) : Inv κ bad w z' := by
  have back {i id} (hi : ¬ bad i) (c : (w i).books id ≠ none) {q'} (f : z' id = some q') : ∃ q, z id = some q ∧ q'.set = q.set ∧ q'.order = q.order := by
    obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨q, g, -⟩ := h.tie i hi id p c
    obtain ⟨q'', g', r⟩ := e.keep id q g
    cases f.symm.trans g'; exact ⟨q, g, r⟩
  refine ⟨h.own, fun i hi id p a => ?_, fun i hi id q a b => ?_, e.full h.full, fun id q y a b hy => ?_, fun i hi id b q a c => ?_, h.cross⟩
  · obtain ⟨q, g, s, o⟩ := h.tie i hi id p a
    obtain ⟨q', g', s', o'⟩ := e.keep id q g
    exact ⟨q', g', s'.trans s, o'.trans o⟩
  · exact (e.entries id q i a b).elim (fun ⟨p, f, g⟩ => h.entered i hi id p f g) fun ⟨f, g⟩ => hen i hi f id g
  · obtain ⟨p, f, g⟩ | ⟨f, g⟩ := e.proved id q y a b
    · obtain ⟨q', g', -, o⟩ := e.keep id p f
      cases a.symm.trans g'
      exact o ▸ h.proved id p y f g hy
    · obtain ⟨p, f, g⟩ := hpr _ hy f id _ g
      obtain ⟨q₀, a₀, -, o⟩ := h.tie _ hy id p f
      obtain ⟨q', g', -, o'⟩ := e.keep id q₀ a₀
      cases a.symm.trans g'
      rw [o', o]; exact (((h.own _ hy).pool id p f).2.2.2.2 _).2 g
  · obtain ⟨y, c'⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨-, -, p, f, -⟩ := (h.own i hi).answered id b y c'
    obtain ⟨q₀, g, s, -⟩ := back hi (f ▸ Option.some_ne_none _) a
    exact s ▸ h.follows i hi id b q₀ g c
/-- The state of one honest party changes. -/
theorem Inv.side (h : Inv κ bad w z) (o : Own κ i s) (bound : ∀ id b, (w i).bound id b → s.bound id b)
    (tie : ∀ id p, s.books id = some p → ∃ q, z id = some q ∧ q.set = p.set ∧ q.order = p.order) (keep : ∀ id, (w i).books id ≠ none → s.books id ≠ none)
    (follows : ∀ id b q, z id = some q → s.tally.answered id b ≠ none → (w i).tally.answered id b ≠ none ∨ ∀ j ∈ q.set, ¬ bad j → j ≠ i → (w j).bound id b)
    (cross : κ.drops → ∀ y, ¬ bad y → y ≠ i → ∀ id b b', b ≠ b' → b % κ.lanes = b' % κ.lanes → s.Open id b → s.tally.answered id b' ≠ none → (w y).Open id b' →
      (w y).tally.answered id b ≠ none → False) : Inv κ bad (update w i s) z := by
  have more (j id b) (c : (w j).bound id b) : (update w i s j).bound id b := by
    by_cases e : j = i
    · subst e; rw [update_self]; exact bound id b c
    · rwa [update_of_ne e]
  have cases' {P : Party Γ.ρ → Side Γ → Prop} (a : P i s) (b : ∀ j, j ≠ i → P j (w j)) (j) : P j (update w i s j) := by
    by_cases e : j = i
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact b j e
  refine ⟨cases' (P := fun j s => ¬ bad j → Own κ j s) (fun _ => o) fun j _ => h.own j, cases' (P := fun j s => ¬ bad j → ∀ id p, s.books id = some p → ∃ q, z id = some q ∧ q.set = p.set ∧ q.order = p.order) (fun _ => tie) fun j _ => h.tie j,
    cases' (P := fun j s => ¬ bad j → ∀ id q, z id = some q → q.entries j ≠ none → s.books id ≠ none) (fun hi id q a b => keep id (h.entered i hi id q a b)) fun j _ => h.entered j,
    h.full, fun id q y a b c => more _ _ _ (h.proved id q y a b c),
    cases' (P := fun j t => ¬ bad j → ∀ id b q, z id = some q → t.tally.answered id b ≠ none → ∀ l ∈ q.set, ¬ bad l → (update w i s l).bound id b) (fun hi id b q a c l hl hb => ?_)
      fun j _ hj id b q a c l hl hb => more _ _ _ (h.follows j hj id b q a c l hl hb), fun d x y hx hy id b b' ne e => ?_⟩
  · by_cases e : l = i
    · subst e; rw [update_self]
      obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 c
      exact (o.answered id b y c).1
    · exact more _ _ _ ((follows id b q a c).elim (fun c => h.follows i hi id b q a c l hl hb) fun c => c l hl hb e)
  by_cases ex : x = i <;> by_cases ey : y = i
  · subst ex ey; rw [update_self]; exact fun a _ c _ => ne (o.lane d id b b' a c e)
  · subst ex; rw [update_self, update_of_ne ey]; exact cross d y hy ey id b b' ne e
  · subst ey; rw [update_self, update_of_ne ex]; exact fun a₁ a₂ a₃ a₄ => cross d x hx ex id b' b ne.symm e.symm a₃ a₄ a₁ a₂
  · rw [update_of_ne ex, update_of_ne ey]; exact h.cross d x y hx hy id b b' ne e
theorem Inv.eases (h : Inv κ bad w z) (hi : ¬ bad i) (e : Eases (w i) s) : Inv κ bad (update w i s) z := by
  refine h.side ((h.own i hi).eases e) (fun _ _ c => e.bound ▸ c) (fun id p c => ?_) (fun id c => ?_) (fun _ _ _ _ c => .inl (e.tally.2.2.1 ▸ c))
    fun d y hy _ id b b' ne l a₁ a₂ => h.cross d i y hi hy id b b' ne l (e.open a₁) (e.tally.2.2.1 ▸ a₂)
  · obtain ⟨p', f, s, o, -⟩ := e.books.back c
    exact s ▸ o ▸ h.tie i hi id p' f
  · obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨q, f, -⟩ := (e.books id).2 p c
    exact f ▸ Option.some_ne_none _
theorem count_mark {t : Tally Γ} {l l' : Books Γ} {id S} (sub : ∀ id', id' ≠ id → ∀ p', l' id' = some p' → ∃ p, l id' = some p ∧ p.set = p'.set) (at' : ∀ p, l' id = some p → p.set = S) (room : κ.Room (t.marks S))
    (h : ∀ S, #{id ∈ t.flags | ∃ p, l id = some p ∧ p.set = S} ≤ t.marks S ∧ (κ.limits → t.marks S ≤ κ.pools)) (S') :
    #{id' ∈ (t.mark id S).flags | ∃ p, l' id' = some p ∧ p.set = S'} ≤ (t.mark id S).marks S' ∧ (κ.limits → (t.mark id S).marks S' ≤ κ.pools) := by
  have old {id'} (ne : id' ≠ id) (c : id' ∈ {id' ∈ (t.mark id S).flags | ∃ p, l' id' = some p ∧ p.set = S'}) : id' ∈ {id ∈ t.flags | ∃ p, l id = some p ∧ p.set = S'} := by
    obtain ⟨a, p', b, c⟩ := mem_filter.1 c
    obtain ⟨p, d, e⟩ := sub id' ne p' b
    exact mem_filter.2 ⟨(mem_insert.1 a).resolve_left ne, p, d, e.trans c⟩
  by_cases e : S' = S
  · subst e
    rw [show (t.mark id S').marks S' = t.marks S' + 1 from update_self ..]
    refine ⟨(card_le_card fun id' c => ?_).trans ((card_insert_le id _).trans (Nat.succ_le_succ (h S').1)), room⟩
    exact mem_insert.2 (or_iff_not_imp_left.2 fun ne => old ne c)
  · rw [show (t.mark id S).marks S' = t.marks S' from update_of_ne e ..]
    refine ⟨(card_le_card fun id' c => old ?_ c).trans (h S').1, (h S').2⟩
    rintro rfl
    obtain ⟨-, p, b, c⟩ := mem_filter.1 c
    exact e (c.symm.trans (at' p b))
/-- Join. -/
theorem Inv.join (h : Inv κ bad w z) (hi : ¬ bad i) {id S B} (new : (w i).books id = none) (mem : i ∈ S) (card : #S = Γ.ρ.T) (size : B.size ≤ κ.most) (room : κ.Room ((w i).tally.marks S))
    (e : Change (some i) (· = id) (fun _ _ => False) z z') (pool : ∃ q, z' id = some q ∧ q.set = S ∧ q.order = B) :
    Inv κ bad (update w i ⟨(w i).bound, update (w i).books id (some { set := S, order := B }), if κ.early then (w i).tally.mark id S else (w i).tally⟩) z' := by
  have o := h.own i hi
  set t := if κ.early then (w i).tally.mark id S else (w i).tally with ht
  have ta : t.answered = (w i).tally.answered ∧ t.sums = (w i).tally.sums ∧ (w i).tally.flags ⊆ t.flags ∧ t.flags ⊆ insert id (w i).tally.flags := by
    rw [ht]; split_ifs
    exacts [⟨rfl, rfl, subset_insert .., Subset.rfl⟩, ⟨rfl, rfl, Subset.rfl, subset_insert ..⟩]
  have old {id' p} (c : (w i).books id' = some p) : update (w i).books id (some { set := S, order := B }) id' = some p := by
    rwa [update_of_ne (by rintro rfl; rw [new] at c; cases c)]
  have split {id' p} (c : update (w i).books id (some { set := S, order := B }) id' = some p) : id' = id ∧ p = { set := S, order := B } ∨ (w i).books id' = some p := by
    by_cases e : id' = id
    · subst e; rw [update_self] at c; exact .inl ⟨rfl, (Option.some.inj c).symm⟩
    · exact .inr (by rwa [update_of_ne e] at c)
  have opn {id' b} : Side.Open ⟨(w i).bound, update (w i).books id (some { set := S, order := B }), t⟩ id' b → (w i).Open id' b := fun ⟨p, c, d⟩ =>
    (split c).elim (fun ⟨_, e⟩ => by subst e; exact d.elim) (⟨p, ·, d⟩)
  have spent {id' b} : (w i).Spent id' b → Side.Spent ⟨(w i).bound, update (w i).books id (some { set := S, order := B }), t⟩ id' b := fun ⟨p, c, d⟩ => ⟨p, old c, d⟩
  obtain ⟨q, hq, qs, qo⟩ := pool
  let z₁ : Pools Γ := update z id ((z id).or (some { set := S, order := B }))
  have grow {id' p} (c : z id' = some p) : z₁ id' = some p := by
    by_cases e : id' = id
    · subst e; simp only [z₁, update_self, c, Option.some_or]
    · simp only [z₁, update_of_ne e, c]
  have back {id' p} (c : z₁ id' = some p) : z id' = some p ∨ id' = id ∧ p = { set := S, order := B } := by
    by_cases e : id' = id
    · subst e
      cases f : z id' <;> simp only [z₁, update_self, f, Option.some_or, Option.none_or] at c
      exacts [.inr ⟨rfl, (Option.some.inj c).symm⟩, .inl c]
    · exact .inl (by simpa only [z₁, update_of_ne e] using c)
  have e₁ : Still none z z₁ := ⟨fun _ p c => ⟨p, grow c, rfl, rfl⟩, fun _ p l c d => (back c).elim (fun c => .inl ⟨p, c, d⟩) fun c => (d (c.2 ▸ rfl)).elim,
    fun _ p l c d => (back c).elim (fun c => .inl ⟨p, c, d⟩) fun c => (d (c.2 ▸ rfl)).elim, fun f _ p c d => (back c).elim (fun c => f _ p c d) fun c => (d (c.2 ▸ rfl)).elim⟩
  have e₂ : Change (some i) (· = id) (fun _ _ => False) z₁ z' := ⟨fun id' p c => (back c).elim (e.keep id' p) fun c => ⟨q, c.1 ▸ hq, c.2 ▸ qs, c.2 ▸ qo⟩,
    fun id' p l c d => (e.entries id' p l c d).imp_left fun ⟨p, c, d⟩ => ⟨p, grow c, d⟩, fun id' p l c d => (e.proved id' p l c d).imp_left fun ⟨p, c, d⟩ => ⟨p, grow c, d⟩,
    fun f => e.full fun id' p c => f id' p (grow c)⟩
  have h₁ := h.change e₁ nofun nofun
  refine (h₁.side (s := ⟨_, _, t⟩) ⟨fun id' p c => ?_, fun id' c => ?_, ?_, fun id' b c => ?_, fun id' b y c => ?_, fun id' F c d => ?_, fun d id' b b' x y => o.lane d id' b b' (opn x) (opn y)⟩
    (fun _ _ c => c) (fun id' p c => ?_) (fun id' c => ?_) (fun _ _ _ _ c => .inl (ta.1 ▸ c))
    fun d y hy _ id' b b' ne l a₁ a₂ => h.cross d i y hi hy id' b b' ne l (opn a₁) (ta.1 ▸ a₂)).change e₂ (fun j _ c id' f => ?_) nofun
  · obtain ⟨rfl, rfl⟩ | c := split c
    · exact ⟨mem, card, size, fun a => by rw [ht, if_pos a]; exact mem_insert_self .., fun _ => ⟨trivial, nofun⟩⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := o.pool id' p c
      exact ⟨a₁, a₂, a₃, fun a => ta.2.2.1 (a₄ a), a₅⟩
  · obtain rfl | c := mem_insert.1 (ta.2.2.2 c)
    · simp
    · obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 (o.flagged id' c)
      exact ne_none (old c)
  · have sub (id') (ne : id' ≠ id) (p') (c : update (w i).books id (some { set := S, order := B }) id' = some p') : ∃ p, (w i).books id' = some p ∧ p.set = p'.set :=
      ⟨p', (split c).resolve_left fun a => ne a.1, rfl⟩
    rw [ht]; split_ifs
    · exact count_mark sub (fun p c => by cases (update_self ..).symm.trans c; rfl) room o.count
    · refine fun S' => ⟨le_trans (card_le_card (monotone_filter_right _ fun id' f ⟨p, c, d⟩ => ?_)) (o.count S').1, (o.count S').2⟩
      obtain ⟨_, c, d'⟩ := sub id' (by rintro rfl; exact o.flagged _ f new) p c
      exact ⟨_, c, d'.trans d⟩
  · obtain ⟨a₁, a₂, p, a₃, a₄⟩ := o.bound id' b c
    exact ⟨ta.2.2.1 a₁, a₂.imp (fun ⟨p, c, d⟩ => ⟨p, old c, d⟩) spent, p, old a₃, a₄⟩
  · obtain ⟨a₁, a₂, a₃⟩ := o.answered id' b y (ta.1 ▸ c)
    exact ⟨a₁, a₂, spent a₃⟩
  · exact ta.2.1 ▸ o.sums id' F c (ta.1 ▸ d)
  · obtain ⟨rfl, rfl⟩ | c := split c
    · cases f : z id'
      · exact ⟨{ set := S, order := B }, by simp only [z₁, update_self, f, Option.none_or], rfl, rfl⟩
      · obtain ⟨q', g, s, r⟩ := e.keep _ _ f
        cases hq.symm.trans g
        exact ⟨_, grow f, s.symm.trans qs, r.symm.trans qo⟩
    · exact h₁.tie i hi id' p c
  · obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 c
    exact ne_none (old c)
  · cases c; subst f; simp
/-- Mark and bind, with no other open block on the lane. -/
theorem Inv.bind (h : Inv κ bad w z) (hi : ¬ bad i) {id b p v} (hp : (w i).books id = some p) (st : p.stage b = .committed)
    (room : id ∈ (w i).tally.flags ∨ κ.Room ((w i).tally.marks p.set)) (alone : κ.drops → ∀ b', Pending (p.stage b') → b' % κ.lanes ≠ b % κ.lanes) :
    Inv κ bad (update w i ⟨fun id' b' => (w i).bound id' b' ∨ id' = id ∧ b' = b, update (w i).books id (some { p with stage := update p.stage b (.bound v) }),
      if id ∈ (w i).tally.flags then (w i).tally else (w i).tally.mark id p.set⟩) z := by
  have o := h.own i hi
  set t := if id ∈ (w i).tally.flags then (w i).tally else (w i).tally.mark id p.set with ht
  set l := update (w i).books id (some { p with stage := update p.stage b (.bound v) }) with hl
  have ta : t.answered = (w i).tally.answered ∧ t.sums = (w i).tally.sums ∧ t.flags = insert id (w i).tally.flags := by
    rw [ht]; split_ifs with c
    exacts [⟨rfl, rfl, (insert_eq_of_mem c).symm⟩, ⟨rfl, rfl, rfl⟩]
  have unbound : ¬ (w i).bound id b := fun c => by
    obtain ⟨q, c, d⟩ | ⟨q, c, d⟩ := (o.bound id b c).2.1 <;> cases hp.symm.trans c <;> rw [st] at d
    exacts [d, nomatch d]
  have fwd {id' q} (c : (w i).books id' = some q) : ∃ q', l id' = some q' ∧ q'.set = q.set ∧ q'.order = q.order ∧ ∀ b', ¬ (id' = id ∧ b' = b) → q'.stage b' = q.stage b' := by
    by_cases e : id' = id
    · subst e; cases hp.symm.trans c
      exact ⟨_, update_self .., rfl, rfl, fun b' n => update_of_ne (fun e => n ⟨rfl, e⟩) ..⟩
    · exact ⟨q, by rwa [hl, update_of_ne e], rfl, rfl, fun _ _ => rfl⟩
  have back {id' q'} (c : l id' = some q') : ∃ q, (w i).books id' = some q ∧ q'.set = q.set ∧ q'.order = q.order ∧ ∀ b', ¬ (id' = id ∧ b' = b) → q'.stage b' = q.stage b' := by
    cases e : (w i).books id' with
    | none => rw [hl, update_of_ne (by rintro rfl; rw [hp] at e; cases e), e] at c; cases c
    | some q => obtain ⟨_, d, f⟩ := fwd e; cases c.symm.trans d; exact ⟨q, rfl, f⟩
  have here : l id = some { p with stage := update p.stage b (.bound v) } := update_self ..
  have opn {f id' b'} (c : Side.Open ⟨f, l, t⟩ id' b') : id' = id ∧ b' = b ∨ (w i).Open id' b' := or_iff_not_imp_left.2 fun n =>
    have ⟨_, c, d⟩ := c; have ⟨q, e, _, _, g⟩ := back c; ⟨q, e, g b' n ▸ d⟩
  have stays {f id' b'} {P : Stage Γ → Prop} (a : (w i).bound id' b') (c : ∃ q, (w i).books id' = some q ∧ P (q.stage b')) : ∃ q, (⟨f, l, t⟩ : Side Γ).books id' = some q ∧ P (q.stage b') :=
    have ⟨_, c, d⟩ := c; have ⟨q, e, _, _, g⟩ := fwd c; ⟨q, e, (g b' (by rintro ⟨rfl, rfl⟩; exact unbound a)).symm ▸ d⟩
  refine h.side ⟨fun id' q' c => ?_, fun id' c => ?_, ?_, fun id' b' c => ?_, fun id' b' y c => ?_, fun id' F c d => ?_, fun d id' b₁ b₂ x y e => ?_⟩
    (fun _ _ => .inl) (fun id' q' c => ?_) (fun id' c => ?_) (fun _ _ _ _ c => .inl (ta.1 ▸ c)) fun d y hy _ id' b₁ b₂ ne e a₁ a₂ a₃ a₄ => ?_
  · obtain ⟨q, e, s, r, g⟩ := back c
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := o.pool id' q e
    refine ⟨s ▸ a₁, s ▸ a₂, r ▸ a₃, fun a => ta.2.2 ▸ mem_insert_of_mem (a₄ a), fun b' => ?_⟩
    by_cases n : id' = id ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := n
      cases here.symm.trans c
      exact ⟨by simp [Sound], fun _ => .inr ⟨rfl, rfl⟩⟩
    · rw [g b' n, r]; exact (a₅ b').imp_right fun a c => .inl (a c)
  · obtain rfl | c := mem_insert.1 (ta.2.2 ▸ c)
    · exact ne_none here
    · obtain ⟨q, c⟩ := Option.ne_none_iff_exists'.1 (o.flagged id' c)
      obtain ⟨_, c, -⟩ := fwd c
      exact ne_none c
  · rw [ht]; split_ifs with c
    · refine fun S => ⟨le_trans (card_le_card (monotone_filter_right _ fun id' _ ⟨q, c, d⟩ => ?_)) (o.count S).1, (o.count S).2⟩
      obtain ⟨q, e, s, -⟩ := back c
      exact ⟨q, e, s ▸ d⟩
    · exact count_mark (fun _ _ _ c => have ⟨q, e, s, _⟩ := back c; ⟨q, e, s.symm⟩) (fun _ c => by cases here.symm.trans c; rfl) (room.resolve_left c) o.count
  · obtain c | ⟨rfl, rfl⟩ := c
    · obtain ⟨a₁, a₂, q, a₃, a₄⟩ := o.bound id' b' c
      obtain ⟨q', e, -, r, -⟩ := fwd a₃
      exact ⟨ta.2.2 ▸ mem_insert_of_mem a₁, a₂.imp (stays c) (stays (P := (· = .used)) c), q', e, r ▸ a₄⟩
    · exact ⟨ta.2.2 ▸ mem_insert_self .., .inl ⟨_, here, by simp [Pending]⟩, _, here, (st ▸ ((o.pool _ p hp).2.2.2.2 b').1 : Sound _ _ .committed)⟩
  · obtain ⟨a₁, a₂, a₃⟩ := o.answered id' b' y (ta.1 ▸ c)
    exact ⟨.inl a₁, a₂, stays (P := (· = .used)) a₁ a₃⟩
  · exact ta.2.1 ▸ o.sums id' F c (ta.1 ▸ d)
  · obtain ⟨rfl, rfl⟩ | x' := opn x <;> obtain ⟨e', rfl⟩ | y' := opn y
    · rfl
    · obtain ⟨q, c, y'⟩ := y'
      cases hp.symm.trans c; exact (alone d _ y' e.symm).elim
    · obtain ⟨q, c, x'⟩ := x'
      subst e'; cases hp.symm.trans c; exact (alone d _ x' e).elim
    · exact o.lane d _ _ _ x' y' e
  · obtain ⟨q, e, s, r, -⟩ := back c
    exact s ▸ r ▸ h.tie i hi id' q e
  · obtain ⟨q, c⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨_, c, -⟩ := fwd c
    exact ne_none c
  · obtain ⟨rfl, rfl⟩ | a₁ := opn a₁
    · obtain ⟨q, c, s, -⟩ := h.tie i hi _ p hp
      exact unbound (h.follows y hy _ _ q c a₄ i (s ▸ (o.pool _ p hp).1) hi)
    · exact h.cross d i y hi hy id' b₁ b₂ ne e a₁ (ta.1 ▸ a₂) a₃ a₄
theorem mem_before {S : Finset (Party Γ.ρ)} {j} (card : #S = Γ.ρ.T) (hi : i ∈ S) (hj : j ∈ S) (ne : j ≠ i) : j ∈ before S i := by
  have lt {x} (hx : x ∈ S) : #{y ∈ S | y < x} < #S := card_lt_card (filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)
  have mono {x y} (hx : x ∈ S) (h : x < y) : #{l ∈ S | l < x} < #{l ∈ S | l < y} := card_lt_card ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans h⟩,
    fun c => lt_irrefl x (mem_filter.1 (c (mem_filter.2 ⟨hx, h⟩))).2⟩
  have a := lt hi; have b := lt hj
  refine mem_filter.2 ⟨hj, mem_Icc.2 ?_⟩
  rw [← card]
  rcases lt_or_gt_of_ne ne with c | c
  · have := mono hj c
    rw [show #{l ∈ S | l < i} + #S - #{l ∈ S | l < j} = #{l ∈ S | l < i} - #{l ∈ S | l < j} + #S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · have := mono hi c
    rw [Nat.mod_eq_of_lt (by omega)]; omega
/-- Charge and answer. -/
theorem Inv.answer (h : Inv κ bad w z) (hi : ¬ bad i) {id b p ct n x os ℓ label} (hp : (w i).books id = some p) (st : p.stage b = .proved ct n x os ℓ)
    (test : κ.tests → ∀ y, ((w i).tally.sums id + charge x.2) y ≤ 2 ^ 16 * κ.bound)
    (checked : ∀ j ∈ before p.set i, ∃ q c, z id = some q ∧ q.proved c ≠ none ∧ c.who = j ∧ c.n = p.order.number b n) :
    Inv κ bad (update w i ⟨(w i).bound, update (w i).books id (some { p with stage := update p.stage b .used }),
      { (w i).tally with sums := update (w i).tally.sums id ((w i).tally.sums id + charge x.2), answered := update (w i).tally.answered id (update ((w i).tally.answered id) b (some (label, x.2))) }⟩) z := by
  have o := h.own i hi
  obtain ⟨mem, card, -, -, st'⟩ := o.pool id p hp
  obtain ⟨⟨lt, fit⟩, bnd⟩ : Sound p.order b (.proved ct n x os ℓ) ∧ _ := st ▸ st' b
  replace bnd := bnd trivial
  have soft : Softly (w i).books (update (w i).books id (some { p with stage := update p.stage b .used })) := softly_staged (l := ⟨fun _ => none, (w i).books⟩) hp (.inr (.inl rfl))
  let s : Side Γ := ⟨(w i).bound, update (w i).books id (some { p with stage := update p.stage b .used }), { (w i).tally with sums := update (w i).tally.sums id ((w i).tally.sums id + charge x.2) }⟩
  have e : Eases (w i) s := ⟨rfl, soft, rfl, rfl, rfl, fun id' => by
    by_cases c : id' = id
    · subst c; simp only [s, update_self]; exact fun y => le_add_of_nonneg_right (charge_nonneg fit y)
    · simp only [s, update_of_ne c]; exact le_rfl⟩
  have o' := o.eases e
  have none' : (w i).tally.answered id b = none := Option.eq_none_iff_forall_ne_some.2 fun y c => by
    obtain ⟨-, -, q, d, f⟩ := o.answered id b y c
    cases hp.symm.trans d; rw [st] at f; cases f
  have look {id' b' y} (c : update (w i).tally.answered id (update ((w i).tally.answered id) b (some (label, x.2))) id' b' = some y) :
      id' = id ∧ b' = b ∧ y = (label, x.2) ∨ ¬ (id' = id ∧ b' = b) ∧ (w i).tally.answered id' b' = some y := by
    by_cases e : id' = id
    · subst e; rw [update_self] at c
      by_cases f : b' = b
      · subst f; rw [update_self] at c; exact .inl ⟨rfl, rfl, (Option.some.inj c).symm⟩
      · exact .inr ⟨fun a => f a.2, by rwa [update_of_ne f] at c⟩
    · exact .inr ⟨fun a => e a.1, by rwa [update_of_ne e] at c⟩
  have h' := h.eases hi e
  refine h.side ⟨o'.pool, o'.flagged, o'.count, o'.bound, fun id' b' y c => ?_, fun id' F c d y => ?_, o'.lane⟩ (fun _ _ c => c) (by simpa only [update_self] using h'.tie i hi)
    (fun id' c => ?_) (fun id' b' q a c => ?_) fun d y hy _ id' b₁ b₂ ne l a₁ a₂ a₃ a₄ => ?_
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, c⟩ := look c
    · exact ⟨bnd, fit, _, update_self .., update_self ..⟩
    · exact o'.answered id' b' y c
  · by_cases m : id' = id ∧ b ∈ F
    · obtain ⟨rfl, m⟩ := m
      have := (o.sums id' (F.erase b) c (fun b' hb => have ⟨y, c⟩ := d b' (mem_of_mem_erase hb); ⟨y, ((look c).resolve_left fun a => ne_of_mem_erase hb a.2.1).2⟩) y).1
      obtain ⟨_, f⟩ := d b m
      obtain ⟨-, -, f⟩ | ⟨f, -⟩ := look f
      swap; · exact (f ⟨rfl, rfl⟩).elim
      have sum : ∑ b ∈ F, charge (c b) y ≤ ((w i).tally.sums id' + charge x.2) y := by rw [← sum_erase_add _ _ m, (Prod.mk.inj f).2]; exact add_le_add_left this _
      exact ⟨by simpa only [update_self] using sum, fun a => sum.trans (test a y)⟩
    · exact o'.sums id' F c (fun b' hb => have ⟨y, c⟩ := d b' hb; ⟨y, ((look c).resolve_left fun a => m ⟨a.1, a.2.1 ▸ hb⟩).2⟩) y
  · obtain ⟨q, c⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨_, c, -⟩ := (soft id').2 q c
    exact ne_none c
  · obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨rfl, rfl, -⟩ | ⟨-, c⟩ := look c
    swap; · exact .inl (c ▸ Option.some_ne_none _)
    obtain ⟨q', a', s', r⟩ := h.tie i hi _ p hp
    cases a.symm.trans a'
    refine .inr fun j hj hb ne => ?_
    obtain ⟨q', c, a', f, rfl, g⟩ := checked j (mem_before card mem (s' ▸ hj) ne)
    cases a.symm.trans a'
    have := h.proved _ _ c a f hb
    rwa [g, r, number_div _ lt] at this
  · obtain ⟨v, c⟩ := Option.ne_none_iff_exists'.1 a₂
    obtain ⟨rfl, rfl, -⟩ | ⟨-, c⟩ := look c
    · exact ne (o.lane d _ _ _ (e.open a₁) ⟨p, hp, st ▸ trivial⟩ l)
    · exact h.cross d i y hi hy id' b₁ b₂ ne l (e.open a₁) (c ▸ Option.some_ne_none _) a₃ a₄

end Glaze.Game.Joined.Counted
