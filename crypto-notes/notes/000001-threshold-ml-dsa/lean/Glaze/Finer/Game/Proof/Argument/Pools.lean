import Glaze.Finer.Game.Proof.Argument.Paths
import Glaze.Finer.Game.Proof.Argument.StepsBase
-- A copy of `Glaze.Game.Proof.Argument.Pools` for cells of 11 bits and more signers.
/-! # Honest pools and openings keep the shape of the tables -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)}

/-! ## Rules for runs -/
theorem goes_loop {n : ℕ} {f : Fin n → Work Γ α} {Inv : Lab Γ → Prop} {P : Fin n → α → Lab Γ → Prop}
    (step : ∀ i s a s', Inv s → Goes s (f i) a s' → Inv s' ∧ Extends C s s' ∧ P i a s')
    (stay : ∀ i a s s', P i a s → Extends C s s' → P i a s') {s s' : Lab Γ} {v : Fin n → α} (h : Inv s) (go : Goes s (each n f) v s') :
    Inv s' ∧ Extends C s s' ∧ ∀ i, P i (v i) s' :=
  goes_each Extends.refl (fun _ _ _ => .trans) (fun i a t u _ e p => stay i a t u p e) step h go
theorem fresh_new {s s' : Lab Γ} {u : Seed} (go : Goes s (low .fresh) u s') :
    u ∉ s.known ∧ u ∈ s'.known ∧ s'.book = s.book ∧ s'.done = s.done := by
  obtain ⟨rfl, -, new⟩ := goes_fresh.1 go
  exact ⟨new, mem_insert_self _ _, rfl, rfl⟩
theorem top_new {s s' : Lab Γ} {l r x : Dig} (go : Goes s (low (.top l r)) x s') :
    narrow x ∉ s.known ∧ narrow x ∈ s'.known ∧ s'.book.table (.tree l r) = some x ∧ s'.done = s.done := by
  obtain ⟨rfl, -, new⟩ := goes_top.1 go
  exact ⟨fun k => new (mem_union_left _ k), mem_insert_self _ _, by simp, rfl⟩
theorem write_done {s s' : Lab Γ} {z v u} (go : Goes s (low (.write z v)) u s') : s'.done = s.done := by
  obtain ⟨rfl, -⟩ := goes_write.1 go; rfl
theorem toil_done {s s' : Lab Γ} {t q v r} (go : Goes s (low (.toil t q v)) r s') : s'.done = update s.done t.1 (some (t.2.1, r.2.2)) := by
  obtain ⟨_, -, rfl, -⟩ := goes_toil.1 go; rfl
theorem Tidy.step (hS : Steps) {s s' : Lab Γ} {x a} (h : Tidy C s) (go : Goes s (low x) a s') (fit : Fit C s x) :
    Tidy C s' ∧ Extends C s s' := hS Γ C s s' x a h fit go
theorem read_step (hR : Reads) {s s' : Lab Γ} {z v} (h : Tidy C s) (go : Goes s (low (.read z)) v s') :
    Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done := by
  obtain ⟨a, b, c, -⟩ := hR Γ C _ (ora₃ z) s s' v h (by rwa [reads, ora₃, via_call])
  exact ⟨a, b, c⟩

/-! ## An honest opening -/
theorem opens_of (hS : Steps) (hR : Reads) : Opens := by
  intro Γ C s s' id i m c o h honest free go
  unfold lowProve at go
  rcases k : m.block (c.1 / Γ.ρ.K) with _ | ⟨ds, f⟩
  · simp only [k, Option.elim] at go
    obtain ⟨-, rfl, -⟩ := goes_pure.1 go
    exact ⟨h, .refl _, fun _ _ => .inl⟩
  simp only [k, Option.elim] at go
  replace go := goes_bind.1 go; obtain ⟨⟨x, salt⟩, s₀, g₀, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_sample.1 g₀
  replace go := goes_bind.1 go; obtain ⟨_, s₁, g₁, go⟩ := go
  obtain ⟨t₁, e₁⟩ := h.step hS g₁ honest
  have d₁ := write_done g₁
  replace go := goes_bind.1 go; obtain ⟨later, s₂, g₂, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_sample.1 g₂
  replace go := goes_bind.1 go; obtain ⟨γ, s₃, g₃, go⟩ := go
  obtain ⟨t₃, e₃, d₃⟩ := read_step hR t₁ g₃
  replace go := goes_bind.1 go; obtain ⟨q, s₄, g₄, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_sample.1 g₄
  replace go := goes_bind.1 go; obtain ⟨e, s₅, g₅, go⟩ := go
  obtain ⟨t₅, e₅, d₅⟩ := read_step hR t₃ g₅
  replace go := goes_bind.1 go; obtain ⟨v, s₆, g₆, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_sample.1 g₆
  replace go := goes_bind.1 go; obtain ⟨⟨more, nonce, places⟩, s₇, g₇, go⟩ := go
  obtain ⟨t₇, e₇⟩ := t₅.step hS g₇ ⟨honest, by rw [d₅, d₃, d₁]; exact free⟩
  have d₇ := toil_done g₇
  replace go := goes_bind.1 go; obtain ⟨γ', s₈, g₈, go⟩ := go
  obtain ⟨t₈, e₈, d₈⟩ := read_step hR t₇ g₈
  replace go := goes_bind.1 go; obtain ⟨shown, s₉, g₉, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_pure.1 go
  obtain ⟨⟨t₉, d₉⟩, e₉, -⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s₈.done) (P := fun _ _ _ => True)
    (fun p u a u' ⟨tu, du⟩ gu => by
      split at gu
      · replace gu := goes_bind.1 gu; obtain ⟨⟨top, salt⟩, u₀, w₀, gu⟩ := gu
        obtain ⟨-, rfl, -⟩ := goes_sample.1 w₀
        replace gu := goes_bind.1 gu; obtain ⟨_, u₁, w₁, gu⟩ := gu
        obtain ⟨-, rfl, -⟩ := goes_pure.1 gu
        obtain ⟨a₁, a₂⟩ := tu.step hS w₁ ⟨honest, (c, places), by rw [du, d₈, d₇]; exact update_self .., ‹_›⟩
        exact ⟨⟨a₁, (write_done w₁).trans du⟩, a₂, trivial⟩
      · obtain ⟨-, rfl, -⟩ := goes_pure.1 gu
        exact ⟨⟨tu, du⟩, .refl _, trivial⟩) (fun _ _ _ _ _ _ => trivial) ⟨t₈, rfl⟩ g₉
  refine ⟨t₉, e₁.trans (e₃.trans (e₅.trans (e₇.trans (e₈.trans e₉)))), fun b y u => ?_⟩
  rw [d₉, d₈, d₇, d₅, d₃, d₁, update_apply] at u
  split at u
  · obtain rfl := Option.some.inj u; exact .inr ⟨‹_›, rfl⟩
  · exact .inl u

/-! ## Paths -/
/-- A path that starts at a new string ends at a new string. -/
theorem Leads.new {s s' : Lab Γ} (h : Tidy C s) (e : Extends C s s') {d p x y} (k : Leads (Trees s'.book.table) d p x y)
    (new : narrow x ∉ s.known) : narrow y ∉ s.known := by
  induction d generalizing p y with
  | zero => exact k.2 ▸ new
  | succ d ih =>
    obtain ⟨l, r, u, k⟩ := k
    rcases e.new _ _ u with old | w | w
    · have := (h.closed _ _ old).2
      split at k
      · exact absurd (this (by simp [holds])) (ih k)
      · exact absurd (this (by simp [holds])) (ih k)
    · exact w
    · exact w.elim
/-- Of two leftmost paths to one end, the shorter starts at an inner node of the longer. -/
theorem Leads.deeper {δ : Type} {E : δ → δ → δ → Prop} (once : ∀ l r l' r' y, E l r y → E l' r' y → l = l') {h d x x' y}
    (a : Leads E h 0 x y) (b : Leads E d 0 x' y) (lt : h < d) : ∃ l r, E l r x := by
  induction h generalizing d y with
  | zero => obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero lt.ne'; obtain ⟨l, r, u, -⟩ := b; exact ⟨l, r, a.2 ▸ u⟩
  | succ h ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt lt)
    obtain ⟨l, r, u, a⟩ := a; obtain ⟨l', r', u', b⟩ := b
    rw [if_pos (Nat.two_pow_pos _)] at a b
    exact ih a (once _ _ _ _ _ u' u ▸ b) (by omega)
/-- The left child in a call of the growth of a tree is the top of a lower tree. -/
theorem asks_lower {F : Table₃ Γ} {d : ℕ} {x : ℕ → Dig} {l r} (h : Asks F (.tree l r) (HashTree.grow (fun l r => ora₃ (.tree l r)) d x)) :
    ∃ k < d, ∃ i, Leads (Trees F) k 0 (x i) l := by
  induction d generalizing x with
  | zero => exact h.elim
  | succ d ih =>
    rcases (asks_bind ..).1 h with h | ⟨a, ra, h⟩
    · obtain ⟨k, u, w⟩ := ih h; exact ⟨k, by omega, w⟩
    rcases (asks_bind ..).1 h with h | ⟨b, -, h⟩
    · obtain ⟨k, u, i, w⟩ := ih h; exact ⟨k, by omega, _, w⟩
    rcases h with h | ⟨_, -, h⟩
    · obtain ⟨rfl, -⟩ := Ora₃.tree.inj h
      exact ⟨d, by omega, 0, trees_of_grow ra (Nat.two_pow_pos _)⟩
    · exact h.elim

/-! ## An honest pool -/
theorem block_step (hS : Steps) (hR : Reads) {s s' : Lab Γ} {b y} (h : Tidy C s) (go : Goes s (lowBlock b) y s') :
    (Tidy C s' ∧ s'.done = s.done) ∧ Extends C s s' ∧ Planted s' b y := by
  replace go := goes_bind.1 go; obtain ⟨x, s₁, g₁, go⟩ := go
  obtain ⟨⟨t₁, d₁⟩, e₁, shut⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s.done) (P := fun p a u => Shut u b p a)
    (fun p u a u' ⟨tu, du⟩ gu => by
      obtain ⟨a₁, a₂⟩ := hS Γ C _ _ .fresh _ tu trivial gu
      obtain ⟨new, shown, book, done⟩ := fresh_new gu
      exact ⟨⟨a₁, done.trans du⟩, a₂, shown, fun x salt k => absurd (tu.closed (.leaf b p x salt) a (book ▸ k)).1 new⟩)
    (fun _ _ _ _ a e => e.shut a) ⟨h, rfl⟩ g₁
  replace go := goes_bind.1 go; obtain ⟨t, s₂, g₂, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_sample.1 g₂
  replace go := goes_map.1 go; obtain ⟨f, go, rfl⟩ := go
  obtain ⟨t₃, e₃, d₃, run, -⟩ := hR Γ C _ _ _ _ _ t₁ go
  obtain ⟨τ, grown, run⟩ := (runs_bind ..).1 run
  obtain ⟨γ, -, run⟩ := (runs_bind ..).1 run
  obtain ⟨d, digest, rfl⟩ := (runs_bind ..).1 run
  refine ⟨⟨t₃, d₃.trans d₁⟩, e₁.trans e₃, (Lab.full_digest _ id).symm.trans ((runs_ora ..).1 digest), fun p => ⟨?_, e₃.shut (shut p)⟩⟩
  simpa [Lab.nodes_full] using nodes_of_grow grown (p := p) p.2

theorem pools_of (hS : Steps) (hR : Reads) : Pools := by
  intro Γ C s s' id i B m row h honest pos go
  have hK : 0 < Γ.ρ.K := by revert row; generalize Γ.ρ = ρ; revert ρ; simp [rows]
  have hN : 0 < B * Γ.ρ.K := Nat.mul_pos pos hK
  obtain ⟨d, hd⟩ : ∃ d, depth Γ B = d + 1 := Nat.exists_eq_add_one_of_ne_zero (Nat.clog_pos one_lt_two (by omega)).ne'
  have room : B < 2 ^ d + 2 ^ d := by
    have := Nat.le_pow_clog one_lt_two (B + B * Γ.ρ.K)
    rw [show Nat.clog 2 (B + B * Γ.ρ.K) = d + 1 from hd, pow_succ] at this; omega
  unfold lowPool at go
  simp only [hd, Nat.add_sub_cancel] at go
  replace go := goes_bind.1 go; obtain ⟨blocks, s₁, g₁, go⟩ := go
  obtain ⟨⟨t₁, d₁⟩, e₁, planted⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s.done)
    (P := fun b y u => Planted u (id, i, b) y)
    (fun b u y u' ⟨tu, du⟩ gu => by
      obtain ⟨⟨a₁, a₂⟩, a₃⟩ := block_step hS hR tu gu
      exact ⟨⟨a₁, a₂.trans du⟩, a₃⟩) (fun _ _ _ _ a e => e.planted a) ⟨h, rfl⟩ g₁
  replace go := goes_bind.1 go; obtain ⟨leaves, s₂, g₂, go⟩ := go
  obtain ⟨⟨t₂, d₂, b₂, -⟩, e₂, bare⟩ := goes_loop (C := C)
    (Inv := fun u => Tidy C u ∧ u.done = s₁.done ∧ u.book = s₁.book ∧ s₁.known ⊆ u.known) (P := fun _ a u => Bare C u a ∧ a ∉ s₁.known)
    (fun p u a u' ⟨tu, du, bu, ku⟩ gu => by
      obtain ⟨a₁, a₂⟩ := hS Γ C _ _ .fresh _ tu trivial gu
      obtain ⟨new, shown, book, done⟩ := fresh_new gu
      exact ⟨⟨a₁, done.trans du, book.trans bu, ku.trans a₂.known⟩, a₂,
        ⟨shown, fun z v _ k w => new (w ▸ (tu.closed _ _ (book ▸ k)).1)⟩, fun k => new (ku k)⟩)
    (fun _ _ _ _ a e => ⟨e.bare a.1, a.2⟩) ⟨t₁, rfl, rfl, subset_rfl⟩ g₂
  replace go := goes_bind.1 go; obtain ⟨left, s₃, g₃, go⟩ := go
  obtain ⟨t₃, e₃, d₃, r₃, -, n₃⟩ := hR Γ C _ _ _ _ _ t₂ g₃
  replace go := goes_bind.1 go; obtain ⟨right, s₄, g₄, go⟩ := go
  obtain ⟨t₄, e₄, d₄, r₄, -, n₄⟩ := hR Γ C _ _ _ _ _ t₃ g₄
  replace go := goes_bind.1 go; obtain ⟨root, s₅, g₅, go⟩ := go
  obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
  set all := poolLeaves B _ (fun b => (blocks b).2.digest) leaves with hall
  have up {u u' : Lab Γ} (e : Extends C u u') {k p x y} (a : Leads (Trees u.book.table) k p x y) : Leads (Trees u'.book.table) k p x y :=
    a.mono e.trees
  have pl (p) (lt : p < 2 ^ d) := up e₄ (s₃.trees_full ▸ trees_of_grow r₃ lt)
  have pr (p) (lt : p < 2 ^ d) : Leads (Trees s₄.book.table) d p (all (2 ^ d + p)) right.top := s₄.trees_full ▸ trees_of_grow r₄ lt
  have leaf (j l r) : ¬ Trees s₄.book.table l r (all j) := fun k => by
    simp only [hall, poolLeaves] at k
    split at k
    · have := t₄.once (.tree l r) _ (.block ..) _ trivial trivial k ((e₂.trans (e₃.trans e₄)).planted (planted ⟨j, ‹_›⟩)).1 (narrow_widen _)
      cases this
    · split at k
      · exact ((e₃.trans e₄).bare (bare _).1).2 (.tree l r) _ trivial k (narrow_widen _)
      · exact t₄.zero.2 (.tree l r) _ trivial k rfl
  have low' {k j} (lt : k < d) (a : Leads (Trees s₄.book.table) k 0 (all j) left.top) : False := by
    obtain ⟨l, r, u⟩ := a.deeper (fun l r l' r' y u u' => (t₄.trees l r l' r' y u u').1)
      (pl 0 (Nat.two_pow_pos _)) lt
    exact leaf j l r u
  have fit : s₄.book.table (.tree left.top right.top) = none := by_contra fun k => by
    rcases n₄ _ k with k | ⟨-, k⟩
    rcases n₃ _ k with k | ⟨-, k⟩
    · obtain ⟨v, k⟩ := Option.ne_none_iff_exists'.1 k
      have held := (t₁.closed _ _ (b₂ ▸ k)).2
      have new : narrow (all B) ∉ s₁.known := by
        simp only [hall, poolLeaves, lt_irrefl, Nat.sub_self, hN, dite_false, dite_true, narrow_widen]; exact (bare _).2
      by_cases side : B < 2 ^ d
      · exact (pl B side).new t₁ (e₂.trans (e₃.trans e₄)) new (held (by simp [holds]))
      · have := pr (B - 2 ^ d) (by omega)
        rw [show 2 ^ d + (B - 2 ^ d) = B by omega] at this
        exact this.new t₁ (e₂.trans (e₃.trans e₄)) new (held (by simp [holds]))
    · obtain ⟨k, lt, j, a⟩ := asks_lower k; exact low' lt (up e₄ (s₃.trees_full ▸ a))
    · obtain ⟨k, lt, j, a⟩ := asks_lower k; exact low' lt (s₄.trees_full ▸ a)
  obtain ⟨t₅, e₅⟩ := hS Γ C _ _ (.top _ _) _ t₄ fit g₅
  obtain ⟨new, shown, entry, d₅⟩ := top_new g₅
  have e₀ := e₁.trans (e₂.trans (e₃.trans e₄))
  refine ⟨t₅, e₀.trans e₅, by rw [d₅, d₄, d₃, d₂, d₁], rfl, fun b lt => ⟨blocks ⟨b, lt⟩, dif_pos lt,
    (e₂.trans (e₃.trans (e₄.trans e₅))).planted (planted ⟨b, lt⟩), ?_⟩, fun k => new (e₀.known k), shown⟩
  have at_b : all b = widen (blocks ⟨b, lt⟩).2.digest := dif_pos lt
  rw [hd, ← at_b]
  refine ⟨_, _, entry, ?_⟩
  split
  · exact up e₅ (pl b ‹_›)
  · have := pr (b - 2 ^ d) (by have : b < B := lt; omega)
    rw [show 2 ^ d + (b - 2 ^ d) = b by omega] at this
    exact up e₅ this

end Glaze.Game.Argument
