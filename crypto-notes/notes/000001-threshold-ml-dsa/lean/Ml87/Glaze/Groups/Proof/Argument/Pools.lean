import Ml87.Glaze.Groups.Proof.Argument.StepsBase
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Pools` for keys on small groups.
/-! # Honest pools and proofs keep the shape of the tables -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
open Glaze.Game.Argument (calls_grow)
variable {Γ : Setting} {α β : Type} {κ : Kind} {C : Finset (Party Γ.ρ)}

/-! ## Rules for runs -/
theorem goes_loop {n : ℕ} {f : Fin n → Work Γ α} {Inv : Lab Γ → Prop} {P : Fin n → α → Lab Γ → Prop}
    (step : ∀ i s a s', Inv s → Goes s (f i) a s' → Inv s' ∧ Extends C s s' ∧ P i a s')
    (stay : ∀ i a s s', P i a s → Extends C s s' → P i a s') {s s' : Lab Γ} {v : Fin n → α} (h : Inv s) (go : Goes s (each n f) v s') :
    Inv s' ∧ Extends C s s' ∧ ∀ i, P i (v i) s' :=
  goes_each Extends.refl (fun _ _ _ => .trans) (fun i a t u _ e p => stay i a t u p e) step h go
theorem write_done {s s' : Lab Γ} {z v u} (go : Goes s (low (.write z v)) u s') : s'.done = s.done := by
  obtain ⟨rfl, -⟩ := goes_write.1 go; rfl
theorem toil_done {s s' : Lab Γ} {t : Start Γ κ} {γ r} (go : Goes s (low (.toil κ t γ)) r s') : s'.done = update s.done (κ, t.name) (some (label t.said, r.2.2.2.2)) := by
  obtain ⟨_, -, rfl, -⟩ := goes_toil.1 go; rfl
theorem Tidy.step (hS : Steps) {s s' : Lab Γ} {x a} (h : Tidy C s) (go : Goes s (low x) a s') (fit : Fit C s x) : Tidy C s' ∧ Extends C s s' := hS Γ C s s' x a h fit go
theorem read_step (hR : Reads) {s s' : Lab Γ} {z v} (h : Tidy C s) (go : Goes s (low (.read z)) v s') :
    Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ s'.full z = some v ∧ ∀ y, z ≠ y → s'.table y = s.table y := by
  obtain ⟨a, b, c, d, -, e⟩ := hR Γ C _ (ora₃ z) s s' v h (by rwa [reads, ora₃, via_call])
  exact ⟨a, b, c, (runs_ora ..).1 d, fun y ne => e y (.call_zero (by simp [ne]) 0)⟩
/-- Fresh strings leave the table as it is. -/
theorem fresh_loop (hS : Steps) {s s' : Lab Γ} {n} {x : Fin n → Seed} (h : Tidy C s) (go : Goes s (each n fun _ => low .fresh) x s') :
    Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ s'.table = s.table ∧ ∀ j, x j ∉ s.known ∧ x j ∈ s'.known := by
  obtain ⟨⟨t, d, b, -⟩, e, new⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s.done ∧ u.table = s.table ∧ s.known ⊆ u.known)
    (P := fun _ a u => a ∉ s.known ∧ a ∈ u.known) (fun p u a u' ⟨tu, du, bu, ku⟩ gu => by
      obtain ⟨a₁, a₂⟩ := tu.step hS gu trivial
      obtain ⟨rfl, -, new⟩ := goes_fresh.1 gu
      exact ⟨⟨a₁, du, bu, ku.trans a₂.known⟩, a₂, fun k => new (ku k), mem_insert_self _ _⟩) (fun _ _ _ _ a e => ⟨a.1, e.known a.2⟩) ⟨h, rfl, rfl, subset_rfl⟩ go
  exact ⟨t, e, d, b, new⟩

/-! ## An honest proof -/
theorem proof_step (hS : Steps) (hR : Reads) {s s' : Lab Γ} {y : Blank κ} {b c π} (h : Tidy C s) (honest : b.2.1 ∉ C) (free : s.done (κ, b) = none)
    (go : Goes s (lowProof y b c) π s') : Tidy C s' ∧ Extends C s s' ∧ ∀ b' x, s'.done b' = some x → s.done b' = some x ∨ b' = (κ, b) ∧ x.1 = label c := by
  unfold lowProof at go
  replace go := goes_bind.1 go; obtain ⟨γ, s₃, g₃, go⟩ := go
  obtain ⟨t₃, e₃, d₃, -⟩ := read_step hR h g₃
  replace go := goes_bind.1 go; obtain ⟨w, s₇, g₇, go⟩ := go
  obtain ⟨t₇, e₇⟩ := t₃.step hS g₇ ⟨honest, by rw [d₃]; exact free⟩
  have d₇ := toil_done g₇
  replace go := goes_bind.1 go; obtain ⟨γ', s₈, g₈, go⟩ := go
  obtain ⟨t₈, e₈, d₈, -⟩ := read_step hR t₇ g₈
  replace go := goes_bind.1 go; obtain ⟨shown, s₉, g₉, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_pure.1 go
  obtain ⟨⟨t₉, d₉⟩, e₉, -⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s₈.done) (P := fun _ _ _ => True)
    (fun p u a u' ⟨tu, du⟩ gu => by
      split at gu
      · replace gu := goes_draw.1 gu; obtain ⟨top, -, gu⟩ := gu
        replace gu := goes_bind.1 gu; obtain ⟨_, u₁, w₁, gu⟩ := gu
        obtain ⟨-, rfl, -⟩ := goes_pure.1 gu
        obtain ⟨a₁, a₂⟩ := tu.step hS w₁ ⟨honest, (label c, w.2.2.2.2), by rw [du, d₈, d₇]; exact update_self .., ‹_›⟩
        exact ⟨⟨a₁, (write_done w₁).trans du⟩, a₂, trivial⟩
      · obtain ⟨-, rfl, -⟩ := goes_pure.1 gu
        exact ⟨⟨tu, du⟩, .refl _, trivial⟩) (fun _ _ _ _ _ _ => trivial) ⟨t₈, rfl⟩ g₉
  refine ⟨t₉, e₃.trans (e₇.trans (e₈.trans e₉)), fun b' x u => ?_⟩
  rw [d₉, d₈, d₇, d₃, update_apply] at u
  split at u
  · obtain rfl := Option.some.inj u; exact .inr ⟨‹_›, rfl⟩
  · exact .inl u
theorem opens_of (hS : Steps) (hR : Reads) : Opens := fun Γ C s s' id i h honest => ⟨fun m c τ o free go => by
  unfold lowProve at go
  rcases k : m.page (c.n / m.K) with _ | ⟨y, leaves, tree⟩
  · simp only [k, Option.elim] at go
    obtain ⟨-, rfl, -⟩ := goes_pure.1 go
    exact ⟨h, .refl _, fun _ _ => .inl⟩
  simp only [k, Option.elim] at go
  replace go := goes_draw.1 go; obtain ⟨⟨salt, x⟩, -, go⟩ := go
  replace go := goes_bind.1 go; obtain ⟨_, s₁, g₁, go⟩ := go
  obtain ⟨t₁, e₁⟩ := h.step hS g₁ honest
  replace go := goes_draw.1 go; obtain ⟨d, -, go⟩ := go
  replace go := goes_bind.1 go; obtain ⟨_, s₂, g₂, go⟩ := go
  obtain ⟨t₂, e₂⟩ := t₁.step hS g₂ honest
  replace go := goes_draw.1 go; obtain ⟨⟨later, bits⟩, -, go⟩ := go
  replace go := goes_bind.1 go; obtain ⟨π, s₃, g₃, go⟩ := go
  obtain ⟨-, rfl, -⟩ := goes_pure.1 go
  have d₂ := (write_done g₂).trans (write_done g₁)
  obtain ⟨t₃, e₃, d₃⟩ := proof_step hS hR t₂ (b := (id, i, c.n / m.K)) honest (d₂ ▸ free) g₃
  exact ⟨t₃, e₁.trans (e₂.trans e₃), d₂ ▸ d₃⟩, fun y c π free go => proof_step hS hR h (b := (id, i, 0)) honest free go⟩

/-! ## An honest pool -/
/-- A path that starts at a new string ends at a new string. -/
theorem leads_new {s s' : Lab Γ} (h : Tidy C s) (e : Extends C s s') {d p x y} (k : Leads (Forks s'.table) d p x y) (new : x ∉ s.known) : y ∉ s.known := by
  induction d generalizing p y with
  | zero => exact k.2 ▸ new
  | succ d ih =>
    obtain ⟨l, r, u, k⟩ := k
    rcases e.new (.fork l r) _ trivial u with old | w | w
    · have := (h.closed (.fork l r) _ trivial old).2
      split at k
      · exact absurd (this (by simp [holds])) (ih k)
      · exact absurd (this (by simp [holds])) (ih k)
    · exact w
    · exact w.elim
attribute [local irreducible] HashTree.grow each
theorem front_calls (b : Name Γ) (x) (t : (Fin 17 → Lines κ) → Degree κ) (u root) : (front b x t).Calls (· = .digest κ b root u) 0 := by
  unfold front
  refine Prog.Calls.bind (a := 0) (b := 0) (calls_grow (fun l r => ?_) 14 _) fun _ => Prog.Calls.bind (a := 0) (b := 0) (.call_zero (by simp) 0) fun _ => .pure _ _
  exact .call_zero (by simp) 0
theorem growing_calls (b : Name Γ) (K x d u) : (growing b K x).Calls (· = .node b d u) 0 := calls_grow (fun l r => .call_zero (x := Ora₃.tree b l r) (by simp) 0) ..
theorem front_runs {F : Table₃ Γ} {b : Name Γ} {x} {t : Degree κ} {f} (h : Runs F (front b x fun _ => t) f) :
    (∀ p : Fin 16384, Leads (Forks F) 14 p (x p) f.tree.top) ∧ F (.degree κ b f.tree.top) ≠ none := by
  unfold front at h
  obtain ⟨τ, grown, run⟩ := (runs_bind ..).1 h
  obtain ⟨γ, degree, e⟩ := (runs_bind ..).1 run
  rw [(runs_pure ..).1 e]
  exact ⟨fun p => by simpa using forks_of_grow grown (p := p) p.2, by rw [(runs_ora ..).1 degree]; simp⟩
attribute [local irreducible] front growing
/-- The trees of a blank stand, its root is new, its challenge is drawn, and the table has grown at inner nodes alone. -/
theorem blank_step (hS : Steps) (hR : Reads) {s s' : Lab Γ} {b} {y : Blank κ} (h : Tidy C s) (go : Goes s (lowBlank κ b) y s') :
    Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ (∀ p : Fin 16384, Leads (Forks s'.table) 14 p (y.leaves p) y.front.tree.top ∧ Shut s' κ b p (y.leaves p)) ∧
      s'.chal (.degree κ b y.front.tree.top) ≠ none ∧ s'.table (.digest κ b y.front.tree.top y.front.test) = none := by
  replace go := goes_bind.1 go; obtain ⟨x, s₁, g₁, go⟩ := go
  obtain ⟨t₁, e₁, d₁, b₁, new⟩ := fresh_loop hS h g₁
  replace go := goes_draw.1 go; obtain ⟨t, -, go⟩ := go
  replace go := goes_map.1 go; obtain ⟨f, go, rfl⟩ := go
  obtain ⟨t₃, e₃, d₃, run, -, off⟩ := hR Γ C _ _ _ _ _ t₁ go
  obtain ⟨up, degree⟩ := front_runs run
  rw [Lab.forks_full] at up
  refine ⟨t₃, e₁.trans e₃, d₃.trans d₁, fun p => ⟨up p, e₃.shut ⟨(new p).2, fun v k => absurd (h.closed (.leaf κ b p v) _ trivial (b₁ ▸ k)).1 (new p).1⟩⟩,
    Lab.full_challenge s' (z := .degree κ b f.tree.top) trivial ▸ degree, ?_⟩
  rw [off _ (front_calls ..), b₁]
  by_contra k
  obtain ⟨v, k⟩ := Option.ne_none_iff_exists'.1 k
  exact leads_new h (e₁.trans e₃) (up 0) (new 0).1 ((h.closed (.digest ..) _ trivial k).2 (mem_singleton_self _))
theorem top_step (hS : Steps) {s s' : Lab Γ} {y : Roof Γ} {x} (h : Tidy C s) (fit : Fit C s (.top y)) (go : Goes s (low (.top y)) x s') :
    Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ s'.table y.point = some (y.value x) ∧ x ∉ s.known ∧ x ∈ s'.known := by
  obtain ⟨t, e⟩ := h.step hS go fit
  obtain ⟨rfl, -, new⟩ := goes_top.1 go
  exact ⟨t, e, rfl, by simp, fun k => new (mem_union_left _ k), mem_insert_self _ _⟩
theorem page_step (hS : Steps) (hR : Reads) {s s' : Lab Γ} {b K y} (h : Tidy C s) (go : Goes s (lowPage b K) y s') :
    Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ (∃ d, Planted s' b y.1.1 d ∧ s'.table (.node b d y.1.2.2.top) = some y.2) ∧ y.2 ∉ s.known ∧ y.2 ∈ s'.known := by
  replace go := goes_bind.1 go; obtain ⟨z, s₁, g₁, go⟩ := go
  obtain ⟨t₁, e₁, d₁, leaves, -, free⟩ := blank_step hS hR h g₁
  replace go := goes_bind.1 go; obtain ⟨d, s₂, g₂, go⟩ := go
  obtain ⟨t₂, e₂, d₂, digest, off₂⟩ := read_step hR t₁ g₂
  rw [Lab.full_table _ (z := .digest ..) id] at digest
  have new : d ∉ s₁.known := ((e₂.new (.digest ..) _ trivial digest).resolve_left (by simp [free])).resolve_right id
  replace go := goes_bind.1 go; obtain ⟨x, s₃, g₃, go⟩ := go
  obtain ⟨t₃, e₃, d₃, b₃, -⟩ := fresh_loop hS t₂ g₃
  replace go := goes_bind.1 go; obtain ⟨tree, s₄, g₄, go⟩ := go
  obtain ⟨t₄, e₄, d₄, -, -, off₄⟩ := hR Γ C _ _ _ _ _ t₃ g₄
  replace go := goes_map.1 go; obtain ⟨u, go, rfl⟩ := go
  obtain ⟨t₅, e₅, d₅, entry, fresh, shown⟩ := top_step hS (y := .inl (b, d, tree.top)) t₄ ⟨by
    show s₄.table (.node b d tree.top) = none
    rw [off₄ _ (growing_calls ..), b₃, off₂ _ (by simp)]
    by_contra k
    obtain ⟨v, k⟩ := Option.ne_none_iff_exists'.1 k
    exact new ((t₁.closed (.node ..) _ trivial k).2 (by simp [holds])), trivial⟩ go
  have e₀ := e₁.trans (e₂.trans (e₃.trans e₄))
  exact ⟨t₅, e₀.trans e₅, by rw [d₅, d₄, d₃, d₂, d₁], ⟨d, (e₃.trans (e₄.trans e₅)).planted ⟨digest, fun p => ⟨(leaves p).1.mono e₂.forks, e₂.shut (leaves p).2⟩⟩, entry⟩,
    fun k => fresh (e₀.known k), shown⟩

theorem pools_of (hS : Steps) (hR : Reads) : Pools := by
  intro Γ C s s' id i K B m h go
  replace go := goes_bind.1 go; obtain ⟨pages, s₁, g₁, go⟩ := go
  obtain ⟨⟨t₁, d₁, -⟩, e₁, paged⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s.done ∧ s.known ⊆ u.known)
    (P := fun b y u => (∃ d, Planted u (id, i, b) y.1.1 d ∧ u.table (.node (id, i, b) d y.1.2.2.top) = some y.2) ∧ y.2 ∉ s.known ∧ y.2 ∈ u.known)
    (fun b u y u' ⟨tu, du, ku⟩ gu => by
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := page_step hS hR tu gu
      exact ⟨⟨a₁, a₃.trans du, ku.trans a₂.known⟩, a₂, a₄, fun k => a₅ (ku k), a₆⟩)
    (fun _ _ _ _ ⟨⟨d, a, b⟩, c, c'⟩ e => ⟨⟨d, e.planted a, e.kept (.node ..) _ trivial b⟩, c, e.known c'⟩) ⟨h, rfl, subset_rfl⟩ g₁
  replace go := goes_bind.1 go; obtain ⟨y, s₂, g₂, go⟩ := go
  obtain ⟨t₂, e₂, d₂, leaves, ready, free⟩ := blank_step hS hR t₁ g₂
  replace go := goes_bind.1 go; obtain ⟨k, s₃, g₃, go⟩ := go
  obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
  obtain ⟨t₃, e₃, d₃, entry, fresh, shown⟩ := top_step hS (y := .inr ((id, i, 0), y.front.tree.top, y.front.test)) t₂ ⟨free, ready⟩ g₃
  refine ⟨t₃, e₁.trans (e₂.trans e₃), by rw [d₃, d₂, d₁], rfl, ⟨⟨entry, fun p => ⟨(leaves p).1.mono e₃.forks, e₃.shut (leaves p).2⟩⟩, fun b u hu => ?_⟩, ?_⟩
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    rw [List.length_ofFn] at lt
    obtain ⟨⟨d, a, c⟩, -⟩ := paged ⟨b, lt⟩
    exact ⟨_, dif_pos lt, d, (e₂.trans e₃).planted a, by rw [List.getElem_ofFn]; exact (e₂.trans e₃).kept (.node ..) _ trivial c⟩
  · rintro u (hu | rfl)
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hu
      exact ⟨(paged b).2.1, (e₂.trans e₃).known (paged b).2.2⟩
    · exact ⟨fun k => fresh ((e₁.trans e₂).known k), shown⟩

end Glaze.Game.Joined.Argument
