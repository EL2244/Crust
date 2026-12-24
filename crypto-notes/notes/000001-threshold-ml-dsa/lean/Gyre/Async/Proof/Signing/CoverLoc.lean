import Mathlib
namespace Gyre.Async.Base.Cover
open Filter
variable {T α β γ δ : Type} {l : Filter T} {t₀ : T}

def Loc {β : Sort _} (l : Filter T) (t₀ : T) (f : T → β) : Prop := ∀ᶠ t in l, f t = f t₀

namespace Loc
theorem ev {β : Sort _} {f : T → β} (h : Loc l t₀ f) : ∀ᶠ t in l, f t = f t₀ := h
theorem of_ev {β : Sort _} {f : T → β} (h : ∀ᶠ t in l, f t = f t₀) : Loc l t₀ f := h
theorem of_all {β : Sort _} {f : T → β} (h : ∀ t, f t = f t₀) : Loc l t₀ f := Eventually.of_forall h
theorem const {β : Sort _} (b : β) : Loc l t₀ fun _ => b := of_all fun _ => rfl
theorem app {β γ : Sort _} {a : T → β} (f : T → β → γ) (ha : Loc l t₀ a) (hf : Loc l t₀ fun t => f t (a t₀)) :
    Loc l t₀ fun t => f t (a t) := by
  filter_upwards [ha.ev, hf.ev] with t e1 e2
  rw [e1, e2]
theorem comp {β γ : Sort _} {a : T → β} (g : β → γ) (ha : Loc l t₀ a) : Loc l t₀ fun t => g (a t) :=
  app (fun _ => g) ha (const _)
theorem comp₂ {β γ δ : Sort _} {a : T → β} {b : T → γ} (g : β → γ → δ) (ha : Loc l t₀ a) (hb : Loc l t₀ b) :
    Loc l t₀ fun t => g (a t) (b t) := app (fun t x => g x (b t)) ha (hb.comp _)
theorem list {β : Sort _} {f : T → α → β} {L : List α} (h : ∀ a ∈ L, Loc l t₀ fun t => f t a) :
    ∀ᶠ t in l, ∀ a ∈ L, f t a = f t₀ a := by
  induction L with
  | nil => simp
  | cons a L ih =>
    filter_upwards [(h a (by simp)).ev, ih fun b hb => h b (by simp [hb])] with t e1 e2
    simpa using ⟨e1, e2⟩
theorem set {α : Type _} {β : Sort _} {f : T → α → β} {s : Set α} (hs : s.Finite)
    (h : ∀ a ∈ s, Loc l t₀ fun t => f t a) : ∀ᶠ t in l, ∀ a ∈ s, f t a = f t₀ a :=
  (eventually_all_finite hs).2 h
theorem pi {α : Type _} [Finite α] {β : α → Sort _} {f : T → (a : α) → β a} (h : ∀ a, Loc l t₀ fun t => f t a) :
    Loc l t₀ f := by
  filter_upwards [eventually_all.2 h] with t e
  exact funext e
theorem map {f : T → α → β} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) : Loc l t₀ fun t => L.map (f t) := by
  filter_upwards [list (L := L) fun a _ => h a] with t e
  exact List.map_congr_left e
theorem filter {f : T → α → Bool} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) :
    Loc l t₀ fun t => L.filter (f t) := by
  filter_upwards [list (L := L) fun a _ => h a] with t e
  exact List.filter_congr e
theorem all {f : T → α → Bool} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) : Loc l t₀ fun t => L.all (f t) := by
  simpa only [List.all_map, Function.comp_def, id] using (map (L := L) h).comp fun x => x.all id
theorem mapM {f : T → α → Option β} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) :
    Loc l t₀ fun t => L.mapM (f t) := by
  simpa only [List.mapM_map, Function.comp_def, id] using (map (L := L) h).comp fun x => x.mapM id
theorem bind {o : T → Option α} {g : T → α → Option β} (ho : Loc l t₀ o) (h : ∀ y, Loc l t₀ fun t => g t y) :
    Loc l t₀ fun t => (o t).bind (g t) := by
  refine app (fun t x => Option.bind x (g t)) ho ?_
  cases o t₀ with
  | none => exact const _
  | some y => exact h y
theorem omap {o : T → Option α} {g : T → α → β} (ho : Loc l t₀ o) (h : ∀ y, Loc l t₀ fun t => g t y) :
    Loc l t₀ fun t => (o t).map (g t) := by
  refine app (fun t x => Option.map (g t) x) ho ?_
  cases o t₀ with
  | none => exact const _
  | some y => exact (h y).comp some
theorem ofilter {o : T → Option α} {g : T → α → Bool} (ho : Loc l t₀ o) (h : ∀ y, Loc l t₀ fun t => g t y) :
    Loc l t₀ fun t => (o t).filter (g t) := by
  refine app (fun t x => Option.filter (g t) x) ho ?_
  cases o t₀ with
  | none => exact const _
  | some y => exact (h y).comp fun b => if b then some y else none
theorem cond {b : T → Bool} {x y : T → β} (hb : Loc l t₀ b) (hx : Loc l t₀ x) (hy : Loc l t₀ y) :
    Loc l t₀ fun t => if b t = true then x t else y t :=
  app (fun t (v : Bool) => if v = true then x t else y t) hb (comp₂ (fun u w => if b t₀ = true then u else w) hx hy)
theorem ite {p : Prop} [Decidable p] {x y : T → β} (hx : Loc l t₀ x) (hy : Loc l t₀ y) :
    Loc l t₀ fun t => if p then x t else y t := comp₂ (fun u w => if p then u else w) hx hy
end Loc

variable {ι : Type} {X : ι → Type}

def near (τ : (i : ι) → X i) : Filter ((i : ι) → X i) := Filter.pi fun i => pure (τ i)

theorem read_near (τ : (i : ι) → X i) (i : ι) : Loc (near τ) τ fun t => t i :=
  (tendsto_eval_pi (fun i => pure (τ i)) i).eventually (p := fun a => a = τ i) (by simp)

theorem exists_of_near {β : Sort _} {f : ((i : ι) → X i) → β} {τ : (i : ι) → X i} (h : Loc (near τ) τ f) :
    ∃ S : Set ι, S.Finite ∧ ∀ τ', (∀ i ∈ S, τ' i = τ i) → f τ' = f τ := by
  obtain ⟨S, hS, t, ht, hsub⟩ := mem_pi.1 h.ev
  exact ⟨S, hS, fun τ' e => hsub fun i hi => by rw [e i hi]; exact ht i⟩

theorem uniform [∀ i, Finite (X i)] {β : Sort _} {f : ((i : ι) → X i) → β} (h : ∀ τ, Loc (near τ) τ f) :
    ∃ S : Finset ι, ∀ τ τ', (∀ i ∈ S, τ i = τ' i) → f τ = f τ' := by
  classical
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  choose S hS hf using fun τ => exists_of_near (h τ)
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover (fun τ : (i : ι) → X i => (S τ).pi fun i => {τ i})
    (fun τ => isOpen_set_pi (hS τ) fun i _ => isOpen_discrete _)
    (fun τ _ => Set.mem_iUnion.2 ⟨τ, fun i _ => rfl⟩)
  refine ⟨C.biUnion fun τ => (hS τ).toFinset, fun τ τ' e => ?_⟩
  obtain ⟨c, hc, hτ⟩ := Set.mem_iUnion₂.1 (hC (Set.mem_univ τ))
  have e' : ∀ i ∈ S c, τ i = τ' i := fun i hi => e i (Finset.mem_biUnion.2 ⟨c, hc, (hS c).mem_toFinset.2 hi⟩)
  rw [hf c τ fun i hi => hτ i hi, hf c τ' fun i hi => (e' i hi).symm.trans (hτ i hi)]

theorem finite_range [∀ i, Finite (X i)] {β : Type _} {f : ((i : ι) → X i) → β} (h : ∀ τ, Loc (near τ) τ f) :
    (Set.range f).Finite := by
  classical
  obtain ⟨S, hS⟩ := uniform h
  rcases isEmpty_or_nonempty ((i : ι) → X i) with he | ⟨⟨d⟩⟩
  · simp [Set.range_eq_empty]
  refine (Set.finite_range fun ω : (i : S) → X i => f fun i => if hi : i ∈ S then ω ⟨i, hi⟩ else d i).subset ?_
  rintro _ ⟨τ, rfl⟩
  exact ⟨fun i => τ i, hS _ _ fun i hi => by simp [hi]⟩

theorem named [∀ i, Finite (X i)] {κ : Type} {f : ((i : ι) → X i) → Set κ} (h : ∀ τ, Loc (near τ) τ f)
    (hf : ∀ τ, (f τ).Finite) : ∃ S : Finset κ, ∀ τ, ∀ x ∈ f τ, x ∈ S := by
  have : (⋃ s ∈ Set.range f, s).Finite := (finite_range h).biUnion (by rintro _ ⟨τ, rfl⟩; exact hf τ)
  exact ⟨this.toFinset, fun τ x hx => this.mem_toFinset.2 (Set.mem_biUnion ⟨τ, rfl⟩ hx)⟩
end Gyre.Async.Base.Cover
