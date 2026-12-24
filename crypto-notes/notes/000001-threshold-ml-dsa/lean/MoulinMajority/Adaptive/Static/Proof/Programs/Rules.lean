-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Rules`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Plan
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {α β γ : Type}

def claimAt (mask : Option Bool) (p : Pairs Affine) (v : ℕ → Affine) (i : ℕ) : Relation Affine :=
  ⟨p.map fun x => (x.1 i, x.2 i), v i, mask⟩

theorem flights_map_eq {S : Type} (f : α → β) (p : Program S α) : f <$> p = p.bind fun a => .done (f a) := rfl
theorem flights_bind_eq {S : Type} (p : Program S α) (f : α → Program S β) : p >>= f = p.bind f := rfl

theorem Program.uses_map_iff {p : Program Affine α} {f : α → β} {last : β → Prop} {s w cl pr : ℕ} {m : Bool → ℕ} :
    (f <$> p).Uses last s w cl pr m ↔ p.Uses (fun a => last (f a)) s w cl pr m := by
  induction p generalizing s cl pr m with
  | done a => rfl
  | fail => rfl
  | step c k ih =>
    show (step c fun r => f <$> k r).Uses last s w cl pr m ↔ _
    simp only [Uses, ih]
theorem Program.Uses.mono {p : Program Affine β} {last last' : β → Prop} {s w cl pr s' w' cl' pr' : ℕ} {m m' : Bool → ℕ}
    (h : p.Uses last s w cl pr m) (hs : s ≤ s') (hw : w ≤ w') (hc : cl ≤ cl') (hp : pr ≤ pr') (hm : ∀ b, m b ≤ m' b)
    (hl : ∀ a, last a → last' a) : p.Uses last' s' w' cl' pr' m' := by
  induction p generalizing s w cl pr m s' w' cl' pr' m' with
  | done b => exact hl b h
  | fail => trivial
  | step c k ih =>
    simp only [Uses] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨by omega, by omega, by omega, by omega, fun b => (h4 b).trans (hm b), fun r hr => ?_⟩
    exact ih r (h5 r hr) (by omega) hw (by omega) (by omega) (fun b => by have := hm b; omega)
theorem Program.Uses.bind {p : Program Affine α} {f : α → Program Affine β} {last : β → Prop} {s₁ s₂ w cl₁ cl₂ pr₁ pr₂ : ℕ}
    {m₁ m₂ : Bool → ℕ} (h : p.Uses (fun a => (f a).Uses last s₂ w cl₂ pr₂ m₂) s₁ w cl₁ pr₁ m₁) :
    (p.bind f).Uses last (s₁ + s₂) w (cl₁ + cl₂) (pr₁ + pr₂) (m₁ + m₂) := by
  induction p generalizing s₁ cl₁ pr₁ m₁ with
  | done a =>
    exact Uses.mono (p := f a) h (by omega) le_rfl (by omega) (by omega) (fun b => by simp) (fun _ x => x)
  | fail => trivial
  | step c k ih =>
    simp only [Program.bind, Uses] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨by omega, h1, by omega, by omega, fun b => by have := h4 b; simp only [Pi.add_apply]; omega, fun r hr => ?_⟩
    exact (ih r (h5 r hr)).mono (by omega) le_rfl (by omega) (by omega)
      (fun b => by have := h4 b; simp only [Pi.add_apply]; omega) (fun _ x => x)
theorem Program.Uses.par {p : Program Affine α} {q : Program Affine β} {l₁ : α → Prop} {l₂ : β → Prop} {s w₁ w₂ cl₁ cl₂ pr₁ pr₂ : ℕ}
    {m₁ m₂ : Bool → ℕ} (h₁ : p.Uses l₁ s w₁ cl₁ pr₁ m₁) (h₂ : q.Uses l₂ s w₂ cl₂ pr₂ m₂) :
    (p.par q).Uses (fun z => l₁ z.1 ∧ l₂ z.2) s (w₁ + w₂) (cl₁ + cl₂) (pr₁ + pr₂) (m₁ + m₂) := by
  induction p generalizing q cl₁ cl₂ pr₁ pr₂ m₁ m₂ s with
  | done a =>
    show ((a, ·) <$> q).Uses _ s _ _ _ _
    rw [uses_map_iff]
    exact h₂.mono le_rfl (by omega) (by omega) (by omega) (fun b => by simp) (fun b hb => ⟨h₁, hb⟩)
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b =>
      show ((·, b) <$> step c k).Uses _ s _ _ _ _
      rw [uses_map_iff]
      exact h₁.mono le_rfl (by omega) (by omega) (by omega) (fun b => by simp) (fun a ha => ⟨ha, h₂⟩)
    | fail => trivial
    | step c' k' =>
      simp only [Program.par, Uses] at h₁ h₂ ⊢
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h₁
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := h₂
      have hp : productsOf (c ++ c') = productsOf c + productsOf c' := by simp [productsOf]
      have hm : ∀ b, masksOf (c ++ c') b = masksOf c b + masksOf c' b := fun b => by simp [masksOf, List.countP_append]
      refine ⟨a0, by simp; omega, by simp; omega, by omega, fun b => by rw [hm]; have := a4 b; have := b4 b; simp; omega,
        fun r hr => ?_⟩
      have e1 : (r.take c.length).length = c.length := by simp at hr; simp [hr]
      have e2 : (r.drop c.length).length = c'.length := by simp at hr; simp [hr]
      exact (ih _ (a5 _ e1) (b5 _ e2)).mono le_rfl le_rfl (by simp; omega) (by omega)
        (fun b => by rw [hm]; have := a4 b; have := b4 b; simp; omega) (fun _ x => x)
theorem uses_fold {L : List ℕ} {p : ℕ → Program Affine α} {l : ℕ → α → Prop} {s w cl pr : ℕ} {m : Bool → ℕ}
    (h : ∀ i ∈ L, (p i).Uses (l i) s w cl pr m) :
    ((L.map p).foldr (fun (x : Program Affine α) (y : Program Affine (List α)) => (fun z : α × List α => z.1 :: z.2) <$> x.par y)
      (pure [])).Uses
      (fun res => List.Forall₂ (fun i a => l i a) L res) s (L.length * w) (L.length * cl) (L.length * pr) (L.length • m) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons i L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Program.uses_map_iff]
    have := (h i (by simp)).par (ih fun j hj => h j (by simp [hj]))
    refine this.mono le_rfl (by simp [Nat.succ_mul]; omega) (by simp [Nat.succ_mul]; omega) (by simp [Nat.succ_mul]; omega)
      (fun b => by simp [Nat.succ_mul]; omega) (fun z hz => List.Forall₂.cons hz.1 hz.2)
theorem uses_all [Zero α] {n : ℕ} {p : ℕ → Program Affine α} {l : ℕ → α → Prop} {s w cl pr : ℕ} {m : Bool → ℕ}
    (h : ∀ i < n, (p i).Uses (l i) s w cl pr m) :
    (all n p).Uses (fun f => ∀ i < n, l i (f i)) s (n * w) (n * cl) (n * pr) (n • m) := by
  unfold all
  rw [Program.uses_map_iff]
  have := uses_fold (L := List.range n) (p := p) (l := l) (fun i hi => h i (List.mem_range.1 hi))
  simp only [List.length_range] at this
  refine this.mono le_rfl le_rfl le_rfl le_rfl (fun b => le_rfl) (fun res hr i hi => ?_)
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hr
  simp only [List.length_range] at hl
  have := hg i (by simpa using hi) (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < res.length by omega)] using this
theorem uses_claims {mask : Option Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {last : (ℕ → Fp × Affine) → Prop}
    (h : ∀ r : List (Fp × Affine), last fun i => r.getD i 0) :
    (openRelations mask n p v).Uses last 1 n n (n * p.length) (fun b => if mask = some b then n else 0) := by
  simp only [openRelations, Program.Uses]
  refine ⟨by norm_num, by simp, by simp, ?_, fun b => ?_, fun r _ => h r⟩
  · simp [productsOf, Function.comp_def, List.map_const', List.sum_replicate]
  · by_cases hb : mask = some b
    · simp only [masksOf, hb, if_true, List.countP_map]; exact List.countP_le_length.trans (by simp)
    · simp [masksOf, hb, List.countP_map]

def Grows (last : Submodule Fp Affine → Submodule Fp Affine → β → Prop) : Prop :=
  ∀ A B A' B' b, A ≤ A' → B ≤ B' → last A B b → last A' B' b
theorem Program.reads_map_iff {p : Program Affine α} {f : α → β} {last : Submodule Fp Affine → Submodule Fp Affine → β → Prop}
    {A B : Submodule Fp Affine} : (f <$> p).Reads last A B ↔ p.Reads (fun C D a => last C D (f a)) A B := by
  induction p generalizing A B with
  | done a => rfl
  | fail => rfl
  | step c k ih =>
    show (step c fun r => f <$> k r).Reads last A B ↔ _
    simp only [Reads, ih]
theorem Program.Reads.mono {p : Program Affine β} {last last' : Submodule Fp Affine → Submodule Fp Affine → β → Prop}
    {A B A' B' : Submodule Fp Affine} (h : p.Reads last A B) (hA : A ≤ A') (hB : B ≤ B')
    (hl : ∀ C D C' D' b, C ≤ C' → D ≤ D' → last C D b → last' C' D' b) : p.Reads last' A' B' := by
  induction p generalizing A B A' B' with
  | done b => exact hl A B A' B' b hA hB h
  | fail => trivial
  | step c k ih =>
    simp only [Reads] at h ⊢
    exact ⟨fun x hx => ⟨hA (h.1 x hx).1, fun z hz => ⟨hA ((h.1 x hx).2 z hz).1, hA ((h.1 x hx).2 z hz).2⟩⟩,
      fun r hr => ih r (h.2 r hr) (sup_le_sup_right hA _) (sup_le_sup_right hB _)⟩
theorem Program.Reads.grows {p : Program Affine β} {last : Submodule Fp Affine → Submodule Fp Affine → β → Prop}
    {A B A₀ B₀ : Submodule Fp Affine} (h : p.Reads last A B) (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    p.Reads (fun C D b => A₀ ≤ C ∧ B₀ ≤ D ∧ last C D b) A B := by
  induction p generalizing A B with
  | done b => exact ⟨hA, hB, h⟩
  | fail => trivial
  | step c k ih =>
    simp only [Reads] at h ⊢
    exact ⟨h.1, fun r hr => ih r (h.2 r hr) (hA.trans le_sup_left) (hB.trans le_sup_left)⟩
theorem Program.Reads.bind {p : Program Affine α} {f : α → Program Affine β} {last : Submodule Fp Affine → Submodule Fp Affine → β → Prop}
    {A B : Submodule Fp Affine} (h : p.Reads (fun C D a => (f a).Reads last C D) A B) : (p.bind f).Reads last A B := by
  induction p generalizing A B with
  | done a => exact h
  | fail => trivial
  | step c k ih =>
    simp only [Program.bind, Reads] at h ⊢
    exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem Program.Reads.par {p : Program Affine α} {q : Program Affine β} {l₁ : Submodule Fp Affine → Submodule Fp Affine → α → Prop}
    {l₂ : Submodule Fp Affine → Submodule Fp Affine → β → Prop} {A B : Submodule Fp Affine} (h₁ : p.Reads l₁ A B)
    (h₂ : q.Reads l₂ A B) (g₁ : Grows l₁) (g₂ : Grows l₂) : (p.par q).Reads (fun C D z => l₁ C D z.1 ∧ l₂ C D z.2) A B := by
  induction p generalizing q A B with
  | done a =>
    show ((a, ·) <$> q).Reads _ A B
    rw [reads_map_iff]
    exact (h₂.grows le_rfl le_rfl).mono le_rfl le_rfl fun C D C' D' b hC hD hb =>
      ⟨g₁ A B C' D' a (hb.1.trans hC) (hb.2.1.trans hD) h₁, g₂ C D C' D' b hC hD hb.2.2⟩
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b =>
      show ((·, b) <$> step c k).Reads _ A B
      rw [reads_map_iff]
      exact (h₁.grows le_rfl le_rfl).mono le_rfl le_rfl fun C D C' D' a hC hD ha =>
        ⟨g₁ C D C' D' a hC hD ha.2.2, g₂ A B C' D' b (ha.1.trans hC) (ha.2.1.trans hD) h₂⟩
    | fail => trivial
    | step c' k' =>
      simp only [Program.par, Reads] at h₁ h₂ ⊢
      refine ⟨fun x hx => ?_, fun r hr => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact h₁.1 x hx
        · exact h₂.1 x hx
      · have hl := hr.length_eq
        have e : (c ++ c').zip r = c.zip (r.take c.length) ++ c'.zip (r.drop c.length) := by
          conv_lhs => rw [← List.take_append_drop c.length r]
          exact List.zip_append (by simp at hl ⊢; omega)
        have f1 : List.Forall₂ Fitted c (r.take c.length) := by
          have := List.forall₂_take c.length hr; simpa using this
        have f2 : List.Forall₂ Fitted c' (r.drop c.length) := by
          have := List.forall₂_drop c.length hr; simpa using this
        have s1 : ∀ p : Bool → Prop, maskedOf c (r.take c.length) p ⊆ maskedOf (c ++ c') r p := by
          rintro p h ⟨z, hz, hm, rfl⟩; exact ⟨z, by rw [e]; exact List.mem_append_left _ hz, hm, rfl⟩
        have s2 : ∀ p : Bool → Prop, maskedOf c' (r.drop c.length) p ⊆ maskedOf (c ++ c') r p := by
          rintro p h ⟨z, hz, hm, rfl⟩; exact ⟨z, by rw [e]; exact List.mem_append_right _ hz, hm, rfl⟩
        exact ih _ ((h₁.2 _ f1).mono (sup_le_sup_left (Submodule.span_mono (s1 _)) _)
          (sup_le_sup_left (Submodule.span_mono (s1 _)) _) g₁)
          ((h₂.2 _ f2).mono (sup_le_sup_left (Submodule.span_mono (s2 _)) _) (sup_le_sup_left (Submodule.span_mono (s2 _)) _) g₂)
theorem forall₂_grow {L : List ℕ} {res : List α} {R S : ℕ → α → Prop} (h : ∀ i ∈ L, ∀ a, R i a → S i a)
    (hf : List.Forall₂ R L res) : List.Forall₂ S L res := by
  induction hf with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (h _ (by simp) _ hab) (ih fun i hi a ha => h i (by simp [hi]) a ha)
theorem reads_fold {L : List ℕ} {p : ℕ → Program Affine α} {l : ℕ → Submodule Fp Affine → Submodule Fp Affine → α → Prop}
    {A B : Submodule Fp Affine} (h : ∀ i ∈ L, (p i).Reads (l i) A B) (g : ∀ i ∈ L, Grows (l i)) :
    ((L.map p).foldr (fun (x : Program Affine α) (y : Program Affine (List α)) => (fun z : α × List α => z.1 :: z.2) <$> x.par y)
      (pure [])).Reads (fun C D res => List.Forall₂ (fun i a => l i C D a) L res) A B := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons i L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Program.reads_map_iff]
    have hg : Grows fun C D (res : List α) => List.Forall₂ (fun i a => l i C D a) L res :=
      fun C D C' D' res hC hD hr => forall₂_grow (fun j hj a ha => g j (by simp [hj]) C D C' D' a hC hD ha) hr
    exact ((h i (by simp)).par (ih (fun j hj => h j (by simp [hj])) (fun j hj => g j (by simp [hj]))) (g i (by simp)) hg).mono
      le_rfl le_rfl fun C D C' D' z hC hD hz =>
        List.Forall₂.cons (g i (by simp) C D C' D' z.1 hC hD hz.1) (hg C D C' D' z.2 hC hD hz.2)
theorem reads_all [Zero α] {n : ℕ} {p : ℕ → Program Affine α} {l : ℕ → Submodule Fp Affine → Submodule Fp Affine → α → Prop}
    {A B : Submodule Fp Affine} (h : ∀ i < n, (p i).Reads (l i) A B) (g : ∀ i < n, Grows (l i)) :
    (all n p).Reads (fun C D f => ∀ i < n, l i C D (f i)) A B := by
  unfold all
  rw [Program.reads_map_iff]
  have := reads_fold (L := List.range n) (p := p) (l := l) (fun i hi => h i (List.mem_range.1 hi))
    (fun i hi => g i (List.mem_range.1 hi))
  refine this.mono le_rfl le_rfl fun C D C' D' res hC hD hr i hi => ?_
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hr
  simp only [List.length_range] at hl
  have h' := hg i (by simpa using hi) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at h'
  have := g i hi C D C' D' _ hC hD h'
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < res.length by omega)] using this
theorem reads_claims {mask : Option Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {A B : Submodule Fp Affine}
    {last : Submodule Fp Affine → Submodule Fp Affine → (ℕ → Fp × Affine) → Prop}
    (hv : ∀ i < n, v i ∈ A ∧ ∀ x ∈ p, x.1 i ∈ A ∧ x.2 i ∈ A)
    (h : ∀ (C D : Submodule Fp Affine) (r : ℕ → Fp × Affine), A ≤ C → B ≤ D → (∀ i ≥ n, r i = 0) →
      (∀ i < n, (mask = none → (r i).2 = (r i).1 • 1) ∧ (mask ≠ none → (r i).2 ∈ C) ∧ (mask = some true → (r i).2 ∈ D)) →
      last C D r) :
    (openRelations mask n p v).Reads last A B := by
  simp only [openRelations, Program.Reads]
  refine ⟨fun x hx => ?_, fun r hr => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := hv i (List.mem_range.1 hi)
    exact ⟨this.1, fun z hz => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact this.2 x hx⟩
  · have hl := hr.length_eq
    simp only [List.length_map, List.length_range] at hl
    refine h _ _ _ le_sup_left le_sup_left (fun i hi => ?_) (fun i hi => ?_)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show r.length ≤ i by omega)]
    · have hi' : i < r.length := by omega
      have hz : ((List.range n).map (claimAt mask p v) |>.zip r)[i]'(by simp; omega) ∈ ((List.range n).map (claimAt mask p v)).zip r :=
        List.getElem_mem _
      have hf := (List.forall₂_iff_get.1 hr).2 i (by simpa using hi) hi'
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range] at hz
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at hf
      have gd : r.getD i 0 = r[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rw [gd]
      refine ⟨hf, fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hm
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, hz, ⟨b, hb, trivial⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, hz, ⟨true, hm, rfl⟩, rfl⟩)

def joinAll (Ys : ℕ → List (List Fp)) (n : ℕ) : List (List Fp) := (List.range n).foldr (fun i acc => joinFlights (Ys i) acc) []
theorem Program.Sem.mono {v : Dealt} {p : Program Affine β} {last last' : List (List Fp) → Prop → β → Prop} (h : p.Sem v last)
    (hl : ∀ ys P P' b, (P ↔ P') → last ys P b → last' ys P' b) : p.Sem v last' := by
  induction p generalizing last last' with
  | done b => exact hl [] True True b Iff.rfl h
  | fail => trivial
  | step c k ih =>
    simp only [Sem] at h ⊢
    exact fun r hr => ih r (h r hr) fun ys P P' b hP hb => hl _ _ _ b (and_congr_right' hP) hb
theorem Program.sem_map_iff {v : Dealt} {p : Program Affine α} {f : α → β} {last : List (List Fp) → Prop → β → Prop} :
    (f <$> p).Sem v last ↔ p.Sem v fun ys P a => last ys P (f a) := by
  induction p generalizing last with
  | done a => rfl
  | fail => rfl
  | step c k ih =>
    show (step c fun r => f <$> k r).Sem v last ↔ _
    simp only [Sem, ih]
theorem joinFlights_nil_right (l : List (List Fp)) : joinFlights l [] = l := by cases l <;> rfl
theorem Program.Sem.bind {v : Dealt} {p : Program Affine α} {f : α → Program Affine β} {last : List (List Fp) → Prop → β → Prop}
    (h : p.Sem v fun ys P a => (f a).Sem v fun ys' P' b => last (ys ++ ys') (P' ∧ P) b) : (p.bind f).Sem v last := by
  induction p generalizing last with
  | done a =>
    show (f a).Sem v last
    have h' : (f a).Sem v fun ys' P' b => last ([] ++ ys') (P' ∧ True) b := h
    refine h'.mono fun ys P P' b hP hb => ?_
    rwa [show P' = (P ∧ True) from propext (by rw [and_true]; exact hP.symm)]
  | fail => trivial
  | step c k ih =>
    simp only [Program.bind, Sem] at h ⊢
    refine fun r hr => ih r ((h r hr).mono fun ys P P₂ a hP hs => hs.mono fun ys' Q Q₂ b hQ hl => ?_)
    rwa [show ((∀ z ∈ c.zip r, z.1.mask = none → z.2.1 = z.1.truth v) ∧ Q₂ ∧ P₂) =
      (Q ∧ (∀ z ∈ c.zip r, z.1.mask = none → z.2.1 = z.1.truth v) ∧ P) from
      propext ⟨fun ⟨x, q, p⟩ => ⟨hQ.2 q, x, hP.2 p⟩, fun ⟨q, x, p⟩ => ⟨x, hQ.1 q, hP.1 p⟩⟩]
theorem Program.Sem.par {v : Dealt} {p : Program Affine α} {q : Program Affine β} {l₁ : List (List Fp) → Prop → α → Prop}
    {l₂ : List (List Fp) → Prop → β → Prop} (h₁ : p.Sem v l₁) (h₂ : q.Sem v l₂) :
    (p.par q).Sem v fun ys P z => ∃ ys₁ ys₂ P₁ P₂, ys = joinFlights ys₁ ys₂ ∧ (P ↔ P₁ ∧ P₂) ∧ l₁ ys₁ P₁ z.1 ∧ l₂ ys₂ P₂ z.2 := by
  induction p generalizing q l₁ l₂ with
  | done a =>
    show ((a, ·) <$> q).Sem v _
    rw [sem_map_iff]
    exact h₂.mono fun ys P P' b hP hb => ⟨[], ys, True, P, rfl, by rw [true_and]; exact hP.symm, h₁, hb⟩
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b =>
      show ((·, b) <$> step c k).Sem v _
      rw [sem_map_iff]
      exact h₁.mono fun ys P P' a hP ha => ⟨ys, [], P, True, (joinFlights_nil_right ys).symm, by rw [and_true]; exact hP.symm, ha, h₂⟩
    | fail => trivial
    | step c' k' =>
      simp only [Program.par, Sem] at h₁ h₂ ⊢
      intro r hr
      have hl := hr.length_eq
      have e : (c ++ c').zip r = c.zip (r.take c.length) ++ c'.zip (r.drop c.length) := by
        conv_lhs => rw [← List.take_append_drop c.length r]
        exact List.zip_append (by simp at hl ⊢; omega)
      have f1 : List.Forall₂ (MeetsAt v) c (r.take c.length) := by
        have := List.forall₂_take c.length hr; simpa using this
      have f2 : List.Forall₂ (MeetsAt v) c' (r.drop c.length) := by
        have := List.forall₂_drop c.length hr; simpa using this
      have em : r.map (·.1) = (r.take c.length).map (·.1) ++ (r.drop c.length).map (·.1) := by
        rw [← List.map_append, List.take_append_drop]
      refine (ih _ (h₁ _ f1) (h₂ _ f2)).mono fun ys P P' z hP hz => ?_
      obtain ⟨ys₁, ys₂, P₁, P₂, hy, hP₁, hz₁, hz₂⟩ := hz
      refine ⟨_ :: ys₁, _ :: ys₂, _, _, by rw [hy, em]; rfl, ?_, hz₁, hz₂⟩
      rw [e, List.forall_mem_append, ← hP, hP₁]
      tauto
theorem joinAll_succ (Ys : ℕ → List (List Fp)) (m : ℕ) :
    joinAll Ys (m + 1) = joinFlights (Ys 0) (joinAll (fun j => Ys (j + 1)) m) := by
  unfold joinAll; rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
theorem sem_fold {v : Dealt} {L : List ℕ} {p : ℕ → Program Affine α} {l : ℕ → List (List Fp) → Prop → α → Prop}
    (h : ∀ i ∈ L, (p i).Sem v (l i)) :
    ((L.map p).foldr (fun (x : Program Affine α) (y : Program Affine (List α)) => (fun z : α × List α => z.1 :: z.2) <$> x.par y)
      (pure [])).Sem v fun ys P res => ∃ (Ys : ℕ → List (List Fp)) (Ps : ℕ → Prop), ys = joinAll Ys L.length ∧
        (P ↔ ∀ j < L.length, Ps j) ∧ res.length = L.length ∧ ∀ j (hj : j < res.length), l (L.getD j 0) (Ys j) (Ps j) res[j] := by
  induction L with
  | nil => exact ⟨fun _ => [], fun _ => True, rfl, by simp, rfl, fun j hj => by simp at hj⟩
  | cons i L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Program.sem_map_iff]
    refine ((h i (by simp)).par (ih fun j hj => h j (by simp [hj]))).mono fun ys P P' z hP hz => ?_
    obtain ⟨ys₁, ys₂, P₁, P₂, hy, hP₁, hz₁, Ys, Ps, hy₂, hP₂, hlen, hz₂⟩ := hz
    refine ⟨fun j => if j = 0 then ys₁ else Ys (j - 1), fun j => if j = 0 then P₁ else Ps (j - 1), ?_, ?_, by simp [hlen], ?_⟩
    · rw [hy, List.length_cons, joinAll_succ]; simp only [if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]; rw [hy₂]
    · rw [← hP, hP₁, hP₂]
      constructor
      · rintro ⟨a, b⟩ j hj; cases j with
        | zero => simpa using a
        | succ j => simpa using b j (by simp at hj; omega)
      · intro H; exact ⟨by simpa using H 0 (by simp), fun j hj => by simpa using H (j + 1) (by simp; omega)⟩
    · intro j hj; cases j with
      | zero => simpa using hz₁
      | succ j => simpa using hz₂ j (by simp at hj; omega)
theorem sem_all [Zero α] {v : Dealt} {n : ℕ} {p : ℕ → Program Affine α} {l : ℕ → List (List Fp) → Prop → α → Prop}
    (h : ∀ i < n, (p i).Sem v (l i)) :
    (all n p).Sem v fun ys P f => ∃ (Ys : ℕ → List (List Fp)) (Ps : ℕ → Prop), ys = joinAll Ys n ∧ (P ↔ ∀ i < n, Ps i) ∧
      (∀ i < n, l i (Ys i) (Ps i) (f i)) ∧ ∀ i ≥ n, f i = 0 := by
  unfold all
  rw [Program.sem_map_iff]
  refine (sem_fold (L := List.range n) (p := p) (l := l) fun i hi => h i (List.mem_range.1 hi)).mono fun ys P P' res hP hr => ?_
  obtain ⟨Ys, Ps, hy, hP', hlen, hres⟩ := hr
  simp only [List.length_range] at hy hP' hlen
  refine ⟨Ys, Ps, hy, hP.symm.trans hP', fun i hi => ?_, fun i hi => ?_⟩
  · have := hres i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_range hi, Option.getD_some] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < res.length by omega)] using this
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show res.length ≤ i by omega)]
theorem sem_claims {v : Dealt} {mask : Option Bool} {n : ℕ} {p : Pairs Affine} {w : ℕ → Affine}
    {last : List (List Fp) → Prop → (ℕ → Fp × Affine) → Prop}
    (h : ∀ (r : ℕ → Fp × Affine) (X : Prop), (∀ i ≥ n, r i = 0) → (∀ i < n, MeetsAt v (claimAt mask p w i) (r i)) →
      (X ↔ ∀ i < n, mask = none → (r i).1 = (claimAt mask p w i).truth v) → last [(List.range n).map fun i => (r i).1] X r) :
    (openRelations mask n p w).Sem v last := by
  simp only [openRelations, Program.Sem]
  intro r hr
  have hl := hr.length_eq
  simp only [List.length_map, List.length_range] at hl
  have gd : ∀ i (hi : i < r.length), r.getD i 0 = r[i] := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hm : ∀ i < n, MeetsAt v (claimAt mask p w i) (r.getD i 0) := fun i hi => by
    have := (List.forall₂_iff_get.1 hr).2 i (by simpa using hi) (by omega)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at this
    rw [gd i (by omega)]; exact this
  have hy : (List.range n).map (fun i => (r.getD i 0).1) = r.map (·.1) := by
    apply List.ext_getElem (by simp [hl]); intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]; rw [gd i (by simp at h2; omega)]
  show last [r.map (·.1)] (_ ∧ True) fun i => r.getD i 0
  rw [← hy]
  refine h _ _ (fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show r.length ≤ i by omega)]) hm ?_
  constructor
  · rintro ⟨hx, -⟩ i hi hn
    have hz : (claimAt mask p w i, r[i]'(by omega)) ∈ ((List.range n).map (claimAt mask p w)).zip r := by
      have := List.getElem_mem (l := ((List.range n).map (claimAt mask p w)).zip r) (n := i) (by simp; omega)
      simpa using this
    rw [gd i (by omega)]; exact hx _ hz hn
  · intro hx; refine ⟨fun z hz hn => ?_, trivial⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range] at hi
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range] at hn ⊢
    have := hx i (by omega) hn
    rwa [gd i (by omega)] at this
theorem sem_need {v : Dealt} {P : Prop} {last : List (List Fp) → Prop → Unit → Prop} (h : P → last [] True ()) :
    (need P : Program Affine Unit).Sem v last := by
  unfold need; split
  · exact h ‹_›
  · trivial
private theorem walk_prefix' {G : Setup} : ∀ (p : Program Affine β) (n : Bool → ℕ) (s : List OpenedRelation) (γ : List (Broadcast G)) b seen γ',
    walk p n s γ = some (b, seen, γ') → ∃ l, seen = s ++ l
  | .done _, _, _, _, _, _, _, h => by simp [walk] at h; exact ⟨[], by simp [h.2.1]⟩
  | .fail, _, _, _, _, _, _, h => by simp [walk] at h
  | .step _ _, _, _, [], _, _, _, h => by simp [walk] at h
  | .step c k, n, s, r :: γ, b, seen, γ', h => by
    obtain ⟨l, hl⟩ := walk_prefix' _ _ _ γ b seen γ' h
    rw [hl, List.append_assoc]; exact ⟨_, rfl⟩
private theorem entries_meets (v : Dealt) : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp), y.length = c.length →
    Met v ((List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip y) →
    List.Forall₂ (MeetsAt v) c (results c n y) ∧ ∀ z ∈ c.zip (results c n y), z.1.mask = none → z.2.1 = z.1.truth v
  | [], _, [], _, _ => ⟨.nil, by simp [results]⟩
  | x :: c, n, y :: ys, hy, hm => by
    have hm' : onPoints (read v) (x.pairs, x.v - x.mask.elim 0 fun b => cell b (n b)) = y ∧
        Met v ((List.zipWith (fun c r => (c.pairs, c.v - r)) c
          (assign c fun b => if x.mask = some b then n b + 1 else n b).1).zip ys) := by
      simpa [Met, assign] using hm
    obtain ⟨ih1, ih2⟩ := entries_meets v c _ ys (by simpa using hy) hm'.2
    have e : onPoints (read v) (x.pairs, x.v - x.mask.elim 0 fun b => cell b (n b)) =
        x.truth v - (x.mask.elim 0 fun b => cell b (n b)) v := by
      simp only [Relation.truth, onPoints, read, AffineMap.coe_sub, Pi.sub_apply]; ring
    have hone : (1 : Affine) v = 1 := rfl
    have hres : results (x :: c) n (y :: ys) = (y, (x.mask.elim 0 fun b => cell b (n b)) + y • (1 : Affine)) ::
        results c (fun b => if x.mask = some b then n b + 1 else n b) ys := rfl
    rw [hres]
    refine ⟨.cons ⟨fun hn => by simp [hn], fun hn => ?_⟩ ih1, ?_⟩
    · show ((x.mask.elim 0 fun b => cell b (n b)) + y • (1 : Affine)) v = x.truth v
      rw [AffineMap.coe_add, Pi.add_apply, AffineMap.coe_smul, Pi.smul_apply, hone, smul_eq_mul, mul_one, ← hm'.1, e]; ring
    · intro z hz hn
      rw [List.zip_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · change x.mask = none at hn
        show y = x.truth v
        rw [← hm'.1, e]; simp [hn]
      · exact ih2 z hz hn
theorem walk_sem {G : Setup} {p : Program Affine β} {n : Bool → ℕ} {seen₀ seen : List OpenedRelation} {γ γ' : List (Broadcast G)} {b : β}
    {v : Dealt} {last : List (List Fp) → Prop → β → Prop} (hw : walk p n seen₀ γ = some (b, seen, γ')) (hm : Met v seen)
    (hs : p.Sem v last) : ∃ ys P, P ∧ last ys P b := by
  induction p generalizing n seen₀ γ last with
  | done b' =>
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    exact ⟨[], True, trivial, hs⟩
  | fail => simp [walk] at hw
  | step c k ih =>
    rcases γ with _ | ⟨r₀, γ⟩
    · simp [walk] at hw
    have hw' : walk (k (results c n ((List.range c.length).map fun j => (r₀.sum j).1))) (assign c n).2
      (seen₀ ++ (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip
        ((List.range c.length).map fun j => (r₀.sum j).1)) γ = some (b, seen, γ') := hw
    have hy : ((List.range c.length).map fun j => (r₀.sum j).1).length = c.length := by simp
    generalize (List.range c.length).map (fun j => (r₀.sum j).1) = y at hy hw'
    obtain ⟨l, hl⟩ := walk_prefix' _ _ _ γ b seen γ' hw'
    have hE : Met v ((List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip y) := by
      intro e he; exact hm e (by rw [hl]; simp [he])
    obtain ⟨h1, h2⟩ := entries_meets v c n y hy hE
    simp only [Program.Sem] at hs
    obtain ⟨ys, P, hP, hl'⟩ := ih _ hw' (hs _ h1)
    exact ⟨_, _, ⟨h2, hP⟩, hl'⟩
end MoulinMajority.Adaptive
