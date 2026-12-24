-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeProf`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapePlan
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {α β : Type}

def Quiet (s : ℕ) (F : ℕ → List (Option Bool) × ℕ) : Prop := ∀ j, s ≤ j → F j = ([], 0)
def oneProf (x : List (Option Bool) × ℕ) (j : ℕ) : List (Option Bool) × ℕ := if j = 0 then x else ([], 0)
def joinProf (F G : ℕ → List (Option Bool) × ℕ) (j : ℕ) : List (Option Bool) × ℕ := ((F j).1 ++ (G j).1, (F j).2 + (G j).2)
def bothOf (P : Option α → Prop) (Q : Option β → Prop) : Option (α × β) → Prop
  | some z => P (some z.1) ∧ Q (some z.2)
  | none => P none ∨ Q none

theorem quiet_one (x : List (Option Bool) × ℕ) : Quiet 1 (oneProf x) := fun j hj => if_neg (by omega)

theorem Program.Prof.mono {p : Program Affine β} {last last' : Option β → Prop} {s : ℕ} {F G : ℕ → List (Option Bool) × ℕ}
    (h : p.Prof last s F) (hF : ∀ j < s, F j = G j) (hl : ∀ o, last o → last' o) : p.Prof last' s G := by
  induction p generalizing s F G with
  | done b => cases s <;> simp only [Prof] at h ⊢; exact hl _ h
  | fail => cases s <;> simp only [Prof] at h ⊢; exact hl _ h
  | step c k ih =>
    cases s with
    | zero => simp only [Prof] at h
    | succ s =>
      simp only [Prof] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      rw [← hF 0 (by omega)]
      exact ⟨h1, h2, fun r hr => ih r (h3 r hr) (fun j hj => hF (j + 1) (by omega))⟩

theorem Program.prof_map_iff {p : Program Affine α} {f : α → β} {last : Option β → Prop} {s : ℕ}
    {F : ℕ → List (Option Bool) × ℕ} : (f <$> p).Prof last s F ↔ p.Prof (fun o => last (o.map f)) s F := by
  induction p generalizing s F with
  | done a => cases s <;> rfl
  | fail => cases s <;> rfl
  | step c k ih =>
    show (step c fun r => f <$> k r).Prof last s F ↔ _
    cases s with
    | zero => rfl
    | succ s => simp only [Prof, ih]

theorem Program.Prof.bind {p : Program Affine α} {f : α → Program Affine β} {P : Option α → Prop} {Q : Option β → Prop}
    {s₁ s₂ : ℕ} {F : ℕ → List (Option Bool) × ℕ} (h : p.Prof P s₁ F)
    (hf : ∀ a, P (some a) → (f a).Prof Q s₂ fun j => F (j + s₁)) (hn : P none → s₂ = 0 ∧ Q none) :
    (p.bind f).Prof Q (s₁ + s₂) F := by
  induction p generalizing s₁ F with
  | done a =>
    cases s₁ with
    | zero => rw [Nat.zero_add]; exact hf a h
    | succ s => simp only [Prof] at h
  | fail =>
    cases s₁ with
    | zero =>
      obtain ⟨e, hq⟩ := hn h
      subst e
      exact hq
    | succ s => simp only [Prof] at h
  | step c k ih =>
    cases s₁ with
    | zero => simp only [Prof] at h
    | succ s =>
      obtain ⟨h1, h2, h3⟩ := h
      rw [show s + 1 + s₂ = s + s₂ + 1 by omega]
      exact ⟨h1, h2, fun r hr => ih r (h3 r hr) fun a ha => hf a ha⟩

theorem Program.Prof.par {p : Program Affine α} {q : Program Affine β} {P : Option α → Prop} {Q : Option β → Prop}
    {s s' : ℕ} {F G : ℕ → List (Option Bool) × ℕ} (h₁ : p.Prof P s F) (h₂ : q.Prof Q s' G) (hF : Quiet s F)
    (hG : Quiet s' G) (n₁ : s < s' → ¬ P none) (n₂ : s' < s → ¬ Q none) :
    (p.par q).Prof (bothOf P Q) (max s s') (joinProf F G) := by
  induction p generalizing q s s' F G with
  | done a =>
    cases s with
    | succ s => simp only [Prof] at h₁
    | zero =>
      show ((a, ·) <$> q).Prof _ _ _
      rw [prof_map_iff, Nat.zero_max]
      refine h₂.mono (fun j _ => ?_) fun o ho => ?_
      · simp [joinProf, hF j (Nat.zero_le j)]
      · cases o with
        | none => exact .inr ho
        | some b => exact ⟨h₁, ho⟩
  | fail =>
    cases s with
    | succ s => simp only [Prof] at h₁
    | zero =>
      have : s' = 0 := by
        by_contra e
        exact n₁ (by omega) h₁
      subst this
      cases q <;> exact .inl h₁
  | step c k ih =>
    cases s with
    | zero => simp only [Prof] at h₁
    | succ s =>
      cases q with
      | done b =>
        cases s' with
        | succ s' => simp only [Prof] at h₂
        | zero =>
          show ((·, b) <$> step c k).Prof _ _ _
          rw [prof_map_iff, Nat.max_zero]
          refine h₁.mono (fun j _ => ?_) fun o ho => ?_
          · simp [joinProf, hG j (Nat.zero_le j)]
          · cases o with
            | none => exact .inl ho
            | some a => exact ⟨ho, h₂⟩
      | fail =>
        cases s' with
        | succ s' => simp only [Prof] at h₂
        | zero => exact (n₂ (Nat.succ_pos _) h₂).elim
      | step c' k' =>
        cases s' with
        | zero => simp only [Prof] at h₂
        | succ s' =>
          obtain ⟨a1, a2, a3⟩ := h₁
          obtain ⟨b1, b2, b3⟩ := h₂
          rw [show max (s + 1) (s' + 1) = max s s' + 1 by omega]
          refine ⟨by simp [joinProf, a1, b1], by simp [joinProf, productsOf, ← a2, ← b2], fun r hr => ?_⟩
          have e1 : (r.take c.length).length = c.length := by simp only [List.length_append] at hr; simp; omega
          have e2 : (r.drop c.length).length = c'.length := by simp only [List.length_append] at hr; simp; omega
          exact ih _ (a3 _ e1) (b3 _ e2) (fun j hj => hF (j + 1) (by omega)) (fun j hj => hG (j + 1) (by omega))
            (fun l => n₁ (by omega)) (fun l => n₂ (by omega))

def sumProf (L : List ℕ) (F : ℕ → ℕ → List (Option Bool) × ℕ) (j : ℕ) : List (Option Bool) × ℕ :=
  (L.flatMap fun i => (F i j).1, (L.map fun i => (F i j).2).sum)
theorem prof_fold {L : List ℕ} {p : ℕ → Program Affine α} {P : ℕ → Option α → Prop} {s : ℕ}
    {F : ℕ → ℕ → List (Option Bool) × ℕ} (h : ∀ i ∈ L, (p i).Prof (P i) s (F i)) (hq : ∀ i ∈ L, Quiet s (F i))
    (hn : ∀ i ∈ L, ¬ P i none) :
    ((L.map p).foldr (fun (x : Program Affine α) (y : Program Affine (List α)) => (fun z : α × List α => z.1 :: z.2) <$> x.par y)
      (pure [])).Prof (fun o => o.isSome) (if L = [] then 0 else s) (sumProf L F) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons, List.foldr_cons, List.cons_ne_nil, if_false]
    rw [Program.prof_map_iff]
    have hL := ih (fun j hj => h j (by simp [hj])) (fun j hj => hq j (by simp [hj])) (fun j hj => hn j (by simp [hj]))
    have hQ : Quiet (if L = [] then 0 else s) (sumProf L F) := by
      intro j hj
      split_ifs at hj with e
      · subst e; rfl
      · have hs : ∀ i ∈ L, F i j = ([], 0) := fun i hi => hq i (by simp [hi]) j hj
        simp only [sumProf, List.flatMap_eq_nil_iff, Prod.mk.injEq]
        refine ⟨fun i hi => by rw [hs i hi], ?_⟩
        rw [List.map_congr_left fun i hi => by rw [hs i hi]]
        simp
    have := (h i (by simp)).par hL (hq i (by simp)) hQ (fun l => by split_ifs at l <;> omega)
      (fun _ => by simp)
    rw [show max s (if L = [] then 0 else s) = s by split_ifs <;> simp] at this
    refine this.mono (fun j _ => by simp [joinProf, sumProf]) fun o ho => ?_
    cases o with
    | none => exact (ho.elim (hn i (by simp)) (by simp)).elim
    | some z => rfl

theorem prof_all [Zero α] {n s : ℕ} {p : ℕ → Program Affine α} {P : ℕ → Option α → Prop}
    {F : ℕ → ℕ → List (Option Bool) × ℕ} (hn0 : 0 < n) (h : ∀ i < n, (p i).Prof (P i) s (F i))
    (hq : ∀ i < n, Quiet s (F i)) (hn : ∀ i < n, ¬ P i none) :
    (all n p).Prof (fun o => o.isSome) s (sumProf (List.range n) F) := by
  unfold all
  rw [Program.prof_map_iff]
  have := prof_fold (L := List.range n) (p := p) (P := P) (s := s) (F := F) (fun i hi => h i (List.mem_range.1 hi))
    (fun i hi => hq i (List.mem_range.1 hi)) (fun i hi => hn i (List.mem_range.1 hi))
  rw [if_neg (by simp; omega)] at this
  refine this.mono (fun _ _ => rfl) fun o ho => ?_
  cases o with
  | none => exact ho
  | some z => rfl

theorem quiet_sum {L : List ℕ} {F : ℕ → ℕ → List (Option Bool) × ℕ} {s : ℕ} (hq : ∀ i ∈ L, Quiet s (F i)) :
    Quiet s (sumProf L F) := by
  intro j hj
  have hs : ∀ i ∈ L, F i j = ([], 0) := fun i hi => hq i hi j hj
  simp only [sumProf, Prod.mk.injEq, List.flatMap_eq_nil_iff]
  refine ⟨fun i hi => by rw [hs i hi], ?_⟩
  rw [List.map_congr_left fun i hi => by rw [hs i hi]]
  simp

theorem prof_claims {mask : Option Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {last : Option (ℕ → Fp × Affine) → Prop}
    (h : ∀ r : List (Fp × Affine), last (some fun i => r.getD i 0)) :
    (openRelations mask n p v).Prof last 1 (oneProf (List.replicate n mask, n * p.length)) := by
  simp only [openRelations, Program.Prof, oneProf, if_true]
  refine ⟨by simp [Function.comp_def, List.map_const'], ?_, fun r _ => h r⟩
  simp [productsOf, Function.comp_def, List.map_const', List.sum_replicate]
end MoulinMajority.Adaptive
