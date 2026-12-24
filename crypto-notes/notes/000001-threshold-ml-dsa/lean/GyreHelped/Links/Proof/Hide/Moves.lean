import GyreHelped.Links.Proof.Hide.Defs
/-! # Reads at the ideal places

A program of reads may be read at the ideal places until two reads part (`far_le`), and the hidden keys may then be drawn at
the start (`eager`). -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α : Type}

section Put
variable {Z : Type} {V : Z → Type}
/-- The table with the value `v` at `z`. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z y : Z} (v : V z) (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem mean_ro (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (G : V z × Tab V → ℝ≥0∞) :
    mean (ro ν z T) G = mean ((T z).elim (ν z) PMF.pure) fun v => G (v, put T z v) := by
  cases h : T z with
  | none => rw [ro_none ν h, mean_map]; rfl
  | some v => rw [ro_some ν h, mean_pure, Option.elim, mean_pure, put, ← h, update_eq_self]
theorem mean_heq {A B : Type} (e : A = B) {o : Option A} {o' : Option B} {p : PMF A} {q : PMF B} (ho : HEq o o') (hp : HEq p q)
    {F : A → ℝ≥0∞} {G : B → ℝ≥0∞} (h : ∀ a b, HEq a b → F a ≤ G b) : mean (o.elim p .pure) F ≤ mean (o'.elim q .pure) G := by
  subst e; cases ho; cases hp; exact mean_mono _ fun a _ => h a a .rfl
theorem heq_none {A B : Type} (e : A = B) {o : Option A} {o' : Option B} (ho : HEq o o') : o = none ↔ o' = none := by
  subst e; cases ho; rfl
theorem heq_some {A B : Type} {a : A} {b : B} (e : A = B) (h : HEq a b) : HEq (some a) (some b) := by subst e; cases h; rfl
theorem heq_nones {A B : Type} (e : A = B) : HEq (none : Option A) (none : Option B) := by subst e; rfl
end Put

theorem Read.law_heq (ρ v) (a : Read N κ) : HEq (Raw.law (a.raw ρ v)) (Far.law a.tgt) := by cases a <;> rfl
theorem Read.out_eq (ρ v) (a : Read N κ) : (a.raw ρ v).Out = a.tgt.Out := (a.raw_out ρ v).trans a.tgt_out.symm
/-- The raw table and the far table hold the same values along the log, and nothing else. -/
structure Along (ρ : Ix N → Key) (l : Log₂ N κ) (T : Tab (Raw.Out (N := N) (κ := κ))) (U : Tab (Far.Out (N := N) (κ := κ))) : Prop where
  same : ∀ a ∈ l, HEq (T (a.1.raw ρ a.2)) (U a.1.tgt)
  raw : ∀ x, T x ≠ none → ∃ a ∈ l, a.1.raw ρ a.2 = x
  far : ∀ w, U w ≠ none → ∃ a ∈ l, a.1.tgt = w
theorem heq_move {T : Tab (Raw.Out (N := N) (κ := κ))} {U : Tab (Far.Out (N := N) (κ := κ))} {x x' w w'} (e : x = x') (e' : w = w')
    (h : HEq (T x) (U w)) : HEq (T x') (U w') := by subst e e'; exact h
theorem Along.cons {ρ : Ix N → Key} {l : Log₂ N κ} {T U} (h : Along ρ l T U) (a : Read N κ × (EndIx N → Key))
    (np : ¬ Parts ρ (a :: l)) : Along ρ (a :: l) T U := by
  have iff : ∀ b ∈ l, (b.1.raw ρ b.2 = a.1.raw ρ a.2 ↔ b.1.tgt = a.1.tgt) := fun b hb => by
    by_contra c; exact np ⟨b, .tail _ hb, a, .head _, c⟩
  refine ⟨fun b hb => ?_, fun x hx => (h.raw x hx).imp fun b hb => ⟨.tail _ hb.1, hb.2⟩,
    fun w hw => (h.far w hw).imp fun b hb => ⟨.tail _ hb.1, hb.2⟩⟩
  rcases List.mem_cons.1 hb with rfl | hb
  swap; · exact h.same b hb
  by_cases h1 : T (b.1.raw ρ b.2) = none
  · by_cases h2 : U b.1.tgt = none
    · rw [h1, h2]; exact heq_nones (b.1.out_eq ρ b.2)
    · obtain ⟨c, hc, e⟩ := h.far _ h2
      exact heq_move ((iff c hc).2 e) e (h.same c hc)
  · obtain ⟨c, hc, e⟩ := h.raw _ h1
    exact heq_move e ((iff c hc).1 e) (h.same c hc)
theorem Along.put {ρ : Ix N → Key} {l : Log₂ N κ} {T U} (h : Along ρ l T U) {a : Read N κ × (EndIx N → Key)} (ha : a ∈ l)
    (np : ¬ Parts ρ l) {x : (a.1.raw ρ a.2).Out} {y : a.1.tgt.Out} (e : HEq x y) :
    Along ρ l (put T _ x) (put U _ y) := by
  refine ⟨fun b hb => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have iff : b.1.raw ρ b.2 = a.1.raw ρ a.2 ↔ b.1.tgt = a.1.tgt := by by_contra c; exact np ⟨b, hb, a, ha, c⟩
    by_cases c : b.1.tgt = a.1.tgt
    · refine heq_move (iff.2 c).symm c.symm ?_
      rw [put_self, put_self]; exact heq_some (a.1.out_eq ρ a.2) e
    · rw [put_ne _ _ c, put_ne _ _ (mt iff.1 c)]; exact h.same b hb
  · by_cases c : w = a.1.raw ρ a.2
    · exact ⟨a, ha, c.symm⟩
    · rw [put_ne _ _ c] at hw; exact h.raw w hw
  · by_cases c : w = a.1.tgt
    · exact ⟨a, ha, c.symm⟩
    · rw [put_ne _ _ c] at hw; exact h.far w hw
theorem parts_stay {ρ : Ix N → Key} (c : SCode N κ α) {u} (h : Parts ρ u.1.2) : ∀ r ∈ (lawWith host₂ c u).support, Parts ρ r.2.1.2 :=
  lawWith_inv (Inv := fun u : ((EndIx N → Key) × Log₂ N κ) × Tab (Far.Out (N := N) (κ := κ)) => Parts ρ u.1.2) (fun x u hu r hr => by
    have grow : ∀ a, Parts ρ (a :: u.1.2) := fun _ => by
      obtain ⟨a, ha, b, hb, e⟩ := hu; exact ⟨a, .tail _ ha, b, .tail _ hb, e⟩
    cases x with
    | inl a => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact grow _
    | inr a => rw [host₂, PMF.mem_support_pure_iff] at hr; subst hr; exact grow _) c h
theorem far_le (ρ : Ix N → Key) (φ : α → Prop) (c : SCode N κ α) (v l T U) (h : Along ρ l T U) :
    mean (lawWith (host₁ ρ) c (v, T)) (fun r => ind (φ r.1)) ≤
      mean (lawWith host₂ c ((v, l), U)) fun r => ind (φ r.1 ∨ Parts ρ r.2.1.2) := by
  have bad (c : SCode N κ α) (u) (hu : Parts ρ u.1.2) : 1 ≤ mean (lawWith host₂ c u) fun r => ind (φ r.1 ∨ Parts ρ r.2.1.2) :=
    le_mean _ fun r hr => (ind_pos (.inr (parts_stay c hu r hr))).ge
  induction c generalizing v l T U with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono .inl
  | draw p k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b v l T U h
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    cases x with
    | inr a =>
      simp only [host₁, host₂, mean_pure]
      by_cases np : Parts ρ ((a, v) :: l)
      · exact (mean_ind_le_one _ _).trans (bad _ _ np)
      · exact ih _ v _ T U (h.cons (a, v) np)
    | inl a =>
      simp only [host₁, host₂, mean_map, mean_ro]
      by_cases np : Parts ρ ((a, v) :: l)
      · exact (mean_le_one _ fun _ => mean_ind_le_one _ _).trans (le_mean _ fun _ _ => bad _ _ np)
      have h' := h.cons (a, v) np
      refine mean_heq (a.out_eq ρ v) (h'.same (a, v) (.head _)) (a.law_heq ρ v) fun x y e => ?_
      have : cast (a.raw_out ρ v) x = cast a.tgt_out y := eq_of_heq ((cast_heq _ _).trans (e.trans (cast_heq _ _).symm))
      rw [this]
      exact ih _ _ _ _ _ (h'.put (a := (a, v)) (.head _) np e)

/-- One entry of a uniform family may be drawn apart. -/
theorem mean_entry {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [Nonempty K] (i : I) (g : (I → K) → ℝ≥0∞) :
    mean (unif (I → K)) g = mean (unif K) fun a => mean (unif (I → K)) fun v => g (update v i a) := by
  let e : K × (I → K) ≃ K × (I → K) := ⟨fun p => (p.2 i, update p.2 i p.1), fun p => (p.2 i, update p.2 i p.1),
    fun p => by simp, fun p => by simp⟩
  refine .symm ((mean_unif_prod fun p : K × (I → K) => g (e p).2).symm.trans ?_)
  rw [mean_unif_equiv e fun p => g p.2, mean_unif_prod]
  dsimp only
  exact mean_const _ _
/-- The hidden keys: those in the far table, and `k` elsewhere. -/
def known (U : Tab (Far.Out (N := N) (κ := κ))) (k : GK N → Key) (h : GK N) : Key := (U (.inr h) : Option Key).getD (k h)
theorem eager (F : α → Log₂ N κ → ℝ≥0∞) (c : SCode N κ α) (v l) (U : Tab (Far.Out (N := N) (κ := κ))) (hd : Hd N) (l' : Log₃ N κ)
    (T : Tab₃ N κ) (hT : ∀ w, U (.inl w) = T w) (h : ∀ k, v = hd.keys (known U k) ∧ l = l'.fill (known U k)) :
    mean (lawWith host₂ c ((v, l), U)) (fun r => F r.1 r.2.1.2) = mean (unif (GK N → Key)) fun k =>
      mean (lawWith host₃ c ((hd, l'), T)) fun r => F r.1 (r.2.1.2.fill (known U k)) := by
  have more (a : Read N κ) (k) : (a, v) :: l = Log₃.fill (known U k) ((a, hd) :: l') := by
    rw [Log₃.fill, List.map_cons, ← (h k).1]; exact congrArg _ (h k).2
  induction c generalizing v l U hd l' T with
  | ret a => simp only [lawWith, mean_pure, ← (h _).2, mean_const]
  | draw p k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b v l U hd l' T hT h more
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have cell (w : Cell N κ) (a : Read N κ) (K : w.Out → SCode N κ α)
        (ih : ∀ y v l U hd l' T, (∀ w, U (.inl w) = T w) → (∀ k, v = hd.keys (known U k) ∧ l = l'.fill (known U k)) →
          mean (lawWith host₂ (K y) ((v, l), U)) (fun r => F r.1 r.2.1.2) = mean (unif (GK N → Key)) fun k =>
            mean (lawWith host₃ (K y) ((hd, l'), T)) fun r => F r.1 (r.2.1.2.fill (known U k))) :
        (mean (ro Far.law (.inl w) U) fun r => mean (lawWith host₂ (K r.1) ((v, (a, v) :: l), r.2)) fun r => F r.1 r.2.1.2) =
        mean (unif (GK N → Key)) fun k => mean (ro Cell.law w T) fun r =>
          mean (lawWith host₃ (K r.1) ((hd, (a, hd) :: l'), r.2)) fun r => F r.1 (r.2.1.2.fill (known U k)) := by
      rw [mean_comm, mean_ro, mean_ro, hT]
      refine mean_congr _ fun y _ => ?_
      have e : known (put U (.inl w) y) = known U := by
        funext k h; rw [known, known, put_ne _ _ (by simp)]
      rw [ih y v _ (put U (.inl w) y) hd ((a, hd) :: l') (put T w y) (fun w' => ?_) (fun k => ?_), e]
      · by_cases c : w' = w
        · subst c; rw [put_self, put_self]
        · rw [put_ne _ _ c, put_ne _ _ (by simpa using c), hT]
      · rw [e]; exact ⟨(h k).1, more a k⟩
    have ih' := fun y v l U hd l' T hT h => ih y v l U hd l' T hT h fun a k => by
      rw [Log₃.fill, List.map_cons, ← (h k).1]; exact congrArg _ (h k).2
    rcases x with a | a
    swap
    · simp only [host₂, host₃, mean_pure]
      exact ih' _ _ _ _ _ _ _ hT fun k => ⟨(h k).1, more a k⟩
    cases a with
    | gk e m t g =>
      simp only [host₂, host₃, mean_pure, mean_map, mean_ro]
      have new (x : Key) (k) (hx : known U k g = x) : update v e x = Hd.keys (known U k) (update hd e (some g)) := by
        funext e'; by_cases c : e' = e
        · subst c; simp [Hd.keys, hx]
        · rw [update_of_ne c, Hd.keys, update_of_ne c, (h k).1]; rfl
      cases hU : U (.inr g) with
      | some x =>
        rw [Option.elim, mean_pure]
        have e₁ : put U (.inr g) x = U := by rw [put, ← hU, update_eq_self]
        refine (congrArg (fun U' => mean (lawWith host₂ (k ()) ((update v e x, (.gk e m t g, v) :: l), U')) _) e₁).trans ?_
        exact ih' _ _ _ _ _ _ _ hT fun k => ⟨new x k (by rw [known, hU]; rfl), more _ k⟩
      | none =>
        rw [mean_entry g]
        refine mean_congr (unif Key) fun x _ => ?_
        have e₁ (k) : known (put U (.inr g) x) k = known U (update k g x) := by
          funext h'; by_cases c : h' = g
          · subst c; simp [known, hU]
          · rw [known, known, put_ne _ _ (by simpa using c), update_of_ne c]
        refine (ih' () (update v e x) ((.gk e m t g, v) :: l) (put U (.inr g) x) (update hd e (some g)) ((.gk e m t g, hd) :: l') T
          (fun w => by rw [put_ne _ _ (by simp), hT]) fun k => ?_).trans (by simp only [e₁])
        rw [e₁]; exact ⟨new x _ (by simp [known, hU]), more _ _⟩
    | _ => simp only [host₂, host₃, mean_map]; exact cell _ _ _ ih'

theorem moves : Moves := fun N κ α c ρ φ =>
  (far_le ρ φ c 0 [] _ (fun _ => none) ⟨fun _ h => (by cases h), fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩).trans_eq
    (eager (fun a l => ind (φ a ∨ Parts ρ l)) c 0 [] _ (fun _ => none) [] (fun _ => none) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩)
end GyreHelped.Links.Hide
