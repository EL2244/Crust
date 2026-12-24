import Graupel.LockHides.Proof.Defer
/-! # Draws that are made late, with many keys and a distribution for each -/
noncomputable section
namespace Graupel.Flat.Late
open Classical Function Common Common.Hop
open Graupel.Lock (avg_comm avg_then avg_congr)
open scoped ENNReal
variable {Q α β σ τ K H : Type} {R : Q → Type}

/-- Draws a value for each listed key in order, each from its own distribution. -/
def draws : List (K × PMF H) → (K → H) → PMF (K → H)
  | [], g => .pure g
  | e :: P, g => e.2.bind fun y => draws P (update g e.1 y)
/-- The distribution of the last entry of a key in a list. -/
def lawOf : List (K × PMF H) → K → Option (PMF H)
  | [], _ => none
  | e :: P, k => (lawOf P k).or (if e.1 = k then some e.2 else none)
theorem lawOf_append (P L : List (K × PMF H)) (k : K) : lawOf (P ++ L) k = (lawOf L k).or (lawOf P k) := by
  induction P with
  | nil => simp [lawOf]
  | cons e P ih => simp only [List.cons_append, lawOf, ih, Option.or_assoc]
theorem lawOf_none {L : List (K × PMF H)} {k : K} (h : ∀ e ∈ L, e.1 ≠ k) : lawOf L k = none := by
  induction L with
  | nil => rfl
  | cons e L ih => simp [lawOf, ih fun a ha => h a (List.mem_cons_of_mem _ ha), h e List.mem_cons_self]
theorem lawOf_mem {L : List (K × PMF H)} {k : K} {μ : PMF H} (h : lawOf L k = some μ) : (k, μ) ∈ L := by
  induction L with
  | nil => cases h
  | cons e L ih =>
    rw [lawOf] at h
    cases c : lawOf L k with
    | some ν => rw [c] at h; exact List.mem_cons_of_mem _ (ih (c.trans h))
    | none =>
      rw [c, Option.none_or] at h
      split_ifs at h with e'
      cases h; subst e'; exact List.mem_cons_self
theorem ne_of_lawOf {L : List (K × PMF H)} {k : K} (c : lawOf L k = none) : ∀ e ∈ L, e.1 ≠ k := by
  induction L with
  | nil => exact fun _ m => by cases m
  | cons e L ih =>
    rw [lawOf, Option.or_eq_none_iff] at c
    intro a m
    rcases List.mem_cons.1 m with rfl | m
    · simpa using c.2
    · exact ih c.1 a m
theorem lawOf_some {L : List (K × PMF H)} {k : K} {μ : PMF H} (m : (k, μ) ∈ L) (one : ∀ ν, (k, ν) ∈ L → ν = μ) :
    lawOf L k = some μ := by
  cases c : lawOf L k with
  | some ν => rw [one ν (lawOf_mem c)]
  | none => exact (ne_of_lawOf c _ m rfl).elim
theorem lawOf_filter (P : List (K × PMF H)) {j k : K} (h : j ≠ k) : lawOf (P.filter (·.1 ≠ k)) j = lawOf P j := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    by_cases c : e.1 = k
    · rw [List.filter_cons_of_neg (by simpa using c), ih, lawOf, if_neg (fun z => h (z.symm.trans c)), Option.or_none]
    · rw [List.filter_cons_of_pos (by simpa using c), lawOf, lawOf, ih]
theorem draws_append (P L : List (K × PMF H)) (g : K → H) : draws (P ++ L) g = (draws P g).bind (draws L) := by
  induction P generalizing g with
  | nil => exact (PMF.pure_bind ..).symm
  | cons e P ih => simp only [List.cons_append, draws, ih, PMF.bind_bind]
theorem draws_first {P : List (K × PMF H)} {k : K} {μ : PMF H} (h : lawOf P k = some μ) (g : K → H) :
    draws P g = μ.bind fun y => draws (P.filter (·.1 ≠ k)) (update g k y) := by
  induction P generalizing g with
  | nil => cases h
  | cons e P ih =>
    rw [lawOf] at h
    by_cases c : e.1 = k
    · rw [List.filter_cons_of_neg (by simpa using c), draws, c]
      cases m : lawOf P k with
      | some ν =>
        rw [m] at h; cases h
        simp only [ih m, update_idem, PMF.bind_const]
      | none =>
        rw [m, if_pos c] at h; cases h
        rw [List.filter_eq_self.2 fun a ha => by simpa using ne_of_lawOf m a ha]
    · rw [if_neg c, Option.or_none] at h
      rw [List.filter_cons_of_pos (by simpa using c)]
      simp only [draws, ih h, update_comm c]
      exact PMF.bind_comm ..
theorem draws_keep {P : List (K × PMF H)} {k : K} (h : ∀ e ∈ P, e.1 ≠ k) (g : K → H) :
    ∀ g' ∈ (draws P g).support, g' k = g k := by
  induction P generalizing g with
  | nil => intro g' m; rw [(PMF.mem_support_pure_iff ..).1 m]
  | cons e P ih =>
    intro g' m
    obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ g' m, update_of_ne (h e List.mem_cons_self).symm]

variable (π : τ → (K → H) → σ) (waits : τ → K → PMF H → Prop)
/-- After the late step has given r, the early step draws the keys that L lists. -/
def after (L : β × τ → List (K × PMF H)) (g : K → H) (r : β × τ) : PMF (β × σ) := (draws (L r) g).map fun g' => (r.1, π r.2 g')
/-- One step. The early host h runs on the state π t g, where g holds the values drawn ahead. The late host h' runs on t.
waits t k μ says that the value at k was drawn from μ and is not yet read. A step draws the keys that L lists, and it may
read one key that waits. -/
def Defers (h : σ → PMF (β × σ)) (h' : τ → PMF (β × τ)) (t : τ) : Prop := ∃ L : β × τ → List (K × PMF H),
  ((∀ g, h (π t g) = (h' t).bind (after π L g)) ∧
    ∀ r ∈ (h' t).support, ∀ j μ, waits r.2 j μ → lawOf (L r) j = some μ ∨ lawOf (L r) j = none ∧ waits t j μ) ∨
  ∃ (k : K) (ν : PMF H) (use : H → PMF (β × τ)), waits t k ν ∧ h' t = ν.bind use ∧
    (∀ g, h (π t g) = (use (g k)).bind (after π L g)) ∧ ∀ y, ∀ r ∈ (use y).support, ∀ j μ, waits r.2 j μ →
      lawOf (L r) j = some μ ∨ lawOf (L r) j = none ∧ waits t j μ ∧ j ≠ k
theorem after_nil (g : K → H) (p : PMF (β × τ)) :
    p.bind (after π (fun _ => []) g) = p.map fun r => (r.1, π r.2 g) :=
  congrArg _ (funext fun _ => PMF.pure_map ..)
variable {π waits} {h : σ → PMF (β × σ)} {h' : τ → PMF (β × τ)} {t : τ}
/-- A step that neither draws nor reads a key. -/
theorem Defers.still (e : ∀ g, h (π t g) = (h' t).map fun r => (r.1, π r.2 g))
    (w : ∀ r ∈ (h' t).support, ∀ j μ, waits r.2 j μ → waits t j μ) : Defers π waits h h' t :=
  ⟨fun _ => [], .inl ⟨fun g => (e g).trans (after_nil π g _).symm, fun r m j μ a => .inr ⟨rfl, w r m j μ a⟩⟩⟩
/-- A step that reads one key and draws none. -/
theorem Defers.reads (k : K) (ν : PMF H) (use : H → PMF (β × τ)) (wk : waits t k ν) (e' : h' t = ν.bind use)
    (e : ∀ g, h (π t g) = (use (g k)).map fun r => (r.1, π r.2 g))
    (w : ∀ y, ∀ r ∈ (use y).support, ∀ j μ, waits r.2 j μ → waits t j μ ∧ j ≠ k) : Defers π waits h h' t :=
  ⟨fun _ => [], .inr ⟨k, ν, use, wk, e', fun g => (e g).trans (after_nil π g _).symm,
    fun y r m j μ a => .inr ⟨rfl, w y r m j μ a⟩⟩⟩
variable (π waits)
/-- Values that are drawn ahead and read at most once may be drawn when they are read. -/
theorem val_late (Inv : τ → Prop) {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (last : ∀ a t g, Inv t → fin a (π t g) = fin' a t)
    (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2) (step : ∀ x t, Inv t → Defers π waits (h x) (h' x) t)
    (p : Prog Q R α) (t : τ) (inv : Inv t) (P : List (K × PMF H)) (g : K → H)
    (covers : ∀ k μ, waits t k μ → lawOf P k = some μ) :
    avg (draws P g) (fun g => val h fin p (π t g)) = val h' fin' p t := by
  induction p generalizing t P g with
  | ret a => simp only [val_ret, last _ _ _ inv, avg_const]
  | draw q k ih => simp only [val_draw]; exact (avg_comm ..).trans (congrArg _ (funext fun b => ih b t inv P g covers))
  | ask x c ih =>
    simp only [val_ask]
    have join (L : R x × τ → List (K × PMF H)) (P : List (K × PMF H)) (g : K → H) (r : R x × τ) :
        avg (draws P g) (fun g => avg (after π L g r) fun r => val h fin (c r.1) r.2) =
          avg (draws (P ++ L r) g) fun g => val h fin (c r.1) (π r.2 g) := by
      simp only [draws_append, avg_then, after, avg_map, comp_def]
    obtain ⟨L, ⟨e, w⟩ | ⟨k, ν, use, wk, e', e, w⟩⟩ := step x t inv
    · simp only [e, avg_then]
      refine (avg_comm ..).trans (avg_congr fun r hr => (join L P g r).trans (ih r.1 r.2 (keep x t inv r hr) _ g fun j μ hj => ?_))
      rw [lawOf_append]
      rcases w r hr j μ hj with a | ⟨a, b⟩
      · rw [a]; rfl
      · rw [a, covers j μ b]; rfl
    · simp only [e, e', avg_then]
      rw [draws_first (covers k ν wk), avg_then]
      refine avg_congr fun y hy => ?_
      rw [avg_congr (F' := fun g' => avg (use y) fun r => avg (after π L g' r) fun r => val h fin (c r.1) r.2) fun g' m => by
        rw [draws_keep (k := k) (fun a ha => by simpa using (List.mem_filter.1 ha).2) _ g' m, update_self]]
      refine (avg_comm ..).trans (avg_congr fun r hr => (join L _ _ r).trans (ih r.1 r.2 (keep x t inv r ?_) _ _ fun j μ hj => ?_))
      · rw [e']; exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr⟩
      rw [lawOf_append]
      rcases w y r hr j μ hj with a | ⟨a, b, d⟩
      · rw [a]; rfl
      · rw [a, lawOf_filter P d, covers j μ b]; rfl
/-- The same from a state in which no key waits. -/
theorem val_late_start (Inv : τ → Prop) {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (last : ∀ a t g, Inv t → fin a (π t g) = fin' a t)
    (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2) (step : ∀ x t, Inv t → Defers π waits (h x) (h' x) t)
    (p : Prog Q R α) (t : τ) (inv : Inv t) (g : K → H) (none : ∀ k μ, ¬ waits t k μ) :
    val h fin p (π t g) = val h' fin' p t :=
  (avg_pure g fun g => val h fin p (π t g)).symm.trans
    (val_late π waits Inv last keep step p t inv [] g fun k μ w => (none k μ w).elim)
end Graupel.Flat.Late
