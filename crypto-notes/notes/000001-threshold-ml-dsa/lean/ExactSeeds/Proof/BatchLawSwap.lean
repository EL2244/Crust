import ExactSeeds.Proof.BatchDraw
import ExactSeeds.Proof.BatchPlain
import ExactSeeds.Proof.LinesFillNonce
/-! # Kept lines that serve one use each give uniform values, apart from all that shows -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open ExactSeeds.Sorter (Row)
open scoped BigOperators ENNReal

section Swap
variable {α γ τ J : Type} {n : ℕ} (sh : α → τ) (code : α → γ) (build : τ → γ → α) (d : α) (t₀ : τ)
  (use : (ℕ → τ) → J → Option ℕ)
/-- What shows of `n` lines. -/
def shows (s : Fin n → α) (l : ℕ) : τ := if l < n then sh (spread d s l) else t₀
/-- The code of each line that serves a use changes places with a fresh value for this use. -/
def swap (x : (Fin n → α) × (J → γ)) : (Fin n → α) × (J → γ) :=
  (fun l => if h : ∃ j, use (shows sh d t₀ x.1) j = some l.val then build (sh (x.1 l)) (x.2 h.choose) else x.1 l,
    fun j => (use (shows sh d t₀ x.1) j).elim (x.2 j) fun l => code (spread d x.1 l))
/-- Each use takes a kept line, and no line serves two uses. -/
def Serves (n : ℕ) (keep : τ → Prop) : Prop :=
  (∀ t j l, use t j = some l → l < n ∧ keep (t l)) ∧ ∀ t j j' l, use t j = some l → use t j' = some l → j = j'
variable {sh code build use} {keep : τ → Prop} (W : Whole sh keep code build) (U : Serves use n keep)
include W U
omit W in
theorem swap_keep {s : Fin n → α} {j : J} {l : Fin n} (h : use (shows sh d t₀ s) j = some l.val) : keep (sh (s l)) := by
  have := (U.1 _ _ _ h).2
  simpa [shows, spread] using this
theorem swap_shows (x : (Fin n → α) × (J → γ)) : shows sh d t₀ (swap sh code build d t₀ use x).1 = shows sh d t₀ x.1 := by
  funext l
  unfold shows spread
  split_ifs with hl
  · simp only [swap]
    split_ifs with h
    exacts [W.shows _ _ (swap_keep d t₀ U h.choose_spec), rfl]
  · rfl
theorem swap_code (x : (Fin n → α) × (J → γ)) {j : J} {l : ℕ} (h : use (shows sh d t₀ x.1) j = some l) :
    code (spread d (swap sh code build d t₀ use x).1 l) = x.2 j := by
  have hl := (U.1 _ _ _ h).1
  have e : ∃ j, use (shows sh d t₀ x.1) j = some (⟨l, hl⟩ : Fin n).val := ⟨j, h⟩
  simp only [spread, dif_pos hl, swap, dif_pos e]
  rw [W.codes _ _ (swap_keep d t₀ U (l := ⟨l, hl⟩) h), U.2 _ _ _ _ e.choose_spec h]
theorem swap_swap : Function.Involutive (swap (n := n) sh code build d t₀ use) := fun x => by
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · conv_lhs => rw [swap]
    simp only [swap_shows d t₀ W U]
    split_ifs with h
    · have k := swap_keep d t₀ U h.choose_spec
      have e : (swap sh code build d t₀ use x).2 h.choose = code (x.1 l) := by
        simp only [swap, h.choose_spec, Option.elim, spread, dif_pos l.2]
      have e' : sh ((swap sh code build d t₀ use x).1 l) = sh (x.1 l) := by
        simp only [swap, dif_pos h, W.shows _ _ k]
      rw [e, e', W.back _ k]
    · simp only [swap, dif_neg h]
  · conv_lhs => rw [swap]
    simp only [swap_shows d t₀ W U]
    cases e : use (shows sh d t₀ x.1) j with
    | none => simp only [swap, e, Option.elim]
    | some l => exact swap_code d t₀ W U x e
theorem swap_map (x : (Fin n → α) × (J → γ)) (j : J) :
    ((use (shows sh d t₀ x.1) j).map fun l => code (spread d (swap sh code build d t₀ use x).1 l)) =
      (use (shows sh d t₀ x.1) j).map fun _ => x.2 j := by
  cases e : use (shows sh d t₀ x.1) j with
  | none => rfl
  | some l => exact congrArg some (swap_code d t₀ W U x e)
end Swap

/-- The codes of lines in use are uniform and independent of what shows, for several stocks of lines at once. -/
theorem mean_uses {U α τ : Type} [Fintype U] [DecidableEq U] [Fintype α] [Nonempty α] {γ J : U → Type} [∀ u, Fintype (γ u)]
    [∀ u, Nonempty (γ u)] [∀ u, Fintype (J u)] [∀ u, DecidableEq (J u)] {n : U → ℕ} {sh : U → α → τ} {keep : τ → Prop}
    {code : (u : U) → α → γ u} {build : (u : U) → τ → γ u → α} (d : α) (t₀ : τ) {use : (u : U) → (ℕ → τ) → J u → Option ℕ}
    (W : ∀ u, Whole (sh u) keep (code u) (build u)) (S : ∀ u, Serves (use u) (n u) keep)
    (g : (U → ℕ → τ) → ((u : U) → J u → Option (γ u)) → ℝ≥0∞) :
    (mean (unif ((u : U) → Fin (n u) → α)) fun s => g (fun u => shows (sh u) d t₀ (s u))
      fun u j => (use u (shows (sh u) d t₀ (s u)) j).map fun l => code u (spread d (s u) l)) =
    mean (unif ((u : U) → Fin (n u) → α)) fun s => mean (unif ((u : U) → J u → γ u)) fun c =>
      g (fun u => shows (sh u) d t₀ (s u)) fun u j => (use u (shows (sh u) d t₀ (s u)) j).map fun _ => c u j := by
  let F (x : ((u : U) → Fin (n u) → α) × ((u : U) → J u → γ u)) := g (fun u => shows (sh u) d t₀ (x.1 u))
    fun u j => (use u (shows (sh u) d t₀ (x.1 u)) j).map fun l => code u (spread d (x.1 u) l)
  let σ (x : ((u : U) → Fin (n u) → α) × ((u : U) → J u → γ u)) : ((u : U) → Fin (n u) → α) × ((u : U) → J u → γ u) :=
    (fun u => (swap (sh u) (code u) (build u) d t₀ (use u) (x.1 u, x.2 u)).1,
      fun u => (swap (sh u) (code u) (build u) d t₀ (use u) (x.1 u, x.2 u)).2)
  have hσ : Function.Involutive σ := fun x => Prod.ext
    (funext fun u => congrArg Prod.fst (swap_swap d t₀ (W u) (S u) (x.1 u, x.2 u)))
    (funext fun u => congrArg Prod.snd (swap_swap d t₀ (W u) (S u) (x.1 u, x.2 u)))
  have e := mean_unif_equiv hσ.toPerm F
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [F, mean_const] at e
  rw [← e]
  refine congrArg _ (funext fun s => congrArg _ (funext fun c => ?_))
  simp only [Function.Involutive.coe_toPerm, σ, swap_shows d t₀ (W _) (S _)]
  exact congrArg _ (funext fun u => funext fun j => swap_map d t₀ (W u) (S u) (s u, c u) j)

theorem pick_inj {n t t' l : ℕ} {keep : ℕ → Prop} (h : pick n keep t = some l) (h' : pick n keep t' = some l) : t = t' := by
  obtain ⟨a, e⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨a', e'⟩ := List.getElem?_eq_some_iff.1 h'
  exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).1 (e.trans e'.symm)
/-- A value less a uniform value is uniform, at each of the first indices. -/
theorem mean_many_sub {A : Type} [Fintype A] [AddCommGroup A] (n : ℕ) (c : ℕ → A) (g : (ℕ → A) → ℝ≥0∞) :
    (mean (many n (unif A) 0) fun x => g fun i => if i < n then c i - x i else 0) = mean (many n (unif A) 0) g := by
  simp only [mean_many_unif]
  rw [← mean_unif_equiv (Equiv.subLeft fun i : Fin n => c i) fun v => g (spread 0 v)]
  refine congrArg _ (funext fun v => congrArg g (funext fun i => ?_))
  unfold spread
  split_ifs <;> simp
theorem mean_many_map {α β : Type} [Fintype α] [Nonempty α] (n : ℕ) (f : α → β) (d : β) (g : (ℕ → β) → ℝ≥0∞) :
    mean (many n (f <$> unif α) d) g = mean (unif (Fin n → α)) fun v => g (spread d fun i => f (v i)) := by
  have e (n : ℕ) : ∀ g : (Fin n → β) → ℝ≥0∞, mean (each n fun _ => f <$> unif α) g =
      mean (each n fun _ => unif α) fun v => g fun i => f (v i) := by
    induction n with
    | zero => exact fun g => by simp only [each_zero, mean_pure']; exact congrArg g (Subsingleton.elim _ _)
    | succ n ih =>
      intro g
      simp only [mean_each_succ, mean_map', ih]
      refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg g (funext fun i => ?_)))
      cases i using Fin.cases <;> rfl
  rw [many_eq, mean_map, ← each_unif, e]
/-- Adding fixed bits to a digit is a bijection. -/
def plusBits (b : ℕ) (B : Row) : Fin (2 ^ b) ≃ Fin (2 ^ b) :=
  Function.Involutive.toPerm (fun V => ⟨num b fun e => B e + bit V.val e, num_lt _ _⟩) fun V => Fin.ext (by
    show num b (fun e => B e + bit (num b fun e => B e + bit V.val e) e) = V.val
    rw [num_congr (y := bit V.val) fun e he => by rw [bit_num, below, if_pos he, ← add_assoc, bit_add_self, zero_add],
      num_bit, Nat.mod_eq_of_lt V.2])
end ExactSeeds.Proof.Batch
