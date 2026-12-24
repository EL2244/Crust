import SeedEngine.Specified.Proof.HopsCore
import SeedEngine.Keyed.Proof.Eager
/-! Pages laid out under keys, tables drawn afresh in parts, and keys that seldom meet. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Book
open Finset Function Classical Common
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K No Page : Type}

section Lay
variable {e : Reach No} {κ : Fin e.keys → K} {w : e.Pages Page} {b : K × No → Page}

theorem lay_at (hκ : Injective κ) (k : Fin e.keys) (p : Fin (e.count k)) : bookLay e κ w b (κ k, e.number k p) = w k p := by
  have ex : ∃ x : Σ k, Fin (e.count k), (κ k, e.number k p) = (κ x.1, e.number x.1 x.2) := ⟨⟨k, p⟩, rfl⟩
  rw [bookLay, dif_pos ex]
  have := ex.choose_spec
  generalize ex.choose = x at this
  obtain ⟨k', p'⟩ := x
  obtain ⟨a, c⟩ := Prod.mk.inj this
  obtain rfl := hκ a
  obtain rfl := (e.number k).injective c
  rfl

theorem lay_off {y : K × No} (h : ∀ k p, y ≠ (κ k, e.number k p)) : bookLay e κ w b y = b y :=
  dif_neg fun ⟨x, a⟩ => h x.1 x.2 a

theorem lay_on {y : K × No} (h : ∃ k p, y = (κ k, e.number k p)) (b' : K × No → Page) : bookLay e κ w b y = bookLay e κ w b' y := by
  obtain ⟨k, p, a⟩ := h
  have ex : ∃ x : Σ k, Fin (e.count k), y = (κ x.1, e.number x.1 x.2) := ⟨⟨k, p⟩, a⟩
  rw [bookLay, bookLay, dif_pos ex, dif_pos ex]

theorem lay_self (h : ∀ k p, b (κ k, e.number k p) = w k p) : bookLay e κ w b = b := by
  funext y
  unfold bookLay
  split_ifs with ex
  · exact (h _ _).symm.trans (congrArg b ex.choose_spec.symm)
  · rfl

/-- The pages under distinct keys may be drawn afresh. -/
theorem mean_lay [Fintype Page] [Nonempty Page] [Fintype (K × No → Page)] (hκ : Injective κ) (g : (K × No → Page) → ℝ≥0∞) :
    mean (unif (K × No → Page)) g = mean (unif (e.Pages Page)) fun v => mean (unif (K × No → Page)) fun b => g (bookLay e κ v b) := by
  let f (z : e.Pages Page × (K × No → Page)) : e.Pages Page × (K × No → Page) :=
    (fun k p => z.2 (κ k, e.number k p), bookLay e κ z.1 z.2)
  have inv : Involutive f := fun z => by
    refine Prod.ext (funext fun k => funext fun p => lay_at hκ k p) (funext fun y => ?_)
    by_cases h : ∃ k p, y = (κ k, e.number k p)
    · obtain ⟨k, p, rfl⟩ := h
      exact lay_at hκ k p
    · have h' (k p) : y ≠ (κ k, e.number k p) := fun a => h ⟨k, p, a⟩
      exact (lay_off h').trans (lay_off h')
  have h := mean_unif_equiv inv.toPerm fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
end Lay

/-- The pages under the keys in E from the first book, and all others from the second. -/
def mix (E : Finset K) (b b' : K × No → Page) : K × No → Page := fun y => if y.1 ∈ E then b y else b' y

theorem mix_mem {E : Finset K} {b b' : K × No → Page} {y : K × No} (h : y.1 ∈ E) : mix E b b' y = b y := if_pos h
theorem mix_not {E : Finset K} {b b' : K × No → Page} {y : K × No} (h : y.1 ∉ E) : mix E b b' y = b' y := if_neg h

theorem mean_mix [Nonempty Page] [Fintype (K × No → Page)] (E : Finset K) (g : (K × No → Page) → ℝ≥0∞) :
    mean (unif (K × No → Page)) g = mean (unif (K × No → Page)) fun b => mean (unif (K × No → Page)) fun b' => g (mix E b b') := by
  let f (z : (K × No → Page) × (K × No → Page)) : (K × No → Page) × (K × No → Page) := (mix E z.2 z.1, mix E z.1 z.2)
  have inv : Involutive f := fun z => by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> by_cases h : y.1 ∈ E <;> simp only [f, mix, h, if_true, if_false]
  have h := mean_unif_equiv inv.toPerm fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

section Place
variable {X L : Type} {loc : X → L} {ok : X → Prop} {v : X → Page} {b : L → Page}

/-- The values v at the places loc of the indices that meet ok, and b at all other places. -/
def place (loc : X → L) (ok : X → Prop) (v : X → Page) (b : L → Page) : L → Page := fun y =>
  if h : ∃ x, ok x ∧ loc x = y then v h.choose else b y

theorem place_at (inj : ∀ x x', ok x → ok x' → loc x = loc x' → x = x') {x : X} (h : ok x) : place loc ok v b (loc x) = v x := by
  have ex : ∃ x', ok x' ∧ loc x' = loc x := ⟨x, h, rfl⟩
  rw [place, dif_pos ex, inj _ x ex.choose_spec.1 h ex.choose_spec.2]

theorem place_off {y : L} (h : ∀ x, ok x → loc x ≠ y) : place loc ok v b y = b y := dif_neg fun ⟨x, a, c⟩ => h x a c

theorem place_congr {y : L} {b' : L → Page} (h : b y = b' y) : place loc ok v b y = place loc ok v b' y := by
  unfold place
  rw [h]
end Place

section Rare
variable {ι : Type} [Fintype ι] [Fintype K] [Nonempty K] [Fintype (ι → K)]

theorem one_rare (m : ι) (B : (ι → K) → Set K) (hB : ∀ u v, B (update u m v) = B u) {k : ℕ} (hk : ∀ u, (B u).encard ≤ k) :
    mean (unif (ι → K)) (fun u => ind (u m ∈ B u)) ≤ k / Fintype.card K := by
  rw [Keyed.Proof.mean_unif_update (Y := fun _ : ι => K) m, mean_comm]
  refine mean_le _ fun u _ => ?_
  simp only [update_self, hB]
  exact mean_unif_set _ k (hk u)

/-- Uniform keys seldom meet a small set or each other. -/
theorem keys_rare (E : Finset K) : mean (unif (ι → K)) (fun u => ind (¬ (Injective u ∧ ∀ m, u m ∉ E))) ≤
    Fintype.card ι * (((#E + Fintype.card ι : ℕ) : ℝ≥0∞) / Fintype.card K) := by
  refine (mean_ind_mono _ (E' := fun u => ∃ m ∈ (univ : Finset ι), u m ∈ (E : Set K) ∪ u '' {m}ᶜ) ?_).trans
    ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun m _ => one_rare m (fun u => (E : Set K) ∪ u '' {m}ᶜ) (fun u v => ?_)
      (k := #E + Fintype.card ι) fun u => ?_).trans_eq ?_))
  · intro u _ a
    by_cases i : Injective u
    · obtain ⟨m, c⟩ : ∃ m, u m ∈ E := by simpa [i] using a
      exact ⟨m, mem_univ _, .inl c⟩
    · obtain ⟨m, m', c, n⟩ : ∃ m m', u m = u m' ∧ m ≠ m' := by simpa [Injective] using i
      exact ⟨m, mem_univ _, .inr ⟨m', Ne.symm n, c.symm⟩⟩
  · exact congrArg _ (Set.image_congr fun a ha => update_of_ne ha ..)
  · refine (Set.encard_union_le ..).trans ?_
    push_cast
    exact add_le_add (Set.encard_coe_eq_coe_finsetCard E).le
      ((Set.encard_image_le ..).trans ((Set.encard_le_card).trans_eq (ENat.card_eq_coe_fintype_card)))
  · rw [card_univ, nsmul_eq_mul]
end Rare

end SeedEngine.Specified.Proof.Book
