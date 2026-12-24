import LargeTables.Proof.Wire.Moves.Defs

/-! # The order of reads and draws, and a blind with a nonzero factor -/
noncomputable section
namespace LargeTables.Wire.Moves.Blinds
open Common Finset Function Classical
open MoulinCores (Blur)
open scoped ENNReal

section General
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem lazy_ask (z : Z) (f : V z → Prog Z V α) (T : Tab V) : lazy ν (.ask z f) T = (ro ν z T).bind fun r => lazy ν (f r.1) r.2 := by
  simp only [Blur.lazy_ro]; exact PMF.map_bind ..
theorem bind_congr' {μ : PMF α} {f g : α → PMF β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g :=
  ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun a ha => by rw [h a ha]
theorem lazy_comm (p : Prog Z V α) (q : Prog Z V β) (k : α → β → Prog Z V γ) (T : Tab V) :
    lazy ν (p >>= fun a => q >>= k a) T = lazy ν (q >>= fun b => p >>= fun a => k a b) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l f ih =>
    have e : lazy ν (Prog.draw l f >>= fun a => q >>= k a) T = l.bind fun x => lazy ν (f x >>= fun a => q >>= k a) T := rfl
    rw [e, Blur.lazy_seq q]
    simp only [ih, Blur.lazy_seq q]
    exact PMF.bind_comm _ _ _
  | ask z f ih =>
    have e : lazy ν (Prog.ask z f >>= fun a => q >>= k a) T = (ro ν z T).bind fun r => lazy ν (f r.1 >>= fun a => q >>= k a) r.2 := lazy_ask z _ T
    rw [e, ← Blur.touch z (q >>= fun b => Prog.ask z f >>= fun a => k a b) T]
    refine bind_congr' fun r hr => ?_
    rw [ih, Blur.lazy_seq q, Blur.lazy_seq q]
    refine bind_congr' fun s hs => ?_
    have h : s.2 z = some r.1 := Swap.grows q r.2 s hs z _ (Swap.ro_read hr).1
    exact ((lazy_ask z (fun v => f v >>= fun a => k a s.1) s.2).trans (by rw [ro_some ν h, PMF.pure_bind])).symm
/-- Two programs may change places. -/
theorem blur_comm (p : Prog Z V α) (q : Prog Z V β) (k : α → β → Prog Z V γ) :
    Blur ν (p >>= fun a => q >>= k a) (q >>= fun b => p >>= fun a => k a b) := fun _ c T => by
  simp only [bind_assoc]; exact lazy_comm p q (fun a b => k a b >>= c) T
theorem blur_eq {p q : Prog Z V α} (e : p = q) : Blur ν p q := e ▸ .refl p
theorem blur_each {n : ℕ} {f g : Fin n → Prog Z V α} (h : ∀ i, Blur ν (f i) (g i)) : Blur ν (each n f) (each n g) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).left _
/-- Two loops in a row are one loop. -/
theorem blur_fuse {n : ℕ} (f : Fin n → Prog Z V α) (g : Fin n → α → Prog Z V β) :
    Blur ν (each n f >>= fun a => each n fun i => g i (a i)) (each n fun i => f i >>= g i) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    simp only [each_succ, bind_assoc, pure_bind, Fin.cons_zero, Fin.cons_succ]
    refine Blur.right _ fun a => (blur_comm _ _ _).trans (Blur.right _ fun b => ?_)
    rw [← bind_assoc]
    exact (ih (fun i => f i.succ) fun i => g i.succ).left _
theorem blur_sample {l : PMF α} {l' : PMF β} {f : α → γ} {g : β → γ} (e : l.map f = l'.map g) :
    Blur ν (sample l >>= fun a => pure (f a)) (sample l' >>= fun b => pure (g b)) := fun _ k T => by
  have a : lazy ν ((sample l >>= fun a => pure (f a)) >>= k) T = (l.map f).bind fun c => lazy ν (k c) T := by rw [PMF.bind_map]; rfl
  have b : lazy ν ((sample l' >>= fun a => pure (g a)) >>= k) T = (l'.map g).bind fun c => lazy ν (k c) T := by rw [PMF.bind_map]; rfl
  rw [a, b, e]
theorem each_unif [Fintype α] [Nonempty α] (n : ℕ) : each n (fun _ => unif α) = unif (Fin n → α) := by
  ext x; simp [each_apply, Fintype.card_pi, ENNReal.inv_pow]
theorem blur_samples {n : ℕ} (l : Fin n → PMF α) : Blur ν (sample (each n l)) (each n fun i => sample (l i)) := by
  induction n with
  | zero => exact fun _ k T => PMF.pure_bind _ _
  | succ n ih =>
    refine Blur.trans (p' := sample (l 0) >>= fun a => sample (each n fun i => l i.succ) >>= fun v => pure (Fin.cons a v)) (fun _ k T => ?_)
      (Blur.right _ fun a => (ih fun i => l i.succ).left _)
    have a : lazy ν (sample (each (n + 1) l) >>= k) T = (each (n + 1) l).bind fun c => lazy ν (k c) T := rfl
    have b : lazy ν ((sample (l 0) >>= fun a => sample (each n fun i => l i.succ) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → α)) >>= k) T =
      (l 0).bind fun a => (each n fun i => l i.succ).bind fun v => lazy ν (k (Fin.cons a v)) T := rfl
    rw [a, b, each_succ]
    simp only [bind, pure, PMF.bind_bind, PMF.pure_bind]
theorem blur_unif [Fintype α] [Nonempty α] (n : ℕ) : Blur ν (sample (unif (Fin n → α))) (each n fun _ => sample (unif α)) :=
  each_unif (α := α) n ▸ blur_samples _
/-- A map of finite groups that is onto keeps the uniform distribution. -/
theorem unif_onto {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] (φ : A →+ B) (h : Surjective φ) : (unif A).map φ = unif B :=
  ext_mean fun g => by
    rw [mean_map, ← mean_const (unif B) (mean (unif A) fun a => g (φ a))]
    have e (b : B) : mean (unif A) (fun a => g (φ a)) = mean (unif A) fun a => g (φ a + b) := by
      obtain ⟨c, rfl⟩ := h b
      rw [← mean_unif_equiv (Equiv.addRight c)]; simp
    rw [mean_congr _ fun b _ => e b, mean_comm, ← mean_const (unif A) (mean (unif B) g)]
    exact mean_congr _ fun a _ => mean_unif_equiv (Equiv.addLeft (φ a)) g
end General

variable {p : Profile} {R : Rings p}
/-- The entries on S. -/
def cut (S : Finset p.Party) (t : Terms R) : Terms R := fun l => if l ∈ S then t l else 0
theorem rank_lt {S : Finset p.Party} {l} (h : l ∈ S) : #{l' ∈ S | l' < l} < #S :=
  card_lt_card ⟨filter_subset _ _, fun s => lt_irrefl l (mem_filter.1 (s h)).2⟩
theorem rank_mono {S : Finset p.Party} {l l'} (h : l ∈ S) (lt : l < l') : #{x ∈ S | x < l} < #{x ∈ S | x < l'} :=
  card_lt_card ⟨fun x m => mem_filter.2 ⟨(mem_filter.1 m).1, (mem_filter.1 m).2.trans lt⟩, fun s => lt_irrefl l (mem_filter.1 (s (mem_filter.2 ⟨h, lt⟩))).2⟩
/-- **A fresh blind with a nonzero factor** makes the entries on S uniform. -/
theorem rank_law {S : Finset p.Party} (hS : #S = p.T) {δ : R.K} (hδ : δ ≠ 0) (k : Terms R) :
    (unif (Fin p.T → R.K)).map (fun b => cut S fun l => ranked b S l * δ + k l) = (unif (Terms R)).map (cut S) := by
  let φ : (Fin p.T → R.K) →+ (S → R.K) := .mk' (fun b l => ranked b S l * δ) fun a b => funext fun l => by simp [ranked, sum_add_distrib, add_mul]
  let ψ : Terms R →+ (S → R.K) := .mk' (fun t l => t l) fun _ _ => rfl
  let ext (y : S → R.K) : Terms R := fun l => if h : l ∈ S then y ⟨l, h⟩ else 0
  let rk (l : S) : Fin p.T := ⟨#{x ∈ S | x < l.1}, hS ▸ rank_lt l.2⟩
  have inj : Injective rk := fun a b e => by
    have e' := congrArg Fin.val e
    rcases lt_trichotomy a.1 b.1 with c | c | c
    · exact absurd e' (rank_mono a.2 c).ne
    · exact Subtype.ext c
    · exact absurd e' (rank_mono b.2 c).ne'
  have a : Surjective φ := fun y => ⟨extend rk (fun l => y l / δ) 0, funext fun l => by
    have : ranked (extend rk (fun l => y l / δ) 0) S l = y l / δ := by
      rw [ranked, sum_eq_single_of_mem (rk l) (by simp [rk]) fun i hi ne => absurd (Fin.ext (mem_filter.1 hi).2) ne, inj.extend_apply]
    show ranked _ S l * δ = _
    rw [this, div_mul_cancel₀ _ hδ]⟩
  have b : Surjective ψ := fun y => ⟨ext y, funext fun l => dif_pos l.2⟩
  have e₁ : (fun b => cut S fun l => ranked b S l * δ + k l) = ext ∘ (ψ k + ·) ∘ φ := funext fun b => funext fun l => by
    by_cases h : l ∈ S
    · simp only [cut, ext, comp, if_pos h, dif_pos h]; exact add_comm _ _
    · simp only [cut, ext, comp, if_neg h, dif_neg h]
  have e₂ : cut S = ext ∘ ψ := funext fun b => funext fun l => by
    by_cases h : l ∈ S
    · simp only [cut, ext, comp, if_pos h, dif_pos h]; rfl
    · simp only [cut, ext, comp, if_neg h, dif_neg h]
  rw [e₁, e₂, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, unif_onto φ a, unif_onto ψ b, unif_map_add]

end LargeTables.Wire.Moves.Blinds
