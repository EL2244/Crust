import SeedEngine.Keyed.Statement.Prf
import Common.Tools.Same
import Common.Tools.StatDistBind
/-! Values read from uniform streams, in ways that the reader names, against uniform values. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {O L W α σ : Type} {RO : O → Type} {Y Raw : L → Type}

/-- Under the host h each read of the program names a way and a label that the state of the host owns. -/
def Owned (h : (c : O) → σ → PMF (RO c × σ)) (Owns : σ → W → L → Prop) : Prog (O ⊕ W × L) (Two RO fun y => Y y.2) α → σ → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Owned h Owns (k b) s
  | .ask (.inl y) k, s => ∀ r ∈ (h y s).support, Owned h Owns (k r.1) r.2
  | .ask (.inr y) k, s => Owns s y.1 y.2 ∧ ∀ a, Owned h Owns (k a) s

/-- One entry of a uniform family may be drawn apart. -/
theorem mean_redraw [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [i : Fintype ((l : L) → Y l)] (c : L)
    (g : ((l : L) → Y l) → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) g = mean (unif (Y c)) fun v => mean (unif ((l : L) → Y l)) fun t => g (update t c v) := by
  let e : Equiv.Perm (Y c × ((l : L) → Y l)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-- A table, filled from a family. -/
def filled (T : (l : L) → Option (Y l)) (t : (l : L) → Y l) (l : L) : Y l := (T l).getD (t l)

theorem filled_update {T : (l : L) → Option (Y l)} {c : L} (hc : T c = none) (t : (l : L) → Y l) (v : Y c) :
    filled T (update t c v) = filled (update T c (some v)) t := by
  funext l
  by_cases e : l = c
  · subst e; simp [filled, hc]
  · simp [filled, e]

theorem filled_self (T : (l : L) → Option (Y l)) (c : L) (t : (l : L) → Y l) (v : Y c) :
    filled (update T c (some v)) t c = v := by simp [filled]

section
variable {β : Type} (h : (c : O) → σ → PMF (RO c × σ)) (g : (y : W × L) → Y y.2) (s : σ) (f : β × σ → ℝ≥0∞)
theorem run_ret (a : β) :
    mean (lawWith h ((Prog.ret a : Prog (O ⊕ W × L) (Two RO fun y => Y y.2) β).via (answering g)) s) f = f (a, s) :=
  mean_pure _ _
theorem run_draw {γ : Type} (p : PMF γ) (k : γ → Prog (O ⊕ W × L) (Two RO fun y => Y y.2) β) :
    mean (lawWith h ((Prog.draw p k).via (answering g)) s) f = mean p fun b => mean (lawWith h ((k b).via (answering g)) s) f :=
  mean_bind _ _ _
theorem run_left (y : O) (k : RO y → Prog (O ⊕ W × L) (Two RO fun y => Y y.2) β) :
    mean (lawWith h ((Prog.ask (R := Two RO fun y : W × L => Y y.2) (.inl y) k).via (answering g)) s) f =
      mean (h y s) fun r => mean (lawWith h ((k r.1).via (answering g)) r.2) f := mean_bind _ _ _
theorem run_right (y : W × L) (k : Y y.2 → Prog (O ⊕ W × L) (Two RO fun y => Y y.2) β) :
    mean (lawWith h ((Prog.ask (R := Two RO fun y : W × L => Y y.2) (.inr y) k).via (answering g)) s) f =
      mean (lawWith h ((k (g y)).via (answering g)) s) f := rfl
end

/-- The streams that were read, and the values that their first readers took. -/
def Paired (read : W → (l : L) → Raw l → Y l) (Owns : σ → W → L → Prop) (s : σ) (T : (l : L) → Option (Raw l))
    (V : (l : L) → Option (Y l)) : Prop :=
  ∀ l, (T l = none ∧ V l = none) ∨ ∃ w r, T l = some r ∧ V l = some (read w l r) ∧ Owns s w l

theorem decode_tables [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Raw l)] [∀ l, Nonempty (Raw l)]
    [i : Fintype ((l : L) → Y l)] [i' : Fintype ((l : L) → Raw l)] (read : W → (l : L) → Raw l → Y l)
    (h : (c : O) → σ → PMF (RO c × σ)) {Owns : σ → W → L → Prop} {Bad : σ → Prop} {δ : ℝ}
    (keep : ∀ c s w l, Owns s w l → ∀ r ∈ (h c s).support, Owns r.2 w l)
    (stay : ∀ c s, Bad s → ∀ r ∈ (h c s).support, Bad r.2)
    (one : ∀ s w w' l, ¬ Bad s → Owns s w l → Owns s w' l → read w l = read w' l)
    (near : ∀ s w l, Owns s w l → statDist ((unif (Raw l)).map (read w l)) (unif (Y l)) ≤ δ)
    {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1)
    (D : Prog (O ⊕ W × L) (Two RO fun y => Y y.2) α) {n : ℕ} (hn : D.Calls Sum.isRight n) {s : σ} (hs : Owned h Owns D s)
    {T : (l : L) → Option (Raw l)} {V : (l : L) → Option (Y l)} (hT : Paired read Owns s T V) :
    mean (unif ((l : L) → Raw l)) (fun g =>
        mean (lawWith h (D.via (answering fun y : W × L => read y.1 y.2 (filled T g y.2))) s) fun r => φ r.1) ≤
      mean (unif ((l : L) → Y l)) (fun t => mean (lawWith h (D.via (answering fun y : W × L => filled V t y.2)) s)
        fun r => min 1 (φ r.1 + ind (Bad r.2))) + n * ENNReal.ofReal δ := by
  induction D generalizing n s T V with
  | ret a =>
    simp only [run_ret, mean_const]
    exact (le_min (hφ a) le_self_add).trans le_self_add
  | draw p k ih =>
    simp only [run_draw]
    rw [mean_comm, mean_comm (unif ((l : L) → Y l)), ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) (hs b) hT
  | ask c k ih =>
    rcases c with y | ⟨w, l⟩
    · simp only [run_left]
      rw [mean_comm, mean_comm (unif ((l : L) → Y l)), ← mean_add_const]
      refine mean_mono _ fun r hr => ih r.1 (hn.2 r.1) (hs r hr) fun l => ?_
      rcases hT l with e | ⟨w, x, e₁, e₂, e₃⟩
      exacts [.inl e, .inr ⟨w, x, e₁, e₂, keep y s w l e₃ r hr⟩]
    by_cases hb : Bad s
    · refine (mean_le_one _ fun g => mean_le_one _ fun r => hφ _).trans (le_trans ?_ le_self_add)
      refine le_mean _ fun t _ => le_mean _ fun r hr => le_min le_rfl ?_
      rw [ind_pos (lawWith_inv (Inv := Bad) stay _ hb r hr)]
      exact le_add_self
    have pos : 1 ≤ n := hn.1
    have hk (a) : (k a).Calls Sum.isRight (n - 1) := hn.2 a
    simp only [run_right]
    rcases hT l with ⟨e₁, e₂⟩ | ⟨w', x, e₁, e₂, e₃⟩
    · rw [mean_redraw l, mean_redraw (Y := Y) l]
      simp only [filled_update e₁, filled_update e₂, filled_self]
      let B (a : Y l) : ℝ≥0∞ := mean (unif ((l : L) → Y l)) fun t => mean (lawWith h ((k a).via
        (answering fun y : W × L => filled (update V l (some a)) t y.2)) s) fun r => min 1 (φ r.1 + ind (Bad r.2))
      have one_step (x : Raw l) := ih (read w l x) (hk _) (hs.2 _) (T := update T l (some x))
        (V := update V l (some (read w l x))) fun l' => by
          by_cases e : l' = l
          · subst e; exact .inr ⟨w, x, by simp, by simp, hs.1⟩
          · simpa only [update_of_ne e] using hT l'
      refine (mean_mono _ fun x _ => one_step x).trans ?_
      rw [mean_add_const]
      have swap : mean (unif (Raw l)) (fun x => B (read w l x)) ≤ mean (unif (Y l)) B + ENNReal.ofReal δ := by
        rw [← mean_map (unif (Raw l)) (read w l) B]
        exact (mean_le_add_excess _ _ fun a => mean_le_one _ fun t => mean_le_one _ fun r => min_le_left _ _).trans
          (add_le_add_right (excess_le_ofReal (near s w l hs.1)) _)
      refine (add_le_add_left swap _).trans (le_of_eq ?_)
      rw [add_assoc]
      congr 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · have a₁ (g) : filled T g l = x := by simp [filled, e₁]
      have a₂ (t) : filled V t l = read w l x := by simp [filled, e₂, one s w w' l hb hs.1 e₃]
      simp only [a₁, a₂]
      refine (ih _ (hk _) (hs.2 _) hT).trans ?_
      gcongr
      exact Nat.sub_le _ _

/-- A run on values that are read from uniform streams lies below the run on uniform values, up to δ for each read and the chance
of a bad state, off which each label has one way to be read. -/
theorem decode [Fintype L] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Raw l)] [∀ l, Nonempty (Raw l)]
    [i : Fintype ((l : L) → Y l)] [i' : Fintype ((l : L) → Raw l)] (read : W → (l : L) → Raw l → Y l)
    (h : (c : O) → σ → PMF (RO c × σ)) {Owns : σ → W → L → Prop} {Bad : σ → Prop} {δ : ℝ} (_hδ : 0 ≤ δ)
    (keep : ∀ c s w l, Owns s w l → ∀ r ∈ (h c s).support, Owns r.2 w l)
    (stay : ∀ c s, Bad s → ∀ r ∈ (h c s).support, Bad r.2)
    (one : ∀ s w w' l, ¬ Bad s → Owns s w l → Owns s w' l → read w l = read w' l)
    (near : ∀ s w l, Owns s w l → statDist ((unif (Raw l)).map (read w l)) (unif (Y l)) ≤ δ)
    {D : Prog (O ⊕ W × L) (Two RO fun y => Y y.2) α} {n : ℕ} (hn : D.Calls Sum.isRight n) {s : σ} (hs : Owned h Owns D s)
    {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (unif ((l : L) → Raw l)) (fun g =>
        mean (lawWith h (D.via (answering fun y : W × L => read y.1 y.2 (g y.2))) s) fun r => φ r.1) ≤
      mean (unif ((l : L) → Y l)) (fun t =>
        mean (lawWith h (D.via (answering fun y : W × L => t y.2)) s) fun r => φ r.1 + ind (Bad r.2)) + n * ENNReal.ofReal δ := by
  refine (decode_tables read h keep stay one near hφ D hn hs (T := fun _ => none) (V := fun _ => none)
    fun _ => .inl ⟨rfl, rfl⟩).trans ?_
  exact add_le_add_left (mean_mono _ fun t _ => mean_mono _ fun r _ => min_le_right _ _) _

end SeedEngine.Keyed.Proof
