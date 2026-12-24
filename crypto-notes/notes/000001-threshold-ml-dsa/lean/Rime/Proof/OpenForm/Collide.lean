import Rime.Proof.OpenForm.CollideCount
open Common.Hop
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ℓ : Line} {W : World ℓ.n}

def watch : Point ℓ W → Bool
  | .inr _ | .inl (.h (.group ..)) | .inl (.h (.publicValues _)) | .inl (.s (.offer ..)) | .inl (.s (.handle _))
  | .inl (.s (.ns ..)) | .inl (.s (.cs ..)) => true
  | _ => false
theorem watch_of_mark {z : Point ℓ W} {y d} (h : mark z y = some d) : watch z := by
  rcases z with (x | x | x | x) | x
  · cases x <;> first | rfl | cases h
  · cases h
  · cases x <;> first | rfl | cases h
  · cases h
  · rfl
theorem mass_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (o : Option α) :
    (unif (α × β)).toOuterMeasure {y | some y.1 = o} ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  cases o with
  | none => simp
  | some d =>
    rw [PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type, sum_eq_single d (fun a _ h => by simp [Set.indicator, h]) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, if_true, PMF.uniformOfFintype_apply, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (.inr (by simp)) (.inl (by simp)), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem mass_one [Fintype α] [Nonempty α] (o : Option α) :
    (unif α).toOuterMeasure {y | some y = o} ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  cases o with
  | none => simp
  | some d =>
    rw [PMF.toOuterMeasure_apply_fintype, sum_eq_single d (fun a _ h => by simp [Set.indicator, h]) (by simp)]
    simp [Set.indicator]
theorem card_dig : (Fintype.card Dig : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 512) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
theorem spread (E) : Spread (game (ℓ := ℓ) (W := W) none id E) watch mark (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rw [← card_dig]
  rcases z with (x | x | x | x) | x
  · cases x <;> simp only [watch, Bool.false_eq_true] at h
    exacts [mass_one (α := Dig) _, mass_one (α := Dig) _]
  · cases h
  · cases x <;> simp only [watch, Bool.false_eq_true] at h
    exacts [mass_one (α := Dig) _, mass_fst (α := Dig) (β := Key × Dig) _, mass_fst (α := Dig) (β := B 8) _, mass_one (α := Dig) _]
  · cases h
  · exact mass_one (α := Dig) _
theorem profile (E) : (game (ℓ := ℓ) (W := W) none id E).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s h => by
  cases x <;> simp only [Call.isOra, Bool.false_eq_true] at h
  exact ⟨call (Sum.inr _), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩

variable (g : (z : Z) → V z) (w : Z → Bool)
theorem logged_reads (l : List Z) (L : Seen V) : ∀ r ∈ (fixed g ((reads l).serve (logger w) L)).support,
    (∀ a ∈ L, a ∈ r.2) ∧ ∀ a ∈ r.1, w a.1 → a ∈ r.2 := by
  induction l generalizing L with
  | nil => intro r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
  | cons z l ih =>
    intro r hr
    have e : fixed g ((reads (z :: l)).serve (logger w) L) = fixed g (((⟨z, g z⟩ :: ·) <$> reads l).serve (logger w)
      (if w z then ⟨z, g z⟩ :: L else L)) := rfl
    rw [e, serve_map, ← bind_pure_comp, fix_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    obtain ⟨h1, h2⟩ := ih _ y hy
    refine ⟨fun a h => h1 a (by split <;> simp [h]), fun a h c => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact h1 _ (by simp [show w z = true from c])
    · exact h2 a h c
theorem logged_clash (τ) (s : State ℓ W) (L) : ∀ r ∈ (fixed τ ((clash s).serve (logger watch) L)).support,
    r.1 = true → ¬ Hop.Apart mark r.2 := by
  intro r hr t h
  rw [clash, serve_seq, fix_bind] at hr
  obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rw [serve_map, ← bind_pure_comp, fix_bind] at hr
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  obtain ⟨a, ha, b, hb, ne, d, h1, h2⟩ := of_decide_eq_true t
  have := (logged_reads τ watch y.1 y.2 x hx).2
  exact ne (h a (this a ha (watch_of_mark h1)) b (this b hb (watch_of_mark h2)) (h1.trans h2.symm))
theorem on_le {I Q σ : Type} {R : Q → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l l' : α → σ → Prog Z V Bool) (A : I → Prog Q R α)
    (e : ∀ g a s, fixed g (l a s) true ≤ fixed g (l' a s) true) : (Game.on ν f h l).chance A ≤ (Game.on ν f h l').chance A := by
  have k := fixes _ _ _ _ _ _ _ ν f h l A
  rw [k.2.1, (fixes _ _ _ _ _ _ _ ν f h l' A).2.1]
  have := k.2.2 (play f h l A) (play f h l' A) (pure false) 1 0 (by simp) (by simp) fun g => by
    refine le_trans ?_ (le_self_add.trans le_self_add)
    simp only [one_mul, true_eq_avg, play, avg_fix_bind]
    exact avg_mono fun y _ => avg_mono fun r _ => by simpa only [true_eq_avg] using e g r.1 r.2
  simpa [lazy, pure] using this
theorem one_of {p : Prop} (h : p) : 1 ≤ one p := (if_pos h).ge
theorem collides_of (tool : Hop.Collides) : Collides := fun ℓ W => ⟨clash, fix_clash, fun A v m hv hm => by
  obtain ⟨h1, h2⟩ := tool _ _ _ _ (game none id clash) Call.isOra watch A
  refine h1 ▸ le_trans (on_le (V := Answer ℓ W) _ _ _ _ _ A fun τ a s => ?_)
    (((h2 v 1 _ (profile _) hv).1 _ mark _ (by positivity) (spread _)).1 (own_clash _ A m hm))
  have e : raise ((game none id clash).last a s.1) = clash s.1 := (plays.1 _ _ _).1 _
  simp only [e, true_eq_avg, ← bind_pure_comp]
  refine (avg_fix_bind (V := Answer ℓ W) τ _ _ _).trans_le (le_trans (avg_mono fun r hr => ?_) (avg_fix_bind (V := Answer ℓ W) τ _ _ _).ge)
  show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
  rw [avg_pure, avg_pure]
  cases c : r.1
  · simp [one]
  · exact (one_le _).trans (one_of (@decide_eq_true _ (propDecidable _) (logged_clash τ s.1 s.2 r hr c)))⟩
end Rime.OpenForm.Blame
