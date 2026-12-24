import Seed.Proof.Tree
import Common.Tools.Law
/-! # Three general steps for the lock: hosts that answer on the state before a call, simulations, and maps of paths -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Ω' D Q Q' α β St σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem law_host (step : Q → St → St) (init : St) (reply : St → (x : Q) → R x) (E : α → Prop)
    (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun x s => .pure (reply s x, step x s)) p (after step init xs)).map fun r => E r.1) True =
      val (fun xs x => reply (after step init xs) x) (fun a _ => if E a then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a <;> simp [hE]
  | draw q k ih => simp only [lawWith, val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, val, PMF.pure_bind]
    exact ih _ (x :: xs)

/-- A game whose host answers on the state before the call. -/
theorem chance_host [Fintype Ω] [Nonempty Ω] (step : Q → St → St) (init : St) (reply : Ω → St → (x : Q) → R x)
    (𝒜 : Prog Q R α) (E : α → Ω → Prop) :
    chance (fun ω x s => (reply ω s x, step x s)) init 𝒜 (fun a ω _ => E a ω) =
      (prob (fun ω xs x => reply ω (after step init xs) x) 𝒜 fun a ω _ => E a ω).toReal := by
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_host step init (reply ω) (fun a => E a ω) 𝒜 []

/-- A program served by hd under the host H answers as rep, along a relation that each call keeps. -/
theorem law_sim (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (rep : List Q → (x : Q) → R x) (Rel : List Q → σ → τ → Prop)
    (hstep : ∀ xs s t x, Rel xs s t → ∃ s' t',
      lawWith (fun y t => .pure (H y t)) (hd x s) t = .pure ((rep xs x, s'), t') ∧ Rel (x :: xs) s' t')
    (E : α → Prop) (p : Prog Q R α) (xs : List Q) (s : σ) (t : τ) (h : Rel xs s t) :
    ((lawWith (fun y t => .pure (H y t)) (p.serve hd s) t).map fun r => E r.1.1) True =
      val rep (fun a _ => if E a then 1 else 0) p xs := by
  induction p generalizing xs s t with
  | ret a =>
    simp only [Prog.serve, lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, val, PMF.map_bind, PMF.bind_apply, ih _ xs s t h]
  | ask x k ih =>
    obtain ⟨s', t', e, hr⟩ := hstep xs s t x h
    have hb := lawWith_seq (h := fun y t => PMF.pure (H y t)) (hd x s) (fun r => (k r.1).serve hd r.2) t
    rw [e, PMF.pure_bind] at hb
    show ((lawWith _ (hd x s >>= fun r => (k r.1).serve hd r.2) t).map _) True = _
    rw [hb, val]
    exact ih _ (x :: xs) s' t' hr

/-- A reduction that draws e, serves 𝒜 and gives out its result, as a game on the draws of both. -/
theorem chance_reduction [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D] (I : Fintype (Ω × D))
    (H : Ω → (y : Q') → τ → R' y × τ) (t₀ : τ) (hd : D → (x : Q) → σ → Prog Q' R' (R x × σ)) (s₀ : σ)
    (out : α → D → β) (E' : β → Ω → Prop) (E : α → Ω × D → Prop) (hE : ∀ a ω e, E' (out a e) ω ↔ E a (ω, e))
    (rep : Rep (Ω × D) Q R) (Rel : Ω × D → List Q → σ → τ → Prop) (h₀ : ∀ z, Rel z [] s₀ t₀)
    (hstep : ∀ z xs s t x, Rel z xs s t → ∃ s' t',
      lawWith (fun y t => .pure (H z.1 y t)) (hd z.2 x s) t = .pure ((rep z xs x, s'), t') ∧ Rel z (x :: xs) s' t')
    (𝒜 : Prog Q R α) :
    chance H t₀ (sample (unif D) >>= fun e => 𝒜.serve (hd e) s₀ >>= fun r => pure (out r.1 e)) (fun b ω _ => E' b ω) =
      (@prob _ _ _ _ I rep 𝒜 fun a z _ => E a z).toReal := by
  obtain rfl : I = instFintypeProd _ _ := Subsingleton.elim _ _
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_seq, PMF.map_bind]
  have := law_sim (H ω) (hd e) (rep (ω, e)) (Rel (ω, e)) (hstep (ω, e)) (fun a => E a (ω, e)) 𝒜 [] s₀ t₀ (h₀ _)
  rw [← this]
  congr 1
  simp only [lawWith_pure, PMF.pure_map, hE]
  rfl

theorem sum_le_of_paths {rep : Rep Ω Q R} {rep' : Rep Ω' Q R} (Φ : List Q → Ω → Ω')
    (hΦ : ∀ xs, Function.Injective (Φ xs)) (h : ∀ xs ω x ys, x :: ys <:+ xs → rep' (Φ xs ω) ys x = rep ω ys x)
    (E : α → Ω → Prop) (E' : α → Ω' → Prop) (hE : ∀ a ω xs, E a ω → E' a (Φ xs ω))
    (p : Prog Q R α) (xs : List Q) (A : Finset Ω) (B : Finset Ω') (hAB : ∀ zs, xs <:+ zs → ∀ ω ∈ A, Φ zs ω ∈ B) :
    ∑ ω ∈ A, val (rep ω) (fun a _ => if E a ω then 1 else 0) p xs ≤
      ∑ ω ∈ B, val (rep' ω) (fun a _ => if E' a ω then 1 else 0) p xs := by
  induction p generalizing xs A B with
  | ret a =>
    simp only [val, Finset.sum_boole, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (Φ xs) (fun ω hω => ?_) (hΦ xs).injOn
    have hω := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hAB xs List.suffix_rfl ω hω.1, hE a ω xs hω.2⟩)
  | draw q k ih =>
    simp only [val]
    rw [sum_draw, sum_draw]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs A B hAB
  | ask x k ih =>
    simp only [val]
    let t := A.image (fun ω => rep ω xs x) ∪ B.image fun ω => rep' ω xs x
    rw [sum_by_reply A (fun ω => rep ω xs x) t (fun ω hω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (rep ω) (fun a _ => if E a ω then 1 else 0) (k y) (x :: xs),
      sum_by_reply B (fun ω => rep' ω xs x) t (fun ω hω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (rep' ω) (fun a _ => if E' a ω then 1 else 0) (k y) (x :: xs)]
    refine Finset.sum_le_sum fun y _ => ih y (x :: xs) _ _ fun zs hzs ω hω => ?_
    have hω := Finset.mem_filter.1 hω
    exact Finset.mem_filter.2 ⟨hAB zs ((List.suffix_cons x xs).trans hzs) ω hω.1, (h zs ω x xs hzs).trans hω.2⟩

/-- Two games on as many draws, matched path by path, give an event and its match one chance. -/
theorem prob_eq_of_paths [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (hc : Fintype.card Ω = Fintype.card Ω')
    {rep : Rep Ω Q R} {rep' : Rep Ω' Q R} (Φ : List Q → Ω → Ω') (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω x ys, x :: ys <:+ xs → rep' (Φ xs ω) ys x = rep ω ys x)
    (E : α → Ω → Prop) (E' : α → Ω' → Prop) (hE : ∀ a ω xs, E a ω ↔ E' a (Φ xs ω)) (𝒜 : Prog Q R α) :
    (prob rep 𝒜 fun a ω _ => E a ω).toReal = (prob rep' 𝒜 fun a ω _ => E' a ω).toReal := by
  have le : ∀ (F : α → Ω → Prop) (F' : α → Ω' → Prop), (∀ a ω xs, F a ω → F' a (Φ xs ω)) →
      (prob rep 𝒜 fun a ω _ => F a ω).toReal ≤ (prob rep' 𝒜 fun a ω _ => F' a ω).toReal := fun F F' hF => by
    refine ENNReal.toReal_mono (prob_ne_top _ _ _) ?_
    unfold prob
    rw [hc]
    exact ENNReal.div_le_div_right (sum_le_of_paths Φ hΦ h F F' hF 𝒜 [] univ univ fun _ _ _ _ => mem_univ _) _
  have h1 := le E E' fun a ω xs => (hE a ω xs).1
  have h2 := le (fun a ω => ¬ E a ω) (fun a ω => ¬ E' a ω) fun a ω xs hn he => hn ((hE a ω xs).2 he)
  rw [toReal_not rep 𝒜 fun a ω _ => E a ω, toReal_not rep' 𝒜 fun a ω _ => E' a ω] at h2
  linarith
end Seed.Tree
