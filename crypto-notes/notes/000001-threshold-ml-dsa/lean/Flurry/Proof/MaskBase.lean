import Flurry.Proof.MaskHost
import Flurry.Proof.Base.BaseOra
import Common.OracleGames.Proof.Move
import Common.Laws
import Common.Oracle
import Common.Prog
import Common.OracleGames.Proof.Law
import Common.HintMlwe.Proof.Sample
/-! # Games on a private oracle: the step to a game with no oracle, and reads of many cells -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {Q Z Z' σ α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem join_none : (join (fun _ => none) (fun _ => none) : Tab (Two V V')) = fun _ => none := by
  funext c; cases c <;> rfl
theorem lazyT_right (t : Prog Z' V' α) (T : Tab V) (T' : Tab V') :
    lazyT (laws ν ν') (t.via fun z => call (Sum.inr z)) (join T T') = (lazyT ν' t T').map fun r => (r.1, join T r.2) := by
  induction t generalizing T' with
  | ret a => exact (PMF.pure_map (fun r : α × Tab V' => (r.1, join T r.2)) (a, T')).symm
  | draw p k ih => simp only [Prog.via, lazyT_draw, ih, PMF.map_bind]
  | ask z k ih =>
    show lazyT (laws ν ν') (.ask (Sum.inr z) fun r : V' z => (k r).via (R' := Two V V') fun z => call (Sum.inr z)) _ = _
    cases h : T' z with
    | some v => rw [lazyT_ask_some (T := join T T') (z := Sum.inr z) _ h, lazyT_ask_some _ h, ih]
    | none =>
      rw [lazyT_ask_none (T := join T T') (z := Sum.inr z) _ h, lazyT_ask_none _ h, PMF.map_bind]
      exact congrArg (ν' z).bind (funext fun v => by rw [← join_right, ih])

variable {real : (x : Q) → σ → Prog Z' V' (R x × σ)} {ideal : Kernel R σ} (Inv : σ → Tab V' → Prop)
/-- If each answer on the private oracle has the distribution of ideal and keeps Inv, the two games give one distribution. -/
theorem private_eq (law : ∀ x s T, Inv s T → lazy ν' (real x s) T = ideal x s)
    (keep : ∀ x s T, Inv s T → ∀ r ∈ (lazyT ν' (real x s) T).support, Inv r.1.2 r.2)
    (p : Prog (Z ⊕ Q) (Two V R) α) : ∀ s T T', Inv s T' →
      lazy (laws ν ν') (p.serve (hosting real) s) (join T T') = lazy ν (p.serve (passing ideal) s) T := by
  induction p with
  | ret a => intro s T T' _; rfl
  | draw q k ih => intro s T T' i; exact congrArg q.bind (funext fun b => ih b s T T' i)
  | ask c k ih =>
    intro s T T' i
    cases c with
    | inl z =>
      show lazy (laws ν ν') (.ask (Sum.inl z) fun v : V z => (k v).serve (hosting (V := V) real) s) _ =
        lazy ν (.ask z fun v => (k v).serve (passing ideal) s) _
      cases h : T z with
      | some v => rw [lazy_ask_some (T := join T T') (z := Sum.inl z) _ h, lazy_ask_some _ h, ih v s T T' i]
      | none =>
        rw [lazy_ask_none (T := join T T') (z := Sum.inl z) _ h, lazy_ask_none _ h]
        exact congrArg (ν z).bind (funext fun v => by rw [← join_left, ih v s _ T' i])
    | inr x =>
      show lazy _ (((real x s).via fun z => call (Sum.inr z)) >>= fun r => (k r.1).serve (hosting real) r.2) _ =
        (ideal x s).bind fun r => lazy ν ((k r.1).serve (passing ideal) r.2) T
      rw [lazy_bind, lazyT_right, PMF.bind_map, ← law x s T' i, lazy_eq_map, PMF.bind_map]
      exact bind_congr_on fun r hr => ih r.1.1 r.1.2 T r.2 (keep x s T' i r hr)
/-- The same with no other oracle. -/
theorem private_run (law : ∀ x s T, Inv s T → lazy ν' (real x s) T = ideal x s)
    (keep : ∀ x s T, Inv s T → ∀ r ∈ (lazyT ν' (real x s) T).support, Inv r.1.2 r.2)
    (p : Prog Q R α) : ∀ s T', Inv s T' → lazy ν' (p.serve real s) T' = run ideal p s := by
  induction p with
  | ret a => intro s T' _; rfl
  | draw q k ih => intro s T' i; exact congrArg q.bind (funext fun b => ih b s T' i)
  | ask x k ih =>
    intro s T' i
    show lazy _ (real x s >>= fun r => (k r.1).serve real r.2) _ = _
    rw [lazy_bind, run_ask, ← law x s T' i, lazy_eq_map, PMF.bind_map]
    exact bind_congr_on fun r hr => ih r.1.1 r.1.2 r.2 (keep x s T' i r hr)

/-! ## Reads of many cells -/
variable {X Y : Type} [Fintype Y] [Nonempty Y]
/-- Reads the cell p j for each j that J holds, and gives d elsewhere. -/
def reads {n : ℕ} (J : Fin n → Prop) (p : Fin n → X) (d : Y) : Prog X (fun _ => Y) (Fin n → Y) :=
  each n fun j => if J j then call (p j) else pure d
omit [Fintype Y] [Nonempty Y] in
theorem reads_succ {n : ℕ} (J : Fin (n + 1) → Prop) (p : Fin (n + 1) → X) (d : Y) : reads J p d =
    (if J 0 then call (p 0) else pure d) >>= fun a => reads (fun j => J j.succ) (fun j => p j.succ) d >>= fun v =>
      pure (Fin.cons a v) := rfl
theorem unif_succ (n : ℕ) : unif (Fin (n + 1) → Y) = (unif Y).bind fun a => (unif (Fin n → Y)).map (Fin.cons a) := by
  rw [← HintMlwe.each_unif, ← HintMlwe.each_unif]; rfl
/-- At distinct cells the values are those of the table, or else independent and uniform. -/
theorem lazy_reads : ∀ {n : ℕ} (J : Fin n → Prop) (p : Fin n → X) (d : Y) (T : Tab fun _ : X => Y),
    (∀ i j, J i → J j → p i = p j → i = j) → lazy (fun _ => unif Y) (reads J p d) T =
      (unif (Fin n → Y)).map fun m j => if J j then (T (p j)).getD (m j) else d
  | 0, J, p, d, T, _ => by
    show PMF.pure _ = _
    rw [show (fun (m : Fin 0 → Y) (j : Fin 0) => if J j then (T (p j)).getD (m j) else d) = const _ Fin.elim0 from
      funext fun _ => Subsingleton.elim _ _, PMF.map_const]
  | n + 1, J, p, d, T, inj => by
    have ih (T : Tab fun _ : X => Y) (a : Y) : lazy (fun _ => unif Y) (reads (fun j : Fin n => J j.succ) (fun j => p j.succ) d >>=
        fun v => (pure (Fin.cons a v) : Prog X (fun _ => Y) (Fin (n + 1) → Y))) T = (unif (Fin n → Y)).map fun m =>
          Fin.cons a fun j => if J j.succ then (T (p j.succ)).getD (m j) else d := by
      rw [← map_eq_bind, lazy_map, lazy_reads _ _ _ _ fun i j hi hj e => Fin.succ_injective _ (inj _ _ hi hj e), PMF.map_comp]
      rfl
    rw [reads_succ, unif_succ, PMF.map_bind]
    simp only [PMF.map_comp]
    by_cases h0 : J 0
    · rw [if_pos h0]
      show lazy _ (.ask (p 0) _) _ = _
      cases h : T (p 0) with
      | some v =>
        rw [lazy_ask_some _ h]
        refine (ih T v).trans ((PMF.bind_const (unif Y) _).symm.trans (congrArg _ (funext fun a => ?_)))
        congr 1; funext m j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [h0, h]
      | none =>
        rw [lazy_ask_none _ h]
        refine congrArg _ (funext fun a => (ih _ a).trans ?_)
        congr 1; funext m j; refine Fin.cases ?_ (fun j => ?_) j
        · simp [h0, h]
        · by_cases hj : J j.succ
          · have : p j.succ ≠ p 0 := fun e => Fin.succ_ne_zero j (inj _ _ hj h0 e)
            simp [hj, update_of_ne this]
          · simp [hj]
    · rw [if_neg h0]
      refine (ih T d).trans ((PMF.bind_const (unif Y) _).symm.trans (congrArg _ (funext fun a => ?_)))
      congr 1; funext m j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [h0]
omit [Fintype Y] [Nonempty Y] in
/-- After the reads the table holds each value read, and no other cell has changed. -/
theorem path_reads {μ : X → PMF Y} : ∀ {n : ℕ} (J : Fin n → Prop) (p : Fin n → X) (d : Y) (T : Tab fun _ : X => Y),
    ∀ r ∈ (lazyT μ (reads J p d) T).support, (∀ j, if J j then r.2 (p j) = some (r.1 j) else r.1 j = d) ∧
      ∀ z, (∀ j, J j → p j ≠ z) → r.2 z = T z
  | 0, J, p, d, T, r, hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨fun j => j.elim0, fun _ _ => rfl⟩
  | n + 1, J, p, d, T, r, hr => by
    rw [reads_succ, lazyT_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    rw [← map_eq_bind, lazyT_map, PMF.mem_support_map_iff] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    have ih := path_reads _ _ d a.2 v hv
    have ext := Common.grows _ _ v hv
    have first : (if J 0 then a.2 (p 0) = some a.1 else a.1 = d) ∧ ∀ z, (J 0 → p 0 ≠ z) → a.2 z = T z := by
      by_cases h0 : J 0
      · rw [if_pos h0] at ha ⊢
        change a ∈ (lazyT μ (.ask (p 0) .ret) T).support at ha
        cases h : T (p 0) with
        | some y =>
          rw [lazyT_ask_some _ h, lazyT_ret, PMF.mem_support_pure_iff] at ha; subst ha; exact ⟨h, fun _ _ => rfl⟩
        | none =>
          rw [lazyT_ask_none _ h, PMF.mem_support_bind_iff] at ha
          obtain ⟨y, -, ha⟩ := ha
          rw [lazyT_ret, PMF.mem_support_pure_iff] at ha; subst ha
          exact ⟨by simp, fun z hz => by simp [update_of_ne (hz h0).symm]⟩
      · rw [if_neg h0] at ha ⊢
        rw [lazyT_pure, PMF.mem_support_pure_iff] at ha; subst ha; exact ⟨rfl, fun _ _ => rfl⟩
    refine ⟨fun j => Fin.cases ?_ (fun j => ih.1 j) j, fun z hz => (ih.2 z fun j => hz j.succ).trans (first.2 z (hz 0))⟩
    by_cases h0 : J 0
    · rw [if_pos h0]; exact ext _ _ (by simpa [h0] using first.1)
    · simpa [h0] using first.1
/-- A distribution on a finite group that each shift keeps is uniform. -/
theorem unif_of_shift {V : Type} [AddCommGroup V] [Fintype V] (p : PMF V) (h : ∀ δ, p.map (· + δ) = p) : p = unif V := by
  have c (x : V) : p x = p 0 := by
    rw [← h x, PMF.map_apply, tsum_eq_single 0 fun b hb => if_neg fun e => hb (by simpa using e.symm)]
    simp [h x]
  have one : (Fintype.card V : ENNReal) * p 0 = 1 := by
    rw [← p.tsum_coe, tsum_fintype, sum_congr rfl fun x _ => c x, sum_const, card_univ, nsmul_eq_mul]
  ext x
  rw [c x, unif, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact one)
end Flurry
