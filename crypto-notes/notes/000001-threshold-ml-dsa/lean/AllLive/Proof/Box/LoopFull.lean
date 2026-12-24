import AllLive.Proof.Box.LoopStep
import AllLive.Proof.Box.LoopLaw
/-! # A call that completes a session: uniform trials with sums on their cosets, against the loop -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan Trial cellsAt)
open Rime.Core (avg_mul avg_mono avg_comm)
open scoped ENNReal
attribute [local irreducible] Rime.cells Row.choose sampleInBall
variable {r : Row} {C : Finset r.Party} {qs : ℕ} {G : Bytes → Out} {α : Type} {n : ℕ}

theorem fixed_each (f : Fin n → P α) : fixed G (each n f) = each n fun i => fixed G (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_bind, ih, fixed_pure]; rfl
/-- A bound on the mass of each coordinate gives a bound on the product. -/
theorem avg_each_some {P : Fin n → PMF α} {L : Fin n → PMF (Option α)} {e : ℝ≥0∞} (h : ∀ k a, P k a ≤ e * L k (some a))
    (Ψ : (Fin n → α) → ℝ≥0∞) (Ψ' : (Fin n → Option α) → ℝ≥0∞) (hΨ : ∀ x, Ψ x ≤ Ψ' fun k => some (x k)) :
    avg (each n P) Ψ ≤ e ^ n * avg (each n L) Ψ' := by
  have inj : Injective fun (x : Fin n → α) k => some (x k) := fun x y q => funext fun k => Option.some.inj (congrFun q k)
  refine le_trans ?_ (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective inj fun y => each n L y * Ψ' y) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_assoc, each_apply, each_apply]
  refine mul_le_mul' ((Finset.prod_le_prod' fun k _ => h k (x k)).trans_eq ?_) (hΨ x)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem avg_point (p : PMF α) (a : α) : avg p (Set.indicator {a} 1) = p a :=
  (tsum_eq_single a fun b hb => by simp [hb]).trans (by simp)

variable {d : Data r} {t σ : Inner.State r} {m : ℕ} {c : Content r} {i : r.Party}
def others (C : Finset r.Party) (c : Content r) (i : r.Party) (k : Fin r.K) : Vec 6 Fq := ∑ j ∈ Cᶜ.erase i, (c.w j).elim 0 (· k)
def sumOf (rest : Pair) (x : Trial) : Option (Vec 5 Fq) := x.pick.bind fun p => x.z.map fun z => modq (z + shift p.c rest).1
/-- The reply and the state after trials `x` with the coins `b`. -/
def closed (d : Data r) (σ : Inner.State r) (m : ℕ) (c : Content r) (i : r.Party) (off : r.Wraps) (b : Fin r.K → r.Party → Bool)
    (w : Images r) (o : Fin r.K → Fin 8 → Out) (p : Fin r.K → Option Pick) (z : Sums r) : Option r.Wraps × Both r :=
  (some fun k => r.cell (w k), d,
    { put σ m { joined c i w with plan := some fun k => ⟨p k, b k, z k⟩ } with set := cover σ c.mu off w o })
abbrev Last (C : Finset r.Party) (c : Content r) (i : r.Party) : Prop := ¬ c.spoilt ∧ ∀ j ∉ C, j ≠ i → (c.w j).isSome
theorem full_iff (w) : Full C (joined c i w) ↔ Last C c i := by
  refine and_congr_right fun _ => forall₂_congr fun j _ => ?_
  by_cases e : j = i
  · subst e; simp [joined]
  · simp [joined, update_of_ne e, e]
theorem looping_bind (hc : σ.contents[m]? = some c) (off : r.Wraps) : looping C qs (.bind m i off) (d, σ) =
    if May C qs σ c i then
      if Last C c i then do
        let b ← sample (each r.K fun _ => Inner.coins C)
        let x ← each r.K fun k => Inner.attempt C (base (some d.1)) σ (off k) (others C c i k) (∀ j, b k j)
        pure (if ∀ k, (x k).isSome then
          let x (k : Fin r.K) : Trial := (x k).getD ⟨0, 0, none, none⟩
          closed d σ m c i off b (fun k => (x k).w) (fun k => (x k).o) (fun k => (x k).pick) fun k => sumOf σ.rest (x k)
        else (none, d, { σ with lost := true }))
      else (fun w => (some fun k => r.cell (w k), d, put σ m (joined c i w))) <$> sample (unif (Images r))
    else pure (none, d, σ) := by
  simp only [looping, Inner.answer, hc]
  by_cases h : May C qs σ c i
  · rw [if_pos h, if_pos h]
    by_cases l : Last C c i
    · rw [if_pos l, if_pos l]
      simp only [_root_.map_bind]
      refine congrArg _ (funext fun b => congrArg _ (funext fun x => ?_))
      split_ifs <;> rfl
    · rw [if_neg l, if_neg l, Functor.map_map]; rfl
  · rw [if_neg h, if_neg h]; rfl
theorem images_even (A : Mat) : images (r := r) .even A = unif (Images r) := by
  simp only [images, if_true]; exact (Rime.Core.unif_each _ _).symm
theorem planAt_even (A k p) : planAt C .even d A c k p = (Inner.coins C).map fun b => bare ⟨p, b, none⟩ := by
  cases p with
  | none => exact (PMF.map_const _ _).symm
  | some p => simp only [planAt, bitsAt, bit, reduceCtorEq, if_false, Option.elim]; rfl
theorem coins_all {b : r.Party → Bool} (h : b ∈ (Inner.coins C).support) : (∀ j, b j) ↔ ∀ j ∉ C, b j := by
  refine ⟨fun q j _ => q j, fun q j => ?_⟩
  by_cases e : j ∈ C
  · have := Rime.Core.mem_support_each h j
    rw [if_pos e] at this; exact (PMF.mem_support_pure_iff _ _).1 this
  · exact q j e
/-- The part of a plain trial after its image and its values. -/
def after (C : Finset r.Party) (g : Table) (σ : Inner.State r) (off : Pad r.bits) (oth : Vec 6 Fq) (ok : Prop) (w : Vec 6 Fq)
    (o : Fin 8 → Out) : PMF Trial :=
  (pk g σ off w o).elim (.pure (keptAt g σ off w o none)) fun J =>
    if ok then (cosetAt C σ oth w (g.at (o J))).map fun z => keptAt g σ off w o (some z) else .pure (keptAt g σ off w o none)
theorem mem_after {g off oth ok w o} {x : Trial} (h : x ∈ (after C g σ off oth ok w o).support) : ∃ z, x = keptAt g σ off w o z := by
  unfold after at h
  cases e : pk g σ off w o <;> simp only [e, Option.elim] at h
  · exact ⟨_, (PMF.mem_support_pure_iff _ _).1 h⟩
  · split_ifs at h
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨_, rfl⟩
    · exact ⟨_, (PMF.mem_support_pure_iff _ _).1 h⟩
theorem after_sum (hi : i ∉ C) (g off) (w : Images r) (o k) {b : r.Party → Bool} (hb : b ∈ (Inner.coins C).support) :
    (after C g σ off (others C c i k) (∀ j, b j) (w k) o).map (sumOf σ.rest) =
      sumLaw C σ.A σ.star σ.rest (fun j => ((joined c i w).w j).elim 0 (· k)) ⟨pickOn (r := r) g σ.t (cellsAt σ.A off (w k)) o, b, none⟩ := by
  have sum : ∑ j ∈ Cᶜ, ((joined c i w).w j).elim 0 (· k) = w k + others C c i k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_compl.2 hi)]
    simp only [joined, update_self, Option.elim_some]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  have e : pickOn (r := r) g σ.t (cellsAt σ.A off (w k)) o = (pk g σ off (w k) o).map fun j => ⟨take 48 (o j), g.at (o j)⟩ := rfl
  simp only [after, sumLaw, coins_all hb, keptAt, e]
  cases pk g σ off (w k) o with
  | none => exact PMF.pure_map _ _
  | some J =>
    simp only [Option.elim_some, Option.map_some]
    split_ifs
    · rw [idealSum, sum, add_assoc, PMF.map_comp, PMF.map_comp]; rfl
    · exact PMF.pure_map _ _
/-- The completion on one state of the mixture. -/
theorem close_le (ok : r.Ok) (hA : Good σ.A) (hg : Balanced d.1) (hc : σ.contents[m]? = some c) (h : May C qs σ c i) (l : Last C c i)
    (off : r.Wraps) (F' : Option r.Wraps × Both r → ℝ≥0∞) :
    (avg (each r.K fun _ => Inner.coins C) fun b => avg (unif (Images r)) fun w => avg (unif (Fin r.K → Fin 8 → Out)) fun o =>
      let p (k : Fin r.K) := pickOn (r := r) d.1 σ.t (cellsAt σ.A (off k) (w k)) (o k)
      avg (each r.K fun k => sumLaw C σ.A σ.star σ.rest (fun j => ((joined c i w).w j).elim 0 (· k)) ⟨p k, b k, none⟩) fun z =>
        F' (closed d σ m c i off b w o p z)) ≤
      ENNReal.ofReal factor ^ r.K * avg (fixed G (looping C qs (.bind m i off) (d, σ))) F' := by
  have one : 1 ≤ #Cᶜ := Finset.card_pos.2 ⟨i, Finset.mem_compl.2 h.2.1⟩
  rw [looping_bind hc, if_pos h, if_pos l, fixed_sample, Rime.Core.avg_bind', ← avg_mul]
  refine avg_le_avg fun b hb => ?_
  rw [fixed_bind, fixed_each, Rime.Core.avg_bind']
  refine le_trans (le_of_eq ?_) (avg_each_some (P := fun k => plain C d.1 σ (off k) (others C c i k) (∀ j, b k j)) (fun k a => ?_)
    (fun x => F' (closed d σ m c i off b (fun k => (x k).w) (fun k => (x k).o) (fun k => (x k).pick) fun k => sumOf σ.rest (x k))) _
    fun x => ?_)
  · have e (k) : plain C d.1 σ (off k) (others C c i k) (∀ j, b k j) = (unif _).bind fun w => (unif _).bind fun o =>
        after C d.1 σ (off k) (others C c i k) (∀ j, b k j) w o := rfl
    simp only [e, Rime.Core.each_bind, ← Rime.Core.unif_each, Rime.Core.avg_bind']
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
    simp only [← fun k => after_sum (σ := σ) (c := c) h.2.1 d.1 (off k) w (o k) k (Rime.Core.mem_support_each hb k)]
    rw [Rime.Core.each_pmf_map _ fun _ => sumOf σ.rest, Rime.Core.avg_map]
    refine avg_congr fun x hx => ?_
    choose z hz using fun k => mem_after (Rime.Core.mem_support_each hx k)
    rw [show x = _ from funext hz]; rfl
  · have := plain_le (off k) (others C c i k) G (Set.indicator {some a} 1) ok.width.1 hA hg one (by simp) (∀ j, b k j)
    rwa [avg_point, show (fun t => Set.indicator {some a} 1 (some t)) = (Set.indicator {a} 1 : Trial → ℝ≥0∞) from
      funext fun t => by simp [Set.indicator], avg_point] at this
  · rw [fixed_pure, avg_pure, if_pos (show ∀ k, ((fun k => some (x k)) k).isSome from fun _ => rfl)]; rfl
theorem goal_bind {S} (ok : r.Ok) (hg : Balanced d.1) (hs : Inv C qs S d (eraseAll t)) (off) :
    Goal C qs (.ofReal factor ^ r.K) G (.bind m i off) d t := by
  rcases hc : t.contents[m]? with _ | c
  · exact refuse_step none (staging_bind_none (by simp [eraseAll, hc]) off) fun σ h => by
      simp only [looping, Inner.answer, mix_none h hc]; rfl
  by_cases h : May C qs (eraseAll t) (erase c) i
  swap
  · refine refuse_step none ((staging_bind (erase_get hc) off).trans (if_neg h)) fun σ hσ => ?_
    obtain ⟨u, hu, e⟩ := mix_get hσ hc
    rw [looping_bind hu, if_neg (mt (may_mix hσ e).1 h)]
  have fine := hs.fine _ (List.mem_of_getElem? (erase_get hc))
  have n : c.plan = none := Option.map_eq_none_iff.1 (fine.no_plan h.2.1 h.2.2.1)
  have ec : erase c = c := eq_of_erase (by simp only [erase, n, Option.map_none]) n
  have get (σ) (hσ : σ ∈ (mix C t).support) : σ.contents[m]? = some c ∧ May C qs σ c i := by
    obtain ⟨u, hu, e⟩ := mix_get hσ hc
    obtain rfl := eq_of_erase e n
    exact ⟨hu, (may_mix hσ rfl).2 h⟩
  intro F F' hF
  rw [staging_bind (erase_get hc), if_pos h, ec, images_even, fixed_sample, Rime.Core.avg_bind']
  by_cases l : Last C c i
  swap
  · rw [avg_congr (p := mix C t) fun σ hσ => by
      rw [looping_bind (get σ hσ).1, if_pos (get σ hσ).2, if_neg l, fixed_map_sample, Rime.Core.avg_map],
      avg_comm (mix C t) (unif _) fun σ w => F' (some fun k => r.cell (w k), d, put σ m (joined c i w)), ← avg_mul]
    refine avg_mono fun w => ?_
    have := hF (some fun k => r.cell (w k)) (put t m (joined c i w))
    rw [wt_put hc (c' := joined c i w) rfl, avg_mix_put' hc, redraw_none (c := joined c i w) n, avg_pure,
      show eraseAll (put t m _) = _ from eraseAll_put _ t.set,
      show erase (joined c i w) = joined c i w from eq_of_erase (by simp only [erase, joined, n, Option.map_none]) n] at this
    rwa [afterImages, if_neg (mt (full_iff w).1 l), fixed_pure, avg_pure]
  let E := ENNReal.ofReal factor ^ r.K
  have room : completed (eraseAll t) < qs := (completed_le hs h.2.1).trans_lt h.room
  have nd : ¬ Done C c := ec ▸ fine.not_done h.2.1 (fine.asked_none h.2.2.1)
  calc _ = avg (unif (Images r)) fun w => avg (unif (Fin r.K → Fin 8 → Out)) fun o => avg (each r.K fun _ => Inner.coins C) fun b =>
        F (some fun k => r.cell (w k), d, eraseAll { put t m { joined c i w with
          plan := some fun k => ⟨pickOn (r := r) d.1 t.t (cellsAt t.A (off k) (w k)) (o k), b k, none⟩ } with set := cover t c.mu off w o }) := by
        refine congrArg _ (funext fun w => ?_)
        rw [afterImages, if_pos ((full_iff w).2 l), fixed_sample, Rime.Core.avg_bind']
        refine congrArg _ (funext fun o => ?_)
        simp only [fixed_sample, Rime.Core.avg_bind', fixed_pure, avg_pure, planAt_even, eraseAll_put]
        rw [Rime.Core.each_pmf_map, Rime.Core.avg_map]; rfl
    _ ≤ avg (unif (Images r)) fun w => avg (unif (Fin r.K → Fin 8 → Out)) fun o => avg (each r.K fun _ => Inner.coins C) fun b =>
        E ^ (qs - (completed (eraseAll t) + 1)) * avg (mix C t) fun σ =>
          let p (k : Fin r.K) := pickOn (r := r) d.1 σ.t (cellsAt σ.A (off k) (w k)) (o k)
          avg (each r.K fun k => sumLaw C σ.A σ.star σ.rest (fun j => ((joined c i w).w j).elim 0 (· k)) ⟨p k, b k, none⟩) fun z =>
            F' (closed d σ m c i off b w o p z) := by
        refine avg_mono fun w => avg_mono fun o => avg_mono fun b => (hF _ _).trans_eq ?_
        congr 1
        · have := completed_put (erase_get hc) (erase { joined c i w with
            plan := some fun k => ⟨pickOn (r := r) d.1 t.t (cellsAt t.A (off k) (w k)) (o k), b k, none⟩ }) (cover t c.mu off w o)
          rw [ec, n] at this
          rw [wt, eraseAll_put]; exact congrArg (fun x => E ^ (qs - x)) this
        · rw [avg_mix_put hc, redraw, if_neg (show ¬ Done C { joined c i w with plan := _ } from nd), Rime.Core.avg_map, avg_comm]
          exact avg_congr fun σ hσ => by obtain ⟨l, -, rfl⟩ := mem_mix hσ; rfl
    _ = E ^ (qs - (completed (eraseAll t) + 1)) * avg (mix C t) fun σ => avg (each r.K fun _ => Inner.coins C) fun b =>
        avg (unif (Images r)) fun w => avg (unif (Fin r.K → Fin 8 → Out)) fun o =>
          let p (k : Fin r.K) := pickOn (r := r) d.1 σ.t (cellsAt σ.A (off k) (w k)) (o k)
          avg (each r.K fun k => sumLaw C σ.A σ.star σ.rest (fun j => ((joined c i w).w j).elim 0 (· k)) ⟨p k, b k, none⟩) fun z =>
            F' (closed d σ m c i off b w o p z) := by
        simp only [avg_mul]
        congr 1
        simp only [avg_comm _ (mix C t)]
        refine congrArg _ (funext fun σ => ?_)
        rw [avg_comm (each r.K fun _ => Inner.coins C) (unif (Images r))]
        exact congrArg _ (funext fun w => avg_comm _ _ _)
    _ ≤ _ := by
        rw [wt, show qs - completed (eraseAll t) = qs - (completed (eraseAll t) + 1) + 1 by omega, pow_succ, mul_assoc,
          ← avg_mul (mix C t) (ENNReal.ofReal factor ^ r.K)]
        refine mul_le_mul_right (avg_le_avg fun σ hσ => close_le ok ?_ hg (get σ hσ).1 (get σ hσ).2 l off F') _
        obtain ⟨l, -, rfl⟩ := mem_mix hσ
        exact (hs.good (by simpa using h.1)).1
end AllLive.Proof.Steps
