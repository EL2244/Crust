import AllLive.Proof.Box.LoopFull
/-! # Sums are drawn ahead, and then first, in the loop -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content)
open Rime.Core (avg_mul avg_add avg_mono)
open scoped ENNReal
variable {r : Row} {C S : Finset r.Party} {qs : ℕ} {G : Bytes → Out}

theorem ending_mix (h : Bytes → P Out) (o) {t σ : Inner.State r} (hσ : σ ∈ (mix C t).support) :
    Inner.ending h o σ = Inner.ending h o (eraseAll t) := by
  obtain ⟨l, hl, rfl⟩ := mem_mix hσ
  have e (mu : Bytes) : (∀ c ∈ l, c.plan.isSome → List.ofFn c.mu ≠ mu) ↔ ∀ c ∈ l.map erase, c.plan.isSome → List.ofFn c.mu ≠ mu := by
    simp only [List.forall_mem_map, erase, Option.isSome_map]
  simp only [Inner.ending, e, hl]; rfl
theorem run_le (ok : r.Ok) {d : Data r} (hg : Balanced d.1) {t : Inner.State r} (ht : Inv C qs S d t) (n : t.contents = [])
    (p : Prog (Call r) Call.Reply (Bytes × Sig)) :
    val (fun x s => fixed G (staging C qs .even x s)) (fun a s => fixed G (Inner.ending (base (some s.1.1)) a s.2) true) p (d, t) ≤
      (ENNReal.ofReal factor ^ r.K) ^ qs *
        val (fun x s => fixed G (looping C qs x s)) (fun a s => fixed G (Inner.ending (base (some s.1.1)) a s.2) true) p (d, t) := by
  have E1 : 1 ≤ ENNReal.ofReal factor ^ r.K := one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_factor)
  have e : eraseAll t = t := by cases t; cases n; rfl
  have k : mix C t = .pure t := by cases t; cases n; exact PMF.pure_map _ _
  have := val_le_mix (h := fun x s => fixed G (staging C qs .even x s)) (h' := fun x s => fixed G (looping C qs x s))
    (fin := fun a s => fixed G (Inner.ending (base (some s.1.1)) a s.2) true)
    (fin' := fun a s => fixed G (Inner.ending (base (some s.1.1)) a s.2) true) (fun t => (d, eraseAll t))
    (fun t => (mix C t).map (d, ·)) (fun s => wt qs (.ofReal factor ^ r.K) s.2) (fun s => s.1 = d ∧ Inv C qs S d s.2)
    (fun x s hs y hy => ?_) (fun a t _ => ?_) (fun x t F F' hs h => ?_) p t ⟨rfl, e.symm ▸ ht⟩
  · rwa [e, k, PMF.pure_map, avg_pure, wt, show completed t = 0 by rw [completed, n]; rfl] at this
  · obtain ⟨d', s⟩ := s
    obtain rfl : d' = d := hs.1
    have := (staging_inv hs.2 x).fixed G y hy
    exact ⟨this.2.1, this.2.1 ▸ this.1⟩
  · rw [Rime.Core.avg_map, avg_congr fun σ hσ => by rw [ending_mix _ a hσ]]
    dsimp only
    rw [avg_const]
    exact le_mul_of_one_le_left' (one_le_pow₀ E1)
  · simp only [Rime.Core.avg_map] at h ⊢
    cases x with
    | f y => exact goal_f y F F' h
    | start mu => exact goal_start mu F F' h
    | bind m i off => exact goal_bind ok hg hs.2 off F F' h
    | flag m i y => exact goal_flag y F F' h
    | respond m i want => exact goal_respond hs.2 want F F' h
theorem _root_.AllLive.Proof.loops : Loops := by
  intro rate r C S qs B ok _ _ _ σ snd
  have f0 : 0 ≤ factor := zero_le_one.trans one_le_factor
  have key := lazy_le (fun _ : Bytes => unif Out)
    (play (do let k ← sample σ; let g ← sample (unif Table); pure (k.shown C, (((g, k.x), k.inner C S) : Both r)))
      (staging C qs .even) (fun o s => Inner.ending (base (some s.1.1)) o s.2) B)
    (play (do let k ← sample σ; let g ← sample (unif Table); pure (k.shown C, (((g, k.x), k.inner C S) : Both r)))
      (looping C qs) (fun o s => Inner.ending (base (some s.1.1)) o s.2) B)
    (pure false) ((ENNReal.ofReal factor ^ r.K) ^ qs) (1 / 2 ^ 540) fun G => ?_
  · rw [lazy_pure, PMF.pure_apply, if_neg (by simp), add_zero] at key
    have top : (ENNReal.ofReal factor ^ r.K) ^ qs ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    rw [staged, looped, onBoth, onBoth, chance_on, chance_on]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top top (PMF.apply_ne_top _ _), by simp⟩) key).trans_eq ?_
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top top (PMF.apply_ne_top _ _)) (by simp), ENNReal.toReal_mul, ← pow_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal f0, add_comm, mul_comm r.K]
    congr 1; simp
  · have e (h : (x : Call r) → Both r → P (x.Reply × Both r)) : fixed G (play (do
          let k ← sample σ; let g ← sample (unif Table); pure (k.shown C, (((g, k.x), k.inner C S) : Both r))) h
          (fun o s => Inner.ending (base (some s.1.1)) o s.2) B) true = avg σ fun k => avg (unif Table) fun g =>
        val (fun x s => fixed G (h x s)) (fun a s => fixed G (Inner.ending (base (some s.1.1)) a s.2) true) (B (k.shown C))
          ((g, k.x), k.inner C S) :=
      (bind_true σ _).trans (congrArg _ (funext fun k => (bind_true _ _).trans (congrArg _ (funext fun g =>
        fixed_run G h (fun o s => Inner.ending (base (some s.1.1)) o s.2) _ _))))
    rw [e, e, fixed_pure, PMF.pure_apply, if_neg (by simp), add_zero, ← avg_mul, ← avg_const σ (1 / 2 ^ 540), ← avg_add]
    refine avg_le_avg fun k hk => ?_
    have bad : avg (unif Table) (fun g => if Balanced g then 0 else 1) ≤ 1 / 2 ^ 540 := by
      refine le_trans (le_of_eq ?_) (fewUneven rate)
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun g => by
        by_cases q : Balanced g <;>
          simp only [Set.indicator, Set.mem_setOf_eq, q, if_true, if_false, not_true, not_false_eq_true, mul_zero, mul_one]
    refine le_trans ?_ (add_le_add_right bad _)
    rw [← avg_mul, ← avg_add]
    refine avg_mono fun g => ?_
    split_ifs with hg
    · rw [add_zero]; exact run_le ok (d := (g, k.x)) hg (inv_start snd hk g) rfl _
    · exact le_add_left ((val_le_falls (fun _ => 1) (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => (avg_const _ 1).le) _ _))
end AllLive.Proof.Steps
