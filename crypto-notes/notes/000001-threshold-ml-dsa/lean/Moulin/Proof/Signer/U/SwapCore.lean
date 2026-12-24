import Moulin.Proof.Chain.GateAll
import Moulin.Proof.Signer.U.Plan
import Moulin.Proof.Signer.U.SwapBase
open Common.Hop Shared.Games.Lifted
noncomputable section
namespace Moulin.Proof.Firm
namespace Swap
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Common.Hop (val)
open Shared.Gauss.Numbers (coin)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out) (s : Pair) (A : Mat)

def filling (κ : Row → Kernel) (j : State × Picks) : PMF (State × Picks) := match j.1.named with
  | some n => (fillT (κ n.1.row) j.1.tries).map fun t => ({ j.1 with tries := t }, j.2)
  | none => PMF.pure j
theorem fill_named (κ A T n t set l) (G : State × Picks → ℝ≥0∞) : mean (filling κ (⟨A, T, some n, t, set⟩, l)) G =
    mean (fillT (κ n.1.row) t) fun u => G (⟨A, T, some n, u, set⟩, l) := mean_map _ _ _
theorem fill_unnamed (κ A T t set l) (G : State × Picks → ℝ≥0∞) : mean (filling κ (⟨A, T, none, t, set⟩, l)) G =
    G (⟨A, T, none, t, set⟩, l) := mean_pure _ _
theorem fill_empty (κ A T n set l) (G : State × Picks → ℝ≥0∞) : mean (filling κ (⟨A, T, some n, ⟨[], []⟩, set⟩, l)) G =
    G (⟨A, T, some n, ⟨[], []⟩, set⟩, l) := by simp only [fill_named, fillT, fillL, mean_map, mean_pure]
def Sound (j : State × Picks) : Prop :=
  (j.1.named = none → j.1.tries = ⟨[], []⟩) ∧ (keys j.1.tries.blocks).Nodup ∧ j.1.A = A ∧ j.1.T = image A s
def Lost (σ : State × Picks) : Prop := ∃ n, σ.1.named = some n ∧ ¬ Good n.1 σ.1.A
def leftEnd (o : Claim) (σ : State × Picks) : ℝ≥0∞ := fixed g ((· && decide (Guard true (s, σ.1))) <$> pleaded o σ) true
theorem stays (code) (x σ) (d : Lost σ) : ∀ r ∈ (lawOf code g x σ).support, Lost r.2 := by
  obtain ⟨⟨A, T, _, t, set⟩, l⟩ := σ
  obtain ⟨n, rfl, bad⟩ := d
  intro r hr
  cases x with
  | f y => rw [law_f] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | opens cls rho => rw [law_named] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | use u => rw [law_use] at hr; obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨n, rfl, bad⟩
theorem unguarded (o σ) (h : ¬ Guard true (s, σ.1)) : leftEnd g s o σ = 0 := by
  rw [leftEnd, decide_eq_false h, fixed_map', PMF.apply_eq_zero_iff]
  intro h
  obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp at hb
theorem flip_one : ENNReal.ofReal (500 / 131) * .ofReal (131 / 500) = 1 := by
  rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
theorem last_le (o T n t set l) (k : (keys t.blocks).Nodup) :
    mean (fillT stripped t) (fun u => leftEnd g s o (⟨A, T, some n, u, set⟩, l)) ≤ mean (fillT (ahead n.1.row s A) t) fun u =>
      .ofReal (500 / 131) * fixed g (judged o (⟨A, T, some n, u, set⟩, l)) true := by
  by_cases pass : Passes n.1.row s
  swap; · exact (mean_le _ fun u _ => (unguarded g s o _ fun h => pass (h n rfl).1).le).trans zero_le
  obtain ⟨bb, Smax, cap, ρ0, -, -, -, -, -, -, gate⟩ := gates n.1 s pass
  have low (gv) : rate n.1.row gv ≤ 369 / 500 := gate.g_le 0 (gv, 0)
  obtain ⟨x, hx⟩ := both_pure g set ⟨n.2, A, high T⟩ o
  have R (u) : fixed g (judged o (⟨A, T, some n, u, set⟩, l)) = if ∃ y ∈ x, New u l y.1 then
      PMF.pure (decide (∃ y ∈ x, ¬ Hidden u l y.1)) else if (∃ y ∈ x, y.2) ∨ ∃ z ∈ o.2, Finds A T z then coin (131 / 500)
      else PMF.pure false := by
    simp only [judged, Option.elim, State.pk, fixed_bind', hx, PMF.pure_bind]
    split_ifs
    exacts [rfl, fixed_sample' .., rfl]
  by_cases E : (∃ y ∈ x, New t l y.1 ∨ y.2) ∨ ∃ z ∈ o.2, Finds A T z
  · refine (mean_le _ fun u _ => PMF.coe_le_one ..).trans ?_
    rw [mean_mul, ← flip_one]
    refine mul_le_mul_right ?_ _
    by_cases N : ∃ y ∈ x, New t l y.1
    · obtain ⟨y, hy, new⟩ := N
      refine (unhidden A l low s k new).trans (mean_mono _ fun u hu => ?_)
      rw [R, if_pos (show ∃ y ∈ x, New u l y.1 from ⟨y, hy, (fill_staged (keeps_ahead _ s A) hu).new l new⟩)]
      split_ifs with h
      · exact zero_le
      · rw [decide_eq_true (show ∃ y ∈ x, ¬ Hidden u l y.1 from ⟨y, hy, h⟩), PMF.pure_apply_self]
    · refine (mean_const _ _).ge.trans (mean_mono _ fun u hu => ?_)
      rw [R, if_neg fun ⟨y, hy, new⟩ => N ⟨y, hy, (fill_staged (keeps_ahead _ s A) hu).symm.new l new⟩,
        if_pos (E.imp_left fun ⟨y, hy, h⟩ => ⟨y, hy, h.resolve_left fun new => N ⟨y, hy, new⟩⟩), coin_true]
  · refine (mean_le _ fun u hu => le_of_eq ?_).trans zero_le
    have no : decide ((∃ y ∈ x, New u l y.1 ∨ y.2) ∨ ∃ z ∈ o.2, Finds A T z) = false := decide_eq_false fun h => E
      (h.imp_left fun ⟨y, hy, h⟩ => ⟨y, hy, h.imp_left ((fill_staged keeps_stripped hu).symm.new l)⟩)
    simp only [leftEnd, pleaded, Option.elim, State.pk, fixed_map', fixed_bind', hx, PMF.pure_bind, fixed_pure', no]
    exact (congrArg (fun p : PMF Bool => p true) (PMF.pure_map _ false)).trans (PMF.pure_apply_of_ne false true (by simp))
theorem run_le (p : Prog Ask Ask.Reply Claim) :
    val (lawOf (code C .set s) g) (leftEnd g s) p (State.start A (image A s), []) ≤ swapWeight C 0 0 *
      val (lawOf (early C) g) (fun o σ => .ofReal (500 / 131) * fixed g (judged o σ) true) p (State.start A (image A s), []) := by
  have := val_fill (h := lawOf (code C .set s) g) (h' := lawOf (early C) g) (fin := leftEnd g s)
    (fin' := fun o σ => .ofReal (500 / 131) * fixed g (judged o σ) true) (filling fun _ => stripped)
    (filling fun r => ahead r s A) (fun j => swapWeight C j.1.tries.blocks.length j.1.tries.mus.length) (Sound s A) Lost
    (stays g _) (fun o σ ⟨n, e, bad⟩ => unguarded g s o σ fun h => bad ((h n e).2 rfl)) ?_ ?_ p
    (State.start A (image A s), []) ⟨fun _ => rfl, List.nodup_nil, rfl, rfl⟩
  · rwa [State.start, fill_unnamed, fill_unnamed] at this
  · rintro o ⟨⟨A, T, _ | n, t, set⟩, l⟩ ⟨-, k, rfl, -⟩
    · rw [fill_unnamed]; exact (PMF.pure_apply_of_ne false true (by simp)).trans_le zero_le
    · rw [fill_named, fill_named]
      exact (last_le g s A o T n t set l k).trans (le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)))
  rintro x F F' dead H ⟨⟨A, T, n, t, set⟩, l⟩ ⟨empty, k, rfl, (rfl : T = image A s)⟩
  cases x with
  | f y =>
    have := H (rd g set y) (⟨A, image A s, n, t, set⟩, l) ⟨empty, k, rfl, rfl⟩
    cases n <;> simpa only [fill_named, fill_unnamed, law_f, mean_pure] using this
  | opens cls rho =>
    rcases n with _ | n
    · obtain rfl := empty rfl
      have := H (some (image A s)) (⟨A, image A s, some (cls, rho), ⟨[], []⟩, set⟩, l) ⟨nofun, k, rfl, rfl⟩
      simpa only [fill_empty, fill_unnamed, law_opens, mean_pure] using this
    · have := H none (⟨A, image A s, some n, t, set⟩, l) ⟨nofun, k, rfl, rfl⟩
      simpa only [fill_named, law_named, mean_pure] using this
  | use u =>
    rcases n with _ | n
    · have := H none (⟨A, image A s, none, t, set⟩, l) ⟨empty, k, rfl, rfl⟩
      simpa only [fill_unnamed, law_unnamed, mean_pure] using this
    simp only [fill_named, law_use, mean_map]
    by_cases G : Good n.1 A
    · refine ahead_step C g n.1 n.2 A s u G
        (fun o => F (o.1, ⟨A, image A s, some n, o.2.1, o.2.2⟩, noted (.use u) o.1 ⟨A, image A s, some n, o.2.1, o.2.2⟩ l))
        (fun o => F' (o.1, ⟨A, image A s, some n, o.2.1, o.2.2⟩, noted (.use u) o.1 ⟨A, image A s, some n, o.2.1, o.2.2⟩ l))
        (fun v t set k => ?_) t set k
      have := H v (⟨A, image A s, some n, t, set⟩, noted (.use u) v ⟨A, image A s, some n, t, set⟩ l) ⟨nofun, k, rfl, rfl⟩
      rw [fill_named, fill_named] at this
      refine le_of_eq_of_le (mean_congr _ fun a ha => ?_) (this.trans_eq (congrArg _ (mean_congr _ fun a ha => ?_)))
      · rw [← noted_congr A _ set l (fill_staged keeps_stripped ha)]
      · rw [← noted_congr A _ set l (fill_staged (keeps_ahead _ s A) ha)]
    · refine le_trans (mean_le _ fun _ _ => mean_le _ fun o _ => ?_) zero_le
      exact (dead (o.1, ⟨A, image A s, some n, o.2.1, o.2.2⟩, _) ⟨n, rfl, G⟩).le
theorem drop_key (p : Prog Ask Ask.Reply Claim) (σ : State × Picks) :
    val (fun x s => fixed g (listing (host C .set) (fun x v σ => noted x v σ.2) x s))
      (fun o s => (fixed g (pleaded o (s.1.2, s.2))).map (· && decide (Guard true s.1)) true) p ((s, σ.1), σ.2) ≤
      val (lawOf (code C .set s) g) (leftEnd g s) p σ := by
  refine val_le_rel (fun a b => a = ((s, b.1), b.2)) ?_ ?_ p _ _ rfl
  · rintro o _ b rfl; rw [leftEnd, fixed_map']
  · rintro x _ b F F' rfl h
    simp only [lawOf, listing, host, fixed_map', avg_eq_mean, mean_map]
    exact mean_mono _ fun y _ => h _ _ _ rfl
end Swap
open Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither Moulin.Proof.Firm.Swap in
theorem swaps (T : Tools) : Swaps := fun C B => by
  have p : 0 ≤ swapped ^ C.opens := pow_nonneg (zero_le_one.trans one_le_swapped) _
  rw [← mul_assoc]
  refine on_scaled T B (by positivity) fun g => ?_
  simp only [start, fixed_map', fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure', ← mean_mul]
  refine mean_mono _ fun A _ => mean_mono _ fun s _ => ?_
  refine (drop_key C g s (B A) (State.start A (image A s), [])).trans ((Firm.Swap.run_le C g s A (B A)).trans (le_of_eq ?_))
  rw [val_mul, ← mul_assoc, ENNReal.ofReal_mul p, ENNReal.ofReal_pow (zero_le_one.trans one_le_swapped)]; rfl
end Moulin.Proof.Firm
