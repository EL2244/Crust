import Graupel.Keygen.Quantum.Joins.Proof.Many.Watcher
import Graupel.Keygen.Quantum.Proof.Early.Tools
/-! # One key generation among many: the first session that stores, and the chance of a second -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Links (Tools)
open Links.Joins (Among among' wire atRun Twice)
open Links.Joins.Many
open Whole.Joins (lacking forge_lacking)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {O α : Type} {RO : O → Type} {F : Later O RO Λ.Hist α}
  {ρ : Routing O RO} {Q g q d h M : ℕ}

theorem second_le (hops : Hops) (sims : Simulates) (answers : Answers F ρ) (l : T ≤ N) (l' : N ≤ 128) (few : #C < T)
    {A : (Links.Joins.many Λ T N C loads (F.over ρ) Q).Adversary} (u : Acts shared q d h A) (s : Law.Calls moves (A ()) M) :
    (wire Λ T N C loads (lacking N C (F.over ρ))).chance N C (second g A) ≤
      (√(Late.extra q d (h + 131 * M) M) + Late.root q d (h + 131 * M) M) ^ 2 := by
  obtain ⟨k, hk⟩ := Acts.finite (R := Tamper.Named (Among.Ans Λ (F.over ρ)) Names) u
  have hash : Law.Calls (among' Links.Joins.isHash) (A ()) (k + M) := Early.calls_or (by
    rintro (((_ | _) | _ | _ | _) | _) e <;> first | exact .inl rfl | exact .inr rfl | cases e) (hk ()) s
  have sent : Law.Calls (among' Links.Joins.isMessage) (A ()) (0 + M) := Early.calls_or (o := fun _ => false) (by
    rintro (((_ | _) | _ | _ | x) | _) e <;> first | exact .inr rfl | cases e | skip
    exact .inr (by simpa [among', moves, Links.Joins.isMessage, Links.Joins.isOracle, Links.Joins.isHash] using e)) (calls_none _) s
  have told : Law.Calls orders (second g A ()) M := by
    simpa using (rate_second (g := g) (b := 0) (c := 1) (k := 1) (Nat.zero_le _) le_rfl hash sent).calls (c := orders) fun x => by
      rcases x with (_ | _ | _ | _) | _ <;> first | exact Nat.zero_le _ | exact le_rfl
  have near := hops Λ T N C loads α _ (second g A) q d _ (h + 131 * M) M l l' (Second.acts_second answers u s told) told (by omega)
  have zero := sims Λ T N C loads α _ (second g A) l l'
  rw [forge_lacking ⟨l, l', few⟩, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at zero
  rw [zero, ENNReal.toReal_zero, Common.Near, zero_add] at near
  exact (Real.sq_sqrt (Env.pr_nonneg ..)).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) near 2)
theorem hasty_le {F : After Λ.Hist α} (A : (Links.Joins.many Λ T N C loads F Q).Adversary) :
    mean (runLeft A) (fun r => ind (Hasty N C g r.2.1)) ≤ .ofReal ((wire Λ T N C loads (lacking N C F)).chance N C (second g A)) := by
  rw [second_eq]
  refine le_trans ?_ (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun r => mean_ind_le_one ..))).ge
  refine (run_near g A _ _ (fun _ => ind_le_one _) fun r r' u => ?_).trans_eq (by rw [one_mul, add_zero])
  by_cases e : Hasty N C g r.2.1
  swap; · exact (ind_neg e).le.trans zero_le
  obtain ⟨z, hz, is, done, i, hi, no⟩ := e
  rcases u with ⟨n, is', all⟩ | ⟨-, d, k⟩ | ⟨-, u⟩
  · exact (no (all z hz (Option.some.inj (is.symm.trans is')) i hi)).elim
  · exact (ind_le_one _).trans ((mean_pure _ fun a : Prop × Links.Many.Whole Λ => ind a.1).trans (ind_pos (And.intro d k))).ge
  · rw [u.list] at hz is
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    rw [List.map_map] at is
    rw [(u.which z' hz').2 is] at done
    exact (u.idle done).elim
/-- The guess, with the chances of the second reduction in place of their bound. -/
theorem guess {F : After Λ.Hist α} (A : (Links.Joins.many Λ T N C loads F Q).Adversary) (l : T ≤ N) (l' : N ≤ 128) (few : #C < T) :
    Program.everyChance (Links.Joins.many Λ T N C loads F Q) N C A ≤ ∑ g ∈ range Q, ((wire Λ T N C loads F).chance N C (atRun g A) +
      (wire Λ T N C loads (lacking N C F)).chance N C (second g A)) := by
  have fin (g : ℕ) := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one (runRight g A)
    fun r => (mean_ind_le_one .. : Links.Many.worth Links.Many.laws ((wire Λ T N C loads F).last r.1 r.2.2.2.1.2) r.2.2.2.2 ≤ 1))
  have pos (g : ℕ) : 0 ≤ (wire Λ T N C loads (lacking N C F)).chance N C (second g A) := Env.pr_nonneg ..
  have split : mean (runLeft A) (fun r => Links.Many.worth Links.Many.laws ((Links.Joins.many Λ T N C loads F Q).last r.1 r.2.1) r.2.2) ≤
      mean (runLeft A) (fun r => Links.Many.worth Links.Many.laws (firstLast r.1 r.2.1) r.2.2) +
        ∑ g ∈ range Q, mean (runLeft A) fun r => ind (Hasty N C g r.2.1) := by
    rw [← mean_sum, ← mean_add]
    refine mean_mono _ fun r hr => (mean_lawWith_map ..).trans_le ?_
    by_cases c : Twice N C r.2.1.2
    · obtain ⟨g, lt, e⟩ := twice_early l l' few (run_small A r hr) c
      exact (mean_le_one _ fun _ => ind_le_one _).trans (le_add_left ((ind_pos e).ge.trans
        (single_le_sum (f := fun g => ind (Hasty N C g r.2.1)) (fun _ _ => zero_le) (mem_range.2 lt))))
    · exact le_add_right (le_trans (by exact mean_mono _ fun _ _ => ind_mono fun w => w.resolve_right c) (mean_lawWith_map ..).ge)
  simp only [left_eq, right_eq]
  refine ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun g _ => add_nonneg ENNReal.toReal_nonneg (pos g)) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun g _ => add_nonneg ENNReal.toReal_nonneg (pos g)]
  refine split.trans ((add_le_add (first_le A) (sum_le_sum fun g _ => hasty_le A)).trans_eq ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun g _ => by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (pos g), ENNReal.ofReal_toReal (fin g)]
theorem many (hops : Hops) (sims : Simulates) (one : OnRandom) : Many := fun Λ T N C loads O α RO F ρ answers Q A q d h M l l' few u s => by
  refine (guess A l l' few).trans (sum_le_sum fun g _ => add_le_add ?_ (second_le hops sims answers l l' few u s))
  obtain ⟨u₁, s₁⟩ := acts_atRun (g := g) u s
  exact (Real.sq_sqrt (Env.pr_nonneg ..)).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (one Λ T N C loads O α RO F ρ answers _ q d _ M l l' u₁ s₁) 2)
end Graupel.Keygen.Quantum.Joins
