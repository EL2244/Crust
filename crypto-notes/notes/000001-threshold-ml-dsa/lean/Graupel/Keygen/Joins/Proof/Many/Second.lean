import Graupel.Keygen.Joins.Proof.Many.Watch
import Graupel.Keygen.Joins.Proof.Many.Costs
import Graupel.Keygen.Joins.Proof.Wire.Top
import Graupel.Keygen.Whole.Proof.Unread
/-! # One key generation among many: the first session that stores, and the chance of a second -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Channels (Cp)
open Program (every everyChance)
open Whole.Joins (lacking forge_lacking)
open Graupel.Proof.Whole (costs_map costs_then costs_ite costs_via costs_serve costs_of_calls)
open scoped ENNReal
namespace Many
open _root_.Graupel.Keygen.Links.Many
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {Q g : ℕ}

/-! ## The calls of the second reduction -/
section
variable {b c k : ℕ}
theorem rate_watching (l : 128 * b ≤ k) (l' : c ≤ k) (x u) : Costs (Proof.Whole.sided (rate 0 b c) 0) (watching T N C loads F Q g x u)
    (b * (among' isHash x).toNat + k * (among' isMessage x).toNat) := by
  have pass (x : Call Λ F) : rate 0 b c (.inl (resent (N := N) (C := C) x)) ≤ b * (isHash (.inl x)).toNat + k * (isMessage (.inl x)).toNat := by
    have : rate 0 b c (.inl (resent (N := N) (C := C) x)) = b * (isHash (.inl x)).toNat + c * (isMessage (.inl x)).toNat := by
      rcases x with x | z | x | y <;> simp [rate, resent, isOracle, isHash, isMessage]
    rw [this]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ l') _
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  · refine costs_then (rate_outside _) ?_
    rcases z with z | z <;> simp [among', Links.Many.low, isOracle, isHash, isMessage]
  · trivial
  · simp only [watching]
    split_ifs with f
    swap; · trivial
    split
    · exact costs_map (costs_via rate_outside (costs_map ((low_answer (a := 0) (b := b) (k := k) (by omega) x f _).mono (by simp [rate, among']))))
    · exact ⟨pass _, fun _ => trivial⟩
    · trivial
  · refine costs_then (costs_via rate_outside (costs_via (w := fun _ => 0) (fun _ => ?_) (weighs_free _))) (Nat.zero_le _)
    exact ⟨by simp [Links.Many.low], fun _ => trivial⟩
  · refine costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨?_, fun _ => trivial⟩) fun _ _ => trivial)
    simpa [Proof.Whole.sided, rate, among', isOracle, isHash, isMessage] using l'
theorem rate_second (l : 128 * b ≤ k) (l' : c ≤ k) {A : (many Λ T N C loads F Q).Adversary} {q M : ℕ}
    (h' : Law.Calls (among' isHash) (A ()) q) (h'' : Law.Calls (among' isMessage) (A ()) M) :
    Costs (rate 0 b c) (second g A ()) (b * q + k * M) := by
  refine costs_map (costs_serve (w := Proof.Whole.sided (rate 0 b c) 0) (fun x t => ?_) (costs_map (costs_serve (rate_watching l l')
    (costs_plus (costs_of_calls h' fun _ => le_rfl) (costs_of_calls h'' fun _ => le_rfl)) _)) _)
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
end

/-! ## The whole run -/
variable (A : (many Λ T N C loads F Q).Adversary)
variable (g) in
def runWatched := lawWith (under (single T N C loads (lacking N C F)) (watching T N C loads F Q g)) (A ())
  (((default, none, F.init), []), fun _ => none, (false, join (.first Λ) False), fun _ => none)
variable (g) in
theorem run_near : Cp (fun r r' => Closed N C g r.2.1 ∨ Won r'.2.2.2.1 ∨ r.1 = r'.1 ∧ Near g r.2 r'.2) (runLeft A) (runWatched g A) := by
  refine run_either (Bad := fun u : Left Λ F => Closed N C g u.1) (Won := fun u : Watched Λ T N C loads F => Won u.2.2.1)
    (fun x u h r hr => ?_) (fun x u h r hr => ?_) (fun x a b h => Coupled.map ?_) _
    ⟨rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩, fun c => (c rfl).elim, nofun, fun ⟨_, c⟩ => absurd c (show 21 ≠ 32 by decide),
      fun _ c => (c rfl).elim, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact only_support (closed_stays x u.1 h) _ y hy
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_inv (Inv := fun u : Own Λ × (Bool × St Λ T N C loads (lacking N C F)) × Whole Λ => Won u.2.1) won_single _ h y hy
  · rcases x with (z | n | ⟨n, x⟩ | x) | σ
    exacts [turn_pub z h, turn_name n h, turn_within n x h, turn_later x h, turn_enter σ h]
theorem second_eq : (wire Λ T N C loads (lacking N C F)).chance N C (second g A) =
    (mean (runWatched g A) fun r => Links.Many.worth Links.Many.laws ((wire Λ T N C loads (lacking N C F)).last r.1 r.2.2.2.1.2) r.2.2.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans
    ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))))))))
theorem early_le {q M : ℕ} (l : T ≤ N) (l' : N ≤ 128) (few : #C < T) (h : Law.Calls (among' isHash) (A ()) q)
    (h' : Law.Calls (among' isMessage) (A ()) M) :
    mean (runLeft A) (fun r => ind (Hasty N C g r.2.1)) ≤ .ofReal (guesses (q + 128 * M) M) := by
  have bound := onRandom_of (A := second g A) (q := q + 128 * M) (M := M)
    (by simpa using (rate_second (b := 1) (c := 0) (k := 128) le_rfl (Nat.zero_le _) h h').calls fun _ => by simp [rate])
    (by simpa using (rate_second (b := 0) (c := 1) (k := 1) (Nat.zero_le _) le_rfl h h').calls fun _ => by simp [rate]) l l'
  rw [forge_lacking ⟨l, l', few⟩, zero_add, second_eq] at bound
  refine le_trans ?_ ((ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun r => mean_ind_le_one ..))).ge.trans (ENNReal.ofReal_le_ofReal bound))
  refine (run_near g A _ _ (fun _ => ind_le_one _) fun r r' u => ?_).trans_eq (by rw [one_mul, add_zero])
  by_cases e : Hasty N C g r.2.1
  swap; · exact (ind_neg e).le.trans zero_le
  obtain ⟨z, hz, is, done, i, hi, no⟩ := e
  rcases u with ⟨n, is', all⟩ | ⟨-, d, k⟩ | ⟨-, u⟩
  · exact (no (all z hz (Option.some.inj (is.symm.trans is')) i hi)).elim
  · exact (ind_le_one _).trans ((mean_pure _ fun a : Prop × Whole Λ => ind a.1).trans (ind_pos (And.intro d k))).ge
  · rw [u.list] at hz is
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    rw [List.map_map] at is
    rw [(u.which z' hz').2 is] at done
    exact (u.idle done).elim
theorem twice_early (l : T ≤ N) (l' : N ≤ 128) (few : #C < T) {u : All Λ F} (s : Small Q u) (h : Twice N C u.2) : ∃ g < Q, Hasty N C g u := by
  obtain ⟨y, hy, z, hz, -, a, b, no⟩ := h
  have i := Unread.lead_mem (⟨l, l', few⟩ : Fit T N C)
  have pick (y) (hy : y ∈ u.2) (a : Done y.2) (c : ¬ Gone (y.2.1.1 (lead N C))) : ∃ g < Q, Hasty N C g u := by
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hy
    exact ⟨g, (List.getElem?_eq_some_iff.1 hg).1.trans_le s.1, y, hy, by rw [List.getElem?_map, hg]; rfl, a, _, i, c⟩
  by_cases c : Gone (y.2.1.1 (lead N C))
  exacts [pick z hz b fun d => no _ i ⟨c.1, d.1⟩, pick y hy a c]
end Many
open Joins.Many Links.Many in
theorem guess : Guess := fun Λ T N C loads α F Q A q M l l' few h h' => by
  have fin (g : ℕ) := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one (runRight g A)
    fun r => (mean_ind_le_one .. : Links.Many.worth Links.Many.laws ((wire Λ T N C loads F).last r.1 r.2.2.2.1.2) r.2.2.2.2 ≤ 1))
  have pos : 0 ≤ guesses (q + 128 * M) M := by unfold guesses; positivity
  have split : mean (runLeft A) (fun r => Links.Many.worth Links.Many.laws ((many Λ T N C loads F Q).last r.1 r.2.1) r.2.2) ≤
      mean (runLeft A) (fun r => Links.Many.worth Links.Many.laws (firstLast r.1 r.2.1) r.2.2) + ∑ g ∈ range Q, mean (runLeft A) fun r => ind (Hasty N C g r.2.1) := by
    rw [← mean_sum, ← mean_add]
    refine mean_mono _ fun r hr => (mean_lawWith_map ..).trans_le ?_
    by_cases c : Twice N C r.2.1.2
    · obtain ⟨g, lt, e⟩ := twice_early l l' few (run_small A r hr) c
      exact (mean_le_one _ fun _ => ind_le_one _).trans (le_add_left ((ind_pos e).ge.trans
        (single_le_sum (f := fun g => ind (Hasty N C g r.2.1)) (fun _ _ => zero_le) (mem_range.2 lt))))
    · exact le_add_right ((mean_mono _ fun _ _ => ind_mono fun w => w.resolve_right c).trans
        (le_of_eq_of_le (by rfl) (mean_lawWith_map ..).ge))
  simp only [Joins.Many.left_eq, Joins.Many.right_eq]
  refine ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg pos) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg pos]
  refine split.trans ((add_le_add (first_le A) (sum_le_sum fun g _ => early_le A l l' few h h')).trans_eq ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun g _ => by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg pos, ENNReal.ofReal_toReal (fin g)]
end Graupel.Keygen.Links.Joins
