import Common.LowBits.Proof.GameAsks
import MoulinHelped.Adaptive.Counted.Witness.Shapes
/-! # The premises are met, and honest tasks are narrow -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 1100
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Met
open Cost.Data (code)
open MoulinHelped.Counted.Witness (sampler samples)
open MoulinHelped.Adaptive.Witness (corrupt_at large_fit)
variable {G : Setup}

/-- Committees of k parties in a row. -/
theorem fit_rows {k : ℕ} (h3 : 3 ≤ k) (hk : k ≤ 128) (hn : k ∣ G.n) (hc : ∀ j, G.committee j = j.val / k) (hp : ∀ j, G.point j = j.val % k + 1)
    (ht : ∀ ρ, (1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ) ∧ G.minBatch ρ ≤ k ∧ G.params ρ = .c32) : G.Fit := by
  have lt (j : ℕ) : j % k < k := Nat.mod_lt _ (by omega)
  refine ⟨fun j => by have := lt j; rw [hp]; omega, fun ρ => ⟨fun a ha b hb (h : a.val < b.val) => ?_, by rw [corrupt_at]; simp, ?_⟩⟩
  · have u := Nat.div_add_mod a k; have := Nat.div_add_mod b k
    have e : a.val / k = b.val / k := by rw [← hc, ← hc, (mem_filter.1 ha).2, (mem_filter.1 hb).2]
    rw [hp, hp]; rw [e] at u; omega
  · refine (G.members ρ).eq_empty_or_nonempty.imp_right fun ⟨j, hj⟩ => ⟨(ht ρ).1, (ht ρ).2.1.trans ?_, (ht ρ).2.2⟩
    obtain ⟨m, hm⟩ := hn
    have hρ : ρ < m := (mem_filter.1 hj).2 ▸ hc j ▸ Nat.div_lt_of_lt_mul (hm ▸ j.2)
    have up (i : Fin k) : k * ρ + i < G.n := by rw [hm]; have := i.2; nlinarith
    refine (card_fin k).ge.trans (card_le_card_of_injOn (fun i => ⟨_, up i⟩) (fun i _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)) fun a _ b _ e => ?_)
    · rw [hc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2]; rfl
    · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
theorem met : Met := ⟨⟨LowBits.someSolver⟩, sampler, fun M hM B hB pre hp => ⟨
  ⟨⟨large_fit, le_rfl, samples, by show 128 + _ + _ + _ + _ + _ + M + B < _; simp only [Adaptive.Witness.large]; omega, fun _ => by positivity,
    fun _ => show 64 < _ by norm_num, hp⟩, large_fit, le_rfl, le_rfl, le_rfl, hM⟩, fun m hm R hR =>
  have fit : (many m R).Fit := fit_rows (k := 128) (by decide) le_rfl (Dvd.intro _ rfl) (fun _ => rfl) (fun _ => rfl) fun _ =>
    ⟨show 1 ≤ 63 ∧ 63 < 64 by decide, show max 64 (2 * 63 + 1) ≤ 128 by decide, rfl⟩
  ⟨⟨fit, le_rfl, samples, by simp only [many]; omega, fun j => by have := j.2; simp only [many] at this ⊢; omega,
    fun _ => show 64 < _ by norm_num, hp⟩, fit, le_rfl, le_rfl, le_rfl, hM⟩⟩⟩
theorem slot : Slot := fun G a x h =>
  ⟨⟨Quantum.Wit.one 2, Quantum.Wit.first 2, fun _ => .layer {0}
      (fun i => .ask (Call.h [i.castLE (by decide)]) fun r => .ret (r 0).val) (.ret a)⟩,
    ⟨Quantum.Wit.mass_first (by norm_num), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, trivial⟩⟩,
    fun c => Nat.not_succ_le_zero 0 ((card_singleton _).ge.trans (c.2 ()).2.1),
    ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, fun _ => ⟨⟨by simp [Call.Tidy], fun _ => ⟨by simp [Call.Tidy], fun _ => trivial⟩⟩,
      le_rfl, fun _ => ⟨le_rfl, fun _ => h⟩⟩⟩, fun c => Nat.not_succ_le_zero 0 c.1⟩

theorem audit_reads : AuditReads := fun G t P i o r rows ht h => by
  have a : t.audits ≤ 32 := by
    have : t.attempts ≤ 32 := by
      rcases t with _ | ⟨_, _, _⟩ | _
      exacts [Nat.zero_le _, ht.2.2.2.2.1, Nat.zero_le _]
    unfold Task.audits; split_ifs <;> omega
  unfold Plan.audit
  congr 1
  funext g
  by_cases hg : g < 40
  · simp only [MoulinMajority.cut]
    rw [filter_congr fun n hn => by rw [h g hg n (by have := mem_range.1 hn; omega)]]
  · simp only [MoulinMajority.cut, if_neg hg]

theorem tasks : Tasks := fun G D x pre hG t ht hk => by
  have home {ρ : ℕ} (h : (G.members ρ).Nonempty) : ρ < 2 ^ 256 := h.elim fun j hj => (mem_filter.1 hj).2 ▸ hG.2.2.2.2.1 j
  have hc := home (ht.2.1.mono ht.1)
  have few := (card_le_card ht.1).trans (card_members hG.1 _)
  have set : (code t.parties).size ≤ 33025 := (list_size' (b := 257) (t.parties.sort (· ≤ ·)) fun j _ =>
    nat_size (j.2.trans_le (by have := hG.2.2.2.1; omega))).trans (by rw [length_sort]; omega)
  have key (k : KeyInfo) (h : k.runNo < 2 ^ 256 ∧ k.keyNo < 2 ^ 256) (h' : k.committee < 2 ^ 256) : (code k).size ≤ 40000 := by
    have := nat_size h.1; have := nat_size h.2; have := nat_size h'; have := vec_size' k.t; have := bytes_size' (List.ofFn k.rho)
    rw [List.length_ofFn] at this
    show (code (k.runNo, k.keyNo, k.committee, (List.ofFn k.rho : Bytes), k.t)).size ≤ _
    simp only [pair_size]; omega
  have small {n : ℕ} (h : n ≤ 128) : (code n).size ≤ 9 := nat_size (k := 8) (by omega)
  rcases t with ρ | ⟨S, k, K, s, w, T⟩ | ⟨S, k, ρ⟩
  · have := nat_size hc; have := small (n := 0) (by decide)
    exact ⟨show (code (0, ρ)).size ≤ _ by simp only [pair_size, Task.committee] at *; omega, trivial⟩
  · obtain ⟨-, -, ⟨-, -, hT⟩, -, hK, -, hs⟩ := ht
    have := key k hk hc; have := small (n := 1) (by decide); have := small (n := K) (by omega)
    simp only [Task.parties] at few set
    have := small (n := s) (by omega); have := small (n := w) (by omega)
    have : (code (T.sort (· ≤ ·))).size ≤ 1281 := (list_size' (b := 9) (T.sort (· ≤ ·)) fun n hn => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 (hT ((mem_sort _).1 hn)); exact small (hG.1.1 j).2).trans (by
      have : #T ≤ #S := (card_le_card hT).trans card_image_le; rw [length_sort]; omega)
    exact ⟨show (code (1, S, k, K, s, w, T.sort (· ≤ ·))).size ≤ _ by simp only [pair_size]; omega, hk.1, hk.2, hc⟩
  · have := key k hk hc; have := small (n := 2) (by decide); have := nat_size (home ht.2.2.2.2.2)
    simp only [Task.parties] at set
    exact ⟨show (code (2, S, k, ρ)).size ≤ _ by simp only [pair_size]; omega, hk.1, hk.2, hc⟩
end MoulinHelped.Adaptive.Counted.Witness
