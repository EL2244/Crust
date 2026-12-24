import MoulinHelped.Sealed.Witness
import MoulinHelped.Sealed.Witness.Drive
import MoulinHelped.Witness.Fast.ReadyDuoC
/-! # The premises can be met -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop MoulinHelped.Witness Shared.Games Moulin.Proof
open MoulinHelped.Fast.Witness (duoC duoC_ok duoC_on0 duoC_duo duoC_tb_ok sizeD)
open MoulinHelped.Sessions (types holding mine drive drive_calls opensRun startsBatch Room share)
variable {G : Setup}
set_option exponentiation.threshold 600

/-- A code of length 0. The premises read no code. -/
def mute (G : Setup) : Wire G := ⟨fun _ _ _ => 0, fun _ _ _ _ => Fin.elim0, fun _ _ _ => by norm_num⟩
/-- A set-up that ends with the key 0 at 2 of 3, beside one corrupt party. -/
theorem met_zero : ∃ (D : Form duoC Unit) (o : (z : Oracle duoC) → Oracle.Ans duoC z), Fits D 1024 1024 3 (2 ^ 128) 1 ∧ (∀ z, o (.inl z) = Chain.table z) ∧
    ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1, key.t = 0 ∧ key.committee = 0 ∧
      let w : Log (layered D) := ⟨y.1, duoC.corrupt.toList.map .corrupt⟩; let h := holding duoC Unit D.level y.1.1 key
      (∀ strict, (model D).Protects w strict h) ∧ (∀ strict new, ¬ (model D).Agreed w strict h new) ∧ (∀ P, (∀ c, ¬ P c) → ¬ (model D).Enough w h P) ∧
      ∀ j ∈ duoC.members key.committee \ duoC.corrupt, Admits j (y.2.1 j).1.1 (.batch (duoC.members key.committee) key sizeD) := by
  obtain ⟨key, xs, z, -, home, t0, len, no, st, m, all, -⟩ := Sessions.keys duoC_duo (by decide) ⟨⟨1, by decide⟩, by decide⟩
  let g : Oracles := Chain.table
  let D : Form duoC Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 2, mute duoC⟩
  let o : (z : Oracle duoC) → Oracle.Ans duoC z := fun | .inl z => g z | .inr x => x.law.support_nonempty.some
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key)
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := all ⟨1, by decide⟩ (by decide)
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp⟩, rfl⟩
  have calls (c : Move duoC → Bool) : Law.Calls c D.driver 1024 :=
    Law.calls_map.2 (Law.calls_mono (drive_calls c xs) (List.countP_le_length.trans len))
  refine ⟨D, o, ⟨duoC_ok, ⟨Law.calls_map.2 (no ▸ drive_calls startsBatch xs), calls _, calls _,
      Law.calls_map.2 (Law.calls_mono (n := xs.countP opensRun) (by convert drive_calls opensRun xs using 2; rename_i x; cases x <;> rfl) st),
      by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, duoC]⟩, fun _ => rfl,
    ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()), ?_, key, mk, t0, home, ?_⟩
  · show _ ∈ (fixed o (_ >>= _)).support
    rw [fixed_bind, Sessions.fixed_through _ g o fun _ => rfl, Sessions.serve_mapped, fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  intro w h
  have T2 : h.com.T = 2 := rfl
  have bad (c) (u : ¬ (model D).Honest w h c) : c ∈ duoC.corrupt := by
    by_contra n
    exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [w, Threshold.Log.Corrupt] using v)⟩
  have idle {i run x} (u : w.Started i run x) : False := by obtain ⟨_, _, m⟩ := u; simp [w] at m
  have few (P) (no : ∀ c, ¬ P c) (a : (model D).Enough w h P) : False :=
    absurd (T2.symm.trans_le (le_trans a (card_le_card (t := duoC.corrupt) fun c m => (mem_filter.1 m).2.elim (fun u => (no c u).elim) (bad c)))) (by decide)
  have stays (strict new) (a : (model D).Agreed w strict h new) : False := by
    obtain ⟨aux, a⟩ := a
    cases strict
    · obtain ⟨c, -, i, -, run, u⟩ := a; exact idle u
    · exact few _ (fun c ⟨i, _, run, u⟩ => idle u) a
  refine ⟨fun strict => ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h' v => ?_⟩, stays, few, fun j hj => ?_⟩
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    rw [show y.2.1 = key from of_decide_eq_true (List.mem_filter.1 my).2]
    exact ⟨rfl, Nat.le_add_right ..⟩
  · obtain rfl : h' = h := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays _ _ a).elim
    exact ⟨(card_le_card (t := duoC.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T2]; decide),
      (card_le_card (t := duoC.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T2]; decide)⟩
  · obtain ⟨v, u⟩ := all j (mem_sdiff.1 hj).2
    refine ⟨by have := duoC_tb_ok key home; rwa [← home] at this, rfl, (mem_sdiff.1 hj).1, ?_⟩
    simp only [share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp⟩, if_pos rfl⟩, by simp⟩
theorem met : Met := by
  obtain ⟨D, o, f, -, y, my, key, mk, -, home, prot, -, -, adm⟩ := met_zero
  exact ⟨duoC, D, _, _, _, o, f, y, my, key, mk, prot true, by rw [home]; decide, by rw [home]; rfl, by rw [home, duoC_on0, univ_inter]; rfl, sizeD, adm⟩

/-- One committee of 128 parties with large caps. -/
def large : Setup := ⟨128, 2 ^ 63, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem large_ok : large.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., j.2⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  by_cases h : ρ = 0
  · have : large.members ρ = univ := by subst h; ext j; simp [Setup.members, large]
    exact .inr ⟨⟨le_rfl, (by decide : 1 < 3)⟩, by rw [this, card_univ, Fintype.card_fin]; exact (by decide : 3 ≤ 128), rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
theorem roomy : Roomy := by
  refine ⟨large, ⟨.ret ((), fun _ => false), fun _ _ => 3, mute large⟩, rfl, rfl, ⟨large_ok, ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, large]⟩, ?_, ?_⟩
  · unfold addedTerm own secrets
    dsimp only [Gains.counted, large]
    norm_num
  · norm_num [loss, large]
theorem runsCost : RunsCost := fun G V D n₀ M₀ S₀ n M adv h hn ha => by
  have h0 := h.2.1.2.2.2.2.1
  rw [min_eq_right hn] at h0
  have h1 : (128 * M : ℝ) ≤ G.maxRuns := by exact_mod_cast (by omega : 128 * M ≤ G.maxRuns)
  have h2 : (0 : ℝ) ≤ ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) :=
    sum_nonneg fun κ _ => by have := Real.rpow_nonneg (ha κ) (511 / 512 : ℝ); positivity
  have h3 : (0 : ℝ) ≤ G.maxRuns / 2 ^ 329 := by positivity
  have h4 : (M / 2 ^ 162 : ℝ) ≤ G.maxRuns / 2 ^ 169 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold loss; linarith
theorem roomyQuantum : RoomyQuantum := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  refine ⟨large, ⟨.ret ((), fun _ => false), fun _ _ => 3, mute large⟩, rfl, ⟨large_ok, ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, large]⟩, ?_, ?_⟩
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, large]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num)) (root (k := 99) ?_ |>.trans_eq' rfl))
      (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  · have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (own large (2 ^ 56)) (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + own large (2 ^ 56)) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + own large (2 ^ 56)) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, large]
    norm_num
end MoulinHelped.Sealed
