import MoulinMajority.Sealed.Witness
import MoulinMajority.Sealed.Witness.Short
/-! # The premises can be met -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Witness Shared.Games Moulin.Proof
open MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (types holding mine drive drive_calls isStart startsBatch Room share)
variable {G : Setup}
set_option exponentiation.threshold 600

/-- A code of length 0. The premises read no code. -/
def mute (G : Setup) : Wire G := ⟨fun _ _ _ => 0, fun _ _ _ _ => Fin.elim0, fun _ _ _ => by norm_num⟩
theorem met : Met := by
  obtain ⟨g, key, xs, z, home, len, no, st, m, all⟩ := Short.keys
  let D : Form quad Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 3, mute quad⟩
  let o : (z : Oracle quad) → Oracle.Ans quad z := fun | .inl z => g z | .inr x => x.law.support_nonempty.some
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key)
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := all ⟨1, by decide⟩ (by rw [quad_on0]; decide)
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp⟩, rfl⟩
  have calls (c : Move quad → Bool) : Law.Calls c D.driver 108 :=
    Law.calls_map.2 (Law.calls_mono (drive_calls c xs) (List.countP_le_length.trans len))
  refine ⟨quad, D, 108, 108, 3, o, ⟨quad_ok, ⟨Law.calls_map.2 (no ▸ drive_calls startsBatch xs), calls _, calls _,
      Law.calls_map.2 (Law.calls_mono (n := xs.countP isStart) (by convert drive_calls isStart xs using 2; rename_i x; cases x <;> rfl) st),
      by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, quad]⟩,
    ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()), ?_, key, mk, ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h u => ?_⟩,
    by rw [home]; decide, by rw [home, quad_on0, univ_inter]; rfl, fun j hj => ?_⟩
  · show _ ∈ (fixed o (_ >>= _)).support
    rw [fixed_bind, fixed_via _ g o fun _ => rfl, Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    rw [show y.2.1 = key from of_decide_eq_true (List.mem_filter.1 my).2]
    exact ⟨rfl, Nat.le_add_right ..⟩
  · have T3 : (holding quad Unit D.level (kept.map (·.2.1)) key).com.T = 3 := rfl
    have bad (c) (u : ¬ (model D).Honest ⟨(kept.map (·.2.1), ()), quad.corrupt.toList.map .corrupt⟩ (holding quad Unit D.level (kept.map (·.2.1)) key) c) :
        c ∈ quad.corrupt := by
      by_contra n
      exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [Threshold.Log.Corrupt] using v)⟩
    obtain rfl : h = holding _ Unit D.level (kept.map (·.2.1)) key := by
      induction u with
      | first => rfl
      | next _ a ih =>
        subst ih
        obtain ⟨aux, a⟩ := a
        refine absurd (T3.symm.trans_le (le_trans a (card_le_card (t := quad.corrupt) fun c m => (mem_filter.1 m).2.elim ?_ (bad c)))) (by decide)
        rintro ⟨i, -, run, _, _, m⟩; simp at m
    exact ⟨(card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T3]; decide),
      (card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T3]; decide)⟩
  · obtain ⟨v, u⟩ := all j (home ▸ hj)
    have all' : quad.members key.committee = univ := by rw [home, quad_on0]
    refine ⟨⟨subset_rfl, ⟨j, (mem_sdiff.1 hj).1⟩, ?_, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩, rfl, (mem_sdiff.1 hj).1, ?_⟩
    · show 3 ≤ #(quad.members key.committee); rw [all']; decide
    · simp only [share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
      exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp⟩, if_pos rfl⟩, by simp⟩

/-- One committee of 128 parties with the largest caps. -/
def large : Setup := ⟨128, 2 ^ 64, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
theorem large_ok : large.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., j.2⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  by_cases h : ρ = 0
  · have : large.members ρ = univ := by subst h; ext j; simp [Setup.members, large]
    exact .inr ⟨le_rfl, by rw [this, card_univ, Fintype.card_fin]; exact (by decide : 3 ≤ 128), rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
theorem roomy : Roomy := by
  refine ⟨large, ⟨.ret ((), fun _ => false), fun _ _ => 3, mute large⟩, rfl, ⟨large_ok, ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, large]⟩, ?_⟩
  unfold addedTerm own secrets
  dsimp only [Gains.counted, large]
  norm_num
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
    refine le_trans (add_le_add (add_le_add le_rfl e) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, large]
    norm_num
end MoulinMajority.Sealed
