import MoulinHelped.Live.Main
import MoulinHelped.Live.Proof.Completes.Figure
import MoulinHelped.Live.Proof.Kind
import MoulinHelped.Live.Proof.NetworkSigns
import MoulinHelped.Live.Proof.Opens
import MoulinHelped.Live.Proof.SignedOutcomes
import MoulinHelped.Proof.TopJoinNum
/-! # The two chances of failure add up -/
open MoulinMajority MoulinMajority.Live
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Threshold
set_option exponentiation.threshold 600

theorem opens_with {G : Setup} {ρ attempts search m late fast n δ ε} (o₀) (hG : G.Ok) (room : Room G ρ 2048 n) (choice : Choice G ρ late) (ne : (G.members ρ).Nonempty)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (fit : HintsFit (.ofReal δ) (.ofReal ε)) {last} (hl : ∀ q s, q.short = fast → last q s = opens q s) :
    1 - failure G n δ ε ≤ (game last).chance (signer (oneSession ρ 2048 attempts search m late fast) n o₀) := by
  have a := completes_figure G ρ attempts search m late fast n hG room choice ne
  have b := network_signs Main.one_attempt Main.rest_tail_task G (oneSession ρ 2048 attempts search m late fast) m n δ ε hG hδ hε fit
  have c := Opens.neither (network (oneSession ρ 2048 attempts search m late fast) n) (Done ρ m n) fun o => Signed (o.1, o.2.2)
  have d := Opens.opens_of (D := oneSession ρ 2048 attempts search m late fast) (n := n) (E := Done ρ m n) hl o₀ fun g r hr e o mo =>
    let ⟨a, b, c, d, e, _, _, w, hw, f⟩ := signed_outcomes G _ ρ m n n g hG r hr e o mo; ⟨a, b, c, d, e, w, Kind.kinds _ n g _ r hr w hw, f⟩
  refine le_trans ?_ (c.trans d)
  have eb : outLast (Missed (Done (oneSession ρ 2048 attempts search m late fast).committee m n)) = fun (y : Output G) (_ : State G) =>
      pure (decide (Done ρ m n y ∧ ¬ Signed (y.1, y.2.2))) := funext₂ fun y _ => congrArg pure (decide_eq_decide.2 Iff.rfl)
  have em : (moves G (oneSession ρ 2048 attempts search m late fast) n : ℝ) = 2 ^ 24 * (G.n + 1) ^ 2 * (2048 + n ^ 2) := by
    rw [moves, show (oneSession ρ 2048 attempts search m late fast).runs = 2048 from rfl]; push_cast; ring
  rw [eb, em, show (oneSession ρ 2048 attempts search m late fast).runs = 2048 from rfl] at b
  generalize Game.chance _ (network _ n) = x at a ⊢
  generalize Game.chance _ (network _ n) = y at b ⊢
  simp only [blameError, failure, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add] at a b ⊢
  have e : (G.maxKeys : ℝ) / 2 ^ 145 = 2 * (G.maxKeys / 2 ^ 146) := by ring
  have e' : (2 + samplerFactor G) / 2 ^ 90 = 1 / 2 ^ 89 + samplerFactor G * (1 / 2 ^ 90) := by ring
  rw [mul_add _ _ (1 / 2 ^ 90 : ℝ)]
  linarith
theorem opensSignature : OpensSignature := fun _ _ _ _ _ _ _ _ _ _ o₀ hG room choice ne hδ hε fit => opens_with o₀ hG room choice ne hδ hε fit fun _ _ e => if_pos e
theorem reachesSignature : ReachesSignature := fun G _ _ _ _ _ _ n _ _ o₀ i hG room choice ne hδ hε fit =>
  relayReaches G i _ _ hG (Opens.signer_unnamed _ n o₀) (opens_with o₀ hG room choice ne hδ hε fit fun _ _ _ => rfl)
theorem canChoose : CanChoose := fun G ρ _ h few => by
  obtain ⟨L, a, b, c⟩ := exists_subsuperset_card_eq (inter_subset_left : G.members ρ ∩ G.corrupt ⊆ _) (n := #(G.members ρ) - G.minBatch ρ)
    (by omega) (Nat.sub_le ..)
  refine ⟨L, by omega, few.imp_right fun few => ?_, fun j m u => ?_⟩
  · rw [card_sdiff_of_subset b, c]; unfold Setup.minBatch at h ⊢; omega
  · have := mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take m)); exact this.2 (a (mem_inter.2 ⟨this.1, u⟩))
theorem roomAtCaps : RoomAtCaps := by
  let G : Setup := ⟨25, 1180591620717411303424, 8388608, 18446744073709551616, 0, 18446744073709551616, univ.filter (·.val < 8), fun _ => 0,
    fun j => j + 1, fun _ => 9, fun _ => .c32, fun _ => 8⟩
  have on (ρ) : G.members ρ = if ρ = 0 then univ else ∅ := by
    ext j; by_cases h : ρ = 0 <;> simp [Setup.members, G, h, eq_comm]
  have eight : #G.corrupt = 8 := by decide
  have all : #(G.members 0) = 25 := by rw [on, if_pos rfl]; rfl
  refine ⟨G, ⟨fun j => ⟨Nat.le_add_left .., by have := j.2; simp only [G] at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_, ?_⟩⟩,
    ⟨by rw [all]; simp [G], by simp [G], by simp [G], by simp [G]⟩, ⟨by rw [eight, all]; rfl, .inr ?_, fun j m => ?_⟩, by simp [Clean.Sizes, G], rfl,
    by simp [G], all, rfl, by rw [on, if_pos rfl, univ_inter, eight], rfl⟩
  · exact (card_le_card inter_subset_right).trans (by rw [eight])
  · by_cases h : ρ = 0 <;> simp [on, h, G, Setup.minBatch]
  · rw [on, if_pos rfl, card_univ_diff, eight]; decide
  · exact (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take m))).2
theorem failureFigure : FailureFigure := fun G hs hn => by
  have r := ratio_le hs.1 hs.2.1
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have n' : (G.n : ℝ) + 1 ≤ 1024 := by exact_mod_cast Nat.succ_le_succ hn
  have n'' : (G.n : ℝ) ≤ 1024 := by linarith
  have k : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hs.1
  have c : checkError G ≤ 2 ^ 90 / 2 ^ 329 + 2 ^ 90 / 2 ^ 169 := by
    have : (G.maxRuns : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hs.2.2.2
    unfold checkError; gcongr
  have p : (1.84 * 2 ^ 22 : ℝ) ≤ 2 ^ (22.88 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ (22.88 : ℝ)), ← Real.rpow_mul zero_le_two, show (22.88 * (25 : ℕ) : ℝ) = (572 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  unfold failure
  generalize hM : (2 ^ 24 * ((G.n : ℝ) + 1) ^ 2 * (2048 + ((32 : ℕ) : ℝ) ^ 2)) = M
  have M0 : 0 ≤ M := by rw [← hM]; positivity
  have M1 : M ≤ 2 ^ 24 * 1024 ^ 2 * 3072 := by rw [← hM]; gcongr; norm_num
  dsimp only
  calc _ ≤ 1.001 * ((0.622 + 0.05 + (2 ^ 24 * 1024 ^ 2 * 3072 + 1) / 2 ^ 368) ^ 32 + (2048 + ((32 : ℕ) : ℝ)) * 1024 / 2 ^ 82 +
        2048 * (1 / 2 ^ 40 + 1 / 2 ^ 198 + 2 ^ 24 * 1024 ^ 2 * 3072 / 2 ^ 241) + 1 / 2 ^ 90) + (((32 : ℕ) : ℝ) + 1) / (1.84 * 2 ^ 22) + ((32 : ℕ) : ℝ) / 2 ^ 31 +
        1 / 2 ^ 89 + 6 * (2 ^ 90 / 2 ^ 329 + 2 ^ 90 / 2 ^ 169) + 2 ^ 23 / 2 ^ 145 := by gcongr
    _ ≤ 1.001 * (0.67201 ^ 32 + (2048 + ((32 : ℕ) : ℝ)) * 1024 / 2 ^ 82 +
        2048 * (1 / 2 ^ 40 + 1 / 2 ^ 198 + 2 ^ 24 * 1024 ^ 2 * 3072 / 2 ^ 241) + 1 / 2 ^ 90) + (((32 : ℕ) : ℝ) + 1) / (1.84 * 2 ^ 22) + ((32 : ℕ) : ℝ) / 2 ^ 31 +
        1 / 2 ^ 89 + 6 * (2 ^ 90 / 2 ^ 329 + 2 ^ 90 / 2 ^ 169) + 2 ^ 23 / 2 ^ 145 := by gcongr; norm_num
    _ ≤ 1 / 2 ^ 17 := by norm_num
end MoulinHelped.Live
