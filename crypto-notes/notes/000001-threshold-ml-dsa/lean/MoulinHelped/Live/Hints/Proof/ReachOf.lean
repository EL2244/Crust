import MoulinHelped.Live.Hints.GamePlan
import MoulinHelped.Live.Hints.Statement
import MoulinHelped.Live.Proof.Reach
/-! # The chances of failure add up, for a proved chance of success -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live.Hints
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Threshold
set_option exponentiation.threshold 600
variable {G : Setup}

theorem key_ends (D : Driver G) (n : ℕ) (hG : G.Ok) (room : Room G D.committee D.runs n) (ne : (G.members D.committee).Nonempty) (e : D.runs = 256) :
    KeyEnds D n (checkError G + 1 / 2 ^ 13 + samplerFactor G * (1 / 2 ^ 14)) := by
  refine (keygen_bound G D n 1 3 6 256 32 hG room ne (by decide) (by decide) (by decide)).trans ?_
  rw [e]
  have r : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have a : (1 + ((256 : ℕ) - 1 : ℝ) * (1 / 2 ^ 17)) ^ 256 / (256 : ℕ) ^ (1 + 1) ≤ 1 / 2 ^ 14 := by norm_num
  have b : (1 + ((32 : ℕ) - 1 : ℝ) * (1 / 2 ^ 11)) ^ 256 / (32 : ℕ) ^ (3 + 1) ≤ 1 / 2 ^ 14 := by norm_num
  have c : ((1 + 12 * (6 : ℕ) : ℝ) / 13) ^ 256 / (6 : ℕ) ^ (256 - 1 - 3) ≤ 1 / 2 ^ 14 := by norm_num
  have := mul_le_mul_of_nonneg_left c r
  linarith
theorem chance_or {α : Type} (A : Adversary G α) (E F H : α → Prop) [∀ y, Decidable (E y)] [∀ y, Decidable (F y)] [∀ y, Decidable (H y)]
    (h : ∀ y, E y → F y ∨ H y) : (game fun y _ => pure (decide (E y))).chance A ≤
    (game fun y _ => pure (decide (F y))).chance A + (game fun y _ => pure (decide (H y))).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  exact Shared.Gauss.Four.last_le Box.Ora.law (f := pure ((), GameState.init)) (h := Threshold.core) (l := fun (y : α) _ => pure (decide (E y)))
    (l' := fun y _ => pure (decide (F y))) (l'' := fun y _ => pure (decide (H y))) (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun g y _ _ => by
      by_cases u : E y
      · rcases h y u with v | v <;> simp [u, v]
      · simp [u]) A
theorem opens_of (few : FewEmpty) (most : CompletesFew) (link : LinkedMost) {c attempts search m late fast n k} {ρ ε : ℝ} (o₀) (hG : G.Ok) (room : Room G c 256 n)
    (choice : Choice G c late) (ne : (G.members c).Nonempty) (big : attempts ∈ [8, 12, 16, 20, 24, 28, 32]) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (fit : FailsFit (.ofReal ρ) (.ofReal ε)) {last} (hl : ∀ q s, q.short = fast → last q s = opens q s) :
    1 - failure G n k ρ ε ≤ (game last).chance (signer (oneSession c 256 attempts search m late fast) n o₀) := by
  have a₁ := most G c 256 attempts search m late fast n _ hG room choice big (key_ends (oneSession c 256 attempts search m late fast) n hG room ne rfl)
  have a₂ := few G (oneSession c 256 attempts search m late fast) n k hG
  have a := chance_or (network (oneSession c 256 attempts search m late fast) n) (fun o => ¬ Enough c m n k o) (fun o => ¬ Done c m (n - empties o) o) (fun o => k < empties o)
    fun o h => (not_and_or.1 h).imp_right not_le.1
  have b := network_signs_of Main.rest_tail_task (oneSession c 256 attempts search m late fast) m n (n - k) hG hρ hε fit (link G (oneSession c 256 attempts search m late fast) m n k hG)
  have c' := Opens.neither (network (oneSession c 256 attempts search m late fast) n) (Enough c m n k) fun o => Signed (o.1, o.2.2)
  have d := Opens.opens_of (D := (oneSession c 256 attempts search m late fast)) (n := n) (E := Enough c m n k) hl o₀ fun g r hr e o mo =>
    let ⟨a, b, c, d, e, _, _, w, hw, f⟩ := signed_outcomes G _ c m n _ g hG r hr e.1 o mo; ⟨a, b, c, d, e, w, Kind.kinds _ n g _ r hr w hw, f⟩
  refine le_trans ?_ (c'.trans d)
  have eb : outLast (Missed (Enough ((oneSession c 256 attempts search m late fast) : Driver G).committee m n k)) = fun (y : Output G) (_ : State G) =>
      pure (decide (Enough c m n k y ∧ ¬ Signed (y.1, y.2.2))) := funext₂ fun y _ => congrArg pure (decide_eq_decide.2 Iff.rfl)
  have em : (moves G (oneSession c 256 attempts search m late fast) n : ℝ) = 2 ^ 24 * (G.n + 1) ^ 2 * (256 + n ^ 2) := by
    rw [moves, show ((oneSession c 256 attempts search m late fast) : Driver G).runs = 256 from rfl]; push_cast; ring
  rw [eb, em, show ((oneSession c 256 attempts search m late fast) : Driver G).runs = 256 from rfl] at b
  have a' := a.trans (add_le_add a₁ a₂)
  refine le_trans ?_ (sub_le_sub_left (add_le_add a' b) 1)
  simp only [failure, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add]
  rw [mul_add _ _ (1 / 2 ^ 14 : ℝ)]
  linarith
theorem opensWith_of (few : FewEmpty) (most : CompletesFew) (link : LinkedMost) : OpensWith :=
  fun _ _ _ _ _ _ _ _ _ _ _ o₀ hG room choice ne big hρ hε fit => opens_of few most link o₀ hG room choice ne big hρ hε fit fun _ _ e => if_pos e
theorem reachesWith_of (few : FewEmpty) (most : CompletesFew) (link : LinkedMost) : ReachesWith :=
  fun G _ _ _ _ _ _ n _ _ _ o₀ i hG room choice ne big hρ hε fit =>
  relayReaches G i _ _ hG (Opens.signer_unnamed _ n o₀) (opens_of few most link o₀ hG room choice ne big hρ hε fit fun _ _ _ => rfl)
theorem roomForMany : RoomForMany := by
  let G : Setup := ⟨25, 1180591620717411303424, 8388608, 18446744073709551616, 0, 18446744073709551616, univ.filter (·.val < 8), fun _ => 0,
    fun j => j + 1, fun _ => 9, fun _ => .c32, fun _ => 8⟩
  have on (ρ) : G.members ρ = if ρ = 0 then univ else ∅ := by
    ext j; by_cases h : ρ = 0 <;> simp [Setup.members, G, h, eq_comm]
  have eight : #G.corrupt = 8 := by decide
  have all : #(G.members 0) = 25 := by rw [on, if_pos rfl]; rfl
  refine ⟨G, ⟨fun j => ⟨Nat.le_add_left .., by have := j.2; simp only [G] at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_, ?_⟩⟩,
    fun n hn => ⟨by rw [all]; simp only [G]; omega, by simp only [G]; omega, by simp only [G]; omega, by simp only [G]; omega⟩,
    ⟨by rw [eight, all]; rfl, .inr ?_, fun j m => ?_⟩, by simp [Clean.Sizes, G], rfl,
    all, rfl, rfl, by rw [on, if_pos rfl, univ_inter, eight]⟩
  · exact (card_le_card inter_subset_right).trans (by rw [eight])
  · by_cases h : ρ = 0 <;> simp [on, h, G, Setup.minBatch]
  · rw [on, if_pos rfl, card_univ_sdiff, eight]; decide
  · exact (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take m))).2
theorem figureWith : FigureWith := fun G k p ε x hs hn hk p1 hε hx => by
  have r := ratio_le hs.1 hs.2.1
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have n' : (G.n : ℝ) + 1 ≤ 1024 := by exact_mod_cast Nat.succ_le_succ hn
  have n'' : (G.n : ℝ) ≤ 1024 := by linarith
  have mk : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hs.1
  have c : checkError G ≤ 2 ^ 90 / 2 ^ 329 + 2 ^ 90 / 2 ^ 169 := by
    have : (G.maxRuns : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hs.2.2.2
    unfold checkError; gcongr
  have w : (1.84 * 2 ^ 22 : ℝ) ≤ 2 ^ (22.88 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ (22.88 : ℝ)), ← Real.rpow_mul zero_le_two, show (22.88 * (25 : ℕ) : ℝ) = (572 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k1 : (1024 * k : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hk
  unfold failure
  rw [show 1024 * k - k = 1023 * k by omega]
  push_cast
  generalize hM : (2 ^ 24 * ((G.n : ℝ) + 1) ^ 2 * (256 + (1024 * (k : ℝ)) ^ 2)) = M
  have M0 : 0 ≤ M := by rw [← hM]; positivity
  have M1 : M ≤ 2 ^ 24 * 1024 ^ 2 * (256 + (2 ^ 50) ^ 2) := by rw [← hM]; gcongr
  have t : (M + 1) / 2 ^ 368 ≤ 1 / 2 ^ 200 := by rw [div_le_iff₀ (by positivity)]; norm_num at M1 ⊢; linarith
  have t0 : 0 ≤ (M + 1) / 2 ^ 368 := by positivity
  have pw : (1 - p + (M + 1) / 2 ^ 368) ^ (1023 * k) ≤ 1.0005 * Real.exp (-x) := by
    calc _ ≤ Real.exp (-p + 1 / 2 ^ 200) ^ (1023 * k) := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p + 1 / 2 ^ 200)]) _
      _ = Real.exp (1023 * k * (1 / 2 ^ 200)) * Real.exp (-(1023 * k * p)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := by
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
        have s : 1023 * (k : ℝ) * (1 / 2 ^ 200) ≤ 1 / 10000 := by nlinarith
        have := Real.abs_exp_sub_one_le (x := 1023 * (k : ℝ) * (1 / 2 ^ 200)) (by rw [abs_of_nonneg (by positivity)]; linarith)
        rw [abs_of_nonneg (by positivity : 0 ≤ 1023 * (k : ℝ) * (1 / 2 ^ 200))] at this
        linarith [(abs_le.1 this).2]
  have v : 1024 * (k : ℝ) / ((k + 1) * 2 ^ (22.88 : ℝ)) ≤ 1024 / (1.84 * 2 ^ 22) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e0 := Real.exp_pos (-x)
  have u : (256 + 1024 * (k : ℝ)) * G.n / 2 ^ 82 ≤ (256 + 2 ^ 50) * 1024 / 2 ^ 82 := by gcongr
  have m : M / 2 ^ 241 ≤ 2 ^ 24 * 1024 ^ 2 * (256 + (2 ^ 50) ^ 2) / 2 ^ 241 := by gcongr
  have j : (G.maxKeys : ℝ) / 2 ^ 146 ≤ 2 ^ 23 / 2 ^ 146 := by gcongr
  have top := mul_le_mul r (show (1 - p + (M + 1) / 2 ^ 368) ^ (1023 * k) + (256 + 1024 * (k : ℝ)) * G.n / 2 ^ 82 + 256 * (ε + 1 / 2 ^ 198 + M / 2 ^ 241) + 1 / 2 ^ 14 ≤
    1.0005 * Real.exp (-x) + 256 * ε + 1 / 2 ^ 13 by norm_num at u m ⊢; linarith) (by positivity) (by norm_num)
  norm_num at top c v j ⊢
  linarith
theorem reachesAt_of (h : ReachesWith) {k : ℕ} {p ε x η : ℝ} (hk : 1024 * k ≤ 2 ^ 50) (p1 : p < 1) (hε : 0 ≤ ε) (hx : x ≤ 1023 * k * p)
    (fit : FailsFit (.ofReal (1 - p)) (.ofReal ε)) (hη : 1.002 * (Real.exp (-x) + 256 * ε) + 1024 * k / 2 ^ 53 + 1 / 2 ^ 11 ≤ η) : ReachesAt (1024 * k) η := by
  obtain ⟨G, ok, room, ch, sz, hn, all, t, f, eight⟩ := roomForMany
  refine ⟨G, ok, sz, all, t, f, eight, fun K big z m fast o₀ i => ?_⟩
  have a := h G 0 K z m G.corrupt fast (1024 * k) k (1 - p) ε o₀ i ok (room _ hk) ch (card_pos.1 (by omega)) big (by linarith) hε fit
  have b := figureWith G k p ε x sz (by omega) hk p1.le hε hx
  exact le_trans (by linarith) a
end MoulinHelped.Live.Hints
