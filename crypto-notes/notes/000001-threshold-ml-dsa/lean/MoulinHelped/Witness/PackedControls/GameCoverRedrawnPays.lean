import MoulinHelped.Witness.PackedControls.GameCoverDrawPay
import MoulinHelped.Witness.PackedControls.GameCoverRedrawLaw
open Common.Hop MoulinMajority MoulinHelped.Ablation
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
open MoulinHelped.Packed.Ablation.Walk (num)

theorem Z_curve (j : Party Gc) :
    vanishing tc.committee j = curve 1 (fun k => if k = 0 then (1 : Twin) else -((5 : Twin)⁻¹)) (Gc.point j) := by
  have hC : Gc.members tc.committee ∩ Gc.corrupt = {bad} := by
    rw [show tc.committee = 0 from rfl, Gc_on_zero, univ_inter]; rfl
  have hb : (Gc.point bad : Twin) = 5 := by simp [Gc, bad]
  simp only [vanishing, hC, prod_singleton, hb, curve, sum_range_succ, sum_range_zero, zero_add, pow_zero, one_smul, pow_one,
    if_pos rfl, show (1 : ℕ) ≠ 0 by decide, if_false, smul_eq_mul, ite_true, if_true]
  ring

theorem Z_three : through Gc.point three (fun j => vanishing tc.committee j) 0 = 1 := by
  simp only [Z_curve]
  rw [through_three_curve (by norm_num)]
  simp

theorem through_add' (s : Finset (Party Gc)) (f g : Party Gc → Twin) (e : ℕ) :
    through Gc.point s (fun a => f a + g a) e = through Gc.point s f e + through Gc.point s g e := by
  simp only [through, smul_add, sum_add_distrib]
theorem through_mul' (s : Finset (Party Gc)) (f : Party Gc → Twin) (D : Twin) (e : ℕ) :
    through Gc.point s (fun a => f a * D) e = through Gc.point s f e * D := by
  simp only [through, smul_eq_mul, sum_mul, mul_assoc]

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}

theorem added_coin (w : World Gc) (a : PrepRun Gc) (ha : a.transcript.task = tc) (κ : PrepResult Gc) (aim : OutputShares) (π : Table Gc)
    (j : Party Gc) (τ : ℕ) :
    (w.added a κ aim π j) (.noise τ) 0 = vanishing tc.committee j * (aim (.noise τ) 0 - w.secrets a κ (.noise τ) 0) := by
  simp only [World.added, ha, Pi.add_apply]
  rw [Pi.single_apply, if_neg (by simp)]
  simp [shiftTo, tc]

theorem outOf_coin (hgo : Goes tc (γT T δ) 17) {w₀ : World Gc}
    (hw : Walk.WorldAt bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) 17 w₀) {j : Party Gc}
    (hj : j ∈ three) (τ : ℕ) (v : Party Gc → OutputShares) :
    (outOf w₀ (keptT T δ j) (ended tc (γT T δ)) v) (.noise τ) 0 =
      ((eval tc j (oT bareCopy T δ j) ((outs tc (γT T δ)).shared (.noise τ) 0), 0) : Twin) + v j (.noise τ) 0 := by
  have hown : w₀.own (keptT T δ j) = oT bareCopy T δ j := by
    rw [Witness.own_eq_ownT (T := T) (by rw [keptT_rid]; simpa using hw.tables (by omega)), ownT_kept,
      Walk.ownT_runC tcPack (hδ0 δ) (three_hon hj) (by omega), oT, Walk.oC_eq]
  simp only [outOf, keptT_seat, hown, Pi.add_apply]
  rw [Pi.single_apply, if_neg (by simp)]
  simp [ended]

theorem pay_draw (hun : ¬ Unlucky tc (values tc (pointsOf tc (oT bareCopy T δ))))
    (h0 : ∀ e < Packed.roots tc, (pointsOf tc (oT bareCopy T δ) false bad (rest tc false + e)).1 ≠ 0) {w₀ : World Gc}
    (hw : Walk.WorldAt bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) 17 w₀) (aim : OutputShares) (π : Table Gc) :
    payc (guessC bareCopy (histT T δ)) (sDraw T δ w₀ (({ w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } :
      World Gc).added (keptT T δ s0) (ended tc (γT T δ)) aim π) false) =
    if (aim (.noise (firstTold (ysOf tc (γT T δ)))) 0).1 = ((({ w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } :
      World Gc).secrets (keptT T δ s0) (ended tc (γT T δ)) (.noise (firstTold (ysOf tc (γT T δ)))) 0).1) then 1 else 0 := by
  obtain ⟨T17, S, hgo⟩ := true17 hun
  rw [guess_true hun h0]
  set τ := firstTold (ysOf tc (γT T δ))
  set X := (outs tc (γT T δ)).shared (.noise τ) 0
  set w' : World Gc := { w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) }
  set v := w'.added (keptT T δ s0) (ended tc (γT T δ)) aim π with hv
  set D := aim (.noise τ) 0 - w'.secrets (keptT T δ s0) (ended tc (γT T δ)) (.noise τ) 0
  have hdt : (keptT T δ s0).transcript.task = tc := by rw [keptT_dg]
  have hent : ∀ j ∈ three, (((sDraw T δ w₀ v false).1 j).elim 0 fun o => o (.noise τ) 0) =
      ((eval tc j (oT bareCopy T δ j) X, 0) : Twin) + vanishing tc.committee j * D := fun j hj => by
    have e : (((sDraw T δ w₀ v false).1 j).elim 0 fun o => o (.noise τ) 0) =
        (outOf w₀ (keptT T δ j) (ended tc (γT T δ)) v) (.noise τ) 0 := by
      rcases three_cases j hj with rfl | rfl | rfl
      · simp only [sDraw, Function.update_apply, show s0 ≠ s2 by decide, show s0 ≠ s1 by decide, if_false, if_true,
          Option.elim]
      · simp only [sDraw, Function.update_apply, show s1 ≠ s2 by decide, if_false, if_true, Option.elim]
      · simp only [sDraw, Function.update_apply, if_true, Option.elim]
    rw [e, outOf_coin hgo hw hj τ v, hv, added_coin w' _ hdt]
  have hsome : ∀ j ∈ three, ((sDraw T δ w₀ v false).1 j).isSome := fun j hj => by
    rcases three_cases j hj with rfl | rfl | rfl <;> simp only [sDraw, Function.update_apply] <;> split_ifs <;> rfl
  have hthr : through3 (sDraw T δ w₀ v false).1 (.noise τ) = X (values tc (pointsOf tc (oT bareCopy T δ))) + D.1 := by
    unfold through3
    rw [show through Gc.point three (fun j => ((sDraw T δ w₀ v false).1 j).elim 0 fun o => o (.noise τ) 0) 0 =
        through Gc.point three (fun j => ((eval tc j (oT bareCopy T δ j) X, 0) : Twin) + vanishing tc.committee j * D) 0 from
      sum_congr rfl fun j hj => by congr 1; exact hent j hj]
    rw [through_add', through_mul', Z_three, one_mul, Prod.fst_add, held_three T17 (by omega) X (S.outs _ _)]
  simp only [payc]
  by_cases h : (aim (.noise τ) 0).1 = (w'.secrets (keptT T δ s0) (ended tc (γT T δ)) (.noise τ) 0).1
  · rw [if_pos h, if_pos ⟨rfl, hsome, by rw [hthr]; simp [D, Prod.fst_sub, h]⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨-, -, h'⟩
    rw [hthr] at h'
    apply h
    have : D.1 = 0 := by simpa using h'
    simpa [D, Prod.fst_sub, sub_eq_zero] using this

theorem firstTold_spec (ys : List (List Moulin.Fp)) (h : ∃ τ < tc.attempts, toldOf tc.attempts ys τ) :
    firstTold ys < tc.attempts ∧ toldOf tc.attempts ys (firstTold ys) := by
  obtain ⟨τ, hτ, ht⟩ := h
  have hs : ((List.range tc.attempts).find? fun τ => decide (toldOf tc.attempts ys τ)).isSome := by
    rw [List.find?_isSome]; exact ⟨τ, List.mem_range.2 hτ, by simpa using ht⟩
  obtain ⟨τ', e⟩ := Option.isSome_iff_exists.1 hs
  have h1 := List.find?_some e
  have h2 := List.mem_of_find?_eq_some e
  unfold firstTold
  rw [e, Option.getD_some]
  exact ⟨List.mem_range.1 h2, by simpa using h1⟩

theorem redrawnPays : RedrawnPaysC (hubCov bareCopy) (Bad bareCopy) := fun T δ hb => by
  have hun : ¬ Unlucky tc (values tc (pointsOf tc (oT bareCopy T δ))) := fun h => hb (.inl h)
  have h0 : ∀ e < Packed.roots tc, (pointsOf tc (oT bareCopy T δ) false bad (rest tc false + e)).1 ≠ 0 :=
    fun e he h => hb (.inr (.inl ⟨e, he, h⟩))
  have htold : ∃ τ < tc.attempts, ((outs tc (γT T δ)).revealed τ).isSome := by
    by_contra h; exact hb (.inr (.inr h))
  obtain ⟨T17, S, hgo⟩ := true17 hun
  have ht := tcPack
  obtain ⟨-, -, met⟩ := trueRun Gc tc ht (γT T δ) (oT bareCopy T δ) 17 (by omega) T17 hun
  obtain ⟨hR, hM, -⟩ := (Prog.splits Gc tc ht (γT T δ) _ S).1 (met (by omega))
  have hm := Prog.means Gc tc ht (γT T δ) _ (sizes Gc tc ht) S (kinds Gc tc ht) kron (hgo 3 (by omega)) (hgo 11 (by omega)) hR hM
  obtain ⟨hτ, hτt⟩ := firstTold_spec (ysOf tc (γT T δ)) (by
    obtain ⟨τ, hτ, h⟩ := htold; exact ⟨τ, hτ, (hm.2.1 τ).1 h⟩)
  have htτ : ((outs tc (γT T δ)).revealed (firstTold (ysOf tc (γT T δ)))).isSome := (hm.2.1 _).2 hτt
  obtain ⟨w₀, hw, hlaw⟩ := Walk.walk17 bareCopy Gc tc Task.plan Uc (μD T δ) rc T Kc (dRound δ) 0
    (bareGives tc) 0 (finC bareCopy) sc okc tcPack hon_ne (by rw [hon_len]; rfl) cap_tc names_rc quiet_rc (gvAlike_bare tc)
    (bad_round δ) (hδ0 δ) (fun w hw => fixedC_table w hw) (fun w a hr hd => fixedC_dith w a hr hd)
    (fun j s' => by rw [fixedC_takes]; rfl) hgo
  have hval : worthAt (hubCov bareCopy) true Gc.maxRuns (fixedC · T δ) =
      Hop.val (Game.stepC bareCopy.mem true Task.plan (μD T δ)) (fun a z => payc a z.2)
        (finC bareCopy (histT T δ)) (w₀, sc) := by
    unfold worthAt Game.worthC Hop.val
    exact congrArg (fun p => avg p _) hlaw
  rw [hval, worth_draw hgo hw]
  set w' : World Gc := { w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0) } with hw'
  split_ifs with hs
  · have e : ∀ aim, (avg (unif (Table Gc)) fun π => payc (guessC bareCopy (histT T δ))
        (sDraw T δ w₀ (w'.added (keptT T δ s0) (ended tc (γT T δ)) aim π) false)) =
        if (aim (.noise (firstTold (ysOf tc (γT T δ)))) 0).1 =
          (w'.secrets (keptT T δ s0) (ended tc (γT T δ)) (.noise (firstTold (ysOf tc (γT T δ)))) 0).1 then 1 else 0 :=
      fun aim => (congrArg _ (funext fun π => pay_draw hun h0 hw aim π)).trans (Shared.Gauss.Tool.Hyb.avg_const _ _)
    refine le_of_eq ((congrArg _ (funext e)).trans ?_)
    have hr := dreply (T := T) (δ := δ)
    refine redraw_coin_hit w' (keptT T δ s0) (ended tc (γT T δ)) (keptT_dg s0) hs ?_ ?_ hτ ?_ _
    · rw [hr]; exact hgo 3 (by omega)
    · rw [hr]; exact hgo 11 (by omega)
    · rw [hr]; exact htτ
  · simp only [payc]
    rw [if_neg (fun h => by simp [sDraw] at h)]
    exact zero_le
end MoulinHelped.Packed.Ablation.Game.Cover
