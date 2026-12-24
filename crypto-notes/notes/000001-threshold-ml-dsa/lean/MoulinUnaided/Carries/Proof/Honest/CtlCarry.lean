import MoulinUnaided.Carries.Proof.Engine.Sound
import MoulinUnaided.Carries.Proof.Honest.CopyMember
import MoulinUnaided.Carries.Proof.Honest.Ctl
/-! # A false carry passes without E7 -/
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset MoulinUnaided.Engine.Witness.Ctl.Easy
open scoped ENNReal
attribute [local irreducible] Z co poly strand cell

def shifted (κ : O) : Plot four := { easyPlot false false with
  move := Sum.elim (fun _ => 0) fun y => cell (-((Q : ℤ) • κ)) y.2 - cell ((0 : Fin 192 → O) y.1) y.2, ε := 0 }
theorem shifted_mild (κ : O) : (shifted κ).Mild := have h := easy_mild false false; ⟨h.ring, h.zero, h.ka, h.apart⟩
theorem shifted_ring (κ : O) (B γ m) : (shifted κ).ring B γ m = 0 := by
  funext f
  rcases f with l | _ | _ | _ | _ | _ | _ | p
  · cases l <;> rfl
  any_goals rfl
  cases p <;> rfl
theorem shifted_move (κ : O) (y) : (shifted κ).move (.inr y) = -cell ((Q : ℤ) • κ) y.2 := by
  have e : (shifted κ).move = Sum.elim (fun _ => 0) fun y => cell (-((Q : ℤ) • κ)) y.2 - cell ((0 : Fin 192 → O) y.1) y.2 := rfl
  rw [e, Sum.elim_inr, cell_neg, Pi.zero_apply, cell_zero, sub_zero]
theorem shifted_back (κ : O) (τ : Tape four) (B γ n) : (shifted κ).backC 0 τ B γ n = mineC 0 τ B γ n := by
  rw [Plot.backC, shifted_ring, add_zero]
theorem echo_step (v) (m : Sent four) (w : Option (Log four)) (n : ℕ) : (echoing v).logged m (w, n) =
    .pure (coined m (reply m.body (if n = 2 then v else 0)), w <|> some (m.body.ring, m.body.ring, some (0, 0)), n + 1) := by
  unfold Network.logged echoing; rw [PMF.pure_map]; rfl
theorem echo_show (v) (D : Scene four) (σ g x) (o : Results) (w : Log four) (f : _ → Steps four (Kept four)) :
    flows false (echoing v).logged (D.shows 0 σ g (.step false false [x] fun _ => .done (some o)) ⟨0, 0, []⟩ [] >>= f).run (some w, 3) =
      flows false (echoing v).logged (f (some o, ⟨0, 0, [D.share 0 σ x]⟩, [(x, D.share 0 σ x)])).run (some w, 4) := by
  rw [Scene.shows, bind_assoc, call_step (echo_step ..), bind_assoc, test_step ⟨le_rfl, nofun⟩]
  rfl
theorem holds_zero {D : Scene four} (h : D.t = task) : (0 : Fin 192).val % D.T = #{i ∈ D.t.old | i < 0} := by
  rw [Fin.val_zero, Nat.zero_mod, filter_false_of_mem fun i _ => Fin.not_lt_zero i, card_empty]
variable {κ : O} {v : Fin 192 → Cell → Moulin.Fp} (hv : ∀ n : Cell, v 0 n = co κ n) {s : Crs four} (τ : Tape four) (c : Fin 3 → Coins four)
include hv in
theorem echo_plays (h0 : τ.pad = 0) (fine : (shifted κ).FineC 0 τ (picked c) (first s) {.e7}) : ∃ a u,
    flows false (echoing v).logged (τ.replayC (first s) 0 {.e7} c).run (none, 0) = .pure (some a, some ((shifted κ).logC 0 τ (first s)), u) ∧
      (∀ x, a.σ (.inl x) = cell ((first s).phase τ.x x.1) x.2) ∧ a.seen = ((shifted κ).ranC 0 τ (picked c) (first s)).2.2 := by
  let X := shifted κ; let D := first s
  let k := picked c; let γ := challenge k.2.2; let w := X.logC 0 τ D
  let D1 := X.s1C 0 τ D; let D2 := X.s2C 0 τ k D; let D3 := X.s3C 0 τ k D; let D4 := X.s4C 0 τ k D
  let D6 := X.s6C 0 τ k D; let D8 := X.s8C 0 τ k D
  have hw : (mineC 0 τ D 0 1, mineC 0 τ D 0 1, some (0, 0)) = w := by rw [← shifted_back κ τ D 0 1]; simp only [w, X, Plot.logC, shifted_back]
  have nx (B γ n) : X.nextC 0 τ B γ n = took B n (mineC 0 τ B γ n) := congrArg _ (shifted_back κ τ B γ n)
  have sh {B γ n} (h : X.ShapesC 0 τ B γ n) (f) (hf : f.step = n) :
      In f.stride (mineC 0 τ B γ n f) ∧ (f.Of 0 → mineC 0 τ B γ n f = mineC 0 τ B γ n f) :=
    ⟨shifted_back κ τ B γ n ▸ (h f hf).1, fun _ => rfl⟩
  have c0 (m : Sent four) (hm : m.coin = none) (r : Got four) : coined m r = r := by unfold coined; rw [hm]; simp
  have op {e : Echo} {b} {d} (he : some e = some .one ∨ some e = some .two ∨ some e = some .three) (c : Coins four) (n) (hn : n ≠ 2) :
      (echoing v).logged ⟨b, e, d, c⟩ (some w, n) = .pure ({ reply b 0 with coin := c }, some w, n + 1) :=
    (echo_step ..).trans (by rw [if_neg hn, coined, if_pos he]; rfl)
  have hc : (fun p c => if D2.L.Shown D2.t p c then τ.slots D2 0 p c else 0) = 0 := funext₂ fun _ _ => if_neg id
  let r3 : Got four := reply { ring := mineC 0 τ D2 0 3, pr := τ.pr D2 } v
  let σ3 : Var → Moulin.Fp := Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) (D3.keeps 0 (τ.slots D2 0) r3)
  have val : D3.share 0 σ3 (one (.inr (0, 0))) = (one (.inr (0, 0))).on (X.totalC 0 τ k D) + (one (.inr (0, 0))).2 + X.ε := by
    rw [Scene.share, if_pos (by exact start_least s), one_on, one_on, Plot.totalC, Pi.add_apply, Sum.elim_inr]
    have e : σ3 (.inr (0, 0)) = D3.keeps 0 (τ.slots D2 0) r3 (0, 0) := Sum.elim_inr _ _ _
    rw [e, show X.ε = 0 from rfl, shifted_move, Scene.keeps, if_neg (by exact id), carried_cast (κ := κ) hv, if_pos (holds_zero rfl),
      sub_eq_add_neg, add_zero]
  have seen : (X.ranC 0 τ k D).2.2 = [(one (.inr (0, 0)), D3.share 0 σ3 (one (.inr (0, 0))))] := by
    rw [val]; exact forged_seen (first_lone s) _
  have a6 : Alike 6 D4 D6 := ⟨rfl, rfl, rfl, fun f hf => (if_neg (by omega)).symm, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  have key := replay_pathC (h := (echoing v).logged) (c := c) (skip := {.e7}) (σ3 := σ3) (out := ⟨[], []⟩) (D8 := D8) (s := (none, 0)) (D := D) (j := 0)
    (r1 := reply { ring := mineC 0 τ D 0 1 } 0) (s1 := (some w, 1)) (s2 := (some w, 2)) (s5 := (some w, 5)) (s6 := (some w, 6))
    (r2 := { reply { ring := mineC 0 τ D1 0 2 } 0 with coin := c 0 }) (r5 := { reply {} 0 with coin := c 1 })
    (r6 := reply { ring := mineC 0 τ D4 0 6 } 0) (r7 := { reply {} 0 with coin := c 2 }) (s7 := (some w, 7))
    (r8 := reply { ring := mineC 0 τ D6 γ 8 } 0) (s8 := (some w, 8))
    (hd := ⟨0, 0, [D3.share 0 σ3 (one (.inr (0, 0)))]⟩) (seen := (X.ranC 0 τ k D).2.2) (s4 := (some w, 4))
    h0 ((echo_step ..).trans (by rw [c0 _ rfl, ← hw]; rfl)) rfl (sh fine.k1) (D1 := D1) (nx ..) rfl
    (op (.inl rfl) _ _ (by omega)) (sh fine.k2)
    (fine.t14.imp_right (T14_congr (D := D8) (D' := took D1 2 (mineC 0 τ D1 0 2)) rfl fun r =>
      (X.V8C 0 τ k D (by simp [Field.step])).trans ((X.V6C 0 τ k D (by simp [Field.step])).trans
        ((X.V3C 0 τ k D (by simp [Field.step])).trans (congrFun (congrArg Scene.V (nx D1 0 2)) (.line (.ko r)) :)))).1) (D2 := D2)
    (congrArg (fun B : Scene four => ({ B with c1 := k.1 } : Scene four)) (nx D1 0 2))
    (pr_congr τ (D := D6) (D' := D2) rfl rfl rfl rfl ▸ fine.goes.1)
    (r3 := r3) (s3 := (some w, 3)) (by rw [hc]; exact (echo_step ..).trans (by rw [c0 _ rfl]; rfl)) (sh fine.k3) (D3 := D3) (nx ..)
    (fine.t16.imp_right fun h => by rwa [show X.pr D2 = 0 from rfl, add_zero] at h)
    (elim_eq (by rw [phase_congr (D := D1) (D' := D) rfl]) rfl)
    (fun f => by
      rw [seen, show program D3.L r3.body.cells r3.g = prog D from prog_congr (D := D3) rfl, (first_lone s).prog]
      exact echo_show ..)
    (op (.inr (.inl rfl)) _ _ (by omega)) (D4 := D4) (X.s4_eqC 0 τ k D) ((T15_congr τ a6).2 fine.goes.2.1)
    (echo_step ..) (sh fine.k6) (D6 := D6) (nx ..) (op (.inr (.inr rfl)) _ _ (by omega))
    (γ := γ) rfl fine.goes.2.2.1 fine.goes.2.2.2 (echo_step ..) (sh fine.k8) (nx ..)
    fine.binds fine.claims fine.ko (fine.t19.imp_right fun h => by rwa [show X.pr D2 = 0 from rfl, add_zero] at h) fine.t20
  exact ⟨_, _, key, fun x => (Sum.elim_inl _ _ x : σ3 (.inl x) = _), rfl⟩
variable {τ} {k : Coins four} (hG : GivenC) (hs : s.Rings) (hτ : τ.Ranged 0)
  (hgo : τ.GoesC ((shifted κ).s6C 0 τ k (first s)) 0 (challenge k.2.2))
include hG hs hτ hgo in
theorem shifted_fine : (shifted κ).FineC 0 τ k (first s) {.e7} ∧ ((shifted κ).ranC 0 τ k (first s)).2.2 =
    [(one (.inr (0, 0)), truth s τ (.inr (0, 0)) - cell ((Q : ℤ) • κ) 0)] := by
  have hX := shifted_mild κ
  have last := Plot.lastC hG hX hs hτ hgo
  have hΔ : (shifted κ).diffC τ k s = easyRing false false ((shifted κ).endC τ k s) (challenge k.2.2) := by
    funext f
    exact easyRing_congr false false f (fun h => (((shifted κ).alikeC 0 τ k (first s) _ (step_cases f)).c2 h).1) fun h => if_pos h
  rw [hΔ] at last
  obtain ⟨t14, hΩ, t19, binds, claims, ko⟩ := easy_testsC hG.own false false last nofun
  have tot := Plot.total_eqC hG hX hs hτ hgo (κ := 0) (δ := fun _ => -((Q : ℤ) • κ)) hΩ
    (fun p _ => ⟨by rw [quad_zero]; exact Cong.refl _ _, (size_eq_zero.2 rfl).trans_le (Nat.zero_le _)⟩) rfl (.inr (0, 0)) Nat.one_pos
  refine ⟨Plot.fineC hG hX hs hτ hgo (.inr t14) (.inr (last.two ▸ last.t16 hG.own))
    ⟨.inr (binds rfl), .inr (claims rfl), .inr ko⟩ (.inr t19) (.inl rfl), (forged_seen (first_lone s) _).trans ?_⟩
  rw [one_on, tot, Sum.elim_inr, cell_neg, show (shifted κ).ε = 0 from rfl, add_zero, show (one (.inr (0, 0))).2 = 0 from rfl, add_zero,
    sub_eq_add_neg]
theorem shifted_rest (x : Slot four) : let y := (shifted κ).logC 0 τ (first s); (first s).rest y.1 y.2.1 (0, 0) x = 0 := by
  intro y
  have e : y.1 = y.2.1 := shifted_back κ τ _ 0 1
  rw [e]
  cases x <;> simp [Scene.rest, cen_zero]
theorem shifted_sound {a : Kept four} {b : Moulin.Fp} (h : ∀ x, a.σ (.inl x) = cell ((first s).phase τ.x x.1) x.2)
    (h' : a.seen = [(one (.inr (0, 0)), truth s τ (.inr (0, 0)) - b)]) : let y := (shifted κ).logC 0 τ (first s)
    (first s).Sound y.1 y.2.1 y.2.2 a ↔ b = 0 := by
  intro y
  have z : (first s).rest y.1 y.2.1 (0, 0) = 0 := funext shifted_rest
  have e : (first s).values a.σ 0 = truth s τ := congrArg (first s).L.exact (funext fun x => by rw [h, Pi.zero_apply, cell_zero, add_zero])
  have o : (one (.inr (0, 0))).on (truth s τ) + (one (.inr (0, 0))).2 = truth s τ (.inr (0, 0)) := (add_zero _).trans (one_on ..)
  refine ⟨fun ⟨r, hr, _, _, H⟩ => ?_, fun hb => ⟨(0, 0), rfl, ?_⟩⟩
  · obtain rfl : (0, 0) = r := Option.some.inj hr
    have := H _ (h' ▸ List.mem_singleton_self _)
    rwa [z, e, o, sub_eq_self] at this
  · dsimp only
    rw [z, e, h', hb, sub_zero]
    refine ⟨fun i => le_trans (le_of_eq ?_) (sq_nonneg _), fun _ _ => False.elim, fun y hy => List.mem_singleton.1 hy ▸ o.symm⟩
    simp [len2, co_zero]
include hv hG hs in
theorem echo_unsound :
    let go := mean (lawD false (taped 0)) fun τ => mean (PMF.uniformOfFintype (Coins four)) fun c =>
      if τ.GoesC ((shifted κ).s6C 0 τ c (first s)) 0 (challenge c.2.2) then 1 else 0
    let no := mean (lawD false (taped 0)) fun τ => mean (PMF.uniformOfFintype (Coins four)) fun c =>
      if τ.GoesC ((shifted κ).s6C 0 τ c (first s)) 0 (challenge c.2.2) then 0 else 1
    let p := unsound (first s) 0 (copyC {.e7} (first s) 0) (echoing v) 0
    (cell ((Q : ℤ) • κ) 0 ≠ 0 → go ≤ p) ∧ (cell ((Q : ℤ) • κ) 0 = 0 → p ≤ no) := by
  intro go no p
  have run (τ) (hτ : τ ∈ (lawD false (taped (G := four) 0)).support) (c) (hgo) := echo_plays hv τ c (hG.ranged _ 0 τ hτ).pad
    (shifted_fine hG hs (hG.ranged _ 0 τ hτ) hgo).1
  unfold go no p unsound copyC
  rw [flows_logged, Moulin.Base.mean_map, liftM_eq, run_lift_bind, flows_quiet_bind _ (quiet_taped 0), Moulin.Base.mean_bind]
  refine ⟨fun hκ => Moulin.Base.mean_mono _ fun τ hτ => ?_, fun hκ => Moulin.Base.mean_mono _ fun τ hτ => ?_⟩ <;>
    rw [liftM_eq, run_lift_bind, flows_quiet_bind _ (Quiet.unif _), Moulin.Base.mean_bind, lawD_unif, ← mean_diagonal] <;>
    refine Moulin.Base.mean_mono _ fun c _ => ?_ <;> split_ifs with hgo
  · obtain ⟨a, u, hu, h1, h2⟩ := run τ hτ c hgo
    have R := hG.ranged _ 0 τ hτ
    have ua (e) : ((shifted κ).logC 0 τ (first s)).1 (.line (.ua 1 e)) = 0 :=
      (congrFun (shifted_back κ τ _ 0 1) _).trans ((if_pos rfl).trans (Mine.sent_apartC R (i := 1) (by decide) _ rfl))
    rw [hu, Moulin.Base.mean_pure, if_pos ⟨_, rfl, _, rfl, (0, 0), rfl, reads hG.nulls s (fun g => congrFun (shifted_back κ τ _ 0 1) _)
      ua, fun h => hκ ((shifted_sound h1 (h2.trans (shifted_fine hG hs R hgo).2)).1 h)⟩]
  · exact zero_le
  · obtain ⟨a, u, hu, h1, h2⟩ := run τ hτ c hgo
    rw [hu, Moulin.Base.mean_pure, if_neg]
    rintro ⟨_, ⟨⟩, _, ⟨⟩, _, -, -, h⟩
    exact h ((shifted_sound h1 (h2.trans (shifted_fine hG hs (hG.ranged _ 0 τ hτ) hgo).2)).2 hκ)
  · exact (Moulin.Base.mean_mono _ fun _ _ => by split_ifs <;> simp).trans (Moulin.Base.mean_const _ 1).le
theorem falseCarry : FalseCarry := by
  obtain ⟨s, hs, hB, hl⟩ := exists_string
  have dec (κ : O) := declinesOnC 0 (start_ok hs).2.2.1 (sc := fun τ c => (shifted κ).s6C 0 τ c (first s))
    (fun τ c => ⟨rfl, rfl, rfl, rfl, (shifted κ).lane_apartC 0 τ c (first s) (shifted_mild κ).apart⟩) (·.2.2)
  refine ⟨four, first s, 0, start_ok hs, hB, (half_le (sum_one _ _ _) (dec 1) hl).trans
    ((echo_unsound (κ := 1) (fun n => ?_) givenC hs).1 ?_), ((echo_unsound (κ := 0) (fun n => ?_) givenC hs).2 ?_).trans ((dec 0).trans ?_),
    le_trans (le_of_eq ?_) (soundnessC four (first s) 0 ℕ (echoing fun _ n => if n = 0 then 1 else 0) 0 (start_ok hs) hB)⟩
  · rw [co_one, apply_ite (Int.cast : ℤ → Moulin.Fp), Int.cast_one, Int.cast_zero]
    exact if_congr Fin.ext_iff rfl rfl
  · rw [cell_smul, cell_one, mul_one, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num [Moulin.P]
  · rw [co_zero]; rfl
  · rw [smul_zero, cell_zero]
  · refine add_le_add_left ?_ _
    rw [show (197 / 1000000 : ℝ≥0∞) = 1970 / 10000000 by
      rw [← ENNReal.mul_div_mul_left (c := 10) 197 1000000 (by norm_num) (by norm_num)]; norm_num]
    exact ENNReal.div_le_div_right (by norm_num) _
  · rw [unsound, flows_logged, flows_logged, copiedC]
end MoulinUnaided.Engine.Witness.Ctl
