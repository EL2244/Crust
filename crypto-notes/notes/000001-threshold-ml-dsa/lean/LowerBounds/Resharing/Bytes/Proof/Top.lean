import LowerBounds.Resharing.Bytes.Proof.Verifier
/-! # The honest run beside the attack -/
noncomputable section
namespace LowerBounds.Resharing.Bytes
open Classical Common Common.Ladder Common.Ladder.Sim
open scoped ENNReal
variable {Z X : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f L : ℕ}

section Leaves
variable {Q Q' α β : Type} {A : Q → Type} {A' : Q' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q A α} {g : α → Prog Q A β} (h : Leaves P p)
    (hg : ∀ a, P a → Leaves P' (g a)) : Leaves P' (p >>= g) := by
  induction p with
  | ret a => exact hg a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_true (p : Prog Q A α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_and {P P' : α → Prop} {p : Prog Q A α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem via_bind_congr {P : α → Prop} {p : Prog Q A α} (hp : Leaves P p) (h : (x : Q) → Prog Q' A' (A x))
    {g g' : α → Prog Q' A' β} (hg : ∀ a, P a → g a = g' a) : p.via h >>= g = p.via h >>= g' := by
  induction p with
  | ret a => exact hg a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih =>
    show (h x >>= fun r => (k r).via h) >>= g = (h x >>= fun r => (k r).via h) >>= g'
    rw [bind_assoc, bind_assoc]
    exact congrArg _ (funext fun r => ih r (hp r))
end Leaves

/-- Counts that hold from every state. -/
def Run.CountsAll (R : Run V f X) (qh₀ qs₀ qh qs : ℕ) : Prop := ∀ k,
  (R.before k).Calls (· matches .inl (.inl _)) qh₀ ∧ (R.before k).Calls Sum.isRight qs₀ ∧
  ∀ x, (R.after k x).Calls (· matches .inl (.inl _)) qh ∧ (R.after k x).Calls Sum.isRight qs

/-- For regular matrices and short keys. -/
theorem fixed_keys {k : OwnKeys f} (hA : ∀ i, Regularity.fine (k i).1.2 ≤ 1)
    (hs : ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) {R : Run V f X} {qh₀ qs₀ qh qs N : ℕ}
    (hR : R.CountsAll qh₀ qs₀ qh qs) (hN : qh₀ + (2 * L + 2) * qs₀ + qh + (2 * L + 2) * qs + 4 = N) {m : Bytes}
    (hm : m.length ≠ 768) :
    run ν ((R.before (shown k)).via (signer ν L k)) empty (fun x G => run ν ((R.after (shown k) x).via (signer ν L k)) G
      fun s G' => run ν (accepts (World.romWith ν).hash 55 x.1 m s) G' fun v _ =>
        ind (v ∧ ∀ i, x.1.encode ≠ code (shown k) i)) ≤
    run ν ((R.before (shown k)).via (signer ν L k)) empty (fun x G =>
      run ν ((R.after (shown k) x).serve (player ν L (shown k)) []) G
        fun s G' => run ν (accepts (World.romWith ν).hash 55 x.1 m s.1) G' fun v _ => ind v) +
    (qs * (L * (2 * N * tiny)) + (N * (N + f) : ℕ) / 2 ^ 512) := by
  have small : Sim.Small 0 (empty : Sim.Tab ν) := by simp [Sim.Small, cell, empty]
  obtain ⟨b1, b2, ha⟩ := hR (shown k)
  have cb := calls_signer (ν := ν) (L := L) (k := k) b1 b2
  have clash := clash_le (ν := ν) (heads_card (k := shown k)) (calls_bind cb fun x => calls_bind
    (calls_player (ν := ν) (L := L) (k := shown k) (ha x).1 (ha x).2 []) fun s => calls_accepts x.1 m s.1 calls_hash 55) small
  rw [ind_neg (p := Clash _ empty) (by rintro ⟨x, o, e, -⟩; cases e), zero_add] at clash
  replace clash := ((run_bind _ _).trans (congrArg _ (funext fun _ => funext fun _ => run_bind _ _))).ge.trans clash
  have le : qh₀ + (2 * L + 2) * qs₀ + (qh + (L + 2) * qs + 4 * 1) ≤ N := by
    have : (L + 2) * qs ≤ (2 * L + 2) * qs := Nat.mul_le_mul_right _ (by omega)
    omega
  replace clash := clash.trans (ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul le
    (show _ ≤ N + f by omega))) _)
  calc _ ≤ run ν ((R.before (shown k)).via (signer ν L k)) empty fun x G =>
        run ν ((R.after (shown k) x).serve (player ν L (shown k)) []) G (fun s G' =>
          run ν (accepts (World.romWith ν).hash 55 x.1 m s.1) G' fun v G'' => ind v + ind (Clash (heads (shown k)) G'')) +
        qs * (L * (2 * N * tiny)) := by
        refine run_mono _ fun x hx => ?_
        have h := hybrid (ν := ν) (L := L) hA hs (N := N) (m := 4)
          (φ := fun s T G => run ν (accepts (overlay ν T) 55 x.1.1 m s) G fun v _ =>
            ind (v ∧ ∀ i, x.1.1.encode ≠ code (shown k) i))
          (fun s => smooth_accepts x.1.1 m s _) (ha x.1).1 (ha x.1).2 (small.run cb hx) (by omega)
        refine h.trans (add_le_add_left ?_ _)
        exact val_mono (φ' := fun s _ G => run ν (accepts (World.romWith ν).hash 55 x.1.1 m s) G fun v G'' =>
            ind v + ind (Clash (heads (shown k)) G''))
          (fun s T G g => g.elim (fun b => (run_le _ fun _ _ => ind_le_one _).trans (one_le_clash b _ _))
            fun g => final_le g _ hm s) _ (.inr fun _ h => absurd h List.not_mem_nil)
    _ ≤ _ := by
        simp only [run_add_const, run_add]
        rw [add_assoc, add_comm _ (qs * _ : ℝ≥0∞)]
        gcongr
        exact clash

theorem loss_eq (f L qh₀ qs₀ qh qs : ℕ) : let N := qh₀ + (2 * L + 2) * qs₀ + qh + (2 * L + 2) * qs + 4
    (qs * (L * (2 * (N : ℕ) * tiny)) + (N * (N + f) : ℕ) / 2 ^ 512 : ℝ≥0∞).toReal =
      loss f L qh₀ qs₀ qh qs - f / 2 ^ 395 := by
  intro N
  unfold tiny loss
  generalize 6142 = j, 512 = k, 395 = i
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, N]
  push_cast; ring

theorem any_all (κ : PMF (OwnKeys f)) {qh₀ qs₀ qh qs : ℕ} (R : Run V f X) {m : Common.Bytes}
    (hs : ∀ k ∈ κ.support, ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) (hR : R.CountsAll qh₀ qs₀ qh qs)
    (hm : m.length ≠ 768) : (World.romWith ν).env.Pr (honest ν κ L R m) ≤ (World.romWith ν).env.Pr (attack ν κ L R m) +
      (loss f L qh₀ qs₀ qh qs - f / 2 ^ 395) + (κ.toOuterMeasure {k | ∃ i, 1 < Regularity.fine (k i).1.2}).toReal := by
  rw [pr_eq_run, pr_eq_run, ← loss_eq, ← mean_ind]
  simp only [honest, attack, run_bind, run_sample, run_pure]
  have top : mean κ (fun k => run ν ((R.before (shown k)).via (signer ν L k)) empty fun x G =>
      run ν ((R.after (shown k) x).serve (player ν L (shown k)) []) G fun s G' =>
        run ν (accepts (World.romWith ν).hash 55 x.1 m s.1) G' fun v _ => ind v) ≠ ⊤ :=
    mean_ne_top _ fun k => run_le _ fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _
  rw [← ENNReal.toReal_add top (by unfold tiny; finiteness)]
  refine toReal_le_add (ENNReal.add_ne_top.2 ⟨top, by unfold tiny; finiteness⟩) (mean_ind_ne_top _ _) ?_
  refine (mean_le_add_bad κ (B := fun k => ∃ i, 1 < Regularity.fine (k i).1.2)
    (fun k => run_le _ fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _)
    fun k hk hb => fixed_keys (fun i => not_lt.1 fun h => hb ⟨i, h⟩) (hs k hk) hR rfl hm).trans ?_
  rw [mean_add_const]

theorem anyMatrix_holds : ClaimAnyMatrix := by
  intro Z V ν f X κ L qh₀ qs₀ qh qs R m hs hR hm
  let ok k x := (R.after k x).Calls (· matches .inl (.inl _)) qh ∧ (R.after k x).Calls Sum.isRight qs
  let R' : Run V f X := ⟨R.before, fun k x => if ok k x then R.after k x else pure ⟨[], 0, fun _ => false⟩⟩
  have h := any_all (ν := ν) (L := L) κ R' hs (qh₀ := qh₀) (qs₀ := qs₀) (qh := qh) (qs := qs) (fun k =>
    ⟨(hR k).1, (hR k).2.1, fun x => by simp only [R']; split_ifs with c; exacts [c, ⟨trivial, trivial⟩]⟩) hm
  have e1 : honest ν κ L R' m = honest ν κ L R m :=
    congrArg _ (funext fun k => via_bind_congr (hR (shown k)).2.2 _ fun x hx => by
      rw [show R'.after (shown k) x = R.after (shown k) x from if_pos hx])
  have e2 : attack ν κ L R' m = attack ν κ L R m :=
    congrArg _ (funext fun k => via_bind_congr (hR (shown k)).2.2 _ fun x hx => by
      rw [show R'.after (shown k) x = R.after (shown k) x from if_pos hx])
  rwa [e1, e2] at h

theorem claim_holds : Claim := by
  intro Z V ν f X κ L qh₀ qs₀ qh qs R m hs hA hR hm
  have h := anyMatrix_holds Z V ν f X κ L qh₀ qs₀ qh qs R m hs hR hm
  have b : (κ.toOuterMeasure {k | ∃ i, 1 < Regularity.fine (k i).1.2}).toReal ≤ f / 2 ^ 395 := by
    rw [← mean_ind]
    refine (ENNReal.toReal_mono (b := f * (2 ^ 395)⁻¹) (by finiteness) ?_).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
        div_eq_mul_inv])
    refine (mean_mono _ fun k _ => ind_mono fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, h⟩).trans
      ((mean_ind_exists_le _ _ fun i (k : OwnKeys f) => 1 < Regularity.fine (k i).1.2).trans
        ((Finset.sum_le_card_nsmul _ _ (2 ^ 395)⁻¹ fun i _ => ?_).trans (by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
    rw [← mean_map κ (fun k => (k i).1.2) fun A => ind (1 < Regularity.fine A), hA i]
    exact irregular
  linarith

theorem calls_holds : ClaimCalls := fun _ _ _ _ _ _ _ _ _ h1 h2 => calls_player h1 h2 []

set_option exponentiation.threshold 600 in
theorem size_holds : Size := by
  unfold Size loss
  have h : (2 : ℝ) ^ 600 ≤ 2 ^ 6142 := pow_le_pow_right₀ one_le_two (by omega)
  generalize (2 : ℝ) ^ 6142 = D at h
  refine (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h) _) _).trans ?_
  push_cast; norm_num

end LowerBounds.Resharing.Bytes
