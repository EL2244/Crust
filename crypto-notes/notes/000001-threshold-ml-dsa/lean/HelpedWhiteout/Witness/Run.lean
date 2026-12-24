import HelpedWhiteout.Witness.RunPlay
import ShortLived.Proof.Ledger
/-! # The honest run plays through, and signs when the draws are narrow -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting} {M S : Finset (Party G)} {H : Bytes → Out} {msg : Bytes} {f : Output 1} {s : Mem G}

/-- An event that follows from the end of the run has probability 1. -/
theorem odds_honest (ok : Ready G M S) (msg : Bytes) (E : Event G 1) (h : ∀ (H : Bytes → Out) (a : Rho × Mat), ∀ k ∈ G.key.support, ∀ f s,
    let pk := PK.of a (image a.2 k)
    Ends H pk k.1 M S msg f s → E f (∀ i, PassAt H pk f.msg (f.sig i)) (fun i => readAt H pk f.msg (f.sig i)) s) :
    odds (honest M S msg) E = 1 := by
  refine odds_one _ _ fun g a y hy => ?_
  simp only [dealer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
  obtain ⟨k, hk, F, -, key, -, rfl⟩ := hy
  exact (run_honest ok _ _ rfl k.1 F rfl msg).mono fun f s _ e => h _ a k hk f s e
theorem Ends.played {pk s₁ ok} (h : Ends H pk s₁ M S msg f s) : Played M S f ok (fun i => readAt H pk f.msg (f.sig i)) s := by
  obtain ⟨rq, y, w, ct, c, -, -, mu, -, hc, rfl, c₁, c₂, ans, n, sig, disks⟩ := h
  exact ⟨rq, c, ⟨_, hc.symm⟩, c₁, c₂, ans, n, fun k => ⟨mu.symm, by simp only [readAt, sig k, combine, hc]⟩, disks⟩
theorem budget_ge : ∀ m ∈ List.range' 2 99, 640 ≤ Rows.budget m := by decide +kernel
theorem ready_rows {N T f m most C pick} {M S : Finset (Fin N)} (hf : f < T) (hN : N ≤ 128) (h2 : 2 ≤ m) (h100 : m ≤ 100) (hm : 1 ≤ most)
    (hM : #M = m) (hS : T ≤ #S) (sub : S ⊆ M) (dis : Disjoint M C) : Ready (Rows.setting N T f m most C pick) M S := by
  refine ⟨⟨?_, hf, hm, ?_⟩, hM, hS, sub, dis⟩
  · show N < if m ≤ 50 then 2 ^ 18 - 5 else 2 ^ 19 - 1
    split <;> omega
  · have := card_le_card sub
    exact (budget_ge m (List.mem_range'_1.2 ⟨h2, by omega⟩)).trans (Nat.le_mul_of_pos_left _ (show 0 < m - f by omega))
theorem plays : Plays :=
  ⟨fun _ _ _ msg ok => odds_honest ok msg _ fun _ _ _ _ _ _ e => e.played, fun _ _ _ _ _ _ _ _ _ => ready_rows,
    fun _ _ h => ready_rows one_lt_two (by norm_num) (by norm_num) (by norm_num) h rfl le_rfl (subset_univ _) (disjoint_empty_right _)⟩

theorem passAt_of {pk σ} (h : verify (fun x => (pure (H x) : Closed Out)) pk msg σ = pure True) : PassAt H pk msg σ := by
  rw [verify_fixed] at h
  exact of_eq_true (Prog.ret.inj h)
/-- With narrow draws both tests of the verifier pass. -/
theorem Ends.passes {a k η γ} (hM : #M = G.m) (small : Small G η γ) (hk : k ∈ G.key.support)
    (h : Ends H (.of a (image a.2 k)) k.1 M S msg f s) (i) : PassAt H (.of a (image a.2 k)) f.msg (f.sig i) := by
  obtain ⟨rq, y, w, ct, c, hy, hw, mu, hct, hc, rfl, -, -, -, -, sig, -⟩ := h
  obtain ⟨key, piece, hp, hb⟩ := small
  replace hw : w = dec (∑ i ∈ M, enc G.b (image a.2 (y i))) := hw
  have sum {n : ℕ} (v : Party G → Vec n ℤ) (h : ∀ i ∈ M, size (v i) ≤ γ) : size (∑ i ∈ M, v i) ≤ G.m * γ :=
    (size_sum_le ..).trans ((sum_le_card_nsmul _ _ _ h).trans_eq (by rw [hM, smul_eq_mul]))
  have e₁ : (∑ i ∈ M, y i).1 = ∑ i ∈ M, (y i).1 := Prod.fst_sum
  have z₁ : size (scale c k.1 + (∑ i ∈ M, y i).1) ≤ 49 * η + G.m * γ := (size_add_le ..).trans (add_le_add
    (hc ▸ size_scale_challenge_int _ (key k hk).1) (e₁ ▸ sum _ fun i m => by obtain ⟨v, e⟩ := hy i m; exact e ▸ (piece v).1))
  have z₂ : size (scale c k.2 + (∑ i ∈ M, y i).2) ≤ 49 * η + G.m * γ := (size_add_le ..).trans (add_le_add
    (hc ▸ size_scale_challenge_int _ (key k hk).2) (Prod.snd_sum (f := y) ▸ sum _ fun i m => by obtain ⟨v, e⟩ := hy i m; exact e ▸ (piece v).2))
  obtain ⟨g₁, -, g₃, g₄⟩ := gaps G a k c M y (by omega)
  have low : size (scale c (low (image a.2 k))) ≤ 49 * 4096 := hc ▸ size_scale_challenge_int _ (size_low_le _)
  have err : size (centred (w - image a.2 (∑ i ∈ M, y i))) + (49 * η + G.m * γ) < 61184 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (G.b + 1)) ?_
    rw [hM, ← hw] at g₄
    rw [mul_add]; omega
  rw [← hw] at g₁ g₃
  have := Wit.passes G H (.of a (image a.2 k)) f.msg w (modp (scale c k.1 + (∑ i ∈ M, y i).1))
  dsimp only at this
  rw [← mu, ← hct, ← hc] at this
  rw [sig i, ← e₁]
  refine passAt_of (this ?_ ?_).1
  · have := (size_add_le _ _).trans (add_le_add z₁ (size_offset (G.pick a.2 w)))
    rw [← g₁] at this
    exact this.trans_lt (by omega)
  · rw [g₃]
    have := (size_centred_modq _).trans ((size_sub_le _ _).trans (add_le_add z₂ low))
    exact (size_add _ _).trans_lt (by omega)
theorem completes : Completes := by
  refine ⟨fun G M S msg η γ ok small => odds_honest ok msg _ fun H a k hk f s e => ⟨e.played, e.passes ok.2.1 small hk, fun hP => ?_⟩,
    fun pick => ⟨⟨⟨(by norm_num : 3 < 2 ^ 18 - 5), one_lt_two, le_rfl, (by decide +kernel : 2402 ≤ (3 - 1) * Rows.budget 3)⟩, rfl, le_rfl,
      subset_univ _, disjoint_empty_right _⟩, fun _ => Stock.key_short, fun v => ⟨size_le_iff.2 fun i => ?_, size_le_iff.2 fun i => ?_⟩,
      (by norm_num : 2 * (49 * 4 + 3 * 255) < 2 ^ 18 - 5), (by decide +kernel :
        2 ^ (Rows.bits 3 + 1) * (49 * 4 + 3 * 255) + 3 * q + 2 ^ Rows.bits 3 < 2 ^ (Rows.bits 3 + 1) * 61184)⟩⟩
  · obtain ⟨-, -, -, ct, c, -, -, -, -, rfl, -, -, -, -, n, -⟩ := e
    exact n.2 fun j => (ShortLived.chargeBounds _ j).2.trans (Nat.mul_le_mul_right _ hP)
  · exact Nat.le_of_lt_succ (v (.castAdd _ i)).isLt
  · exact Nat.le_of_lt_succ (v (.natAdd _ i)).isLt
theorem signs : Signs := ⟨passes, gaps, completes⟩
end HelpedWhiteout.Wit
