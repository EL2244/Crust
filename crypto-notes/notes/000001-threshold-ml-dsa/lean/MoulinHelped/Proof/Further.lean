import MoulinHelped.Model.Further
import MoulinHelped.Proof.All
import MoulinHelped.Proof.Findings.AuditRunEnd
import MoulinHelped.Proof.Findings.DrawsHand
import MoulinHelped.Proof.Findings.FamilyJoin
import MoulinHelped.Proof.Findings.MidHit
import MoulinHelped.Proof.Findings.UnionMine
import MoulinHelped.Proof.KeyOnly.RowTop
import MoulinHelped.Proof.Packed.FindRare
import MoulinHelped.Proof.RealXAll
open Common.Hop MoulinMajority.Reduction MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Further
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Find _root_.Real
open Common (Layer)
open Common.Hop (tools)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Chain (eTable_le moves_le)
open scoped ENNReal
set_option exponentiation.threshold 6000

theorem nestedBound : NestedBound := fun G ok hR hb ho A n d h M Y hA hs hn hM hY => by
  intro x
  set T : ℝ := 1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) with hT
  have sum (c : ℕ → ℕ → ℝ → ℝ) : bound G.caps Chain.law21 4096
      ((Up.mixed n d h c).under id (1024 * (M + 2))) (32 * (M + 2)) ((simulator G).run A.shadow) ≤ G.maxKeys * T := by
    refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul]; rfl)
    have c := core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) ho (n := n) (d := d) (h := h)
      (k := 34 * (G.maxAttempts + 32 * (M + 2)) + 74 + 1 * (1024 * (M + 2))) (by omega) _ (hY κ (mem_range.1 hκ))
    refine add_le_add eTable_le (mul_le_mul (moves_le (Nat.zero_le _)) ?_ (rpow_nonneg (core_nonneg ..) _)
      (by norm_num))
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow (core_nonneg ..) c (by norm_num)
  have S0 : 0 ≤ (G.maxKeys : ℝ) * T := by
    rcases Nat.eq_zero_or_pos G.maxKeys with h0 | hp
    · rw [h0, Nat.cast_zero, zero_mul]
    · have Y0 : 0 ≤ Y := (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg).trans (hY 0 hp)
      have a : 0 ≤ (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) := rpow_nonneg (by positivity) _
      have b : 0 ≤ (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) :=
        rpow_nonneg (by positivity) _
      exact mul_nonneg (Nat.cast_nonneg _) (by rw [hT]; positivity)
  have r0 : 0 ≤ samplerFactor G := (exp_pos _).le
  have t (c : ℕ → ℕ → ℝ → ℝ) : checkError G + samplerFactor G * bound G.caps Chain.law21 4096
      ((Up.mixed n d h c).under id (1024 * (M + 2))) (32 * (M + 2)) ((simulator G).run A.shadow) ≤ x := by
    refine add_le_add (le_rfl) ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sum c) r0).trans (mul_le_mul_of_nonneg_right (ratio_le hR hb) S0)
  have b := security.2.2.1 G 4096 ok (by norm_num) (by norm_num)
  refine ⟨(b.2.2 A n d h M hA hs).1.trans (t (Gains.quantum n d h).collide), fun e r => ?_⟩
  obtain ⟨c, v, u⟩ := Up.ranged_gains tools hA r
  obtain ⟨u0, u1⟩ := u 1 (1024 * (M + 2)) (.inl rfl) (by omega)
  exact (b.1 _ _ M v hs).2.trans (add_le_add (t c) (le_trans (le_mul_of_one_le_left u0 (by norm_num)) u1))

theorem anyj {I Q α' I' Q' α'' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α' I' R' α''} {o o'}
    {data : L.σ → T} {fits c w j j'} (h : Hop.Shaped L o o' data fits c w j False) : Hop.Shaped L o o' data fits c w j' False := by
  obtain ⟨ans, Inv, r, s, f, _⟩ := h
  exact ⟨ans, Inv, r, s, f, fun h => h.elim⟩
theorem keyOnlyRows : KeyOnlyCalls := fun G k all κ hk => by
  intro C
  obtain ⟨⟨e, m, -, -⟩, e', m', -, -⟩ := (KeyOnly.shapes G κ).2.1 all
  refine ⟨(anyj (j' := 2) ((Shaped.comp'' tools lasts (by omega) (ByteMove.leads_reducer ByteMove.reducer_steps hk) (anyj m)).mono
    (w' := 2 ^ 40 + (2 ^ 30 + 1) * 4522) (le_of_eq (by norm_num)) fun _ d => d.2)).solver''' tools lasts (fun A => ?_) rfl
    (fun h => h.elim) fun h => h.elim, (anyj (j' := 2) ((Shaped.comp'' tools lasts (by omega) (ByteMove.leads_reducer ByteMove.reducer_steps hk)
    (anyj m')).mono (w' := 2 ^ 40 + (2 ^ 30 + 1) * 4522) (le_of_eq (by norm_num)) fun _ d => d.2)).solver''' tools lasts (fun A => ?_) rfl
    (fun h => h.elim) fun h => h.elim⟩
  · rw [tools.composes]; exact e _
  · rw [tools.composes]; exact e' _
theorem solvers : Solvers := ⟨security.2.2.2.2.1, ByteMove.host, ByteMove.rows, keyOnlyRows⟩

theorem findBatch : FindBatch := findBatch_of
  (earlyHit_of keeps planned midTied (hitFixed_of hitRid)
    (fixedRare_of (shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (quietHit planned)) (earlyAudit_of keeps planned)
theorem oneBatch : OneBatch := fun G B c n hG hc => by
  have hρ := planned G hG
  refine le_trans (chance_le_of_fixed _ _ eps ENNReal.ofReal_ne_top fun g => ?_) (le_of_eq ?_)
  · refine le_trans (le_of_eq (ends G _ g _ (once B c n) hG fun _ _ _ => rfl).2) ?_
    unfold worth once
    rw [Shared.Gauss.Tool.Hyb.val_map]
    refine le_trans (val_mono_reach g (fin' := fun (r : ((Option (Finding G) × Bool) × CoordRuns G) × B.σ) _ =>
      if ∃ f ∈ r.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) (fun r z _ => ?_) _ _ .refl) ?_
    · unfold paid
      by_cases h1 : z.2.2 = true
      · rw [if_pos h1]; exact bot_le
      · rw [if_neg h1]
        show (PMF.pure _ : PMF Bool) true ≤ _
        by_cases hb : ∃ f ∈ r.1.1.1, ¬ f.Nonempty
        · rw [if_pos hb]; exact PMF.coe_le_one _ _
        · rw [if_neg hb, decide_eq_false hb]; simp
    · simp only [StateT.run_bind]
      rw [serve_bind', Shared.Gauss.Tool.Hyb.val_bind]
      refine val_le_supp g _ _ _ _ fun rr hrr => ?_
      obtain ⟨r, z'⟩ := rr
      have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ _ .refl _ hrr
      have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) {} _ _
        (reaches_sane' hG hρ g .refl) (fun c hc => by simp at hc) _ hrr
      obtain ⟨a, b, f⟩ := hc r.1.1
      have := findBatch G g B _ _ r.1.1.key _ n r.1.2 r.2 z' hG f b a hz' hm'
      unfold hubChance at this
      convert this
      all_goals rfl
  · rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_neg (by norm_num), one_div]
end MoulinHelped.Further
