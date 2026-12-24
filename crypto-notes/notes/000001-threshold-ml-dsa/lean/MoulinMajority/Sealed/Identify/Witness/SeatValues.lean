import MoulinMajority.Sealed.Identify.Batch
import MoulinMajority.Sealed.Identify.Proof.BatchClose
import MoulinMajority.Proof.Correct.Rounding
import MoulinMajority.Witness.Correct.FullReady
/-! # The values of the batch of the witness follow the program -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Shared.Games Moulin Moulin.Proof
open MoulinMajority.Witness hiding honest Keys Ready Signs
open Moulin.Engine (nth)

attribute [local irreducible] batchProgram Block.nonce in
theorem shaped_of {key : KeyInfo} (hkey : key.committee = 0) {T : MoulinMajority.Table (trio 1)} {N κ} (hplain : More.Plain T)
    (hbe : BatchEarly key T (fun _ => 0) batchReplies N (fun _ => κ)) {u : Party (trio 1) → OutputShares}
    (hu : ∀ j y, y ≠ .key → y ≠ .pad → u j y = κ.out j (own' (tb key) T (fun _ => 0) j) y) : let v := secretOf (tb key).parties (tb key).f u
      Shaped (tb key).row v κ.revealed ∧ ∀ τ y, κ.revealed τ = some y → ∀ g < 2816, v (.nonce τ) g = (y g, 0) := by
  intro v
  have hok := tb_ok key hkey
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  have hA := agree_ownOf (tb key) T (dithOf (tb key) fun _ => 0)
  obtain ⟨r₂, out, -, rfl, hsq, -, hgives, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done ⟨0, by decide⟩)
  rw [tb_run] at hsem hgives
  set w := Find.totals (tb key) (ownOf (tb key) T (dithOf (tb key) fun _ => 0)) with hw
  obtain ⟨ys, P, hP, hl⟩ := hsem _ (Prog.semBatch_of Prog.semCoins' _ r₂.sum 4 _ w le_rfl (by norm_num) dvd_rfl (live_lt (tb key) r₂ (by show 0 < 4; norm_num)))
  obtain ⟨-, htold, -, hval⟩ := hl fun n hn => Prog.progSignAt_unit (by rw [(hsq n hn).1]; exact pow_ne_zero 2 (hsq n hn).2) (by rw [(hsq n hn).1, sq])
  have val (y k) (h1 : y ≠ .key) (h2 : y ≠ .pad) : (v y k).1 = MoulinMajority.read w (out.shared y k) := by
    obtain ⟨α, hα, hα0⟩ := held_curve_at (tb key) (own' (tb key) T fun _ => 0) (trio_ok 1) hok rfl hA (tb_seats key) (out.shared y k)
    have := Correct.tot_fst (trio_ok 1) hok (E := u) (y := y) (k := k) (n := 0) (x := 0) (c := fun m _ => (α m, 0)) fun j hj => by
      rw [hu j y h1 h2, add_zero, vals_curve_fst]; exact hα j (mem_univ _)
    rw [add_zero] at this
    exact this.trans hα0
  refine ⟨⟨zOf 4 ys (progSignAt r₂.sum w), fun τ hτ => ?_⟩, fun τ y hy g hg => Prod.ext ?_ ?_⟩
  · have t : toldOf 4 ys τ := (htold τ).1 (Option.isSome_iff_ne_none.2 hτ)
    have nx (k) := (val (.nonce τ) k nofun nofun).trans ((hval hP _ k).trans (if_pos t))
    have km (k) : (v .keyMask k).1 = mOf 4 w k := (val .keyMask k nofun nofun).trans (hval hP _ k)
    refine ⟨t.1.trans (by norm_num), fun k _ => nx k, fun k hk => ?_, (val (.noise τ) 0 nofun nofun).trans ((hval hP _ 0).trans (if_pos t)), fun j _ => ?_⟩
    · rw [val (.cross τ) k nofun nofun, hval hP, funext nx, funext km]; exact (if_pos t).trans (if_pos hk)
    · rw [val (.noise τ) _ nofun nofun, hval hP, Nat.add_comm]; exact if_pos t
  · have hk : w true (2816 * candidateOf (tb key) r₂ τ + g) = 0 := by
      have z (j) : (tb key).plan.points (tb key) j (ownOf (tb key) T (dithOf (tb key) fun _ => 0) j) true = 0 := hplain.kept (tb key) (fun _ => 0) j
      simp only [hw, Find.totals, z]
      simp [through]
    rw [val (.nonce τ) g nofun nofun, hgives _ (More.batching_told _ _ _ _ _) τ y hy g hg, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one]
    exact (congrArg (· + y g) hk).trans (zero_add _)
  · have z (j) : (u j (.nonce τ) g).2 = 0 := by
      rw [hu j (.nonce τ) nofun nofun]; simp only [Plan.ended]
      split_ifs
      · rw [hplain.kept]; rfl
      · rfl
    simp only [v, secretOf, through, Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, smul_eq_mul, Prod.snd_mul, z, mul_zero, sum_const_zero]
theorem near_more {m g n n' : ℕ} {x e y : Fin m → ℤ} (h : Close g n x e y) (l : n ≤ n') : Close g n' x e y := fun k =>
  (h k).trans (by have : (n : ℝ) ≤ n' := by exact_mod_cast l
                  gcongr)
/-- With no mask and no dither, the rounding of the nonce is near it. -/
theorem lift_plain {G : Setup} (t : Task G) {y : ℕ → Moulin.Fp} {x : Pair} (h : both y = modP x) {n : ℕ} (hn : 1 ≤ n) : let r := rounded t y 0
    ∃ z : Pair, (modq r.1, modq r.2) = (modq z.1, modq z.2) ∧ Close t.row.sc1 n x.1 0 z.1 ∧ Close t.row.sc2 n x.2 0 z.2 := by
  obtain ⟨y₁, a1, b1⟩ := Shape.part_close (Correct.row_eq t).1 (∅ : Finset Unit) 0 0 x.1
  obtain ⟨y₂, a2, b2⟩ := Shape.part_close (Correct.row_eq t).2 (∅ : Finset Unit) 0 0 x.2
  simp only [sum_empty, zero_add, sub_zero, card_empty] at a1 a2 b1 b2
  refine ⟨(y₁, y₂), Prod.ext (funext fun k => ?_) (funext fun k => ?_), near_more b1 hn, near_more b2 hn⟩
  · show _ = (y₁ k : Fq)
    rw [a1 k, rounded, h, zero_add]; rfl
  · show _ = (y₂ k : Fq)
    rw [a2 k, rounded, h, zero_add]; rfl
end MoulinMajority.Sealed.Identify
