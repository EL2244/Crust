import RimeCapped.Proof.Any.End.Undrawn
import RimeCapped.Proof.End.Flips
/-! # Any T of N: wins at written inputs, summed over the teams and their members -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function Common Row
open RimeCapped.End (Table hro mean_tsum)
open scoped ENNReal
namespace End
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq}

theorem mem_play {p : Core.Player G} {x : Joint S × Table} (h : Sound g x) {r} (hr : r ∈ (lawWith hro (play a shown img p x.1) x.2).support) :
    (∃ T, Sound g (r.1.1, T)) ∧ (r.1.2.2.2 → ¬ r.1.1.s.lost ∧ ∃ w, r.1.2.2.1 = r.1.2.1 ++ w1Encode w) := by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨⟨y.2, lawWith_serve_inv (Inv := fun u T => Sound g (u, T)) (fun c u T h r hr => ?_) p h y hy⟩, mem_finish hz⟩
  exact h.step (a := a) (shown := shown) (img := img) (c := c) (r := (r.1.1, r.1.2, r.2)) ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
/-- An input fixes the team that was aimed at it, and the coins fix the member. -/
theorem tails_le (p : Core.Player G) {x : Joint S × Table} (h : Sound g x) :
    ∑' j : Name G × Party G, val a shown img (Tails j.1 j.2) p x ≤ val a shown img Sim.Unwritten p x := by
  unfold val
  rw [← mean_tsum]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨⟨T, s⟩, e⟩ := mem_play h hr
  by_cases f : ∃ j : Name G × Party G, r.1.2.2.2 ∧ Tails j.1 j.2 r.1.1.s r.1.2.1 r.1.2.2.1
  · obtain ⟨⟨m, i⟩, v, w, t, I, e1, e2, e3, e4⟩ := f
    refine (tsum_eq_single (m, i) fun ⟨m', i'⟩ hj => ind_neg fun ⟨_, _, t', I', f1, f2, f3, f4⟩ => hj ?_).trans_le
      (ind_mono fun v => ⟨v.1, v.2.1⟩)
    obtain rfl : m' = m := s.unique (e v).1 _ _ _ _ _ _ f1 f2 e1 e2 rfl
    cases e1.symm.trans f1
    exact congrArg _ (by_contra fun n => (f4 _ f3).1 ((e4 _ f3).2 n) rfl)
  · rw [tsum_congr fun j => ind_neg fun v => f ⟨j, v⟩, tsum_zero]; exact bot_le
theorem approval_le (p : Core.Player G) {x : Joint S × Table} (h : Sound g x) :
    val a shown img (Sim.New .approval) p x ≤ val a shown img Sim.Unwritten p x := by
  refine mean_mono _ fun r hr => ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 fun w => ?_⟩
  obtain ⟨⟨T, s⟩, e⟩ := mem_play h hr
  obtain ⟨⟨mu, m, w', e'⟩, -⟩ := s.written _ w
  obtain ⟨-, w'', e⟩ := e v.1
  have n : r.1.2.1 ∉ r.1.1.s.log.aimed := by simpa only [Sim.New, RimeCapped.Core.New, if_true] using v.2
  exact n ((commitment_inj (e.symm.trans e')).1 ▸ m)
theorem released_le (p : Core.Player G) {x : Joint S × Table} (h : Sound g x) : val a shown img (Sim.New .released) p x ≤
    val a shown img Sim.Unwritten p x + ∑' j : Name G × Party G, val a shown img (Heads j.1 j.2) p x := by
  unfold val
  rw [← mean_tsum, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  by_cases w : (r.1.1.s.written r.1.2.2.1).isSome
  swap; · exact le_add_right (ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 w⟩)
  obtain ⟨⟨T, s⟩, -⟩ := mem_play h hr
  obtain ⟨-, m, t, I, e1, e2, e3⟩ := s.written _ w
  by_cases f : ∀ n, Member t n → ∃ v, r.1.1.s.log.attempts n = some v ∧ Sent v.stage
  · rw [ind_neg fun v => ?_]; exact bot_le
    have n : r.1.2.2.1 ∉ r.1.1.s.log.flagged := by simpa only [Sim.New, RimeCapped.Core.New, reduceCtorEq, if_false] using v.2
    exact n (s.flagged m t _ e1 e2 f)
  · obtain ⟨⟨i, j⟩, hn⟩ := not_forall.1 f
    obtain ⟨⟨hi, hj⟩, hn⟩ := Classical.not_imp.1 hn
    obtain rfl : j = t.num i := hj
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum (m, i)))
    exact ind_mono fun v => ⟨v.1, t, I, e1, e2, e3, hi, hn⟩
theorem val_flip (hM : 1 < G.ρ.M) (x φ : Centre) (w : Win) (p : Core.Player G) (g : Seed → Out) :
    val a shown img (Sim.New w) p (start (own G x φ), preload g) ≤
      .ofReal (flip G.ρ w) * val a shown img Sim.Unwritten p (start (own G x φ), preload g) := by
  have h : Sound (fun y => g fun i => y.getD i 0) (start (own G x φ), preload g) := ⟨fun y hy => if_pos hy,
    fun y hy e => by simp [preload, hy] at e, nofun, nofun, nofun, nofun, fun _ => nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  cases w with
  | approval => simpa only [flip, ENNReal.ofReal_one, one_mul] using approval_le p h
  | released =>
    have m := sub_pos.2 hM
    rw [flip, show G.ρ.M / (G.ρ.M - 1) = 1 + 1 / (G.ρ.M - 1) by field_simp; ring, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, add_mul, one_mul]
    refine (released_le p h).trans (add_le_add_right ((ENNReal.tsum_le_tsum fun j => undrawn hM p _ _ h (Nat.zero_le _)).trans ?_) _)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tails_le p h) _
end End

theorem flips : Flips := fun G hM x φ a shown img w B => by
  rw [Outer.law_preload, Outer.law_preload, ← mean_mul]
  refine mean_mono _ fun g _ => ?_
  rw [End.run_eq, End.run_eq]
  exact End.val_flip hM x φ w B g
end RimeCapped.Any
