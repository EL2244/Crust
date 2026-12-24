import Ml87.Glaze.Game.Proof.Honest.WholeOracles
import Ml87.Glaze.Game.Proof.Honest.Choices
-- A copy of `Glaze.Game.Proof.Honest.WholeSigns` at the constants of ML-DSA-87.
/-! # The honest run over the argument: from one attempt to a positive chance of a signature -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {J : Job Γ} {last : Party Γ.ρ} {ι β : Type}

theorem mem_pi [Fintype ι] {p : ι → PMF β} {x : ι → β} : x ∈ (pi p).support ↔ ∀ i, x i ∈ (p i).support := by
  simp only [PMF.mem_support_iff, pi_apply, prod_ne_zero_iff, mem_univ, true_imp_iff]
theorem mem_each {n : ℕ} {p : Fin n → PMF β} {x : Fin n → β} (h : ∀ i, x i ∈ (p i).support) : x ∈ (each n p).support :=
  pi_eq_each p ▸ mem_pi.2 h
/-- The table extends `g`, gives each member one twist, and lets each work pass at once. -/
def Wanted (g : Table Γ) (ω : Party Γ.ρ → Twist Γ.R) : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Hashes₃ Γ y → Prop
  | .inl x, v => v = g (.inl x)
  | .inr (.inl (.inl z)), v => v = g (.inr z)
  | .inr (.inl (.inr (.tossOut _ i _))), v => v = ω i
  | .inr (.inr (.finish ..)), v => v.1 = 0 ∧ v.2.Nonempty
  | _, _ => True
theorem exists_wanted {g : Table Γ} (hg : ∀ y, g y ∈ (laws y).support) {ω} (hω : ω ∈ (tossed Γ.ρ Γ.R).support) :
    ∃ G : Table₄ Γ, ∀ y, G y ∈ (laws₃ y).support ∧ Wanted g ω y (G y) := by
  refine Classical.skolem (p := fun y v => v ∈ (laws₃ y).support ∧ Wanted g ω y v) |>.1 ?_
  rintro (x | (z | z) | z)
  · exact ⟨_, hg (.inl x), rfl⟩
  · exact ⟨_, hg (.inr z), rfl⟩
  · cases z
    case tossOut _ i _ => exact ⟨ω i, by rw [tossed, indep_eq_pi] at hω; simpa only [laws₃, Ora₂.law] using mem_pi.1 hω i, rfl⟩
    all_goals exact (PMF.support_nonempty _).imp fun _ h => ⟨h, trivial⟩
  · cases z
    case finish =>
      obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 27) (by simp)
      have m := PMF.mem_support_uniformOfFintype ((0, S) : Fin 4096 × Finset (Fin 8192))
      refine ⟨(0, S), ?_, rfl, card_pos.1 (hS.symm ▸ by norm_num)⟩
      simp only [laws₃, Ora₃.law]
      rw [given, dif_pos ⟨_, hS, m⟩]
      exact (PMF.mem_support_filter_iff _).2 ⟨hS, m⟩
    all_goals exact (PMF.support_nonempty _).imp fun _ h => ⟨h, trivial⟩
/-- A signature that one plain attempt can give under a table can come from the run with no parties. -/
theorem signed_mem (K : 0 < Γ.ρ.K) (B : 0 < J.B) {a d σ} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) {g : Table Γ}
    (hg : ∀ y, g y ∈ (laws y).support) (h : ∀ m, (True, some (some σ)) ∈ (fixed g (plainAttempt J.S (a, image a.2 d.secret) d m)).support) :
    ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ Works G.three ∧
      ((a, image a.2 d.secret), some σ) ∈ (fixed G (runCode₃ J last (tossCalls J))).support := by
  replace h := h (muAt g.H (Public.pk (a, image a.2 d.secret)) J.M)
  simp only [fixed_plainAttempt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq, eq_iff_iff, iff_true] at h
  obtain ⟨e, he, ω, hω, E, hE, _, h, fits, rfl⟩ := h
  obtain ⟨G, hG⟩ := exists_wanted hg hω
  have low : G.two.low = g := funext fun | .inl x => (hG (.inl x)).2 | .inr z => (hG (.inr (.inl (.inl z)))).2
  have toss (s i n) : G.two.G (.tossOut s i n) = ω i := (hG (.inr (.inl (.inr (.tossOut s i n))))).2
  refine ⟨G, fun y => (hG y).1, fun t q v n => (hG (.inr (.inr (.finish t q v n)))).2, ?_⟩
  have all {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) := PMF.mem_support_uniformOfFintype x
  have draw (x) (i : J.S) : ∃ y ∈ (draws₃ G J d (coinsAt G J 0 last x i) i).support, y.1 = fun _ => e i :=
    let ⟨m, hm⟩ := PMF.support_nonempty _
    ⟨(_, m, 0, 0), (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => mem_pi.1 he i, (PMF.mem_support_bind_iff ..).2 ⟨m, hm,
      (PMF.mem_support_bind_iff ..).2 ⟨0, all _, (PMF.mem_support_map_iff ..).2 ⟨0, all _, rfl⟩⟩⟩⟩, rfl⟩
  choose y hy first using draw
  have coin : ((E.1 : Score), 0, 0, (E.1 : Score) • (0 : Ext), fun j => (0 : Four) j • (0 : Ext)) ∈ (Γ.row #J.S).values.support :=
    (PMF.mem_support_bind_iff ..).2 ⟨E, hE, (PMF.mem_support_bind_iff ..).2 ⟨0, all _, (PMF.mem_support_bind_iff ..).2 ⟨0, all _,
      (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  simp only [fixed_called₃, poolAt₃, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨a, all _, d, hd, 0, all _, _, ⟨_, mem_each fun _ => coin, _, mem_pi.2 (hy _), ?_⟩, rfl⟩
  simp only [afterDraws, rooted, first, fits, implies_true, if_true, tail, low, toss, ← Int.cast_add]
  refine (PMF.mem_support_map_iff ..).2 ⟨_, mem_each fun _ => mem_each fun _ => h, ?_⟩
  obtain ⟨B, eB⟩ := Nat.exists_eq_succ_of_ne_zero B.ne'
  obtain ⟨K, eK⟩ := Nat.exists_eq_succ_of_ne_zero K.ne'
  simp only [List.ofFn_const, eB, eK, List.replicate_succ, List.findSome?_cons, id, Option.join_some]
theorem signs₃_pos (complete : Complete) {Qa Qs Qr C} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (tame : Γ.R.Tame) (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr)
    (hl : last ∈ J.S) (good : last ∉ C) {G : Table₄ Γ} (sup : ∀ y, G y ∈ (laws₃ y).support) (works : Works G.three) {k σ}
    (m : (k, some σ) ∈ (fixed G (runCode₃ J last (tossCalls J))).support) : 0 < J.signs₃ Qa Qs Qr C last (· = k) := by
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((flagged_cpl complete row sized tame fit.1 fit.2.1 fit.2.2.2.2 hl (bad := (· ∈ C)) good G sup).imp
    fun _ _ e => e.resolve_left fun f => f.2 works)
  rw [PMF.map_id, ← fixed_map, ← play_flagged J last fit cap C G, fixed_map] at run
  obtain ⟨⟨r, w⟩, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (run ▸ m)
  obtain ⟨rfl, rfl⟩ : w.log.pub.1 = k ∧ r = some σ := Prod.ext_iff.1 e
  obtain ⟨ok, hok⟩ := (fixed G ((scheme₃ Γ).verify w.log.pub w.log.pub.1.pk J.M σ)).support_nonempty
  have mem (F : Prop → Public → Prop) (hF : F ok w.log.pub.1) :
      True ∈ (fixed G ((model₃ Γ Qa Qs Qr).game C (returns J.M F) (J.network₃ last))).support := by
    rw [Model.game, fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, hr, ?_⟩
    change _ ∈ (fixed G ((F · w.log.pub.1) <$> _)).support
    rw [fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨ok, hok, eq_true hF⟩
  have valid : ok := by
    by_contra c
    exact mem (fun ok _ => ¬ ok) c (Common.Env.law_fixed G _ ▸
      ((ENNReal.toReal_eq_zero_iff _).1 ((correct₃ Γ Qa Qs Qr C J last).2 G)).resolve_right (PMF.apply_ne_top _ _))
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  rw [Job.signs₃, e₃]
  exact ENNReal.toReal_pos (pos_of_fixed_random sup _ _ (mem (fun ok k => ok ∧ k = w.log.pub.1) ⟨valid, rfl⟩)) (PMF.apply_ne_top _ _)

end Glaze.Game.Run
