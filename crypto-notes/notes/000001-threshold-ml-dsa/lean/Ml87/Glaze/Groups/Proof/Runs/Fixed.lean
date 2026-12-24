import Ml87.Glaze.Groups.Proof.Honest.Path
import Ml87.Glaze.Groups.Proof.Runs.Able
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Fixed` for keys on small groups.
/-! # The honest run over the argument: a table under which all honest proofs check -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open Glaze.Game.Argument.Honest (mem_bind mem_pure)
open Joined.Argument.Blinding
variable {Γ : Setting} {κ : Kind} {g : (z : Ora₃ Γ) → z.Ans}

/-- One matrix that the oracle can give, and the test under it. -/
def flat : Wide := testMatrix.support_nonempty.some
def flatTest : Testing := fun a => trials (trialBy (.pure flat) a) 4096 1
theorem keeps_flat : Keeps (Γ := Γ) fun _ => flatTest := fun _ a _ => by
  refine ⟨some (1, flat, 0), ?_, nofun⟩
  have (n) (q : PMF (Option (Wide × (Fin 70 → ℤ)))) : trials q (n + 1) 1 = q.bind fun x => x.elim (trials q n 2) fun x => .pure (some (1, x)) := rfl
  beta_reduce
  rw [show flatTest a = _ from this 4095 _]
  refine (PMF.mem_support_bind_iff ..).2 ⟨some (flat, 0), (PMF.mem_support_bind_iff ..).2 ⟨-(flat *ᵥ a), ?_, ?_⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [testMask, ← pi_eq_each, PMF.mem_support_iff, pi_apply]
    exact prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by norm_num) ..).ne'
  rw [PMF.pure_bind, neg_add_cancel]
  refine (PMF.mem_support_map_iff ..).2 ⟨true, (PMF.mem_support_map_iff ..).2 ⟨true, (PMF.mem_support_bind_iff ..).2
    ⟨true, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩, by simp [Within, Bounded]⟩, rfl⟩
  simp only [biased, PMF.mem_support_iff, PMF.ofFintype_apply, if_true]
  refine (lt_min (ENNReal.ofReal_pos.2 (lt_min one_pos (div_pos (Real.exp_pos _) ?_))) one_pos).ne'
  norm_num
/-- The matrix is constant, and the first try of each work passes. -/
def Wanted : (z : Ora₃ Γ) → z.Ans → Prop | .matrix _, v => v = flat | .points .., v => v.1 = 0 | .finish .., v => v.1 = 0 | _, _ => True
theorem exists_wanted : ∃ g : (z : Ora₃ Γ) → z.Ans, ∀ z, g z ∈ z.law.support ∧ Wanted z (g z) := by
  have mem {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} {a} (h : P a) : a ∈ (given (Common.unif α) P).support := by
    rw [given, dif_pos ⟨a, h, PMF.mem_support_uniformOfFintype a⟩]
    exact (PMF.mem_support_filter_iff _).2 ⟨h, PMF.mem_support_uniformOfFintype a⟩
  refine (Classical.skolem (p := fun (z : Ora₃ Γ) v => v ∈ z.law.support ∧ Wanted z v)).1 fun z => ?_
  cases z
  case matrix => exact ⟨flat, testMatrix.support_nonempty.some_mem, rfl⟩
  case points => exact ⟨(0, fun i => ((2 ^ 20 + i.val : ℕ) : Score)), mem (by decide), rfl⟩
  case finish => exact let ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 16384))) (n := 21) (by simp); ⟨(0, S), mem hS, rfl⟩
  all_goals exact (PMF.support_nonempty _).imp fun _ h => ⟨h, trivial⟩
theorem uncapped (want : ∀ z, Wanted z (g z)) {x : Sealed κ} {f b s π} (hπ : π ∈ (fixed g (x.prove f b s)).support) : ¬ π.Capped := by
  have zero {W : ℕ} {β : Type} {a : ℕ → Fin (W + 1) × β} (h : (a 0).1 = 0) : ¬ 2 ^ 24 ≤ counter a (2 ^ 24) 0 := by
    obtain ⟨k, e⟩ : ∃ k, 2 ^ 24 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    rw [e, counter, if_pos h]; omega
  have one (t q) : ¬ 2 ^ 24 ≤ first g (κ := κ) t q := zero (want (.points κ t q 0))
  have two (t q v) : ¬ 2 ^ 24 ≤ second g (κ := κ) t q v := zero (want (.finish κ t q _ v 0))
  rw [mem_prove hπ]
  exact not_or.2 ⟨one _ _, two _ _ _⟩
theorem mem_opening {m : Made} {id i s r o} (ho : some o ∈ (fixed g (m.prove id i s r)).support) : ∃ x : Sealed .block, ∃ f b t, o.2.proof ∈ (fixed g (x.prove f b t)).support := by
  unfold Made.prove at ho
  dsimp only at ho
  rcases hp : m.page (s.n / m.K) with _ | p <;> rw [hp] at ho
  · cases mem_pure ho
  rcases hx : anyOf (Able Γ m.sheet s r) with _ | ⟨x, w⟩ <;> rw [hx] at ho
  · cases mem_pure ho
  obtain ⟨_ | ⟨count, d, G, z⟩, -, h₁⟩ := mem_bind ho
  · cases mem_pure h₁
  obtain ⟨π, hπ, h₂⟩ := mem_bind h₁
  cases mem_pure h₂
  exact ⟨_, _, _, _, hπ⟩
theorem mem_key {m : Made} {id i s π} (hπ : some π ∈ (fixed g (m.proveKey id i s)).support) : π ∈ (fixed g (m.sealed.prove m.front (id, i, 0) s)).support := by
  unfold Made.proveKey at hπ
  split_ifs at hπ
  · obtain ⟨_, h, e⟩ := mem_bind hπ
    cases mem_pure e; exact h
  · cases mem_pure hπ
/-- **A table in the supports under which no state is bad.** -/
theorem exists_rigged (J : Job Γ) : ∃ g, (∀ z, g z ∈ z.law.support) ∧ ∃ D : Rigged J flatTest (fixedRig g), (∀ x, ¬ D.Bad x) ∧ D.toMarks.Fresh J () := by
  obtain ⟨g, hg⟩ := exists_wanted (Γ := Γ)
  obtain ⟨sup, want⟩ := forall_and.1 hg
  refine ⟨g, sup, {
    On i k e m _ := m.On g J.id i J.B.K J.B.blocks k e, Free _ _ := True, Good p _ := fixed g p.code = pure True, Bad _ := False
    stays _ _ f := f.elim
    commit i k e _ r hr := ?_
    prove i k e m _ c radius l ok := ?_
    proveKey i k e m _ c hm _ holds a ha := ?_
    check p _ h := .inr ((congrArg _ h).trans (PMF.pure_map ..)) }, fun _ => id, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
  · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨made_on hm, listed_length hm, fun _ _ _ _ => id, fun _ => id, fun _ _ => id⟩
  · intro b r hm _ line tame hter lt short one
    rw [fixedRig, Use.code, fixed_checked]
    refine cpl_within (lawWith_fixed g _ ▸ cpl_prove (h := fun z _ => .pure (g z, ())) (fun t _ => (PMF.pure_map ..).trans (congrArg _ (want (.matrix t)))) hm line tame hter lt short one ())
      fun a ha => ⟨fun o ho => ?_, fun _ _ _ _ => id, fun _ => id, fun _ _ => id⟩
    obtain ⟨_, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    cases ho
    obtain ⟨_, _, _, _, h⟩ := mem_opening hb
    exact opening_checks sup hm (Nat.pos_of_mul_pos_left (lt.trans_le' (Nat.zero_le _))) hter hb (uncapped want h)
  · rw [fixedRig, Use.code, fixed_checked] at ha
    obtain ⟨_, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    obtain ⟨π, rfl⟩ := key_given hm holds hb
    exact ⟨⟨π, rfl, key_checks sup hm hb (uncapped want (mem_key hb))⟩, fun _ _ _ _ => id, fun _ => id, fun _ _ => id⟩

end Glaze.Game.Joined.Run
