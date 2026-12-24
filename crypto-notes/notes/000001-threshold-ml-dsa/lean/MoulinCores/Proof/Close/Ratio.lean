import MoulinCores.Proof.Close.Sound
import MoulinCores.Proof.Gauss
import Common.KeyOnly.Proof.Fixed

/-! # The response first: the early host against the simulator -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal

theorem sixteen : (16 : Fq) * 16⁻¹ = 1 := by
  have := ZMod.coe_mul_inv_eq_one (n := q) 16 (by norm_num)
  exact_mod_cast this

variable {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public}

/-- The simulator's draw at a rounding, for a fixed function on commitment hashes. -/
def first (ball : Seed → Out) (k : Public) (π : Plan p) (u : Vec 5 ℝ) (e : Vec 6 Fq) (υ : High) : PMF Ahead := fixed ball (ahead k π u e υ)

theorem early_le_first (ok : p.Ok) (good : Good k.1.2) (π : Plan p) (u : Vec 5 ℝ) (e : Vec 6 Fq) (υ : High) (hh : p.sure ≤ #π.honest) :
    RatioLe (.ofReal smoothFactor) (early ball k π u e υ) (first ball k π u e υ) := by
  refine ratioLe_of_means fun g _ => ?_
  let low (c : Chal) (U : Dither) (t : Vec 6 Fq) : Vec 6 Fq := 16 * (t - scale c k.2 - e) + Dither.modq U
  let arc (U : Dither) (ψ : Vec 6 Fq) : High := fun i => U i + υ i - (ψ i).val
  have e1 : mean (first ball k π u e υ) g = mean (unif Out) fun o => mean (unif Dither) fun U => mean (π.response u) fun Z =>
      g ⟨o, chalOf ball o, arc U (low (chalOf ball o) U (image k.1.2 Z)), low (chalOf ball o) U (image k.1.2 Z), modq Z.1⟩ := by
    have : first ball k π u e υ = (unif Out).bind fun o => (unif Dither).bind fun U => (π.response u).bind fun Z => .pure
        ⟨o, chalOf ball o, arc U (low (chalOf ball o) U (image k.1.2 Z)), low (chalOf ball o) U (image k.1.2 Z), modq Z.1⟩ := rfl
    simp only [this, mean_bind, mean_pure]
  rw [e1, early]
  simp only [mean_bind, mean_map, onCoset, mean_map']
  rw [mean_comm, ← mean_mul]
  refine mean_mono _ fun o _ => ?_
  generalize chalOf ball o = c
  rw [mean_comm]
  -- from arcs to dithers
  have e2 (ψ : Vec 6 Fq) (F : High → ℝ≥0∞) : mean (unif High) F = mean (unif Dither) fun U => F (arc U ψ) :=
    (mean_unif_equiv (Equiv.addRight fun i => υ i - (ψ i).val) F).symm.trans
      (congrArg _ (funext fun U => congrArg F (funext fun i => (add_sub_assoc (U i) _ _).symm)))
  rw [funext fun ψ => e2 ψ _, mean_comm, ← mean_mul]
  refine mean_mono _ fun U _ => ?_
  -- from low parts to images
  have back (t : Vec 6 Fq) : target k e υ (arc U (low c U t)) (low c U t) c = t := by
    have : ditherOf (arc U (low c U t)) υ (low c U t) = U := funext fun i => by simp only [ditherOf, arc]; ring
    funext i
    simp only [target, this, low, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply]
    linear_combination (t i - scale c k.2 i - e i) * sixteen
  have inj : Injective (low c U) := fun t t' h => by rw [← back t, h, back]
  rw [← mean_unif_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))]
  simp only [Equiv.ofBijective_apply, back]
  refine (((response_even ok hh good u).2.mono (by simpa using factor_le' (n := 0) (by norm_num))).mean_le _).trans_eq (congrArg _ ?_)
  exact (mean_split (π.response u) (image k.1.2) fun t (Z : Pair) => g ⟨o, c, arc U (low c U t), low c U t, modq Z.1⟩).symm

theorem fixed_simulate (x : Ask p) (s : Seen p × (Name → Ahead)) : fixed ball (simulate N k x s) = simWith N k (first ball k) x s := by
  unfold simulate simWith
  dsimp only
  split_ifs with hx
  swap
  · rfl
  cases x with
  | round a J υ v => exact fixed_map ..
  | settle a msg => dsimp only; rw [fixed_map, fixed_sample]; exact PMF.pure_map ..
  | low a slots c =>
    dsimp only
    rw [fixed_map]
    split_ifs
    · rfl
    · rw [fixed_sample]
  | verdict a v =>
    dsimp only
    split_ifs
    · rw [fixed_map, fixed_sample]
    · rfl
  | _ => dsimp only; rw [fixed_map, fixed_sample]

theorem mem_simWith {draw} {x : Ask p} {s : Seen p × (Name → Ahead)} {r} (hr : r ∈ (simWith N k draw x s).support) :
    r.2.1 = s.1 ∨ s.1.Allows N x ∧ ∃ y, r.2.1 = s.1.note x y := by
  unfold simWith at hr
  dsimp only at hr
  split_ifs at hr with hx
  swap
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl rfl
  cases x with
  | settle a msg => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inr ⟨hx, (s.2 a).arc, rfl⟩
  | verdict a v =>
    dsimp only at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inr ⟨hx, y, rfl⟩
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl rfl
  | round a J υ v => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inr ⟨hx, (), rfl⟩
  | _ => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inr ⟨hx, y, rfl⟩

theorem turn_note {s : Seen p} {x : Ask p} (hx : ∀ a J υ v, x ≠ .round a J υ v) (y : x.Reply) : (s.note x y).turn = s.turn := by
  cases x with
  | round a J υ v => exact absurd rfl (hx a J υ v)
  | truth a v => simp only [Seen.note]; split_ifs <;> rfl
  | _ => rfl

theorem earlySim : EarlySim := by
  intro p N ball k D ok good
  have := ratioLe_left (h := simWith N k (early ball k)) (h' := simWith N k (first ball k))
    (k := .ofReal smoothFactor) (ENNReal.one_le_ofReal.2 one_le_smoothFactor) (fun s => Counted N s.1)
    (fun s => N.tries - {a | s.1.turn a ≠ none}.ncard) (fun x s hs => ⟨fun r hr => ?_, ?_⟩) D (fun r => ind r.1) ({}, fun _ => {}) .start
  · rw [funext₂ fun x s => fixed_simulate (N := N) (ball := ball) (k := k) x s, ENNReal.ofReal_pow (zero_le_one.trans one_le_smoothFactor)]
    simpa using this
  · rcases mem_simWith hr with e | ⟨hx, y, e⟩
    · rw [e]; exact hs
    · rw [e]; exact hs.note hx y
  by_cases hx : s.1.Allows N x ∧ ∃ a J υ v, x = .round a J υ v
  · obtain ⟨hx, a, J, υ, v, rfl⟩ := hx
    obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 hx.1
    have hh : p.sure ≤ #(s.1.plan a).honest := by simpa [Seen.plan, hπ] using hs.wide a π hπ
    refine .inr ⟨?_, fun r hr => ?_⟩
    · simp only [simWith, if_pos hx]
      exact (early_le_first ok good _ _ _ _ hh).map _
    · simp only [simWith, if_pos hx] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have e : {b | update s.1.turn a (some υ) b ≠ none} = insert a {b | s.1.turn b ≠ none} := by
        ext b; by_cases hb : b = a <;> simp [hb]
      have na : a ∉ {b | s.1.turn b ≠ none} := fun h => h hx.2.2.1
      have := hs.lt hs.turns hx.1 na
      show N.tries - {b | update s.1.turn a (some υ) b ≠ none}.ncard < _
      rw [e, Set.ncard_insert_of_notMem na (hs.finite.subset hs.turns)]
      omega
  · refine .inl ⟨?_, fun r hr => ?_⟩
    · unfold simWith
      dsimp only
      split_ifs with h
      · cases x with
        | round a J υ v => exact absurd ⟨h, a, J, υ, v, rfl⟩ hx
        | _ => rfl
      · rfl
    · rcases mem_simWith hr with e | ⟨h, y, e⟩
      · rw [e]
      · rw [e, turn_note fun a J υ v e => hx ⟨h, a, J, υ, v, e⟩]

end MoulinCores.Close
