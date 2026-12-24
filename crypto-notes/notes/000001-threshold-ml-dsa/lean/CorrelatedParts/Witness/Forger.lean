import CorrelatedParts.Witness.Signer
import Common.Ladder.Witness.Forgery
/-! # Key-only forgery: the game can be won, and the bound can be zero -/
noncomputable section
namespace CorrelatedParts.Witness
open Classical Common Finset Real
open JointTest (accepting solving)
open Pingo.Ramp (frac int)
open Common.Ladder Common.Ladder.Witness

/-- A forger whose `z` is too long. -/
def bad : Sig := ⟨[], fun _ => 4000000, fun _ => false⟩
def idle {K : Type} : K → Common.KeyOnly.Public → P (Bytes × Sig) := fun _ _ => pure ([], bad)
/-- For this forger both advantages of `KeyOnly` are zero. -/
def SideZero : Prop := ∀ (r : Row) (H : Finset (Fin r.N)),
  Pingo.mlweC (errors widths) (Pingo.Ramp.reading World.rom.env (planted H r.common r.own widths) (forger r idle).reduce) = 0 ∧
    World.rom.stmsis65 (solving ((deal r.N r.common r.own).map fun x => (outside H x, frac (∑ i, x i))) idle) = 0
/-- The forger that signs with the zero key wins with a positive chance, through the zero draw. -/
def Won : Prop := ∀ r ∈ rows, ∀ H : Finset (Fin r.N), 0 < forges r H fun _ k => zeroForger World.rom k

theorem long : 724481 < size (centred bad.z) := by
  by_contra h
  have := Common.size_le_iff.1 (not_lt.1 h) ⟨0, by norm_num⟩
  revert this
  decide +kernel
theorem never {K : Type} (k : K) a t s : ∀ x ∈ (lawWith World.rom.env.answer (accepting idle k a t) s).support, ¬ x.1 := by
  intro x hx
  have l := long
  obtain ⟨y, hy, hx⟩ := mem_bind.1 hx
  obtain rfl := mem_pure.1 hy
  have hx' : x ∈ (lawWith World.rom.env.answer (accepts World.rom.hash 55 (.of a t) [] bad) s).support := hx
  rw [accepts_eq] at hx'
  obtain ⟨_, -, hx'⟩ := mem_bind.1 hx'
  obtain ⟨_, -, hx'⟩ := mem_bind.1 hx'
  obtain ⟨_, -, hx'⟩ := mem_bind.1 hx'
  rw [mem_pure.1 hx']
  intro w
  have := w.1.1
  omega
theorem sideZero : SideZero := by
  intro r H
  have l := long
  constructor
  · have e : Pingo.Ramp.reading World.rom.env (planted H r.common r.own widths) (forger r idle).reduce = fun _ _ _ => 0 := by
      funext M f b
      simp only [Pingo.Ramp.reading]
      rw [pr_eq_zero _ fun s x hx => ?_, ENNReal.ofReal_zero]
      obtain ⟨d, -, hx⟩ := mem_bind.1 hx
      unfold Reader.reduce at hx
      split_ifs at hx
      · obtain ⟨z, -, hx⟩ := mem_bind.1 hx
        exact never _ _ _ _ x hx
      · rw [mem_pure.1 hx]; exact id
    rw [e]; simp [Pingo.mlweC]
  · refine pr_eq_zero _ fun s x hx => ?_
    obtain ⟨a, -, hx⟩ := mem_bind.1 hx
    obtain ⟨t, -, hx⟩ := mem_bind.1 hx
    obtain ⟨y, hy, hx⟩ := mem_bind.1 hx
    obtain ⟨c, -, hx⟩ := mem_bind.1 hx
    obtain ⟨k, -, hy⟩ := mem_bind.1 hy
    obtain ⟨u, hu, hy⟩ := mem_bind.1 hy
    obtain rfl := mem_pure.1 hu
    obtain ⟨v, -, hy⟩ := mem_bind.1 hy
    obtain rfl := mem_pure.1 hy
    rw [mem_pure.1 hx]
    intro w
    have : size (centred bad.z) ≤ 724481 := w.2.1
    omega

theorem won : Won := by
  intro r hr H
  obtain ⟨kept, mem⟩ := zero_kept hr
  have mem' : some (0 : Fin r.N → Pair) ∈ (first (deal r.N r.common r.own) r.Kept 32).support := by
    refine (PMF.mem_support_bind_iff ..).2 ⟨0, mem, ?_⟩
    simp only [if_pos kept]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  have hW : World.rom.Consistent := worlds.1.1
  unfold forges
  rw [← World.rom_pr]
  refine lt_of_le_of_ne (Env.pr_nonneg ..) fun e => ?_
  have e' := (ENNReal.toReal_eq_zero_iff _).1 e.symm
  refine e'.elim (fun e0 => ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_iff _ _).1 ?_ e0
  obtain ⟨s₀, h₀⟩ := World.rom.env.start.support_nonempty
  let a : Rho × Mat := (0, 0)
  obtain ⟨x, hx⟩ := (lawWith World.rom.env.answer (accepting (fun (_ : (Fin r.N → Pair) × Pair) k => zeroForger World.rom k) (outside H 0, frac (∑ i, (0 : Fin r.N → Pair) i)) a
    (Common.image a.2 (int (∑ i, (0 : Fin r.N → Pair) i)))) s₀).support_nonempty
  have win : x.1 := by
    have i0 : int (∑ i, (0 : Fin r.N → Pair) i) = 0 := by simp [int]; constructor <;> rfl
    rw [i0] at hx
    obtain ⟨y, hy, hx⟩ := mem_bind.1 hx
    obtain ⟨mu, hmu, hy⟩ := mem_bind.1 hy
    obtain ⟨o, ho, hy⟩ := mem_bind.1 hy
    obtain rfl := mem_pure.1 hy
    have hx' : x ∈ (lawWith World.rom.env.answer (accepts World.rom.hash 55 (.of a (image a.2 0)) [] ⟨take 48 o.1, 0, fun _ => false⟩) o.2).support := hx
    rw [accepts_eq] at hx'
    obtain ⟨mu', hmu', hx'⟩ := mem_bind.1 hx'
    obtain ⟨c, hc, hx'⟩ := mem_bind.1 hx'
    obtain ⟨o', ho', hx'⟩ := mem_bind.1 hx'
    rw [mem_pure.1 hx']
    have ew : w1At (PK.of a (image a.2 0)) ⟨take 48 o.1, 0, fun _ => false⟩ c.1 = 0 := funext fun i => by
      rw [w1At_zero (by rw [Common.image_zero, PK.of, high_zero, scaleUp_zero, Common.scale_zero])]; exact useHint_zero.1
    rw [ew, ← digest_again hW hmu (Reach.of ho) hmu'] at ho'
    exact ⟨⟨by rw [Ladder.Witness.size_zero]; omega, by rw [again hW ho ((Reach.of hmu').trans (Reach.of hc)) ho']⟩, by simp [weight]⟩
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨s₀, h₀, (PMF.mem_support_map_iff _ _ _).2 ⟨x, ?_, eq_true win⟩⟩
  exact mem_bind.2 ⟨(a, s₀), mem_sample.2 ⟨by simp, rfl⟩, mem_bind.2 ⟨(some 0, s₀), mem_sample.2 ⟨mem', rfl⟩, hx⟩⟩
end CorrelatedParts.Witness
