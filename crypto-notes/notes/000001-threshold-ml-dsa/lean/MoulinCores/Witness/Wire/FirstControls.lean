import MoulinCores.Witness.Wire.FirstOpens
import MoulinCores.Witness.Wire.Tags
import MoulinCores.Witness.Wire.Controls

/-! # Controls for the first kind

As for the second kind, each claim drops one rule and shows what sums of honest messages then give. The oracles are fixed functions. -/
noncomputable section
namespace MoulinCores.Wire.First.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Wire.Witness (Passes response)
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} (g : (z : Table R) → z.Val) {C C' : Finset p.Party} {J : Job R} {ε : ℝ}

/-- **With no wrap on the values in the last ring, each view shows its verdict,** also a view with a false number `D`. The coordinator relays the
sums of Open, and reads the values toward a corrupt signer. They sum to zero exactly on a pass. -/
theorem no_wrap (h : Fits panel C C' R ε) (a : Name) (v : View) {i : p.Party} (hi : i ∈ p.signers J.crew ∩ C)
    (hf : ((g (.screens v.kit)).2 i).2 ≠ 0) (hb : (g (.blinds v.kit.1)).2 ≠ 0) :
    let e := opened panel g C C' J a v
    (∑ j ∈ p.signers J.crew \ C, inner panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e)).2.1 i +
      ((kept panel g C C' J v.kit).screened i).2 = 0 ↔ Passes J.base v.mask := by
  intro e
  have := congrArg Prod.snd ((sum_inner (g := g) (J := J) h a v e).1 i (mem_inter.1 hi).1)
  rw [if_pos (mem_inter.1 hi).2, add_zero, show e + _ = _ from (opens h a v).symm ▸ sub_add_cancel _ _] at this
  refine (congrArg (· = 0) this).to_iff.trans ?_
  simp only [Prod.snd_mul]
  split_ifs with b
  · simp [b]
  · let _ := h.rings.fields.2.toField
    simpa [b] using ⟨hf, hb⟩

/-- **A kit that is opened on two views shows the blind of its pool times a known difference.** The screens cancel. -/
theorem twice_opened (h : Fits panel C C' R ε) (a a' : Name) {v v' : View} (kit : v'.kit = v.kit) (chal : v'.chal = v.chal) :
    (opened panel g C C' J a v - opened panel g C C' J a' v').1 = (g (.blinds v.kit.1)).1 * R.upMask (v'.mask - v.mask) ∧
    (v'.mask ≠ v.mask → IsUnit (R.upMask (v'.mask - v.mask))) := by
  refine ⟨?_, fun ne => ?_⟩
  · rw [opens h, opens h, kit, chal]
    simp only [Prod.fst_sub, Prod.fst_mul, map_sub]; ring
  · let _ := h.rings.fields.1.toField
    exact IsUnit.mk0 _ fun z => sub_ne_zero.2 ne (by simpa only [h.rings.back.2.2, map_zero] using congrArg R.prMask z)

/-- **Whoever knows the blinds of a pool opens all locks on each view,** true or false, and whatever the verdict is. It reports the sums of Open less
the blinds times the wires. The first wire is known from `D`, and the second is 0 or 1. -/
theorem known_blinds (h : Fits panel C C' R ε) (a : Name) (v : View) : ∃ b ∈ ({0, 1} : Set (R.Λ .pass)),
    let e := opened panel g C C' J a v - g (.blinds v.kit.1) * (R.upMask (J.base.masked v.chal - v.mask), b)
    unlocked (fun z => g (.hash z)) (p.signers J.crew \ C) a v e
      (∑ j ∈ p.signers J.crew \ C, sent panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e))
      (kept panel g C C' J v.kit).screened = response C J.base v.chal :=
  ⟨if Passes J.base v.mask then 0 else 1, by split_ifs <;> simp, unlocked_eq h a v (by rw [opens h]; abel)⟩

open MoulinCores.Witness in
/-- **On the row 13 of 25 beside 12 the premises of these claims hold together,** with twelve corrupt signers, nonzero factors and blinds, and a view
with a false `D`. -/
theorem controls_met : ∃ (R : Rings alone) (C : Finset (Fin 25)) (J : Job R) (g : (z : Table R) → z.Val) (v : View) (i : Fin 25),
    Fits (fun _ => univ) C C R (bits 252) ∧ C ⊆ alone.signers J.crew ∧ i ∈ alone.signers J.crew ∩ C ∧ ((g (.screens v.kit)).2 i).2 ≠ 0 ∧
    (g (.blinds v.kit.1)).2 ≠ 0 ∧ v.mask ≠ J.base.masked v.chal := by
  obtain ⟨ok, ⟨R, hR, -⟩, -⟩ := Wire.Witness.alone_rings
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 13) (by simp)
  obtain ⟨C, hC, c⟩ := exists_subset_card_eq (s := S) (n := 12) (by omega)
  obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #C by omega)
  let J : Job R := ⟨⟨S, hS⟩, {}, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0⟩
  have one : (1 : R.Λ .pass) ≠ 0 := haveI := hR.fields.2.nontrivial; one_ne_zero
  exact ⟨R, C, J, fun | .blinds _ => 1 | .screens _ => 1 | z => z.law.support_nonempty.some, { msg := [], mask := J.base.masked 0 + 1 }, i,
    ⟨ok, hR, Subset.rfl, c⟩, hC, mem_inter.2 ⟨hC hi, hi⟩, one, one, fun e => absurd (add_eq_left.1 e) (by decide +kernel)⟩

end MoulinCores.Wire.First.Witness
