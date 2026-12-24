import MoulinMajority.Proof.Packed.AlgFit
import MoulinHelped.Proof.Packed.AlgSeats
import MoulinHelped.Proof.Packed.ShapeAll
import MoulinHelped.Witness.Packed.Five
import MoulinHelped.Witness.Packed.Plan
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset MoulinHelped Moulin.Proof

section
variable {ι : Type} (x : ι → ℕ) (s : Finset ι)
theorem through_ofP_snd (v : ι → ℕ → Fp) (e n : ℕ) : (through x s (fun j => ofP (v j)) e n).2 = 0 := by
  simp [through, ofP, Finset.sum_apply, Prod.snd_sum]
theorem through_ofP_fst (v : ι → Vals) (e n : ℕ) :
    (through x s (fun j => ofP fun m => (v j m).1) e n).1 = (through x s v e n).1 := by
  simp [through, ofP, Finset.sum_apply, Prod.fst_sum]
end

variable {G : Setup} (t : Task G) (o : Party G → PartyState G)

def curveVals (e : ℕ) (b : Bool) (n : ℕ) : Fp := (through G.point (core t b) (fun j => ofP fun m => (pointsOf t o b j m).1) e n).1

theorem curveVals_ofP (e : ℕ) (b : Bool) :
    ofP (curveVals t o e b) = through G.point (core t b) (fun j => ofP fun m => (pointsOf t o b j m).1) e :=
  funext fun n => Prod.ext rfl (through_ofP_snd _ _ _ e n).symm

variable {t}
theorem curveVals_of (ht : Ok t) : Curves t (curveVals t o) (values t (pointsOf t o)) := by
  refine ⟨fun b => ?_, fun n => ?_, fun s hs n => ?_⟩
  · have h := deg_through (x := G.point) (s := core t b) (fun j => ofP fun m => (pointsOf t o b j m).1)
    rw [(core_facts ht b).2, Nat.add_sub_cancel] at h
    exact h.of_eq fun e => (curveVals_ofP t o e b).symm
  · simp only [curveVals, values, if_true]
    exact through_ofP_fst _ _ _ 0 n
  · have hk : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
    simp only [curveVals, values, Bool.false_eq_true, if_false, Nat.mul_add_mod, Nat.mod_eq_of_lt hs,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hs, add_zero]
    exact through_ofP_fst _ _ _ _ n

theorem course_l (γ : ℕ → Broadcast G) : (course t γ).l = checked t γ := rfl
theorem course_l' (γ : ℕ → Broadcast G) : (course t γ).l' = spent t γ := rfl

theorem premises (run : TrueRun) (tr : TrueExists) (su : TrueRunSums) : Premises := by
  obtain ⟨key, hkey⟩ : ∃ key : KeyInfo, key.committee = 0 := ⟨⟨0, 0, 0, 0, 0⟩, rfl⟩
  have ht := tp_pack hkey
  obtain ⟨γ, o, htrue, hun⟩ := tr _ _ ht
  obtain ⟨-, hgoes, hmet⟩ := run _ _ ht γ o 17 (by norm_num) htrue hun
  have hg : Goes (tp key 4 : Task five) γ 17 := hgoes
  have L := lists (shapes _ _ ht γ (hg 3 (by norm_num)))
  obtain ⟨h2, h4⟩ := su _ _ ht γ o htrue L
  have hS : ∃ S : SessionView five, S.t = tp key 4 ∧ S.Keyed (tp key 4 : Task five).parties (tp key 4 : Task five).parties :=
    ⟨⟨tp key 4, (tp key 4 : Task five).plan, fun _ => (⟨fun _ => none, 0, ∅⟩, 0)⟩, rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  refine ⟨five, tp key 4, γ, curveVals (tp key 4) o, values (tp key 4) (pointsOf (tp key 4) o), ht, hg, L, ?_, ?_, h2, h4,
    curveVals_of o ht, hS⟩
  · rw [course_l, course_l']; exact hmet (by norm_num)
  have h12 := hg 12 (by norm_num)
  simp only [Test] at h12
  exact h12.2
end MoulinHelped.Packed.Wit
