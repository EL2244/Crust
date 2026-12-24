import Refine.Frazil.Statement.Profiled
import Refine.Frazil.Proof.Commit.Chains
import Refine.Frazil.Proof.Profile.Levels
import MoulinTables.Witness.Sampled
/-! # The rows of the crate are profiles of the model -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Finset
open frazil.profile (Profile)
variable {p : Profile}

theorem card_holdersIn (hn : p.n.val ≤ 32) {c : ℕ} (hc : c ≤ p.n.val) (a : ℕ) : #(holdersIn p (arc p a c)) = c := by
  refine Eq.trans ?_ (card_arc hn hc a)
  refine card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ e => Fin.ext e) fun j hj => ?_
  · simpa [members, holdersIn, j.isLt.trans_le hn] using hj
  · have b : (arc p a c).testBit j := (mem_filter.1 hj).2
    have l : j < p.n.val := by rw [testBit_arc] at b; exact (of_decide_eq_true b).1
    exact ⟨⟨j, l⟩, by simpa [holdersIn] using b, rfl⟩

theorem profiled_holds : Profiled := fun p hp firm all lever index piece => by
  intro m
  have sizes := (by decide +kernel : ∀ x ∈ allRows ++ newRows, (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).1 = .All → (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).2 = x.2.2.2.1 ∧
    x.2.2.1 + x.2.2.2.1 < 2 * x.2.1 ∧ 2 * x.2.2.2.1 + 1 ≤ x.2.1 ∧ x.2.2.1 ≤ 25 ∧ 1 ≤ x.2.2.1.choose x.2.2.2.1 ∧ x.2.2.1.choose x.2.2.2.1 ≤ 5200300 ∧
    x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[0]! ∧ x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[1]! ∧ x.2.2.2.2.2[0]! ≤ x.2.2.1 ∧ x.2.2.2.2.2[1]! ≤ x.2.2.1) _ (hp.mem_loose firm) (hp.seeds_eq ▸ all)
  simp only [← hp.cheaters_eq, const_eq, List.getElem!_cons_zero, List.getElem!_cons_succ] at sizes
  obtain ⟨ch, ov, major, n25, one, most, a₁, a₂, b₁, b₂⟩ := sizes
  obtain ⟨fit, w₁, w₂⟩ := chainsJoined_holds.2 p hp firm lever
  rw [ch] at w₁ w₂
  have loose : Loose p := ⟨hp, by simp [Fixed, all]⟩
  have seeds : known p + 1 = p.n.val.choose p.f.val := by simp only [known, setCount, all]; omega
  have s := MoulinTables.Sampled.smooth_pos (rowOf p)
  have u := MoulinTables.Witness.wide_enough (by omega) (by linarith [s.1]) w₁.2.2.1
  have v := MoulinTables.Witness.wide_enough (by omega) (by linarith [s.2]) w₂.2.2.1
  have panels (a : ℕ) : (∀ i, #(m.wide a i) = m.T₁) ∧ ∀ i, #(m.narrow a i) = m.T₂ :=
    ⟨fun _ => by simp only [m, modelOf, panel_loose loose]; exact card_holdersIn (by omega) b₁ _,
      fun _ => by simp only [m, modelOf, panel_loose loose]; exact card_holdersIn (by omega) b₂ _⟩
  have overlap : #m.preparers + m.f < 2 * m.T := by simpa [m, modelOf] using ov
  refine ⟨fit, major, seeds, ?_⟩
  split_ifs with three
  · have row : rowOf p = .three := by
      have := congrArg Prod.fst hp.kind
      rw [if_pos three] at this
      simp only [rowOf, show p.row = .Three from this]
    simp only [m, modelOf, row] at u v ⊢
    exact ⟨⟨overlap, ⟨n25.trans (by norm_num), seeds ▸ most, a₁, a₂⟩, panels, ⟨u.1, v.1, u.2, v.2⟩, MoulinTables.Honest.ranked_injective⟩, rfl⟩
  · have l := (levels_holds p hp firm).2
    rw [if_neg three] at l
    exact ⟨overlap, ⟨n25.trans (by norm_num), l.2.2, a₁, a₂⟩, panels, ⟨u.1, v.1, u.2, v.2⟩, MoulinTables.Honest.ranked_injective⟩

end Refine.Frazil.Proof
