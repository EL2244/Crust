import Gyre.Records.Late.Statement.Game
import Gyre.Reshare.Witness.Armed
/-! # Control: the event that honest givers disagree -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Classical Finset
open Gyre.Engine (Party Poly)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (nine first first_fit)
variable {n : ℕ} {κ : Kinds (nine n)}

theorem off_line {P : Poly (nine n)} (c : first.cut P = P) (e₀ : first.at P 0 = 0) (e₁ : first.at P 1 = 0) : first.at P 2 ≠ 1 := fun e₂ => by
  have c₂ : P 2 = 0 := by rw [← c]; rfl
  have line (j) : first.at P j = P 0 + P 1 * first.point j :=
    (Fin.sum_univ_three fun k : Fin 3 => P k * first.point j ^ k.val).trans (by simp [c₂])
  rw [line] at e₀ e₁ e₂
  norm_num [first] at e₀ e₁ e₂
  exact absurd (show (1 : Fq) = 0 by linear_combination -e₂ + 2 * e₁ - e₀) (by decide)
/-- Three members of a committee with bound 1 have sent the vectors `u`, `u` and `v` in one resharing. -/
def three (x : Proc κ) (c : κ.Context) (a sid V : κ.Digest) (M : Hellos κ) (u v : List Fq) : State κ :=
  ⟨[{ x with job := .reshare c a, batch := some (sid, M) }], [], [], [], [((0, sid, V), u), ((1, sid, V), u), ((2, sid, V), v)], []⟩
/-- Control: in a made-up state, the values 0, 0, 1 lie on no line and set off the event. Three equal vectors do not. -/
theorem givers (x : Proc κ) (c : κ.Context) (hc : κ.com c = first) (a sid V M) :
    (three x c a sid V M [0] [1]).Disagree ∧ ∀ u, ¬ (three x c a sid V M u u).Disagree := by
  refine ⟨⟨_, .head _, c, a, sid, V, 0, rfl, (show (κ.com c).Fit from hc ▸ first_fit), rfl, fun ⟨P, hP⟩ => ?_⟩, ?_⟩
  · obtain ⟨h, e⟩ := hP 0
    simp only [Job.com, hc] at h e
    exact off_line h (by simpa [Reshare.slice] using e 0 [0] (by simp [State.gift, three]))
      (by simpa [Reshare.slice] using e 1 [0] (by simp [State.gift, three]))
      (by simpa [Reshare.slice] using e 2 [1] (by simp [State.gift, three]))
  · rintro u ⟨y, -, _, _, sid', V', j, -, -, -, no⟩
    refine no ⟨fun k e => if e = 0 then (Reshare.slice u j).getD k 0 else 0, fun k => ⟨funext fun e => ?_, fun i v hv => ?_⟩⟩
    · by_cases h : e = 0 <;> simp [Committee.cut, h]
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hv)
      have : g.2 = u := by
        have := List.mem_of_find?_eq_some hg
        simp only [three, List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl <;> rfl
      simp [Committee.at, this]
end Gyre.Records.Late.Witness
