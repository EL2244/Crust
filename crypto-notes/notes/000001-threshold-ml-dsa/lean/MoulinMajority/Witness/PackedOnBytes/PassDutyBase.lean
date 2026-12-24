import MoulinMajority.Witness.PackedOnBytes.PassOnPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Duty
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.Pass
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' namedOf)
open MoulinMajority.Approvals (Does)

theorem past_length (S : PkScript) : ∀ n, (S.past n).length = n
  | 0 => rfl
  | n + 1 => by simp [PkScript.past, past_length S n]
theorem own_at (S : PkScript) (w : World Tri) (ht : w.tables = []) (x : PrepRun Tri) (n : ℕ) (j : Sit) (hs : x.party = j)
    (ho : x.own = (⟨if 1 ≤ n then namedOf S.T j else fun _ => none, S.held j n, ∅⟩, if 2 ≤ n then dithP (tP S.key) j else 0)) :
    w.own x = S.own n j := by
  simp only [World.own, PkScript.own, ho, ht, List.lookup, hs]
  congr 1
  funext i
  by_cases h1 : 1 ≤ n <;> by_cases e : i = j
  · subst e; simp [h1, namedOf, show Tri.corrupt = ∅ from rfl]
  · simp [h1, namedOf, e]
  · subst e; simp [h1, show Tri.corrupt = ∅ from rfl]
  · simp [h1, show Tri.corrupt = ∅ from rfl]

theorem pk_stop : PkStop := by
  intro S z j c ok u
  obtain ⟨w, s⟩ := z
  obtain ⟨-, x, hx, -, x2, -, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', -, nl, -⟩ := ok.early 16 (by omega) j
  rw [pm] at pm'; cases pm'
  refine R5.OnBytes.does_stop hx ⟨by simp [xw], by rw [x2]; simp [Task.attempts], by rw [x2]; simp [PkScript.past], ?_⟩
  intro y hy
  rw [xl, Option.mem_some_iff] at hy
  subst hy
  exact nl
theorem member_fly (t : Task Tri) (j : Sit) : ∃ k, t.plan.party t j = .send {} k ∧ (t.plan.party t j).cont = some k :=
  ⟨_, rfl, rfl⟩
theorem pk_begin : PkBegin := by
  intro S ok z j c hc
  obtain ⟨m, k, pm, -, -, bd, -, -⟩ := ok.early 0 (by omega) j
  obtain ⟨k₀, hm, hk⟩ := member_fly (tP S.key) j
  rw [ok.first j, hm] at pm
  cases pm
  have b0 : S.B 0 j = {} := by rw [← bd]
  refine ⟨b0, by omega, _, hc, rfl, rfl, rfl, {}, k, by rw [ok.first j, hm], hk, by rw [b0]; rfl⟩
end MoulinMajority.ByteMove.PkWit.Pass.Duty
