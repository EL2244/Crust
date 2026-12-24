import Gyre.Async.Proof.Model.BasicClaims
import Gyre.Async.Proof.Model.LuckDeal
import Gyre.Async.Proof.Model.OutputShown
import Gyre.Async.Statement.Sumcheck.Error

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck.Deal

open Gyre.Async.Whole Gyre.Async.Dealing

open scoped Classical

section Premises

variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A]
  [Algebra L A] [DecidableEq A]
  [DecidableEq P]

theorem hasComs_of_joined {c : Ctx K A P} (hG : c.Good) {σ : State P A} (hσ : c.Reachable Faults.none σ)
    {s : Sid P A} (hj : σ.Joined s) {i : ℕ} (hi : i ∈ s.members) (prev : List Shape) : HasComs s i prev := by
  intro _ k hk
  have hJ := c.always_joinedOk hG σ hσ
  cases ho : s.out with
  | none => simp [Sid.chunks, ho] at hk
  | some o =>
    obtain ⟨hjo, hro, hkey, -, x, -, -, -, -, acks, cs, rho, pb, -, -, -, hmk⟩ :=
      c.always_heldShown c.always_joinedOk hG σ hσ o ((hJ s hj).2.2.2.1 o ho)
    have hgen := (Basic.openOk_spec (hJ _ hjo).2.2.1).1.1
    have hch : s.chunks = o.sid.chunks' := by
      simp only [Sid.chunks, ho, Option.map_some, Option.getD_some, Body.chunks, Sid.chunks']
      by_cases hs : o.sid.src = []
      · rw [if_neg (fun h => hkey.1 h hs), if_pos (hgen.2 hs)]
      · rw [if_pos (hkey.2 hs), if_neg fun h => hs (hgen.1 h)]
    have hros : s.committee = o.body.committee := by
      unfold Sid.out at ho
      unfold Sid.committee
      split at ho
      · cases ho
      · cases ho
        rfl
    have hn : s.n = o.sid.n' := by rw [Sid.n, hros, hro, Sid.n']
    have hcoms : o.body.coms =
        o.sid.positions'.map fun j => pairsAt cs (2 * o.sid.chunks' * (j - 1)) o.sid.chunks' :=
      (congrArg (fun y : Out P A => y.body.coms) hmk).trans rfl
    obtain ⟨h1, h2⟩ := members_bounds hi
    have hlt : i - 1 < o.sid.positions'.length := by
      rw [Sid.positions', List.length_range']
      omega
    simp only [Ctx.comOf, ho, Option.bind_some, hcoms, List.getElem?_map, List.getElem?_eq_getElem hlt,
      Option.map_some]
    rw [List.getElem?_eq_getElem (by rw [Output.pairsAt_length]; omega)]
    rfl

def textC (c : Ctx K A P) (s : Sid P A) : List ℕ :=
  (s.members.filter fun j => !c.honest s j) ++
    (s.members.filter fun j => c.honest s j).take (s.f - (s.members.filter fun j => !c.honest s j).length)

theorem textC_spec {c : Ctx K A P} {s : Sid P A} (hr : c.committeeOk s.committee = true) :
    (textC c s).length ≤ s.f ∧ ∀ j ∈ s.members, c.honest s j = false → j ∈ textC c s := by
  have h := corrupt_le hr (a := s.members.filter fun j => !c.honest s j) (members_nodup.filter _)
    (fun _ hx => members_positions (List.mem_filter.1 hx).1) fun _ hx => by simpa using (List.mem_filter.1 hx).2
  refine ⟨?_, fun j hj hn => List.mem_append_left _ (List.mem_filter.2 ⟨hj, by simp [hn]⟩)⟩
  rw [textC, List.length_append, List.length_take]
  omega

theorem setCount_le_eps {c : Ctx K A P} {s : Sid P A} (hr : c.committeeOk s.committee = true) (h1 : s.t ≤ s.m)
    (h2 : s.m ≤ s.t + s.a) :
    28 * setCount s + 28 * (setCount s * ((s.m - 1) * s.m)) ≤ epsNum s.n s.f s.t := by
  obtain ⟨-, ⟨a1, a2⟩, ⟨a3, a4, a5⟩, -⟩ := Basic.committeeOk_spec hr
  refine le_trans ?_ (lemma2_le (c := 0) ⟨a1, a2, a3, a4, a5, h1, h2, Nat.zero_le _⟩)
  obtain ⟨k, hk⟩ : ∃ k, s.m = k + 1 := ⟨s.m - 1, by change 2 * s.f + 1 ≤ s.t at a4; omega⟩
  change _ ≤ 28 * s.m ^ 2 * setCount s
  rw [hk, Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (k * setCount s)]

def zeroOf (s : Sid P A) (i : ℕ) (H : Header P A) : CallZero P A := ⟨s, i, H.prev, H.N, H.roots⟩

end Premises

end Gyre.Async.Luck.Deal
