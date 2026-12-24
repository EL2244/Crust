import MoulinMajority.Sealed.Adaptive.Moves.Same.Witness
import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Top
/-! # The premises on whole names: met, and needed -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)

theorem third_eq {a b x y c d : Bytes} (l : x.length = y.length) (e : encode [a, b, x, c, d] = encode [a, b, y, c, d]) : x = y := by
  simp only [encode_form, List.flatMap_cons, l, List.append_cancel_left_eq, List.append_cancel_right_eq] at e
  exact e
theorem met_holds : Met := fun G C T o pk cx t parts hc hk => by
  have hc : Hop.eval o (T.cohorts pk) = cx := pure_inj ((fixed_eval _ (quiet_cohorts T pk).1).symm.trans hc)
  refine ⟨fun m => if m.cx = [] then block 64 (cx m.old) 0 else Hop.eval o (Making.valueMore pk cx (.context parts m.old m.new)), ⟨fun ρ n => ?_, nofun⟩, ?_⟩
  · obtain ⟨j, hj⟩ := Finset.min_of_nonempty n
    obtain ⟨v, e⟩ : ∃ v : Dig, cx ρ = List.ofFn v := by rw [← hc, Making.Site.cohorts, eval_map, hj]; exact ⟨_, rfl⟩
    refine (congrArg List.ofFn (if_pos rfl)).trans ?_
    rw [e]
    refine congrArg List.ofFn (funext fun k => ?_)
    rw [block, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]
  · cases t with
    | batch => trivial
    | keygen ρ => exact (if_pos rfl).trans (by rw [hk ρ rfl])
    | reshare S key ρ =>
      refine ⟨_, fixed_eval _ (quiet_more ..).1, if_neg fun e => ?_⟩
      have := congrArg List.length e
      rw [List.length_drop, List.length_ofFn] at this
      cases this
theorem noFill_holds : NoFill := fun _ _ m y y' n ⟨_, h⟩ =>
  n (List.append_cancel_right ((h.2 (m, y) (by simp)).symm.trans (h.2 (m, y') (by simp))))
theorem otherName_holds : OtherName := fun G C ν pk cx top ρ a m len n => by
  let y := encode [le 1 (G.point a), le 1 (G.point a), cx ρ, List.ofFn (0 : Ct), List.ofFn (0 : Ct)]
  refine ⟨fun | .inr (.inl (.prf _ _ x)) => if x = y then 1 else 0 | z => (Making.Octet.law G z).support_nonempty.some, 0, (⟨[], ρ, ρ⟩, 0, 0), fun e => ?_⟩
  have q : MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx top (.half 0 a a (⟨[], ρ, ρ⟩, 0, 0)) = some (.prf (List.ofFn (0 : Short)) (label "pair") y) :=
    (if_pos rfl).trans (if_pos ⟨rfl, m, m, by simp, by simp [len]⟩)
  have d : (upHandle (C := C) ν (⟨[], ρ, ρ⟩, 0, 0)).input a a ≠ y := fun u => n (third_eq (List.length_ofFn.trans len.symm) ((if_pos rfl).symm.trans u))
  rw [fixed_eval _ (quiet_more₀ ..).1, fixed_eval _ (quiet_more ..).1, PMF.pure_map] at e
  have e := congrFun (pure_inj e) 0
  rw [MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore, q] at e
  swap; · nofun
  swap; · nofun
  change nth (if y = y then (1 : Stream) else 0) 0 = nth (fun k : Fin (2 ^ 25) => nth (if (upHandle (C := C) ν (⟨[], ρ, ρ⟩, 0, 0)).input a a = y then (1 : Stream) else 0) k) 0 at e
  rw [if_pos rfl, if_neg d, nth_self] at e
  simp [nth] at e
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
