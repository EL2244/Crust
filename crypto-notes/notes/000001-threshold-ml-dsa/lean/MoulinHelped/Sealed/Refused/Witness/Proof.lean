import MoulinHelped.Sealed.Refused.Witness.Spec
import MoulinHelped.Sealed.Refused.Main
import MoulinHelped.Sealed.Witness.Main
/-! # A fixed output wins beside an honest member -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop MoulinHelped.Witness Shared.Games Moulin.Proof
open MoulinHelped.Fast.Witness (duoC duoC_on0)
open MoulinHelped.Sessions (types holding)
theorem wins' : ∃ (D : Form duoC Unit) (a : Forgery (types duoC Unit)), Fits D 1024 1024 3 (2 ^ 128) 1 ∧ (⟨1, by decide⟩ : Party duoC) ∈ a.origin.com.parties ∧
    ∀ level, 0 < forgery D level fun _ => pure a := by
  obtain ⟨D, o, f, ho, y, my, key, mk, -, home, prot, stays, few, -⟩ := met_zero
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  let h := holding duoC Unit D.level y.1.1 key
  let w : Log (layered D) := ⟨y.1, duoC.corrupt.toList.map .corrupt⟩
  have none {c r} (a : w.Approved c r) : False := by obtain ⟨i, -, run, _, _, m⟩ := a; simp [w] at m
  refine ⟨D, ⟨h, [], σ⟩, f, mem_filter.2 ⟨mem_univ _, key, mk, rfl, home⟩, fun level => at_once o ((model D).unapproved level) _ my ?_⟩
  have valid : fixed o ((model D).valid w level ⟨h, [], σ⟩) = .pure True := by
    have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := More.accepted_zero key _ [] _ fun _ => rfl
    show fixed o ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [fixed_bind, Sessions.fixed_through (W' := Oracle.Ans duoC) (fun z => Prog.ask (Sum.inl z) Prog.ret) Chain.table o fun z => congrArg PMF.pure (ho z)]
    erw [acc]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot _⟩)
  show fixed o ((model D).valid w level ⟨h, [], σ⟩ >>= _) = _
  rw [fixed_bind, valid, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, fun h' v u => ?_⟩)
  obtain rfl : h' = h := by
    clear u
    induction v with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact (stays _ _ a).elim
  fin_cases level
  · obtain ⟨r, f, c, -, a⟩ := u; exact none a
  · exact few _ (fun c ⟨r, _, a⟩ => none a) u
  · obtain ⟨r, f, a⟩ := u; exact few _ (fun c a => none a) a
  · obtain ⟨r, f, a, -⟩ := u; exact few _ (fun c a => none a) a
  · obtain ⟨r, f, a, -⟩ := u; exact few _ (fun c a => none a) a

theorem split_wins : Refused.Witness.Splits := by
  obtain ⟨D, a, f, m, w⟩ := wins'
  have s := Refused.Main.stricter duoC Unit D
  exact ⟨duoC, D, a, ⟨1, by decide⟩, f, s.2.1 a _ _ m (by decide), fun level => by rw [s.2.2]; exact w level⟩
end MoulinHelped.Sealed
