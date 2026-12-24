import MoulinHelped.Sealed.OnBytes.Refused.Witness.Spec
import MoulinHelped.Sealed.OnBytes.Refused.Main
import MoulinHelped.Sealed.OnBytes.Witness.Wins
/-! # A fixed output wins beside an honest member -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Witness Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types holding)
theorem wins' : ∃ (N : Setting duoL Unit) (a : Forgery (types duoL Unit)), Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧ (⟨1, by decide⟩ : Party duoL) ∈ a.origin.com.parties ∧
    ∀ level, 0 < forgeryOnBytes N level fun _ => pure a := by
  obtain ⟨N, -, f, ap, y, my, key, mk, -, home, prot, stays, few, -⟩ := met_zero
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  let h := holding duoL Unit N.level y.1.1 key
  let w : Log (layered N.form) := ⟨y.1, duoL.corrupt.toList.map .corrupt⟩
  have ew : (asRead (N := N) ⟨⟨y.1, duoL.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩).log = w := by
    simp only [asRead, w, List.map_map]; rfl
  have none {c r} (a : w.Approved c r) : False := by obtain ⟨i, -, run, _, _, m⟩ := a; simp [w] at m
  have new (level : Fin 5) : (model N.form).New w w.Approved false level ⟨h, [], σ⟩ := fun h' v u => by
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
  have won (level) (st) : fixed (zeroTable duoL) (((model N.form).unapproved level ⟨h, [], σ⟩ ⟨w, st, ()⟩).via N.oracle) = .pure True := by
    have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := More.accepted_zero key _ [] _ fun _ => rfl
    show fixed _ (Prog.via _ (((Prog.via _ _ : Prog _ _ Prop) >>= _) >>= _)) = _
    rw [Hop.via_bind, Hop.via_bind, fixed_bind, fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table (zeroTable duoL) fun _ => rfl]
    erw [acc]
    rw [PMF.pure_bind]
    exact (PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨⟨trivial, prot _⟩, new level⟩))
  refine ⟨N, ⟨h, [], σ⟩, f, ap, mem_filter.2 ⟨mem_univ _, key, mk, rfl, home⟩, fun level => at_once my _ _ ?_⟩
  have := won level y.2.1
  rw [← ew] at this
  exact this

theorem split_wins : Refused.Witness.Splits := by
  obtain ⟨N, a, f, ap, m, w⟩ := wins'
  have s := Refused.Main.stricter duoL Unit N
  exact ⟨duoL, N, a, ⟨1, by decide⟩, ⟨f, ap⟩, s.2.1 a _ _ m (by decide), fun level => by rw [s.2.2]; exact w level⟩
end MoulinHelped.Sealed.OnBytes
