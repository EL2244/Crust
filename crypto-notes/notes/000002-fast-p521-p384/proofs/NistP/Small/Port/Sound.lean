import NistP.Small.Check.Port
import NistP.Small.Rust.Over
import NistP.Small.Check.Steady
/-! # Soundness of the check for the portable machine of the crate -/
namespace NistP.Small.Port
variable [Routines]
open Isa NistP.Word Isa.Word NistP.Arith NistP.Edge NistP.Edge.Sym NistP.Small.Text
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve}

theorem call_sound {R : ℕ} {D : Dump} (ok : D.Ok C R) {cls} {S : Scans} (fit : S.Fit C.p cls) {P T jobs} {bases : List (ℕ × List Lane)} {judges z tidy more a n}
    (hb : ∀ F, Gives F T → ∀ e ∈ bases, Small.Means (limbFormat C.p cls S.place) (ideal C R) (F.fn e.1) (width T e.1) e.2)
    (c : callOk P D T jobs (limbFormat C.p cls S.place).le (allMeans T S bases judges) z tidy more a n = true) : Answers C D (limbFormat C.p cls S.place) P a n := by
  simp only [callOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨ha, u⟩, c1⟩, c2⟩ := c
  obtain ⟨F, t, G, hs⟩ := units_sound u
  intro ι d k h x y r s valid St Y m args w ld I pw giv
  let fn (π : List Bool) := along P D T jobs z tidy more a n π
  have look (π) (hπ : π ∈ Expect.paths (Expect.api unit D.consts a (min n D.form.size))) : ((Expect.paths (Expect.api unit D.consts a (min n D.form.size))).map fun π => (π, fn π)).lookup π = some (fn π) := by
    generalize Expect.paths _ = l at hπ
    induction l with
    | nil => cases hπ
    | cons q l ih => by_cases e : π = q <;> simp_all [List.lookup_cons, beq_false_of_ne]
  have got {π f} (e : fn π = some f) : Text.calls T f = true ∧ ∃ g, eitherWay P (jobs.map (·.sum)) (entry D a n) (cellsOf (outBytes D.form.size a)) (settledAt D a (min n D.form.size) π) π = some g ∧ ∀ x, g.eval F x = f.eval F x := by
    simp only [fn, along, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
    obtain ⟨g, eg, _, c, rfl⟩ := e
    split at c
    case isFalse => cases c
    rename_i c'
    simp only [Bool.and_eq_true] at c'
    exact ⟨c'.2, g, eg, sameFn_sound (G.inlines _) c'.1⟩
  obtain ⟨π, hπ, ks, out, oc, s1, s2, ans⟩ := api_sound (F := fun _ => F) ok ha c2 (fun π g args k hg => by
    cases e : (((Expect.paths (Expect.api unit D.consts a (min n D.form.size))).map fun π => (π, fn π)).lookup π).join with
    | none => simp only [fn] at e; simp only [e] at hg; cases hg
    | some f =>
      have e' := e
      simp only [fn] at e'; simp only [e'] at hg
      obtain ⟨_, e1, rfl⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, _, e2, -⟩ := List.lookup_eq_some_iff.1 e1
      obtain ⟨q, -, e3⟩ := List.mem_map.1 (e2 ▸ List.mem_append_right _ (.head _))
      exact means_sound fit G (hb F G) (got (Prod.mk.inj e3).2).1 g args k hg) giv St
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (c1 _ (List.mem_map_of_mem hπ))
  have lk := look π hπ
  simp only [fn] at lk
  simp only [lk, show along P D T jobs z tidy more a n π = some f from e, Option.join_some, Option.getD_some] at s1 s2
  obtain ⟨-, g, eg, ev⟩ := got e
  rw [← ev] at s1 s2
  obtain ⟨o, s, call⟩ := either_way t (hs Y) eg ld I pw oc s1 s2 (answer_shape ha ans)
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨out, e ▸ s, ans⟩, r⟩

end NistP.Small.Port
