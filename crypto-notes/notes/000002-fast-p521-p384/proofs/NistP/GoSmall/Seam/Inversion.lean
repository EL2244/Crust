import NistP.GoSmall.Seam.Inverts
import NistP.GoSmall.Seam.Served
import NistP.GoSmall.Seam.Cross
/-! # The inversions by units cross -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes : Bool}

theorem plan_inverse {c F lanes Z k P m s shown} (e : plan c F lanes Z k = some P) (r : P.rel = .inverse m s true shown) :
    ∃ a f, k = ⟨"modulus.inverseByUnits", [.const m, .dat a, .int shown.toNat], f, 1⟩ ∧ P = ⟨.inverse m s true shown, [.words (.dat a)], [], 9, []⟩ ∧ (m = c.p ∨ m = c.n) := by
  obtain ⟨name, args, f, n⟩ := k
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases r; done) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases r)
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases r; done) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases r; done) | skip
    all_goals
      cases e
      simp only [Rel.inverse.injEq, decide_eq_true_eq] at r
      obtain ⟨rfl, rfl, rfl, rfl⟩ := r
      casesm* _ ∧ _
      subst_vars
      refine ⟨_, f, ?_, rfl, by assumption⟩
      casesm* _ = (0 : ℤ) ∨ _ <;> subst_vars <;> rfl

def units (arm b : Bool) : Package × Edge.Program × List (String × ℕ × ℕ) :=
  if arm then (Neon.package, Neon.text, Neon.moduli) else if b then (Ifma.package, Ifma.text, Ifma.moduli) else (Avx2.package, Avx2.text, Avx2.moduli)

theorem units_act {arm b X} (S : Serving (target arm b) (units arm b).1 X) : ∀ v ∈ (units arm b).2.2, ∀ f ∈ [("units_", false), ("unitsPublic_", true)],
    ActsWith (units arm b).2.1 X (Modulus.unitsCall (f.1 ++ v.1)) (Modulus.Inverse v.2.1 v.2.2) := by
  cases arm <;> cases b <;> simp only [units, target, if_true, Bool.false_eq_true, if_false] at S ⊢
  exacts [avx2_acts S, ifma_acts S, neon_acts S, neon_acts S]

/-- STATUS: a call of `inverseByUnits` is a run of its text, in which the units run on the processor, and does what the plan says. -/
theorem inversion (arm b) : Part h lanes (target arm b) fun r => ∃ m s shown, r = .inverse m s true shown := by
  rintro k P e ok - ⟨m, s, shown, r⟩
  obtain ⟨a, f, rfl, rfl, mine⟩ := plan_inverse e r
  have among : (m, s) ∈ inverted := by
    simp only [Link.fine, tied, e, Option.all_some, Bool.and_eq_true] at ok
    simpa [texted, texts, vectors] using ok.2
  obtain ⟨name, hv⟩ : ∃ name, (name, m, s) ∈ (units arm b).2.2 := by
    have : (units arm b).2.2.map (·.2) = inverted := by cases arm <;> cases b <;> rfl
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (this ▸ among)
    exact ⟨v.1, e ▸ hv⟩
  let w := if shown then "unitsPublic_" else "units_"
  have hw : (w, shown) ∈ [("units_", false), ("unitsPublic_", true)] := by cases shown <;> simp [w]
  refine crosses_via (pk := (units arm b).1) (P0 := (units arm b).2.1) (by cases arm <;> cases b <;> simp [units, target, amd64, arm64]) (by cases arm <;> cases b <;> simp only [units, if_true, Bool.false_eq_true, if_false, Avx2.text, Ifma.text, Neon.text] <;> exact ⟨_, _, rfl⟩)
    (serving_met arm b _ (by cases arm <;> cases b <;> simp [units])) (fun _ => w ++ name) none (p := { result := "dat" }) (fun _ => [resultAt f, numberOf (.dat a)]) none ?_
    (fun _ _ => ⟨placed_runs (by simp [resultAt, numberOf]) (by simp [resultAt, numberOf, Given.data, Given.pointer]), by simp [resultAt, numberOf, Given.length]⟩) fun R Q sh known _ ι ν st _ _ _ =>
      ⟨.of (n := f + 1) ?_ rfl, by simp [Sized, resultAt, numberOf, Given.bytes, Given.elements, Given.length, Link.nine], ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · simp only [w]
    rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases arm <;> cases b <;> cases shown <;>
      simp only [units, Neon.moduli, Ifma.moduli, Avx2.moduli, if_true, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv <;>
      rcases hv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> first | (exact absurd mine (by decide +kernel)) | (show _ = _; kernel_rfl)
  · refine ⟨fun _ => True, _, fun _ => Link.nine (value st.env (.dat a)).number, fun o => o 0, [], by simp [resultAt, numberOf], fun X S _ => ⟨_, by simp [Modulus.unitsCall, key], rfl,
      .with (units_act S _ hv _ hw) rfl, by simp only [Modulus.unitsCall]; matched, fun z => by simp [Modulus.unitsCall, inputs, width, input_numberOf, List.zipIdx_cons],
      fun o => by simp [Modulus.unitsCall, outputs, List.zipIdx_cons], by simp [Modulus.unitsCall, changed, resultAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
      fun t _ o v r c => ⟨[o 0], by simpa [Rel.holds, In.read, Rel.flat, Modulus.Inverse] using r, fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
    · obtain rfl : j = 0 := by simpa using hj
      exact ⟨by simpa [resultAt, Given.bytes] using c.length 0 _ rfl, by simp [c.env, resultAt, numberOf, Given.named, Rel.data, List.zipIdx_cons]⟩
    · simp [c.env, resultAt, numberOf, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

end NistP.GoSmall.Seam
