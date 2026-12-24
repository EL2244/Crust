import Selection.Proof.Single.Main
import Selection.Proof.Single.Calls
import Selection.Proof.MqomOne.Clash
/-! The calls of the verifier. -/
namespace Selection.MqomOne
open Faest Scheme Single Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params}

theorem calls_gather (salt s p n) : Calls (gather (P := P) salt s p n) (s.size - 1) := by
  induction s generalizing p n with
  | leaf => trivial
  | node id l r il ir =>
    cases n
    · exact (calls_expand ..).last
    · exact ((il _ _).seq fun _ => (ir _ _).last).mono (by simp only [Shape.size]; omega)

theorem calls_expandPath (salt) {s} (m : Heap Bool s) (p n) : Calls (expandPath (P := P) salt m p n) (s.size - 1) := by
  induction m generalizing p n with
  | leaf => trivial
  | @node id l r ml mr il ir =>
    rw [expandPath]; split
    · exact ((il _ _).seq fun _ => (ir _ _).last).mono (by simp only [Shape.size]; omega)
    · exact (calls_gather ..).last

def verCounts : (VerSig (O P) 2 256 1 256).Q → Bool
  | .other q => Call.counts q
  | _ => false

theorem calls_check (pk μ σ) :
    ((scheme P).check pk μ σ).AtMost (Query.otherIn Call.counts) (genCalls P + nodeCalls P) := by
  refine AtMost.lift (p := verCounts) (fun q => by cases q <;> exact atMost_ask (S := (scheme P).All) _) ?_
  have other {α : Type} {p : Prog (O P) α} {n} (h : Calls p n) :
      (p.lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)).AtMost verCounts n :=
    AtMost.lift (p := Call.counts) (fun q => atMost_ask (S := VerSig (O P) 2 256 1 256) (p := verCounts) (.other q)) h
  have hs (salt i s c aux a) : Calls (fromSeeds (P := P) pk salt i s c aux a) (genCalls P + P.tau * (2 ^ P.ell * 5)) :=
    (calls_equations _).seq fun _ => (calls_leavesWith ..).seq (m := 0) fun _ => Calls.last
      (calls_tabulate (m := 0) fun _ => (calls_hash _ _).skip fun _ => Calls.last (calls_hash _ _).last)
  cases σ with
  | none => trivial
  | some σ =>
    rw [← Nat.zero_add (genCalls P + _)]
    refine AtMost.bind (other (calls_derive _ _).last) fun r => ?_
    cases r with
    | none => trivial
    | some i =>
      refine AtMost.mono (AtMost.bind (other (calls_expandPath ..)) fun _ =>
        AtMost.bind (m := 0) (other (hs ..)) fun _ _ _ _ => trivial) ?_
      rw [size_shape, nodeCalls]; cases P <;> decide

theorem regroup {a b c d f g h : Rat} (h1 : a ≤ b + c + d) (h2 : c ≤ f + g) (h3 : d ≤ h) : a ≤ b + f + g + h := by
  grind

end Selection.MqomOne
