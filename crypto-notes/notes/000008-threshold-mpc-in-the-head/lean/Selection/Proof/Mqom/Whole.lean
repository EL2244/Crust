import Selection.Proof.Single.Main
import Selection.Proof.Single.Calls
import Selection.Proof.Mqom.Seeded
import Selection.Spec.Mqom.Whole
/-! The bounds for MQOM, put into the theorem on public presignatures. -/
namespace Selection.Mqom
open Faest Scheme Single
open Faest.Prog hiding pure bind
variable {P : Params}

def verCounts : (VerSig (O P) 2 256 1 256).Q → Bool
  | .other q => Call.counts q
  | _ => false

theorem calls_check {s} (pk μ σ) :
    ((withOwner P s).check pk μ σ).AtMost (Query.otherIn Call.counts) (genCalls P + nodeCalls P) := by
  refine AtMost.lift (p := verCounts) (fun q => by cases q <;> exact atMost_ask (S := (withOwner P s).All) _) ?_
  have other {α : Type} {p : Prog (O P) α} {n} (h : Calls p n) :
      (p.lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)).AtMost verCounts n :=
    AtMost.lift (p := Call.counts) (fun q => atMost_ask (S := VerSig (O P) 2 256 1 256) (p := verCounts) (.other q)) h
  cases σ with
  | none => trivial
  | some σ =>
    rw [← Nat.zero_add (genCalls P + _)]
    refine AtMost.bind (other (calls_deriveChallenge _ _)) fun r => ?_
    cases r with
    | none => trivial
    | some i => exact AtMost.bind (m := 0) (other (calls_recompute ..)) fun _ _ _ _ => trivial

theorem seeded_numbers (qp q' : Nat) (hq : qp ≤ 2 ^ 64) :
    ((4 : Nat) * ((q' + qp * 26078 : Nat) + q') / 2 ^ 128 + choose qp (4 + 1) / 2 ^ (112 * 4) +
      qp ^ 2 * ((17 : Nat) * ((8 : Nat) + 5)) / 2 ^ 240 : Rat) ≤ 8 * q' / 2 ^ 128 + qp / 2 ^ 111 := by
  have ⟨h4, h5, h6⟩ := powers_le qp hq
  generalize (qp : Rat) ^ 5 = x at *
  generalize (qp : Rat) ^ 2 = y at *
  push_cast at *
  set_option exponentiation.threshold 500 in grind

theorem ask_plain (H : Hashes P) {A : (withOwner P false).PreForger} {qp} (hA : ∀ pk, (A pk).AtMost PreQ.isPre qp) :
    icm (fun E => (withOwner P false).advAsk ((cipherIn H).fns E) (withOwner P false).preBy sim qp
      ((withOwner P false).asker sim A)) = advZkIdeal H qp ((withOwner P false).distinguisher sim A) :=
  congrArg icm (funext fun _ => (askerOnList (withOwner P false) sim A).2 _ qp rfl hA)

theorem ask_seeded (H : Hashes P) (A : (withOwner P true).PreForger) (ν qp q)
    (h : Budget ((withOwner P true).distinguisher sim A) qp q) :
    icm (fun E => (withOwner P true).advAsk ((cipherIn H).fns E) (withOwner P true).preBy sim qp
      ((withOwner P true).asker sim A)) ≤ advPgow H (reduction ν qp ((withOwner P true).distinguisher sim A)) +
      ν * ((q + genCalls P + qp * nodeCalls P : Nat) + (q + genCalls P : Nat)) / 2 ^ 128 +
      choose qp (ν + 1) / 2 ^ (112 * ν) + qp ^ 2 * (P.tau * (P.ell + 5)) / 2 ^ 240 := by
  have e : (withOwner P true).preBy = preOf := funext fun k => by cases k <;> rfl
  rw [← (askerOnList (withOwner P true) sim A).1] at h ⊢
  generalize (withOwner P true).asker sim A = D at h ⊢
  rw [inAdvance_owner (S := scheme P) _ D] at h ⊢
  rw [e]
  have a (f) : (withOwner P true).advAsk f preOf sim qp D = (scheme P).advAsk f preOf sim qp D :=
    advAsk_owner (S := scheme P) f sim (preOf true) preOf qp D
  simp only [a]
  exact (idealBoundKinds P H ν qp q D h).1

attribute [local irreducible] Scheme.distinguisher Scheme.asker reduction advPgow advZkIdeal

theorem budget_distinguisher {s} {A : (withOwner P s).PreForger} {qc qp} (hA : ∀ pk, (A pk).AtMost PreQ.isPre qp)
    (hc : ∀ pk, (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc) :
    Budget ((withOwner P s).distinguisher sim A) qp (qc + (genCalls P + nodeCalls P)) := fun pk l hl =>
  (otherCalls (withOwner P s) sim A pk Call.counts qc qp (hc pk) (hA pk)).2 _ (calls_check pk) l hl

attribute [local irreducible] Budget in
theorem ask_fast (s) (H : Hashes .fast) {A : (withOwner .fast s).PreForger} {qp q} (hA : ∀ pk, (A pk).AtMost PreQ.isPre qp)
    (h : Budget ((withOwner .fast s).distinguisher sim A) qp q) (hq : qp ≤ 2 ^ 64) :
    icm (fun E => (withOwner .fast s).advAsk ((cipherIn H).fns E) (withOwner .fast s).preBy sim qp
      ((withOwner .fast s).asker sim A)) ≤ advPgow H (reduction 4 qp ((withOwner .fast s).distinguisher sim A)) +
      (if s then 8 else 4) * (q + 4288 : Nat) / 2 ^ 128 + qp / 2 ^ 111 := by
  cases s
  · exact ask_plain H hA ▸ (idealBoundFast H qp q _ h hq).1
  · have h1 := ask_seeded H A 4 qp q h
    simp only [show nodeCalls .fast = 26078 by decide, show genCalls .fast = 4288 from rfl, Params.tau, Params.ell] at h1
    exact Rat.le_trans h1 (absorb _ (seeded_numbers qp _ hq))

theorem regroup {a b c d x y z h : Rat} (h1 : a ≤ b + c + d) (h2 : c ≤ x + y + z) (h3 : d ≤ h) :
    a ≤ b + x + y + z + h := by grind

theorem pre_le {s} (H : Hashes P) {A : (withOwner P s).PreForger} {q qp} (hA : (withOwner P s).Bounded A q qp)
    (hq : qp ≤ 2 ^ 64) {x y z : Rat} (h : icm (fun E => (withOwner P s).advAsk ((cipherIn H).fns E) (withOwner P s).preBy
      sim qp ((withOwner P s).asker sim A)) ≤ x + y + z) :
    icm (fun E => (withOwner P s).probROM ((cipherIn H).fns E) ((withOwner P s).preGame A)) ≤
      icm (fun E => (withOwner P s).probROM ((cipherIn H).fns E) ((withOwner P s).nmaGame ((withOwner P s).nmaForger sim A))) +
        x + y + z + (q + qp) / 2 ^ 190 := by
  have := expect_mono (idealCipher 128 128) fun E =>
    preFromKeyOnlyKinds (withOwner P s) ((cipherIn H).fns E) sim _ (minEntropy P _) A q qp hA
  rw [expect_add, expect_add, expect_const] at this
  exact regroup this h (guessTermLevel (withOwner P s) q qp _ (Nat.le_refl _) (Nat.le_refl _) Rat.le_refl hq)

theorem preBoundFast : PreBoundFast := by
  intro s H A q qc qp S q' B hA hc hq
  have e : qc + (genCalls .fast + nodeCalls .fast) + 4288 = q' := by
    have h1 : nodeCalls .fast = 26078 := by decide
    have h2 : genCalls .fast = 4288 := rfl
    omega
  have hB := budget_distinguisher (fun pk => (hA pk).2) hc
  have h1 := ask_fast s H (fun pk => (hA pk).2) hB hq
  have h2 := (idealBoundFast H qp _ _ hB hq).2
  rw [e] at h1 h2
  exact ⟨pre_le H hA hq h1, h2⟩

end Selection.Mqom
