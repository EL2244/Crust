import Selection.Proof.Single.Main
import Selection.Proof.Single.Calls
import Selection.Proof.Sdith.Compact
/-! The game with public presignatures, for an ideal cipher. -/
namespace Selection.Sdith
open Faest Seeds Ratio Scheme Single
open Faest.Prog hiding pure bind
variable {P : Params}

theorem recompute_calls (pk salt) (i : Indices P) {z : List Block} (hz : z.length = i.cover.length) (c y free) :
    Costs (recompute pk salt i z c y free) (P.treeCalls + 39712) :=
  (expand_calls _ i (List.map_fst_zip (Nat.le_of_eq hz.symm))).bind (m := 39712) fun _ =>
    ((auxDigest_calls _ _ _).bind fun _ => ((hash_calls _ _).map _).bind fun _ => (hash_calls _ _).bind fun _ =>
      ((matrix_calls _).bind fun _ => (hash_calls _ _).map _).map _).mono (by omega)

def cipherInVer : VerQ (O P) 0 1 → Bool | .other q => q.isCipher | _ => false

theorem verify_calls (pk σ) :
    (verify (P := P) pk σ).AtMost (S := VerSig (O P) 0 256 1 256) cipherInVer P.verifyCalls := by
  cases σ with
  | none => trivial
  | some σ =>
    have h {α : Type} {p : Prog (O P) α} {n} (hp : Costs p n) := AtMost.lift (p' := cipherInVer)
      (fun q => atMost_ask (S := VerSig (O P) 0 256 1 256) (.other q)) hp
    refine ((h ((challengeAt_calls _ _).mono (n' := 2) (by split <;> omega))).bind (m := P.treeCalls + 39712)
      fun r => ?_).mono (by rw [Params.verifyCalls]; omega)
    cases r with
    | none => trivial
    | some i =>
      dsimp only
      split
      · trivial
      · exact (h (recompute_calls _ _ i (List.length_map ..) _ _ _)).bind (m := 0) fun _ =>
          (atMost_ask (S := VerSig (O P) 0 256 1 256) (.last _ 0)).map _

theorem guess_eq (S : Scheme) (h : S.d = 0) (q qp : Nat) :
    S.guessTerm q qp (1 / 2 ^ 384) = qp * (q + qp) / 2 ^ 384 := by
  rw [guessTerm, h, ← mul_inv_pow (qp * (q + qp))]
  simp [Rat.div_def]

theorem add_chain {a b c d x y : Rat} (h1 : a ≤ b + c + d) (h2 : c ≤ x + y) : a ≤ b + x + y + d := by grind

def functions (hashes : Prog Sig.empty (Hashes P)) : Prog Sig.empty (Fns P) :=
  hashes.bind fun H => (idealCipher 128 128).bind fun E => .pure ((cipherIn H).fns E)

theorem expect_functions (hashes : Prog Sig.empty (Hashes P)) (x) : (functions hashes).expect x = mean hashes x := by
  simp only [functions, expect_bind]; rfl

theorem preIdeal : PreIdeal := by
  intro P H A q qp n S hA hn hq hs
  have h1 := preFromKeyOnlyAveraged S _ (functions H) id sim _ rfl (fun _ => minEntropy P _) A q qp hA
  have h2 := (idealBound P H qp (S.distinguisher sim A) _ ⟨hq, ⟨n + P.verifyCalls, fun pk =>
    (otherCalls S sim A pk _ n qp (hn pk) (hA pk).2).2 _ fun μ σ => AtMost.lift (p := cipherInVer)
      (fun q => by cases q <;> exact atMost_ask (S := S.All) _) (verify_calls pk σ), Rat.le_refl⟩, hs⟩).1
  rw [guess_eq S rfl, expect_functions, expect_functions, expect_functions] at h1
  rw [Rat.natCast_add] at h2
  exact add_chain h1 h2

theorem compactPreIdeal : CompactPreIdeal := by
  intro P H A q qp n S hA hn hq hs
  have h1 := preFromKeyOnlyAveraged S _ (functions H) id compactSim _ rfl
    (fun _ => compactMinEntropy P _) A q qp hA
  have h2 := (compactIdealBound P H qp (S.distinguisher compactSim A) _ ⟨hq, ⟨n + P.verifyCalls, fun pk =>
    (otherCalls S compactSim A pk _ n qp (hn pk) (hA pk).2).2 _ fun μ σ => AtMost.lift (p := cipherInVer)
      (fun q => by cases q <;> exact atMost_ask (S := S.All) _) (verify_calls pk σ), Rat.le_refl⟩, hs⟩).1
  rw [guess_eq S rfl, expect_functions, expect_functions, expect_functions] at h1
  rw [Rat.natCast_add] at h2
  exact add_chain h1 h2

end Selection.Sdith
