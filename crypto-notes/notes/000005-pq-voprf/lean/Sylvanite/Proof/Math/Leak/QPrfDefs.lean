import Sylvanite.Spec.Math.Leak.QPrfDefs
import Sylvanite.Proof.Math.Quantum.PrfKeys
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Leak.KeyDefs
/-!
The keys phase of the quantum PRF proof when KeyGen leaks. The proof in Proof/Math/Quantum/Prf* passes a
number from KeyGen to the adversary; here it encodes what KeyGen and the loading of the key show.
-/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Quantum Suite Suite.QPrf QPrf Seeding Leak
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem unpack_pack (l) : unpack (pack l) = l := by
  have two : ∀ x ∈ l.map (Nat.digits 2) ++ [[1]], ∀ d ∈ x, d < 2 := by
    simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨n, -, rfl⟩ | rfl) d h
    exacts [Nat.digits_lt_base one_lt_two h, by simp_all]
  have e : ∀ m : List (List ℕ), [2].intercalate (m ++ [[1]]) = m.flatMap (· ++ [2]) ++ [1] := fun m => by
    induction m with
    | nil => rfl
    | cons x m ih => cases m <;> simp_all [List.intercalate]
  rw [unpack, pack, Nat.digits_ofDigits 3 (by norm_num) _ ?_ (by simp [e]),
    List.splitOn_intercalate _ (fun x hx h => (two x hx 2 h).false) (by simp)]
  · simp [Function.comp_def, Nat.ofDigits_digits]
  · simp only [e, List.mem_append, List.mem_flatMap, List.mem_singleton]
    rintro d (⟨x, hx, h | rfl⟩ | rfl)
    exacts [(two x (by simp_all) d h).trans (by norm_num), by norm_num, by norm_num]

@[simp] theorem decode_code (g ld) : decode (code g ld) = (g, ld) := by
  simp [decode, code, unpack_pack, Function.comp_def]

variable (L : N.Shows)

variable (T : Setting C N)

noncomputable def phaseK (u : ℕ) : PMF (List (Made C N) × Log (Q₂ C N) (R₂ C N)) :=
  (iter (mkK L T) u).run (ro (unif (R₂ C N))) []

variable (kept : Kept C N)

variable (d : (C.suite N).ServerKey) {u : ℕ} {M : Reg (Q₂ C N)}

/-- From the keys phase to true coins for one key. `z` bounds the calls of KeyGen and of `ownK`,
and `φ` the chance that KeyGen fails. -/
def KeyStep (z : ℕ) (φ : ℝ≥0∞) : Prop :=
  (mkK L T).QBound z ∧ (∀ k, (ownK L kept k).QBound z) ∧
  ∀ {u} {M : Reg (Q₂ C N)} (F : Family C N (u + 1) M) (d q), (∀ n ks ks', Like n ks ks' → F ks n = F ks' n) →
    (∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q) → ∀ X Y r DL v,
    Ex ((C.suite N).keyGen.run (C.suite N).rom (C.suite N).noLogs)
      (pwon ((afterK L T kept d F).toPlay X Y r DL)) ≤ v →
    rt (Ex (phaseK L T (u + 1)) F.total) ≤ rt (u + 1 : ℕ) *
      (rt (v + P.keyTries * T.ε + φ) + (C.seeding N).qKeyErr 0 ((u + 1) * z + q))

end Sylvanite.Final.QPrfL
