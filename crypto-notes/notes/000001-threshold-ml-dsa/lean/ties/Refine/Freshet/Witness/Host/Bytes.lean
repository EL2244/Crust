import Refine.Freshet.Witness.Parts
/-! # The table and the notarization of the run -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function
open Refine.RangeKeys.Spec (cut pack zeros lagrange points numbers Expands)
open Refine.RangeKeys (Wide Gives)
open Refine.Nilas.Code (value value_ok sigOf Hashed)
open _root_.Freshet

theorem numberAt_zeros (head : Bytes) (n a c : ℕ) : numberAt (head ++ zeros n) (head.length + a) c = 0 := by
  rw [numberAt, cut, ← List.drop_drop, List.drop_left, zeros, List.drop_replicate, List.take_replicate, List.reverse_replicate,
    ← List.nil_append (List.replicate _ _), number_zeros]
  rfl
theorem expands_seed {ρ : Rho} {y z : Bytes} (h : Expands (.ofFn ρ ++ y)) : Expands (.ofFn ρ ++ z) := by
  have e (w : Bytes) : (Fips204.pkDecode Fips204.ml65 (.ofFn ρ ++ w)).1 = .ofFn ρ := by
    rewrite [Fips204.pkDecode_form]; exact List.take_left' List.length_ofFn
  unfold Expands at h ⊢
  rwa [e] at h ⊢
variable {S : ShortLived.Signer} {K : Keys}
theorem small_count (h : 1 ≤ S.cap) : (small S K).count = 1 := by
  show (1 + S.cap - 1) / S.cap = 1
  rw [Nat.add_sub_cancel_left, Nat.div_self h]
theorem small_ok (h : 1 ≤ S.cap) (h' : S.cap ≤ 1024) : (small S K).Ok := by
  refine ⟨⟨le_rfl, show 4 ≤ 128 by decide⟩, show ({3} : Finset (Fin 4)).card = Spec.Setting.f ⟨4⟩ by decide, le_rfl, show 1 ≤ 255 by decide, if_neg ?_⟩
  show ¬ (1 = 0 ∨ S.cap = 0 ∨ Spec.Setting.span ⟨4⟩ < S.cap ∨ 16 * S.cap < 1 ∨ 2 ^ 64 ≤ 0 + 1)
  rw [show Spec.Setting.span ⟨4⟩ = 1024 from rfl]
  omega
/-- The table of the run, for the key pk. -/
def oneTable (S : ShortLived.Signer) (K : Keys) (pk : Bytes) : Bytes :=
  zeros 64 ++ ((small S K).terms pk).bytes ++ [1, 2, 3] ++ zeros 774
theorem oneTable_length {pk : Bytes} (l : pk.length = 1952) : (oneTable S K pk).length = 2809 := by
  simp only [oneTable, Terms.bytes, Setting.terms, small, zeros, l, List.length_append, List.length_replicate, le_length, be_length,
    List.length_cons, List.length_nil]
theorem read_oneTable (h : 1 ≤ S.cap) (h' : S.cap ≤ 1024) (O : Oracles) {pk : Bytes} (l : pk.length = 1952) (hp : Expands pk) :
    ∃ T, readTable O ⟨4⟩ (oneTable S K pk) = .ok T ∧ T.terms = (small S K).terms pk ∧ T.placeOf (zeros 8 ++ [1, 1]) = .ok 0 := by
  have c : ((small S K).terms pk).count = 1 := by show pk.length / 1952 = 1; rw [l]
  have ok : ((small S K).terms pk).Ok ⟨4⟩ :=
    ⟨le_rfl, show 1 ≤ 255 by decide, by rw [c]; exact (small_ok (K := K) h h').2.2.2.2.trans (by rw [small_count h]), by rw [c]; exact l⟩
  have e := read_terms ok (zeros 64) ([1, 2, 3] ++ zeros 774)
  rw [← List.length_append, ← List.append_assoc, show (zeros 64).length = 64 from rfl] at e
  have lx := oneTable_length (S := S) (K := K) l
  unfold oneTable at lx ⊢
  generalize hy : zeros 64 ++ ((small S K).terms pk).bytes = y at e lx ⊢
  have ly : (y ++ [1, 2, 3]).length = y.length + 3 := List.length_append
  have base : numbers (cut (y ++ [1, 2, 3] ++ zeros 774) y.length (Spec.Setting.t ⟨4⟩)) = [1, 2, 3] := by
    rw [cut, List.append_assoc, List.drop_left]; rfl
  have z (a n : ℕ) : numberAt (y ++ [1, 2, 3] ++ zeros 774) (y.length + Spec.Setting.t ⟨4⟩ + a) n = 0 := ly ▸ numberAt_zeros _ _ a n
  have z0 : (entryAt (y ++ [1, 2, 3] ++ zeros 774) (y.length + Spec.Setting.t ⟨4⟩) 0).nonce = 0 := z 0 4
  refine ⟨⟨⟨4⟩, bytesG O "freshet/table" (le 1 4 ++ (y ++ [1, 2, 3] ++ zeros 774)) 64, (small S K).terms pk, [1, 2, 3],
    y ++ [1, 2, 3] ++ zeros 774, y.length + Spec.Setting.t ⟨4⟩⟩, ?_, rfl, ?_⟩
  · rw [readTable, e]
    simp only [Bind.bind, Except.bind, base]
    rw [if_neg (not_or.2 ⟨not_not.2 (by rw [List.length_append, ly, zeros, List.length_replicate]; rfl), not_not.2 ⟨by decide, by decide⟩⟩), if_neg, if_neg]
    · rfl
    · refine not_not.2 fun k hk => ?_
      obtain rfl : k = 0 := by omega
      exact (show keyAt pk 0 = pk from List.take_of_length_le l.le).symm ▸ hp
    · refine not_not.2 fun p hp _ => ?_
      obtain rfl : p = 0 := Nat.lt_one_iff.1 hp
      exact ⟨by rw [z0], (z 4 2).trans_lt (by decide), nofun⟩
  · have v : ((small S K).terms pk).viewOf (zeros 8 ++ [1, 1]) = .ok 0 := rfl
    have pl : ((small S K).terms pk).place 0 = .ok 0 := rfl
    simp only [Table.placeOf, Table.place, Table.entry, v, pl, Bind.bind, Except.bind, z0]
    rfl
variable [Lock]
/-- A head with three signatures of the right length passes, if the verifier takes them. -/
theorem claim_passes (O : Oracles) {m : Members} (lm : m.keys.length = 4 * 1952)
    (hv : ∀ i < 4, ∀ b σ : Bytes, σ.length = 3309 → O.verify 65 (keyAt m.keys i) b σ = true) (M : Bytes) {tab rest : Bytes} {φ : List F}
    (lt : tab.length = 64) (lφ : φ.length = 2) (lr : rest.length = 3309 * 3) :
    checkClaim O ⟨4⟩ m M (tab ++ encs φ ++ listHead ⟨4⟩ [1, 2, 3] ++ rest) =
      .ok ⟨tab, Spec.digest O tab M, salt O (Spec.digest O tab M) φ, M⟩ := by
  have l : (tab ++ encs φ).length = Spec.Setting.claimLen ⟨4⟩ := by rw [List.length_append, lt, encs_length, lφ]; rfl
  have e : readElems (tab ++ encs φ) 64 (Spec.Setting.f ⟨4⟩ + 1) = .ok φ := readElems_ok.2 ⟨lφ, by
    rw [cut, List.drop_left' lt, List.take_of_length_le (by rw [encs_length, lφ]; decide)]⟩
  have w : signers ⟨4⟩ (Spec.Setting.t ⟨4⟩) (listHead ⟨4⟩ [1, 2, 3] ++ rest) = some [1, 2, 3] := signers_first (c := 3) (by decide) lr
  have ll := (signers_some w).2.2.2
  rw [checkClaim, List.append_assoc (tab ++ encs φ), if_neg (by rw [List.length_append, l]; omega), List.take_left' l, List.drop_left' l,
    readClaim, if_neg (not_not.2 l), e, List.take_left' lt]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, w]
  rw [if_pos]
  · rfl
  intro j hj
  have hj : j < 3 := hj
  have r : 1 ≤ [1, 2, 3][j]! ∧ [1, 2, 3][j]! ≤ 4 := by interval_cases j <;> decide
  refine ⟨r.1, by rw [lm]; exact r.2, hv _ (by omega) _ _ ?_⟩
  rw [signature, Refine.RangeKeys.cut_length, ll]
  show min 3309 (3 + 3309 * 3 - (3 + 3309 * j)) = 3309
  omega

end Refine.Freshet.Code
