import Rime.Counted.Proof.Bytes.Length
import Rime.Counted.Proof.Bytes.Parts
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec Fq)
open Cost.Data (code)
variable {x : Caps} (h : x.ρ ∈ Rime.rows)
include h

theorem hasParty (i : Fin x.ρ.n) : Has (sized 4) i (code i) := ⟨rfl, size_lt.2 (by have := row_small h; omega)⟩
theorem hasTry (i : Fin x.ρ.K) : Has (sized 9) i (code i) := ⟨rfl, size_lt.2 (by have := row_small h; omega)⟩
theorem hasSet {m : ℕ} (S : {S : Finset (Fin x.ρ.n) // #S = m}) : Has (sized 6) S (code S) :=
  ⟨rfl, size_lt.2 ((setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (row_small h).1))⟩
theorem pt_at : Made 60000 fun c => ∀ E k a (z : Point x.G), (code z).size ≤ a → Few (x := x) k (.h z) →
    Ev E (code z) (input (wire x.suite) z) exact c (strWork (x := x) (.h z) + listWork (x := x) (.h z) * k ^ 2 + 55 * a - 100) := by
  apply Exists.intro (pick .fst [_, .comp (params_at h).code .snd, _, _, pick (.comp .fst (.comp .snd (.comp .snd .snd))) [_, _, _, _, _] 0, .comp (entry_at (x := x)).code .snd, _, _, _, _, _, _, _, .comp (pub_at h).code .snd, _, _, _, _, _, _, pick (.comp .fst (.comp .snd .snd)) [_, _, _, _] 0, _, _, _, _, _, _] 0)
  refine ⟨fun E k a z hs hk => ?_, ?_⟩
  · have := glue_le k; have := square_le k; have hn := (row_small h).1
    have := hasParty h; have := @hasSet x h
    have : glue 5 258 ≤ 50000 := by unfold glue; decide +kernel
    cases z with
    | description p =>
      exact (Ev.pick (k := 1) (m := 1) rfl rfl (evAfter (c' := .snd) ((params_at h).spec E a p ((le_pair hs).2)) rfl)).le
        (by simp +ground only [Heavy, strWork, listWork, if_false]; omega)
    | entry e =>
      refine (Ev.pick (k := 5) (m := 1) rfl rfl (evAfter (c' := .snd) (entry_at.spec E k a e ((le_pair hs).2) hk) rfl)).le ?_
      have : 2 ^ 18 ≤ strWork (x := x) (.h (.entry e)) := by unfold strWork; split_ifs <;> omega
      simp +ground only; omega
    | publicValues P =>
      exact (Ev.pick (k := 13) (m := 1) rfl rfl (evAfter (c' := .snd) ((pub_at h).spec E k P hk) rfl)).le
        (by simp +ground only [Heavy, strWork, listWork, if_true]; omega)
    | identity s =>
      change Val.size (pair (num 0) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 0) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | other s =>
      change Val.size (pair (num 2) (code s)) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll s (a := a) (by omega)
      change Ev E (pair (num 2) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | run s t u =>
      change Val.size (pair (num 3) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 3) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 3) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | round s t u r =>
      change Val.size (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll t (a := a) (by omega)
      have := hasAll u (a := a) (by omega)
      change Ev E (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 6) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | view s t u r =>
      change Val.size (pair (num 7) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll t (a := a) (by omega)
      have := hasAll r (a := a) (by omega)
      have := hasList u (k := k) hk
      change Ev E (pair (num 7) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 7) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | pair s t u r q =>
      change Val.size (pair (num 8) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code q)))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll u (a := a) (by omega)
      have := hasAll r (a := a) (by omega)
      change Ev E (pair (num 8) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code q)))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 8) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | pad s =>
      change Val.size (pair (num 9) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 9) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 9) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | tag s t =>
      change Val.size (pair (num 10) (pair (code s) (code t))) ≤ a at hs; simp only [Val.size] at hs
      have := hasList t (k := k) hk
      change Ev E (pair (num 10) (pair (code s) (code t))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 10) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | give s =>
      change Val.size (pair (num 11) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 11) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 11) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | group s t u =>
      change Val.size (pair (num 12) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 12) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 12) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | mac s t u r =>
      change Val.size (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll u (a := a) (by omega)
      have := hasAll r (a := a) (by omega)
      change Ev E (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 14) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | box s t =>
      change Val.size (pair (num 15) (pair (code s) (code t))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 15) (pair (code s) (code t))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 15) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | id s =>
      change Val.size (pair (num 17) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 17) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 17) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | piece s t u =>
      change Val.size (pair (num 18) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 18) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 18) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | pieceKey s t u =>
      change Val.size (pair (num 19) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 19) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 19) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | rootKey s =>
      change Val.size (pair (num 21) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 21) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 21) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | coin s t u =>
      change Val.size (pair (num 22) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 22) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 22) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | dealDigest s t u r =>
      change Val.size (pair (num 23) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasList r (k := k) hk
      change Ev E (pair (num 23) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 23) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | rho s t =>
      change Val.size (pair (num 24) (pair (code s) (code t))) ≤ a at hs; simp only [Val.size] at hs
      have := hasFun t (N := 5) hn
      change Ev E (pair (num 24) (pair (code s) (code t))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 24) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | pairKey s =>
      change Val.size (pair (num 25) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 25) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 25) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | image s t u =>
      change Val.size (pair (num 26) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 26) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 26) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | certify s t u =>
      obtain ⟨u, r⟩ := u
      change Val.size (pair (num 16) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll t (a := a) (by omega)
      have := hasAll u (a := a) (by omega)
      change Ev E (pair (num 16) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 16) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | draw s t u => cases u with
      | nonce =>
        change Val.size (pair (num 4) (pair (code s) (pair (code t) (pair (num 0) (num 0))))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 4) (pair (code s) (pair (code t) (pair (num 0) (num 0))))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.pick (k := 0) (m := 7) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | role =>
        change Val.size (pair (num 4) (pair (code s) (pair (code t) (pair (num 1) (num 0))))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 4) (pair (code s) (pair (code t) (pair (num 1) (num 0))))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.pick (k := 1) (m := 7) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | kem =>
        change Val.size (pair (num 4) (pair (code s) (pair (code t) (pair (num 2) (num 0))))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 4) (pair (code s) (pair (code t) (pair (num 2) (num 0))))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.pick (k := 2) (m := 7) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | sig =>
        change Val.size (pair (num 4) (pair (code s) (pair (code t) (pair (num 3) (num 0))))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 4) (pair (code s) (pair (code t) (pair (num 3) (num 0))))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.pick (k := 3) (m := 7) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | m u r =>
        change Val.size (pair (num 4) (pair (code s) (pair (code t) (pair (num 4) (pair (code u) (code r)))))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll u (a := a) (by omega)
        change Ev E (pair (num 4) (pair (code s) (pair (code t) (pair (num 4) (pair (code u) (code r)))))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 7) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
    | dealDraw s u => cases u with
      | coin =>
        change Val.size (pair (num 20) (pair (code s) (pair (num 0) (num 0)))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 20) (pair (code s) (pair (num 0) (num 0)))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 20) (m := 1) rfl rfl (Ev.pick (k := 0) (m := 5) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | root =>
        change Val.size (pair (num 20) (pair (code s) (pair (num 1) (num 0)))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 20) (pair (code s) (pair (num 1) (num 0)))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 20) (m := 1) rfl rfl (Ev.pick (k := 1) (m := 5) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | seed u =>
        change Val.size (pair (num 20) (pair (code s) (pair (num 2) (code u)))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 20) (pair (code s) (pair (num 2) (code u)))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 20) (m := 1) rfl rfl (Ev.pick (k := 2) (m := 5) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
      | opening u =>
        change Val.size (pair (num 20) (pair (code s) (pair (num 3) (code u)))) ≤ a at hs; simp only [Val.size] at hs
        change Ev E (pair (num 20) (pair (code s) (pair (num 3) (code u)))) _ _ _ _
        simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
        exact (Ev.pick (k := 20) (m := 1) rfl rfl (Ev.pick (k := 3) (m := 5) rfl rfl (Ev.exactly inferInstance))).le (by simp +ground only [Heavy, strWork, listWork, if_true, if_false]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ses_at : Made 30000 fun c => ∀ E k a (z : Masked.Point x.ρ x.W), (code z).size ≤ a → Few (x := x) k (.s z) →
    Ev E (code z) (inputMasked "rime/masked-65/" z) exact c (strWork (x := x) (.s z) + listWork (x := x) (.s z) * k ^ 2 + 55 * a - 100) := by
  have r := row_small h
  have hb : 0 < bits 1 ∧ bits 1 ≤ 13 := by omega
  have hK : x.ρ.K ≤ 244 := by omega
  apply Exists.intro (pick .fst [_, _, _, _, _, _, _, _] 0)
  refine ⟨fun E k a z hs hk => ?_, ?_⟩
  · have := hasParty h; have := @hasSet x h; have := hasTry h
    cases z with
    | handle s =>
      change Val.size (pair (num 0) (code s)) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 0) (code s)) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | token s t u r =>
      change Val.size (pair (num 1) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 1) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 1) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | nonce s t =>
      change Val.size (pair (num 2) (pair (code s) (code t))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 2) (pair (code s) (code t))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | coin s t u =>
      change Val.size (pair (num 3) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 3) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 3) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | mask s t =>
      change Val.size (pair (num 4) (pair (code s) (code t))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 4) (pair (code s) (code t))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | commit s t u =>
      change Val.size (pair (num 5) (pair (code s) (pair (code t) (code u)))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 5) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 5) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | session s t u r q =>
      have : Has (sized 2562) (members u.1 r) (code (members u.1 r)) :=
        hasAll _ (by rw [Cost.Met.bytes_size, members_len, u.2]; change 8 * (64 * x.ρ.t) + 2 ≤ _; omega)
      have W (v) : Ev E (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (pair v (code q)))))) (wraps q) _ _ _ :=
        evAfter (c' := .comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) ((wraps_made hb hK).spec E q) rfl
      change Val.size (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (pair (code (members u.1 r)) (code q)))))) ≤ a at hs; simp only [Val.size] at hs
      have := hasAll t (a := a) (by omega)
      change Ev E (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (pair (code (members u.1 r)) (code q)))))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 6) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
    | challenges s t =>
      have : Has (many (sized 386) 244) (List.ofFn t) (code t) := ⟨(many_code fun y hy => ⟨rfl, by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; have := hk j; rw [Cost.Met.bytes_size]; omega⟩).le (by simpa using hK)⟩
      change Val.size (pair (num 7) (pair (code s) (code t))) ≤ a at hs; simp only [Val.size] at hs
      change Ev E (pair (num 7) (pair (code s) (code t))) _ _ _ _
      simp only [input, inputMasked, nameParts, dealParts, entryBytes, idsBytes, boxBytes, wire, String.reduceAppend]
      exact (Ev.pick (k := 7) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [wd_eq, Heavy, strWork, listWork, if_true, if_false]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem str_at : Made 91000 fun c => ∀ E k a (z : Ora x.T), (code z).size ≤ a → Few k z →
    Ev E (code z) (x.C.code z) (sized (a + strMore z)) c (strWork z + listWork z * k ^ 2 + 55 * a) := by
  refine ⟨pick .fst [.comp (pt_at h).code .snd, .num 1, .comp (ses_at h).code .snd, .snd] 0, fun E k a z hs hk => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have l := str_len h hk
  have w : 2 ^ 18 ≤ strWork z := by unfold strWork; split_ifs <;> omega
  refine Ev.as (e := x.C.code z) (r := exact) ?_ fun _ u => sized_pack.2 ⟨u, by omega⟩
  rcases z with z | z | z | z
  · exact (Ev.pick (k := 0) (m := 1) rfl rfl (evAfter (c' := .snd) ((pt_at h).spec E k a z (le_pair hs).2 hk) rfl)).le
      (by simp +ground only; omega)
  · exact Ev.le (Ev.pick (k := 1) (m := 1) (n := 2) rfl rfl ⟨_, _, rfl, rfl, le_rfl⟩) (by simp +ground only; omega)
  · exact (Ev.pick (k := 2) (m := 1) rfl rfl (evAfter (c' := .snd) ((ses_at h).spec E k a z (le_pair hs).2 hk) rfl)).le
      (by simp +ground only; omega)
  · exact Ev.le (Ev.pick (k := 3) (m := 1) (n := 1) rfl rfl ⟨_, _, rfl, rfl, le_rfl⟩) (by simp +ground only; omega)
end Rime.Counted.Strings
