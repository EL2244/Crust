import NistP.Cores.P384Avx2.Solve
import NistP.Arith.CertSound
import NistP.Arith.NetSound
/-! # Soundness of `Boxes.check` -/
namespace NistP.Cores.Boxes
open Isa NistP.Arith NistP.Word

/-- STATUS: if the check passes, every routine keeps its ranges, meets its assumptions and computes its chain on residues.
It is stated for inputs in the ranges and congruences of the input side. -/
theorem check_sound {m t jobs s} (h : check m t jobs s = true) {F : Calls} (hF : Implements F t) {j : Job} (hj : j ∈ jobs) :
    Refines m j.inp j.out ((fnAt t j.fn).eval F) ((fnAt t j.fn).Pre F) j.chain.eval := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hj
  refine Cert.refines (h.2 (j, k) (List.mem_zipIdx_iff_getElem?.2 (by simpa using hk))) F fun e he => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, h2⟩ := h.1 l hl
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h1
  have e : fnAt t l.1 = f := by rw [fnAt, hf]; rfl
  rw [e] at h2
  refine (Arith.check_sound F _ [] f _ _ calls_nil h2).exact (hF l.1 f ?_)
  rw [List.getD_eq_getElem?_getD] at hf
  cases e' : t[l.1]? with
  | none => simp [e'] at hf
  | some x => simp [e'] at hf; rw [hf]

end NistP.Cores.Boxes
