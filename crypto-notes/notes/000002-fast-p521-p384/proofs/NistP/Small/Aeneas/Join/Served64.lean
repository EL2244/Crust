import NistP.Small.Aeneas.Join.Chosen64
import NistP.Small.RoutineA64.Sound
/-! # From the theorems on a field of AArch64 to the contract, under any word CHOICE -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
variable {env : Isa.Core.Env} {C : Curve} {R : ℕ} {X : Format C.p} {D : Dump} {p : Isa.Core.Program} {F : A64.Field}

def entry64 (p : Isa.Core.Program) (F : A64.Field) : ℕ := (call p F default).entry
def abis : List Abi := [aapcs 0, aapcs 1]
theorem both {Q : Abi → Prop} (h : ∀ dit ∈ [(0 : W), 1], Q (aapcs dit)) : ∀ A ∈ abis, Q A := by simpa [abis] using h

/-- What a set of routines owes: the runs that call it. -/
def Own64 (env : Isa.Core.Env) (p : Isa.Core.Program) (F : A64.Field) (C : Curve) (E : Dump) (R : ℕ) (X : Format C.p) (cpu : ℕ) : Prop :=
  ∃ _ : Routines, Wholes C E.consts ∧ ∀ dit ∈ [(0 : W), 1], ∀ i ∈ E.own, Serves env p (aapcs dit) (call p F) C (inMode E (cpu &&& 280) cpu 0) R X i
/-- The other runs do not read CHOICE. -/
def apart64 (p : Isa.Core.Program) (D : Dump) (c : ℕ) : Bool := D.numbers.all (fun i => i ∈ (D.chosen c).own || !(D.runOf i).asksChoice) &&
  [0, 1, 3].all (fun i => (D.pieces i).all fun x => !(writerRun D x.1).asksChoice) && !D.has 2 && !D.has 3 && !D.has 6 && c < 2 ^ 64 && A64.frame p % 8 == 0

theorem served64 {cpu run c s} (hs : Room c s) (k : apart64 p D c) (fit : fit C R (D.chosen c) false)
    (rest : ∀ [Routines], ∀ dit ∈ [(0 : W), 1], ∀ i ∈ D.numbers, Serves env p (aapcs dit) (call p F) C (inMode D (cpu &&& 280) cpu 0) R X i)
    (ends : ∀ dit ∈ [(0 : W), 1], Cleans env p (aapcs dit) (call p F (wipeRun (inMode D (cpu &&& 280) cpu 0)))) (own : Own64 env p F C (D.chosen c) R X cpu)
    (writes : ∀ i < 4, Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env p (aapcs dit) (call p F (writerRun (inMode D (cpu &&& 280) cpu v) l)) 0 f) C R X (inMode D (cpu &&& 280) cpu 0) A64.state inState i)
    (ext : Extern env p abis (entry64 p F) (s + 16 + A64.frame p) run) : Obeys C (forCpu (D.chosen c) cpu) X run [109, 119] := by
  simp only [apart64, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨k, plain⟩, p2⟩, p3⟩, p6⟩, l⟩, fr⟩ := k
  obtain ⟨rt, wh, own⟩ := own
  refine a64_obeys (call := call p F) (g := { call p F default with stack := s + 16 + A64.frame p }) (E := inMode (D.chosen c) (cpu &&& 280) cpu 0) fit (call64_eq ..) free64 same64 paced64
    (shaped64 hs (fun x h => ?_) fr) rfl (by simp) (fun j hj => ?_) (both fun d hd i hi => ⟨rt, by rwa [show (inMode (D.chosen c) (cpu &&& 280) cpu 0).consts = (D.chosen c).consts by simp only [Dump.consts, constant_in]; rfl], Routed.serves_chosen ⟨p2, p3, p6⟩ k (own d hd) (rest d hd) i hi⟩)
    (both fun d hd => ?_) (fun i hi => ?_) ext
  · simp only [Dump.chosen, List.getElem?_set_ne (show 119 ≠ 169 by decide), List.getElem?_set_ne (show 109 ≠ 169 by decide), List.getElem?_set_ne (show 129 ≠ 169 by decide), List.getElem?_set_self', Option.map_eq_map, Option.map_eq_some_iff, Function.const] at h
    exact let ⟨_, _, e⟩ := h; e.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, ne_comm (a := j)] at hj
    simp [forCpu, List.getElem?_set, hj]
  · rw [Routed.mode_chosen]
    obtain ⟨_, _, u, a, b, e, _⟩ := (Routed.call_chosen (c := c) (r := wipeRun (inMode D (cpu &&& 280) cpu 0)) rfl rfl).symm ▸ ends d hd
    exact ⟨u, _, a, b, e⟩
  · obtain ⟨steps, a, b⟩ := writes i (by simp at hi; omega)
    refine ⟨steps, (List.forall₂_and_left ..).2 ⟨fun _ h => h, a⟩ |>.imp fun x _ ⟨m, w, u, q, s⟩ => ⟨w, u, both fun d hd => ?_, s⟩, b⟩
    rw [Routed.mode_chosen]
    exact (Routed.call_chosen (c := c) (r := writerRun (inMode D (cpu &&& 280) cpu 0) x.1) (show (writerRun D x.1).asksChoice = false by simpa using List.all_eq_true.1 (List.all_eq_true.1 plain i hi) x m) rfl).symm ▸ q d hd 0

end NistP.Small.Aeneas.Join
