import NistP.Small.Aeneas.Join.Served64
import NistP.Small.Aeneas.Ways.Kits
import NistP.Small.Methods.Under
/-! # From the theorems on a field and on the two runs of a method to the contract -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep
variable {env : Isa.Core.Env} {C : Curve} {R : ℕ} {X : Format C.p} {D E : Dump} {p : Isa.Core.Program}

/-- What `fit` asks besides `Fine`, on a dump without routines -/
def plainly (D : Dump) (t : Bool) : Bool := D.choice == 0 && D.constants.set 169 0 == D.constants && fitting D (state t) &&
  [0, 1, 3].all fun i => (Prep.wants D i).all (among t ·.1) && (D.pieces i).head?.map (·.2) == some [.data 0 (number9 (slot 20))]
theorem fit_plainly {t} (ok : D.Fine C R) (h : plainly D t) : D.chosen 0 = D ∧ fit C R D t := by
  simp only [plainly, Bool.and_eq_true, beq_iff_eq (α := ℕ), beq_iff_eq (α := List ℕ)] at h
  exact ⟨by rw [Dump.chosen, h.1.1.2, ← h.1.1.1], by simp only [fit, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨ok, h.1.2⟩, h.2⟩⟩

theorem stepped_under {Q R st move i} (l : D.combs.length = 4) (hi : i ∈ [0, 1, 3]) (h : Stepped Q C R X D st move i) : Stepped Q C R X (D.under E) st move i := by
  have lt : i < 4 ∧ 2 ≠ i := by simp at hi; omega
  have a : (D.under E).comb i = D.comb i := by rw [comb_under l, if_pos lt.1]
  have b : (D.under E).pieces i = D.pieces i := by
    have : (D.under E).events i = D.events i := by simp only [Dump.events, a]; simp [Dump.under, List.getElem?_set_ne lt.2]
    simp only [Dump.pieces, this]; rfl
  have c : (D.under E).consts.shape i = D.consts.shape i := congrArg (·.shape) a
  simpa only [Stepped, Spread, b, c] using h

theorem serves_under [Routines] {A call R} (l : D.combs.length = 4) (h : ∀ i ∈ D.numbers, i ≠ 1 → i ≠ 17 → Serves env p A call C D R X i) (m : ∀ i ∈ [1, 17], Serves env p A call C (D.under E) R X i) :
    ∀ i ∈ D.numbers, Serves env p A call C (D.under E) R X i := fun i hi =>
  if a : i = 1 then m i (by simp [a]) else if b : i = 17 then m i (by simp [b]) else (h i hi a b).under l hi a b

theorem no_wholes : ∃ _ : Routines, Wholes C (D.chosen 0).consts :=
  ⟨.none, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h⟩

section
open Isa.Core X86
theorem under86 {f cpu run wide} (l : D.combs.length = 4) (ok : (D.under E).Fine C R) (k : apart f (stack86 0) (D.under E) false 0 && plainly (D.under E) (D.form.unit == 12))
    (low : ∀ [Routines], ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p sysV (call p (field f)) C (D.paced v) R X i)
    (own : ∀ [Routines], ∀ v < 16, ∀ i ∈ [1, 17], Serves env p sysV (call p (field f)) C ((D.under E).paced v) R X i)
    (wipe : ∀ v ∈ pacesOf 99, Cleans env p sysV (call p (field f) (wipeRun (D.paced v))) wide)
    (writes : ∀ x ∈ (field f).each [0, 1, 3], Stepped (fun l g => ∀ v ∈ x.1, Performs env p sysV (call p (field f) (writerRun (D.paced v) l)) 0 g) C R X D (X86.state D) (inState D) x.2)
    (ext : Extern env p [sysV] (entry86 p f) (stack86 0) run) : Obeys C (forCpu ((D.under E).chosen 0) cpu) X run [109, 119, 129] := by
  rw [Bool.and_eq_true] at k
  obtain ⟨e, fi⟩ := fit_plainly ok k.2
  refine served86 (wide := wide) false k.1 (e.symm ▸ fi) no_wholes (fun i hi v hv => ?_) nofun (fun v h => wipe v (h.resolve_right nofun)) (fun i hi => by simp [Dump.own, Dump.has, Dump.chosen] at hi)
    (fun x hx => stepped_under l ?_ (writes x hx)) ext
  · by_cases q : i ∈ [1, 17]
    · exact own v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at q; rcases q with rfl | rfl <;> exact List.mem_range.1 hv) i q
    · exact (low i hi v hv).under (D := D.paced v) l hi (fun a => q (by simp [a])) fun a => q (by simp [a])
  · obtain ⟨g, -, hj⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact (List.mem_filter.1 hi).1
end

section
open A64
theorem under64 {F cpu run s} (hs : Room 0 s) (l : D.combs.length = 4) (ok : (D.under E).Fine C R) (k : A64.frame p % 8 == 0 && plainly (D.under E) false)
    (rest : ∀ [Routines], ∀ dit ∈ [(0 : W), 1], ∀ i ∈ D.numbers, Serves env p (aapcs dit) (call p F) C (inMode D (cpu &&& 280) cpu 0) R X i)
    (own : ∀ [Routines], ∀ dit ∈ [(0 : W), 1], ∀ i ∈ [1, 17], Serves env p (aapcs dit) (call p F) C (inMode (D.under E) (cpu &&& 280) cpu 0) R X i)
    (ends : ∀ dit ∈ [(0 : W), 1], Cleans env p (aapcs dit) (call p F (wipeRun (inMode D (cpu &&& 280) cpu 0))))
    (writes : ∀ i < 4, Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env p (aapcs dit) (call p F (writerRun (inMode D (cpu &&& 280) cpu v) l)) 0 f) C R X (inMode D (cpu &&& 280) cpu 0) A64.state inState i)
    (ext : Extern env p abis (entry64 p F) (s + 16 + A64.frame p) run) : Obeys C (forCpu ((D.under E).chosen 0) cpu) X run [109, 119] := by
  rw [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨e, fi⟩ := fit_plainly ok k.2
  obtain ⟨rt, wh⟩ := no_wholes (C := C) (D := D.under E)
  rw [e] at wh ⊢
  refine a64_obeys (call := call p F) (g := { call p F default with stack := s + 16 + A64.frame p }) (E := inMode (D.under E) (cpu &&& 280) cpu 0) fi (call64_eq ..) free64 same64 paced64
    (shaped64 hs (fun x h => ?_) k.1) rfl (by simp) (fun j hj => ?_) (both fun d hd i hi => ⟨rt, by rwa [show (inMode (D.under E) (cpu &&& 280) cpu 0).consts = (D.under E).consts by simp only [Dump.consts, constant_in]; rfl],
      serves_under (D := inMode D (cpu &&& 280) cpu 0) l (fun i hi _ _ => rest d hd i hi) (own d hd) i hi⟩) (both fun d hd => ?_) (fun i hi => ?_) ext
  · rw [← e] at h
    simp only [Dump.chosen, List.getElem?_set_ne (show 119 ≠ 169 by decide), List.getElem?_set_ne (show 109 ≠ 169 by decide), List.getElem?_set_ne (show 129 ≠ 169 by decide), List.getElem?_set_self', Option.map_eq_map, Option.map_eq_some_iff, Function.const] at h
    exact let ⟨_, _, e⟩ := h; e.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, ne_comm (a := j)] at hj
    simp [forCpu, List.getElem?_set, hj]
  · obtain ⟨_, _, u, a, b, e, _⟩ := ends d hd
    exact ⟨u, _, a, b, e⟩
  · exact stepped_under (D := inMode D (cpu &&& 280) cpu 0) l hi (stepped_mono (writes i (by simp at hi; omega)) fun _ _ q => both fun d hd => q d hd 0)
end

end NistP.Small.Aeneas.Join
