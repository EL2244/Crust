import NistP.Small.Aeneas.Ways.Join
import NistP.Small.Aeneas.Laid.Kits
/-! # From the theorems on a dump without routines to the contract -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep
variable {env : Isa.Core.Env} {C : Curve} {R : ℕ} {X : Format C.p} {D : Dump} {p : Isa.Core.Program}

open X86 in
theorem plain86 {f cpu run wide} (ok : D.Fine C R) (k : apart f (stack86 0) D false 0 && plainly D (D.form.unit == 12))
    (low : ∀ [Routines], ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p sysV (call p (field f)) C (D.paced v) R X i)
    (wipe : ∀ v ∈ pacesOf 99, Cleans env p sysV (call p (field f) (wipeRun (D.paced v))) wide)
    (writes : ∀ x ∈ (field f).each [0, 1, 3], Stepped (fun l g => ∀ v ∈ x.1, Performs env p sysV (call p (field f) (writerRun (D.paced v) l)) 0 g) C R X D (X86.state D) (inState D) x.2)
    (ext : Extern env p [sysV] (entry86 p f) (stack86 0) run) : Obeys C (forCpu (D.chosen 0) cpu) X run [109, 119, 129] := by
  rw [Bool.and_eq_true] at k
  obtain ⟨e, fi⟩ := fit_plainly ok k.2
  exact served86 (wide := wide) false k.1 (e.symm ▸ fi) no_wholes low nofun (fun v h => wipe v (h.resolve_right nofun)) (fun i hi => by simp [Dump.own, Dump.has, Dump.chosen] at hi) writes ext

open A64 in
theorem plain64 {F cpu run} (ok : D.Fine C R) (k : apart64 p D 0 && plainly D false)
    (rest : ∀ [Routines], ∀ dit ∈ [(0 : W), 1], ∀ i ∈ D.numbers, Serves env p (aapcs dit) (call p F) C (inMode D (cpu &&& 280) cpu 0) R X i)
    (ends : ∀ dit ∈ [(0 : W), 1], Cleans env p (aapcs dit) (call p F (wipeRun (inMode D (cpu &&& 280) cpu 0))))
    (writes : ∀ i < 4, Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env p (aapcs dit) (call p F (writerRun (inMode D (cpu &&& 280) cpu v) l)) 0 f) C R X (inMode D (cpu &&& 280) cpu 0) A64.state inState i)
    (ext : Extern env p abis (entry64 p F) (16384 + 16 + A64.frame p) run) : Obeys C (forCpu (D.chosen 0) cpu) X run [109, 119] := by
  rw [Bool.and_eq_true] at k
  obtain ⟨e, fi⟩ := fit_plainly ok k.2
  exact served64 (by decide) k.1 (e.symm ▸ fi) rest ends (no_wholes.imp fun _ h => ⟨h, fun _ _ i hi => by simp [Dump.own, Dump.has, Dump.chosen] at hi⟩) writes ext

end NistP.Small.Aeneas.Join
