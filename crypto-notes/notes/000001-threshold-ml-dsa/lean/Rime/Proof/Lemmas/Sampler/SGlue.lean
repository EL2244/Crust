import Rime.Proof.Lemmas.Sampler.SCover
import Rime.Proof.Lemmas.Sampler.SStmt
import Rime.Proof.Lemmas.Sampler.WAllMain

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem jge1_of (hcore : Core) (hfix : FixErr) (hasm : Asm)
    (hcert : ∀ r ∈ Cert.table, CertAt r.1 r.2.1 r.2.2)
    (num den : ℕ) (hden : 0 < den) (hlo : 496 * den < num) (hhi : num ≤ 496 * 4 ^ 12 * den)
    (a : ℕ) (ha : a ∈ ({1024, 2048, 16384} : Finset ℕ)) :
    SampClose num den a (epsS a) ((2 : ℝ) ^ (-23 : ℝ)) := by
  obtain ⟨r, hr, hm, h1, h2⟩ := cover num den hden hlo hhi
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hV1 : (r.2.1 : ℝ) ≤ (num : ℝ) / den := by
    rw [le_div_iff₀ hd]; exact_mod_cast h1
  have hV2 : (num : ℝ) / den ≤ r.2.2 := by
    rw [div_le_iff₀ hd]; exact_mod_cast h2
  obtain ⟨hpar, hchi, hdb, heps⟩ := hcert r hr _ hV1 hV2
  rw [← hm] at hpar hchi hdb heps
  have ha' : 1024 ≤ a ∧ a ≤ 16384 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  exact hasm num den hden hpar (WAll.weightsOK_all num den hden (by omega) hhi) (hfix num den hden hpar) _ _
    (hcore _ _ hpar) hchi hdb r.2.2 h2 a ha'.1 ha'.2 _ (heps a ha)

end Rime.Lemmas.Sampler.S
