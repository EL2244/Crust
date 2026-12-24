import Moulin.Proof.Window.GateNumR
import Moulin.Proof.Window.GateNumRX

namespace Moulin.Proof.Window.NumA
open Moulin.Proof.Window

variable {τ : Ty} {P : Par τ} {k : Cst}

noncomputable def bS64 : ℝ := 261314087214947 / 5000000000000000

noncomputable def gateNumS64 (h : Row P k 1341888974713 10705314658420 bS64)
    (hne : ∀ l : ZMod τ.Pm, ∃ lam, P.Dc * lam < τ.Pm ∧ P.cell l lam) : GateNum P k :=
  gateNumRow (lTh := ((16054365938262286950808145320351504740761 : ℝ) / 10000000000000000000000000000000000000000)) (uM := ((16033284501540578809712433772773930362649 : ℝ) / 10000000000000000000000000000000000000000)) (uS := ((1600578869076060193930178592995349253333 : ℝ) / 1000000000000000000000000000000000000000)) (267 / 5000000000000000 : ℝ) h hne
    (by exact_mod_cast bThS64.1) (by exact_mod_cast bMS64.2)
    (by rw [bS64]; exact bSS64.2) (by norm_num) (by norm_num) (by norm_num) (by rw [bS64]; norm_num)
    (by norm_num) (by norm_num) (by rw [bS64]; push_cast; norm_num) (by rw [bS64]; push_cast; norm_num)
    (by rw [bS64]; push_cast; norm_num) (by rw [bS64]; norm_num) (by rw [bS64]; norm_num)
    (by rw [bS64]; norm_num) (by norm_num [δv]) (by norm_num [δv]) (by rw [CIDQ]; norm_num [δv])
    (by rw [CIDQ]; norm_num)

lemma bbOKS64 : 30 * (bS64 / (1 - 1 / (16476570255361 : ℝ))) ^ 2 * (161 / 160) ≤ 1188 / 10000 := by
  rw [bS64]; norm_num

noncomputable def bS128 : ℝ := 313579149001807 / 5000000000000000

noncomputable def gateNumS128 (h : Row P k 1608560234020 10207528307714 bS128)
    (hne : ∀ l : ZMod τ.Pm, ∃ lam, P.Dc * lam < τ.Pm ∧ P.cell l lam) : GateNum P k :=
  gateNumRow (lTh := ((8819020102147793978464210988101251918937 : ℝ) / 5000000000000000000000000000000000000000)) (uM := ((7842583720733428000358377413190996565797 : ℝ) / 5000000000000000000000000000000000000000)) (uS := ((1758467108042291912816716656417746408439 : ℝ) / 1000000000000000000000000000000000000000)) (641 / 10000000000000000 : ℝ) h hne
    (by exact_mod_cast bThS128.1) (by exact_mod_cast bMS128.2)
    (by rw [bS128]; exact bSS128.2) (by norm_num) (by norm_num) (by norm_num) (by rw [bS128]; norm_num)
    (by norm_num) (by norm_num) (by rw [bS128]; push_cast; norm_num) (by rw [bS128]; push_cast; norm_num)
    (by rw [bS128]; push_cast; norm_num) (by rw [bS128]; norm_num) (by rw [bS128]; norm_num)
    (by rw [bS128]; norm_num) (by norm_num [δv]) (by norm_num [δv]) (by rw [CIDQ]; norm_num [δv])
    (by rw [CIDQ]; norm_num)

lemma bbOKS128 : 30 * (bS128 / (1 - 1 / (16476570255361 : ℝ))) ^ 2 * (161 / 160) ≤ 1188 / 10000 := by
  rw [bS128]; norm_num

end Moulin.Proof.Window.NumA
