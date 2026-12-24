import Moulin.Model.Window.Gate
import Moulin.Proof.Window.GateNumAExp

namespace Moulin.Proof.Window.NumA
open Moulin.Proof.Window

def cv : Fin 11 → ℕ := ![35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929, 34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152, 22182373592940]
noncomputable def hiv : Fin 11 → ℝ := ![((250189470742027039110481048053708520963 : ℝ) / 250000000000000000000000000000000000000), ((2503790850807024153281807059664184950667 : ℝ) / 2500000000000000000000000000000000000000), ((10030349799335939011333215932559653509197 : ℝ) / 10000000000000000000000000000000000000000), ((10060791709703851199071761732054527514119 : ℝ) / 10000000000000000000000000000000000000000), ((1265244122825571766218464804625103271133 : ℝ) / 1250000000000000000000000000000000000000), ((10245393218205763415524545696087648153491 : ℝ) / 10000000000000000000000000000000000000000), ((1049680821956566497278977313658415287907 : ℝ) / 1000000000000000000000000000000000000000), ((1377287284979266317906002261032217770297 : ℝ) / 1250000000000000000000000000000000000000), ((6070144849169788004997885965561989479569 : ℝ) / 5000000000000000000000000000000000000000), ((14738663395961003347579454184671970981879 : ℝ) / 10000000000000000000000000000000000000000), ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000)]
noncomputable def δbv : Fin 11 → ℝ := ![((131 : ℝ) / 20000000000000000), ((293 : ℝ) / 50000000000000000), ((101 : ℝ) / 10000000000000000), ((27 : ℝ) / 2500000000000000), ((49 : ℝ) / 10000000000000000), ((13 : ℝ) / 1000000000000000), ((91 : ℝ) / 25000000000000000), ((467 : ℝ) / 100000000000000000), ((133 : ℝ) / 10000000000000000), ((357 : ℝ) / 100000000000000000), ((183 : ℝ) / 500000000000000000)]
noncomputable def δtv : ℝ := ((477 : ℝ) / 5000000000000000)
noncomputable def δv : ℝ := ((861 : ℝ) / 5000000000000000)

variable {τ : Ty} {P : Par τ} {k : Cst}

structure Bund (P : Par τ) (k : Cst) : Prop where
  dig : P.cdig = cv
  top : P.ctop = (14379542418763, 2514429550063)
  Dc : P.Dc = 2 ^ 37
  Pm : τ.Pm = 16476570255361
  α : k.α = 472433829120
  gb : k.gb = 369 / 500
  cb : k.cb = 99 / 100
  Cp : k.Cp = Cid k

lemma hlam (h : Bund P k) : k.lam = 1 / 2834602974720 := by
  rw [Cst.lam, Cst.nat, h.α]; norm_num

lemma dpair (h : Bund P k) (i : Fin 11) :
    |pR P i - pI k i| ≤ δbv i * pI k i ∧ |(1 - pR P i) - (1 - pI k i)| ≤ δbv i * (1 - pI k i) := by
  simp only [pR, pI, h.dig]
  fin_cases i
  · exact digPair 35171044321101 (δ := ((131 : ℝ) / 20000000000000000)) (by norm_num) (by rw [hlam h]; exact bE0)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 35157716557195 (δ := ((293 : ℝ) / 50000000000000000)) (by norm_num) (by rw [hlam h]; exact bE1)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 35131061056156 (δ := ((101 : ℝ) / 10000000000000000)) (by norm_num) (by rw [hlam h]; exact bE2)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 35077750268263 (δ := ((27 : ℝ) / 2500000000000000)) (by norm_num) (by rw [hlam h]; exact bE3)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 34971130405929 (δ := ((49 : ℝ) / 10000000000000000)) (by norm_num) (by rw [hlam h]; exact bE4)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 34757904388039 (δ := ((13 : ℝ) / 1000000000000000)) (by norm_num) (by rw [hlam h]; exact bE5)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 34331561979729 (δ := ((91 : ℝ) / 25000000000000000)) (by norm_num) (by rw [hlam h]; exact bE6)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 33479753327689 (δ := ((467 : ℝ) / 100000000000000000)) (by norm_num) (by rw [hlam h]; exact bE7)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 31783118078596 (δ := ((133 : ℝ) / 10000000000000000)) (by norm_num) (by rw [hlam h]; exact bE8)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 28444844837152 (δ := ((357 : ℝ) / 100000000000000000)) (by norm_num) (by rw [hlam h]; exact bE9)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)
  · exact digPair 22182373592940 (δ := ((183 : ℝ) / 500000000000000000)) (by norm_num) (by rw [hlam h]; exact bE10)
      (by norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
      (by rw [abs_le]; norm_num)

lemma bx (h : Bund P k) : 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 ≤ xI k ∧ xI k ≤ 1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 := by
  have hx : xI k = 1 / Real.exp (1 / 2834602974720 * 2 ^ (31 + 10)) ^ 2 := by
    rw [xI, hlam h, Real.exp_neg, ← Real.exp_nat_mul, one_div (Real.exp _)]
    congr 2; norm_num
  obtain ⟨h1, h2⟩ := bE10
  rw [hx]
  have h0 : (0 : ℝ) < ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) := by norm_num
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (h0.le.trans h1) h2 2)
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le h1 2)

end Moulin.Proof.Window.NumA
