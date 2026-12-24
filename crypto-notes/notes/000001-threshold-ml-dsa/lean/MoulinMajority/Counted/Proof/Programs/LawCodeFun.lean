import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.LawCodeBase
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Code
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common Cost.Val
open Cost.Data (code)
variable {E : Library} {s π : ℕ}

theorem picked {Q α : Type} {R : Q → Type} {J : Port Q R} {v : Val} {p : Prog Q R α} {r : Cost.Rep α} {c : Code} {cs : List Code} {n : ℕ} (k : ℕ)
    (h : v.fst = num k) (hc : cs[k]? = some c) (H : Cost.Ex E 0 J v p r c n) (hk : k ≤ 2 := by decide) : Cost.Ex E 0 J v p r (Cost.pick .fst cs 0) (n + 64) :=
  (Ex.pick (tag := .fst) (m := 1) (congrArg (fun u => (pure (u, 1) : Cost.Run _)) h) hc H).mono (fun _ _ => id) (by
    have : k.size ≤ 2 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (show k + 1 ≤ 3 by omega) (show 1 + 3 * k.size + 6 ≤ 13 by omega); omega)
theorem routed {Z' α : Type} {V' : Z' → Type} {J : Port Z' V'} {p : Prog Z' V' α} {r : Cost.Rep α} {v c n f}
    (h : Cost.Ex E 0 J v p r c n) (e : n + 16 ≤ f) : Sim 0 J (fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g + 16 ≤ f) p (run E c v) :=
  h.out.mono fun _ _ _ p => ⟨p.1, by have := p.2; omega⟩

section
variable {key w y : Bytes}
theorem g_stem (hs : (code (Fun.g w y)).size ≤ s) : (stem 4 (num 0) (code w) (code y)).size ≤ s + 8 := by
  change _ + ((code w).size + (code y).size + 1) + _ ≤ _ at hs; simp only [stem, Val.size, Nat.size_zero, show Nat.size 4 = 3 from rfl]; omega
theorem prf_stem (hs : (code (Fun.prf key w y)).size ≤ s) : (stem 5 (code key) (code w) (code y)).size ≤ s + 8 := by
  change _ + ((code key).size + ((code w).size + (code y).size + 1) + 1) + _ ≤ _ at hs
  simp only [stem, Val.size, show Nat.size 5 = 3 from rfl]; omega
theorem pub_size {f : Fun} (hs : (code (Sum.inl f : Fun ⊕ Place)).size ≤ s) : (code f).size ≤ s :=
  le_trans (by change _ ≤ _ + (code f).size + 1; omega) hs
theorem place_stem {t : Fin 3} {i : ℕ} (hs : (code (Sum.inr (t, i, w, y) : Fun ⊕ Place)).size ≤ s) :
    (stem (6 + t) (num i) (code w) (code y)).size ≤ s + 8 := by
  have : (6 + t.val).size ≤ 4 := Nat.size_le.2 (by omega)
  change _ + (_ + ((num i).size + ((code w).size + (code y).size + 1) + 1) + 1) + _ ≤ _ at hs
  simp only [stem, Val.size] at *; omega
end
end MoulinMajority.Counted.Programs.Code
