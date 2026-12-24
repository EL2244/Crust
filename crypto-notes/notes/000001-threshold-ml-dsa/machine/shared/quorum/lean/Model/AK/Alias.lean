import Model.AK.Stmt
import Model.SB.Draw
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB

theorem alias_of {K : Kem1} (hS : StmtS) (h1 : StmtOne K) (hC : StmtCount K) (hP : StmtSplit K) (h2 : StmtTwo K) : StmtAlias K := by
  intro cd δ γ hK nk cm n e T T' c hn he
  obtain ⟨k, _⟩ := D.some_supp hK.gen_mass
  have ne : Nonempty K.CT := ⟨(K.encI k.1 fun _ => 0).1⟩
  have a := h1 ne cd nk cm T T' c
  have b : valN cd nk cm true T' ≤ offN cd nk cm true T' + wt (32 * n * n) 0 :=
    (hS _ _ _ _ _ true _ _ _ _ _ (ind_nonneg _) (ind_le_one _) (hC cd T' n e true hn he).1 (hC cd T' n e true hn he).2).1
  have d := hP cd δ γ hK nk cm e T' he
  have f : offN cd nk cm false T' ≤ valN cd nk cm false T' + wt (32 * n * n) (4 * e) :=
    (hS _ _ _ _ _ false _ _ _ _ _ (ind_nonneg _) (ind_le_one _) (hC cd T' n e false hn he).1 (hC cd T' n e false hn he).2).2
  have g := h2 cd nk cm T'
  have q : ∀ (x : Rat) (k : Nat), x / 2 ^ k = x * (1 / 2 ^ k) := fun x k => by simp only [Rat.div_def, Rat.one_mul]
  unfold δAlias; rw [q (64 * n * n), q (4 * e)]
  simp only [wt, Rat.natCast_mul 4, Rat.natCast_mul (32 * n), Rat.natCast_mul 32, show 8 * 64 = 512 from rfl, show 8 * 32 = 256 from rfl,
    show ((32 : Nat) : Rat) = 32 from rfl, show ((4 : Nat) : Rat) = 4 from rfl, show ((0 : Nat) : Rat) = 0 from rfl] at b f
  generalize (1 : Rat) / 2 ^ 512 = x at *; generalize (1 : Rat) / 2 ^ 256 = y at *
  generalize ((nk * cm : Nat) : Rat) * (((nk * cm : Nat) : Rat) + e) * γ = z at *
  clear q; grind

end E2E.AK
