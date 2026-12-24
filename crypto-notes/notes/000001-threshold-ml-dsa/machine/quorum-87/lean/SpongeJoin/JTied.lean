import Moulin.JTied
import SpongeJoin.Tied
/-! What depends on ML-KEM or on the pad in Moulin/JTied, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]

attribute [local irreducible] Fips.challenge Fips.verify verifyProg Fips.expandA in
/-- The strict verifier accepts only if the verifier of the model does. -/
theorem strict_gives (Ω : Pt → Big) {E : Env} {pad : Tbl} (hE : envLaw.Supp E) (hp : Tuned Ω E pad) (k : Key) (M σ : Bytes)
    {v : Option Bool} (h : Gives (oracleOf Ω E pad) (Orc.strict k.pk M σ) v) (hv : v ≠ some false) :
    Gives (opsOf Ω E).H (verifyProg E k M σ) true := by
  obtain ⟨pd, gp, ep⟩ := hp.1
  obtain ⟨r, hr, e⟩ := Gives.bind_iff.1 h
  have e : v = some (r == some true) := e
  have c : r = some true := by
    rcases r with _ | _ | _
    · exact absurd e hv
    · exact absurd e hv
    · rfl
  subst c
  have g := Orc.verify_gives (oracleOf Ω E pad) E k (by rw [oracle_eq Ω ep]; exact Orc.gives_of_tr _ (Orc.tr_expandA id E gp k.ρ))
    (fun c => by rw [oracle_eq Ω ep]; exact Orc.gives_of_tr _ (Orc.tr_challenge id E pd c)) M σ hr
  have hM : M ≠ [] := fun z => by
    rw [Orc.verify_eq, if_pos (.inr (.inr z))] at hr
    exact absurd (Orc.gives_ret hr) (by decide)
  have l : ∀ (y : Y) (x : Bytes), x ≠ [] → (bytesOf y ++ x).length ≠ 64 := fun y x hx => by
    have := List.length_pos_iff.2 hx
    rw [List.length_append, length_bytesOf]; omega
  have lw : ∀ w, Sig.Encode.w1Encode w ≠ [] := fun w z => absurd ((Orc.length_w1 w).symm.trans (congrArg List.length z)) (by decide)
  rw [Orc.verifyProg_gives] at g ⊢
  simp only [oracle_h Ω E pad (l _ _ hM), oracle_h Ω E pad (l _ _ (lw _)), oracle_h Ω E pad (x := k.pk) (by rw [(Orc.pk_facts k).1]; decide)] at g
  exact g
end Threshold.Moulin.Ora
