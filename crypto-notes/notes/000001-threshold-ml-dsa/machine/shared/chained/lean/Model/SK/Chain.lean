import Model.SK.Lift
import Model.SK.Guard
namespace E2E.RO
open Skel Skel.Dist E2E E2E.SK
variable {K : Kem1}

/-- The caps beyond those of the ideal game: processes (clones included), ML-KEM keys, and ciphertexts on new coins per party
(ciphertexts are also capped in total; the total is at most 255 qA, see Calls). -/
structure Caps2 where
  np : Nat
  nk : Nat
  cm : Nat
/-- The terms of the oracle, for qR calls of the adversary and qM other commands: the draw, and keys, tags and the seal. -/
def roLoss (c : Caps2) (γ : Rat) (qR qM qA : Nat) : Rat :=
  δDraw γ (c.nk * c.cm) (255 * qA) (qR + 2 ^ 15 * qM) + δBox γ (256 * qM) (2 ^ 15 * qM) (qR + 2 ^ 15 * qM)
def Counts (T : BP K Bool) (qR qM qA : Nat) : Prop :=
  Prog.Budget BQ.isCheck T (256 * qM) ∧ Prog.Budget BQ.isOwn T (2 ^ 15 * qM) ∧ Prog.Budget BQ.isCall T (qR + 2 ^ 15 * qM) ∧
    Prog.Budget BQ.isDec T (255 * qA)

theorem δDraw_nonneg {γ : Rat} (h : 0 ≤ γ) (a b c : Nat) : 0 ≤ δDraw γ a b c :=
  have n : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have p : ∀ k : Nat, (0 : Rat) ≤ 2 ^ k := fun _ => Rat.pow_nonneg (by decide)
  Rat.add_nonneg (div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _)) (n _)) (p _))
    (Rat.mul_nonneg (Rat.mul_nonneg (n _) (Rat.add_nonneg (n _) (n _))) h)
theorem δBox_nonneg {γ : Rat} (h : 0 ≤ γ) (a b c : Nat) : 0 ≤ δBox γ a b c :=
  have n : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have p : ∀ k : Nat, (0 : Rat) ≤ 2 ^ k := fun _ => Rat.pow_nonneg (by decide)
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (div_nonneg' (Rat.mul_nonneg (by decide) (n _)) (p _))
    (div_nonneg' (n _) (p _)))
    (div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _)) (n _)) h) (p _)))
    (div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _)) (n _)) (p _)))
    (div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _)) (n _)) (p _))

theorem chain5 {a b c d e f x y z : Rat} (h1 : a ≤ b) (h2 : b ≤ c + x) (h3 : c ≤ d + y) (h4 : d ≤ e + z) (h5 : e ≤ f) :
    a ≤ f + (y + (x + z)) := by grind
theorem to_ideal (hD : StmtDraw K) (hB : StmtBox K) (cd : Codec) (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ) (T : Env → BP K Bool)
    {qR qM qA : Nat} (hc : ∀ E, Counts (T E) qR qM qA)
    (hf : (envLaw.E fun E => ((T E).out (boxSys K cd c.nk c.cm)).Pr id) ≤ envLaw.E fun E => ((T E).out (fair cd (boxSys K cd c.nk c.cm))).Pr id) :
    (envLaw.E fun E => ((T E).out (boxSys K cd c.nk c.cm)).Pr id) ≤
      (envLaw.E fun E => ((T E).out (boxISys K cd c.nk c.cm true false)).Pr id) +
        (kemLoss cd T δ γ c.nk c.cm (255 * qA) + roLoss c γ qR qM qA) :=
  chain5 hf (env_le (δDraw_nonneg (γ_nonneg G) _ _ _) fun E => hD cd δ γ G c.nk c.cm _ _ (T E) (hc E).2.2.2 (hc E).2.2.1)
    (liftKem G cd T c.nk c.cm _ fun E => (hc E).2.2.2)
    (env_le (δBox_nonneg (γ_nonneg G) _ _ _) fun E => hB cd δ γ G c.nk c.cm _ _ _ (T E) (hc E).1 (hc E).2.1 (hc E).2.2.1)
    (E_mono _ fun E => fair_le cd _ (T E))

/-- The gap of the explicit program kemProg in the game with many keys and ciphertexts: real keys against fresh
keys in the ciphertexts for honest parties. The ideal side answers the decapsulation of its own ciphertexts with the fresh key, so
the gap also holds failures of decapsulation (about δ for each ciphertext) and equal ciphertexts, beside the IND-CCA2 advantage. -/
noncomputable def kemGap (cd : Codec) (T : Env → BP K Bool) (nk cm : Nat) : Rat :=
  ((kemProg cd T).out (kemSys K.toKem nk cm true)).Pr id - ((kemProg cd T).out (kemSys K.toKem nk cm false)).Pr id
theorem to_ideal_gap (hD : StmtDraw K) (hB : StmtBox K) (cd : Codec) (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ) (T : Env → BP K Bool)
    {qR qM qA : Nat} (hc : ∀ E, Counts (T E) qR qM qA)
    (hf : (envLaw.E fun E => ((T E).out (boxSys K cd c.nk c.cm)).Pr id) ≤ envLaw.E fun E => ((T E).out (fair cd (boxSys K cd c.nk c.cm))).Pr id) :
    (envLaw.E fun E => ((T E).out (boxSys K cd c.nk c.cm)).Pr id) ≤
      (envLaw.E fun E => ((T E).out (boxISys K cd c.nk c.cm true false)).Pr id) + (kemGap cd T c.nk c.cm + roLoss c γ qR qM qA) :=
  chain5 hf (env_le (δDraw_nonneg (γ_nonneg G) _ _ _) fun E => hD cd δ γ G c.nk c.cm _ _ (T E) (hc E).2.2.2 (hc E).2.2.1)
    (by rw [play_kem, play_kem, kemGap]; grind)
    (env_le (δBox_nonneg (γ_nonneg G) _ _ _) fun E => hB cd δ γ G c.nk c.cm _ _ _ (T E) (hc E).1 (hc E).2.1 (hc E).2.2.1)
    (E_mono _ fun E => fair_le cd _ (T E))

end E2E.RO
