import Ml87.Glaze.Centred.Game.Proof.Argument.Places
-- A copy of `Glaze.Centred.Game.Proof.Argument.Said` at the constants of ML-DSA-87.
/-! # The messages of a proof that the columns fix -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
variable {Γ : Setting}

/-- Opened leaf, later entries, quotients and the values at the six points. -/
abbrev Told := Opened × Later × Quotients × (Fin 6 → Fin 221 → Score)
/-- The start of the transcript. -/
def startOf (b : Name Γ) (s : Shown) (f : Front) (leaf : Opened) (later : Later) : Start Γ := (b, s, f.digest, leaf, f.tree.top, f.test, later)
/-- What the honest prover sends for the columns `col`, where `γ` and `e` give the challenges. -/
def told (b : Name Γ) (s : Shown) (f : Front) (x : Opened) (w : Spot → Score) (γ : Start Γ → Fin 5 → Mix)
    (e : Start Γ → Quotients → Fin 6 → Score) (col : Fin 224 → Fin 22 → Score) : Told :=
  let leaf : Opened := fun c => x c - held col c
  let later : Later := fun c => w c - held col c
  let t := startOf b s f leaf later
  let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added leaf later r
  let q : Quotients := (fun j => coeffs 174 (maskOne X P j + (γ t j).rules rows /ₘ vanish),
    fun j => coeffs 57 (maskTwo X P j + spread ((γ t j).laws (Γ.row s.size) s) basis rows).divX)
  (leaf, later, q, fun i g => (P (g.castLE (by norm_num))).eval (e t q i))
/-- What the simulator draws in their place. -/
def drawn (b : Name Γ) (s : Shown) (f : Front) (γ : Start Γ → Fin 5 → Mix) (e : Start Γ → Quotients → Fin 6 → Score) : PMF Told :=
  (Common.unif Opened).bind fun leaf => (Common.unif Later).bind fun later => (Common.unif Quotients).bind fun q =>
    let t := startOf b s f leaf later
    (given (Common.unif _) (Identities t (γ t) q (e t q))).map fun v => (leaf, later, q, v)
/-- **The columns.** Honest columns exist, and for a witness that meets the constraints their messages have the simulator's distribution. -/
def Columns : Prop := (∀ κ, ∃ col, Fair κ col) ∧ ∀ (Γ : Setting) (b : Name Γ) (s : Shown) (f : Front) (x : Leaf) (y : Later) γ e,
  Solves (Γ.row s.size) s (x.witness y) → (∀ t q, Injective (e t q) ∧ ∀ i, 2 ^ 20 ≤ (e t q i).val) →
  (given (Common.unif _) (Fair x.1.κ)).map (told b s f x.entries (x.witness y) γ e) = drawn b s f γ e

end Glaze.Game.Argument
