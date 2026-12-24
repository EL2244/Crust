import Common.HintMlwe.Proof.Sample
import MoulinMajority.Counted.Proof.Programs.LawFlat
import MoulinMajority.Counted.Proof.Programs.LawPiece
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common
open Moulin.Proof.Box (Ora)
variable {A B Z : Type}

theorem unif_onto {_ : Fintype A} {_ : Nonempty A} {_ : Fintype B} {_ : Nonempty B} (f : A → B) (g : B → A) (l : LeftInverse g f)
    (r : RightInverse g f) : (unif A).map f = unif B := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (g b) fun a ha => if_neg fun h => ha (by rw [h, l])]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr (⟨f, g, l, r⟩ : A ≃ B), r b]
def glue {a n : ℕ} (h : n = 64 * a) (v : Fin a → Block) (i : Fin n) : Fin 256 := v ⟨i / 64, by omega⟩ (.ofNat 64 i)
def cut {a n : ℕ} (h : n = 64 * a) (w : Fin n → Fin 256) (j : Fin a) (t : Fin 64) : Fin 256 := w ⟨64 * j + t, by omega⟩
theorem cut_glue {a n : ℕ} (h : n = 64 * a) : LeftInverse (cut h) (glue h) := fun v => by
  funext j t
  simp only [cut, glue]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega
theorem glue_cut {a n : ℕ} (h : n = 64 * a) : RightInverse (cut h) (glue h) := fun w => by
  funext i
  simp only [cut, glue]
  congr 1; apply Fin.ext; simp only [Fin.val_ofNat]; omega
theorem big_blocks : 2 ^ 25 = 64 * 2 ^ 19 := by norm_num
theorem whole_eq (z : Z) : whole z = glue big_blocks <$> each (2 ^ 19) fun j => call (R := fun _ => Block) (z, j) := rfl
theorem only_whole (z : Z) : Only (fun u : Z × Slot => u.1 = z) (whole z) := Only.map _ (Only.each fun _ => ⟨rfl, fun _ => trivial⟩)
theorem lazy_calls {V : Z → Type} {ν : (z : Z) → PMF (V z)} {n : ℕ} [Fintype B] [Nonempty B] (f : Fin n → Prog Z V B) (P : Fin n → Z → Prop)
    (h : ∀ i, Only (P i) (f i)) (d : ∀ i j z, P i z → P j z → i = j) (l : ∀ i, lazy ν (f i) (fun _ => none) = unif B) :
    lazy ν (each n f) (fun _ => none) = unif (Fin n → B) := by
  rw [lazy_each P h d, funext l, HintMlwe.each_unif]
theorem lazy_whole (z : Z) {_ : Fintype Stream} : lazy (fun _ => unif Block) (whole z) (fun _ => none) = unif Stream := by
  have e : lazy (fun _ => unif Block) (each (2 ^ 19) fun j => call (R := fun _ => Block) (z, j)) (fun _ => none) = unif _ :=
    lazy_calls _ (fun j (u : Z × Slot) => u.2 = j) (fun _ => ⟨rfl, fun _ => trivial⟩) (fun _ _ _ a b => a.symm.trans b) fun _ => lazy_call _
  rw [whole_eq, lazy_map, e]
  exact unif_onto _ _ (cut_glue _) (glue_cut _)
theorem pieces_even : Pieces (V := Even) (laws Fun.law fun _ => unif _) (fun _ => unif Block) evenRoute Prod.fst where
  only | .inl (.hash _) => Only.call rfl | .inl (.g ..) => only_whole _ | .inl (.prf ..) => only_whole _ | .inr _ => only_whole _
  law | .inl (.hash _) => lazy_call _ | .inl (.g ..) => lazy_whole _ | .inl (.prf ..) => lazy_whole _ | .inr _ => lazy_whole _
def OraPiece.owner : OraPiece → Ora | .h y => .h y | .a rho => .a rho | .tie rid ω .. => .tie rid ω
theorem row_blocks : 5 * 256 = 64 * 20 := rfl
theorem tie_eq (rid ω) : oraRoute (.tie rid ω) = (fun v l => glue row_blocks (v l)) <$>
    each 21 fun l => each 20 fun j => call (R := OraPiece.Ans) (OraPiece.tie rid ω l j) := rfl
theorem pieces_ora : Pieces Ora.law OraPiece.law oraRoute OraPiece.owner where
  only | .h _ => Only.call rfl | .a _ => Only.call rfl | .tie .. => Only.map _ (Only.each fun _ => Only.each fun _ => ⟨rfl, fun _ => trivial⟩)
  law
    | .h _ => lazy_call _ | .a _ => lazy_call _
    | .tie rid ω => by
      have e : lazy OraPiece.law (each 21 fun l => each 20 fun j => call (R := OraPiece.Ans) (OraPiece.tie rid ω l j)) (fun _ => none) = unif _ :=
        lazy_calls _ (fun l u => ∃ j, u = OraPiece.tie rid ω l j) (fun _ => Only.each fun j => ⟨⟨j, rfl⟩, fun _ => trivial⟩)
          (fun _ _ _ ⟨_, a⟩ ⟨_, b⟩ => by rw [a] at b; cases b; rfl) fun l => lazy_calls _ (fun j u => u = OraPiece.tie rid ω l j)
            (fun _ => ⟨rfl, fun _ => trivial⟩) (fun _ _ _ a b => by rw [a] at b; cases b; rfl) fun _ => lazy_call _
      rw [tie_eq, lazy_map, e]
      change _ = unif Weights
      exact unif_onto _ (fun w l => cut row_blocks (w l)) (fun v => funext fun l => cut_glue _ (v l)) fun w => funext fun l => glue_cut _ (w l)
end MoulinMajority.Counted.Programs
