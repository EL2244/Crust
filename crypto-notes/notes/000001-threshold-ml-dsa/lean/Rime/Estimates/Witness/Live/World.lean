import Rime.Estimates.Witness.Live.Samp
import Rime.Estimates.Witness.Live.Spec
import Rime.Witness.Live.Base
import Rime.Witness.Live.KeyZero
noncomputable section
namespace Rime.Estimates.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Lemmas.Sampler
section
variable {I Q α : Type} {R : Q → Type}
theorem script_eq (l : Play R) : script l = Rime.Live.script l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [script, Rime.Live.script, ih]
theorem ends_of (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l}
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s) : Ends Γ l s := by
  rw [Ends, script_eq]; exact mem_aside Γ.ν g hg _ _ (mem_bind h₀ h.mem)
theorem plays_of (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l}
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s) : Plays Γ l := by
  rw [Plays, script_eq]; exact Rime.Live.plays_of Γ g hg h₀ h
end
theorem toyScheme_binds : Scheme.Binds toyScheme := Rime.Live.toyScheme_binds
theorem toyKem_sound (n C h F) : Sound (toyWorld n C h F) := fun _ _ => rfl
theorem samp_zeroStr {v : Width} (h : Zeroes v.1 v.2) : gaussianSample v.1 v.2 (zeroStr v) = some 0 := by
  have e := h.samp; rw [zeroStr, if_neg h.2.2.2, dif_pos e]; exact e.choose_spec

variable (ρ : Row)
def pieceStr : PieceDist → Strings | .gauss a b => zeroStr ((a, 256), b, 256) | .uniform => fun _ _ => 68
def Drawn : PieceDist → Prop | .gauss a b => Zeroes (a, 256) (b, 256) | .uniform => True
instance : ∀ d, Decidable (Drawn d) | .gauss a b => inferInstanceAs (Decidable (Zeroes (a, 256) (b, 256))) | .uniform => isTrue trivial
theorem kept_four (m : ℕ) : Strings.kept (fun _ _ => 68) m = .replicate 1088 4 := by
  unfold Strings.kept; beta_reduce; decide +kernel
theorem draw_pieceStr : ∀ {d}, Drawn d → d.draw (pieceStr d) = some 0
  | .gauss a b, h => samp_zeroStr (v := ((a, 256), b, 256)) h
  | .uniform, _ => by
    have g (k : ℕ) : (List.replicate 1088 4).getD (k % 256) 0 = 4 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    simp only [PieceDist.draw, pieceStr, stockPiece, kept_four, g, List.length_replicate]
    rw [if_pos fun _ _ => by omega]; rfl
def nonceWidth : Width := ((32 * ρ.V, 1), ρ.V, 1)
def lad₁ : List ℕ := ladder (ρ.own.elim ρ.u1 (·.1)) 1
def lad₂ : List ℕ := ladder (ρ.own.elim ρ.u2 (·.2.1)) 1
def peak (v a : ℕ) : ℤ := 2 ^ (ladder v 1).length * a
def total : ℕ := (ρ.t - 1) * ρ.inside + (ρ.n - ρ.t) * ρ.outside
def sum₁ (a : ℕ) : ℤ := ρ.own.elim 0 (fun o => o.2.2 * peak o.1 a) + total ρ * peak ρ.u1 a
def sum₂ (a : ℕ) : ℤ := ρ.own.elim 0 (fun o => o.2.2 * peak o.2.1 a) + total ρ * peak ρ.u2 a
def big : ℕ := (2 ^ ρ.nb + 1) * 2 ^ 16 / (sum₁ ρ 1).toNat + 1
def index (lab : Dig) : ℕ × ℕ := if lab = 0 then (1, 1) else if lab = 1 then (1, 0) else (big ρ, big ρ)
def noiseStr (lab : Dig) : Strings := peakStr (lad₁ ρ) (lad₂ ρ) (index ρ lab).1 (index ρ lab).2
def rowF (coin : ℕ → B 8) : Prf := fun K p c lab =>
  if p = 9 then noiseStr ρ lab (Fin.ofNat _ c) else if p = 7 then pieceStr ρ.dist (Fin.ofNat _ c)
  else toyF (nonceWidth ρ) (fun _ => nonceWidth ρ) coin K p c lab
variable (coin : ℕ → B 8) (K : Key) (lab : Dig)
theorem use_dither : (rowF ρ coin).use K (.dither lab) = noiseStr ρ lab := by funext i; simp [Prf.use, rowF]
theorem use_piece : (rowF ρ coin).use K (.piece lab) = pieceStr ρ.dist := by funext i; simp [Prf.use, rowF]
theorem use_nonce : (rowF ρ coin).use K (.nonce lab) = zeroStr (nonceWidth ρ) := by funext i; simp [Prf.use, rowF, toyF]
theorem use_id (c) : (rowF ρ coin).use K (.id c lab) = (0 : Dig) := by funext i; simp [Prf.use, rowF, toyF, Block.cut]

abbrev rowToy (ρ : Row) (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf) : Toy :=
  ⟨ρ.n, ρ.t, ρ.dist, true, fun i S C => if i ∉ C then ρ.L / #(S \ C) else 0,
    fun _ _ _ => true, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off, C, h, F⟩
end Rime.Estimates.Live
