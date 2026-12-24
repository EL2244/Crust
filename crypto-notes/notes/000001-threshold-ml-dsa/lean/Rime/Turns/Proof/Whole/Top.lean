import Rime.Proof.Bound.Join
import Rime.Turns.Proof.Whole.Draw
import Rime.Turns.Proof.Whole.Flat
import Rime.Turns.Proof.Whole.Seal
/-! # The third win has the bound of the weak win -/
open Rime.Constants
noncomputable section
namespace Rime.Turns
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Share Rime.Bound
variable {ρ : Row} {W : World ρ.n}
theorem Whole.sessions (T : Tools) (C' : PieceSet (Gs ρ W)) (B : Share.Player ρ W) (t : 0 < ρ.t) (c : #W.C < ρ.t) (v : Gains) (N : ℕ)
    (hv : v.Bounds Share.isOra B) (hN : Sends Share.isOra B N) (a : ℝ) (ha : 1 < a) :
    (wholeGame C').chance B ≤ terms ρ W v N a ((Whole.tries C').chance ((toSums C').run B)) := by
  have s1 := Whole.splits C' B
  have s2 := clashes T ρ W C' true B t c v N hv hN
  have s3 := Whole.draws C' T B
  obtain ⟨p, p0, s4, near⟩ := Whole.seals C' B T v N hv hN
  have s5 := Whole.redraws C' B T
  have s6 := Whole.parts C' B T v N hv hN
  have s7 := Whole.factors C' B T v N hv hN
  have s8 := Whole.evens C' B T a ha
  have s9 := (Whole.flats C' B T).trans (Whole.boxes C' B T)
  have e0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have m0 : 0 ≤ maskMoment a ^ (Share.drawn ρ W / a) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have s10 := s8.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Bound.chance_nonneg _ _) s9 e0) m0)
  simp only [terms]
  set x := v.hideX 1 (mine ρ N) (W.qC / 2 ^ 384)
  set e := v.hideE 1 (mine ρ N) (W.qC / 2 ^ 384)
  set y := maskMoment a ^ (Share.drawn ρ W / a) * (Whole.tries C').chance ((toSums C').run B) ^ (1 - 1 / a)
  have r := chains.2.2.2 p _ x 0 p0 (chains.2.2.1 p _ (y + v.factor 1 (mine ρ N) (2 ^ 512) + v.collide 1 (mine ρ N) (1 / 2 ^ 512) + e)
    x x e 0 (by linarith) le_rfl near)
  rw [add_zero] at r
  linarith
theorem whole : Whole := fun ρ hl W C' ld x f ok B v N p b n => by
  obtain ⟨reads, Inv, -, -, s, s'⟩ := Share.shape ρ W C'
  obtain ⟨b', -⟩ := pass tools ⟨(⟨0, 0, 0, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩ : Share.Above ρ W)⟩
    reads s s' b n
  have z := row_sizes ρ hl
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by have e : #C'.1 = ρ.t - 1 := C'.2; have := z.1; change #C'.1 < ρ.t; omega)
  have core := Whole.tries_le C' ((Share.toSums C').run B) tools z.1 f.sub (holdsMasked.fewer ρ hl x.a ok.1) x.tries _ ok.2.2.2 b'
  have hb : (1 : ℝ) < x.b := by exact_mod_cast ok.2.1
  have hx := ((p 1 (Share.mine ρ N)).1 (W.qC / 2 ^ 384) (by positivity)).1
  refine (Whole.sessions tools C' B z.1 few v N b n x.b hb).trans ((Share.terms_mono ρ W v N hb hx (Bound.chance_nonneg _ _) core).trans ?_)
  have m := mask_le ok.2.1 ok.2.2.1 (Share.drawn ρ W)
  have y := Real.rpow_nonneg ((Bound.chance_nonneg _ _).trans core) (1 - 1 / x.b : ℝ)
  simp only [Share.terms, Bound.masked]
  exact add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) (add_le_add (Real.sqrt_le_sqrt (add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right m y) le_rfl) le_rfl) le_rfl)) le_rfl) 2)
end Rime.Turns
