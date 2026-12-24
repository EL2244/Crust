import RecursiveVerifier.PlainLayerCalls
import RecursiveVerifier.CompressionPrimitives
import RecursiveGate.WholeMessageLayer
/-! The compress-level primitives meet Hp.Ok, for any log Ms that holds the messages whose calls are in B o. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List Leaf
open RecursiveVerifier.WholeMessageStep (Wi ms w4)
open TowerProofs.ChildLayoutSteps (Cell)
open RecursiveGate (lo chn tr top xof)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {o : ℕ} {Ms : TowerProofs.Log Wi Cell}
def uD (x : DD) : Dg := ⟨x.a, x.b, x.c, x.d⟩
def cel (y : ℕ → Dg × Dg) : Cell := fun j => ⟨cD (y j).1, cD (y j).2⟩
theorem dg_app {a b : List K} {i} (h : i + 4 ≤ a.length) : dg (a ++ b) i = dg a i := by simp (disch := omega) only [dg, getD_append]
theorem dg_r {a b : List K} {n} (h : a.length = n) (i) : dg (a ++ b) (n + i) = dg b i := by simp (disch := omega) only [dg, getD_append_right, h, Nat.add_assoc, Nat.add_sub_cancel_left]
variable (hM : ∀ z : Wi, (∀ u ∈ (top ρ.c (uD z.1) (ms z)).1 :: (top ρ.c (uD z.1) (ms z)).2, B o u) → Ms (z, cel (xof ρ.c (uD z.1) (ms z))))
include hM
theorem Al.ms {k m v} (l : m.length ≤ 2048) (h : Al ρ B o (top ρ.c (V4 ρ k) m) (V4 ρ v)) : ∃ e, Ms e ∧ WholeMessageStep.dg e = D4 ρ v ∧ ms e.1 = m ∧ e.1.1 = D4 ρ k :=
  ⟨_, hM (D4 ρ k, ⟨m, l⟩) h.2, congrArg cD (h.1.trans (lo_top _)).symm, rfl, rfl⟩
def hpOk (tw) : (hpC o tw).Ok ρ B Ms where
  cl h := cel fun j => ρ.c (.ofNat 64 j) (lfK h.2.2.2.1 h.2.2.2.2) (V4 ρ h.1) (V4 ρ h.2.1) (V4 ρ h.2.2.1)
  Hv _ := True
  TI k t j w s := w.length = 8 * j ∧ s.length = j ∧ ∀ i < j, Al ρ B o (rb t i (if i % 16 = 0 then V4 ρ k else V4 ρ (s.getD (i - 1) k)) w) (V4 ρ (s.getD i k))
  kh k m l := (wp_khS k ⟨l.1.le, l.2⟩).mono fun y h => by
    have e : (cel fun j => ρ.c (.ofNat 64 j) (lfK y.2.2.2.2.1 y.2.2.2.2.2) (V4 ρ y.2.1) (V4 ρ y.2.2.1) (V4 ρ y.2.2.2.1)) = cel (xof ρ.c (V4 ρ k) (vk ρ m)) := congrArg cel (funext fun j => by rw [xof, h.2])
    rw [e]; exact ⟨trivial, congrArg cD (h.1.1.trans (lo_top _)).symm, (D4 ρ k, ⟨vk ρ m, by rw [vk, length_map]; omega⟩), hM _ h.1.2, rfl, rfl⟩
  xo _ j hi l := (wp_cl ..).mono fun y h => by rw [h.2.1, cel, show (Fin.ofNat 257 j).1 = j from Nat.mod_eq_of_lt (by omega)]; rfl
  lf k m l := (wp_khP k ⟨l.1, by omega⟩).mono fun _ => Al.ms hM (by rw [vk, length_map]; omega)
  nd k u b c h := (wp_nd _ _ k u h).mono fun y ⟨p, q, e, a⟩ => (Al.ms hM (m := p.l ++ q.l) (show 8 ≤ _ by decide) (top_nd _ p q ▸ a)).imp fun z s => ⟨s.1, s.2.1, by rw [s.2.2.1, D4, ← e]; cases c <;> rfl⟩
  t0 _ _ := ⟨rfl, rfl, nofun⟩
  tp {k t j w s} u b c i l h := (wp_nd _ _ _ u h).bind fun y ⟨p, q, e, a⟩ => .pure ⟨p.l ++ q.l, rfl, by rw [D4, ← e]; cases c <;> rfl, by rw [length_append, i.1]; rfl, by rw [length_append, i.2.1]; rfl, fun n v => by
    have g : ∀ x < j, (s ++ [y]).getD x k = s.getD x k := fun x v => getD_append _ _ _ _ (i.2.1 ▸ v)
    obtain v | rfl := Nat.lt_succ_iff_lt_or_eq.1 v
    · rw [g _ v, g _ (by omega), rb, dg_app (by have := i.1; omega), dg_app (by have := i.1; omega)]; exact i.2.2 n v
    · rw [getD_append_right _ _ _ _ i.2.1.le, i.2.1, Nat.sub_self, rb, dg_r i.1 4, show dg _ (8 * n) = _ from dg_r i.1 0]; rw [apply_ite (V4 ρ)] at a
      by_cases z : n % 16 = 0
      · rw [if_pos z] at a ⊢; exact a
      · rw [if_neg z] at a ⊢; rw [g _ (by omega)]; exact a⟩
  te {k t w s} i l n := (wp_parP _ _ _ _ _ _ (by omega) (by omega)).mono fun y h => (Al.ms hM (k := k) (m := w) (by omega) (by
    rw [top, n, show (8 * t + 127) / 128 = (t + 15) / 16 by omega]
    refine h w fun a _ p => ?_
    have := root_chn (y := fun j => V4 ρ (s.getD j k)) n i.2.2 a (min 15 ((w.length - 1) / 8 - 16 * a)) (by omega) (by omega)
    rwa [show 16 * a + min 15 ((w.length - 1) / 8 - 16 * a) = min (16 * a + 15) (t - 1) by omega] at this)).imp fun _ s => ⟨s.1, s.2.1, s.2.2.1⟩
#print axioms hpOk
end RecursiveVerifier.NodeText.WideChildren
