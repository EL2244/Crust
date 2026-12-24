import Flurry.Witness.TypicalRun
import Flurry.Witness.Full
/-! # The typical session passes -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Finset ShortLived.Packed Fips204.Twin

theorem tab_is {m n F} {v : Vec n (ZMod m)} {k : (ℕ → ℕ) → Bool} (h : Is m n F v) (e : tab n F k = true) :
    ∃ f, Is m n f v ∧ k f = true := ⟨_, h.cut, by rwa [tab_eq] at e⟩
def check : Bool := prog fun a b c d => Nat.beq a 0 && Nat.beq b 0 && Nat.beq c 45 && Nat.blt 0 d
theorem check_true : check = true := by decide +kernel
theorem coeff_mem (ws : List ℕ) (n : ℕ) : coeff ws n ∈ (ShortLived.Draw.value ws).support := by
  have b (x : ℕ) : (ShortLived.Draw.signed x).natAbs ≤ 143 := by
    have : ShortLived.Draw.size (x / 2) ≤ 143 := (List.length_filter_le ..).trans (by simp)
    unfold ShortLived.Draw.signed; split_ifs <;> simpa using this
  rw [coeff, ShortLived.Draw.value]
  generalize 0 = s
  suffices ∀ (p : PMF ℤ) (v : ℤ), v ∈ p.support → (ws.zipIdx s).foldl (fun v w => v + w.1 * ShortLived.Draw.signed (mix (8 * n + w.2))) v ∈
      (ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← ShortLived.Draw.base; pure (v + w * a)) p).support from
    this _ _ ((PMF.mem_support_pure_iff _ _).2 rfl)
  induction ws generalizing s with
  | nil => exact fun _ _ h => h
  | cons w ws ih => exact fun p v h => ih _ _ _ (step_mem w h (b _))
theorem drawn_mem (ws ws' : List ℕ) (s : ℕ) : ShortLived.Draw.pair ws ws' (drawn ws ws' s) ≠ 0 :=
  pair_mem (fun _ => coeff_mem _ _) fun _ => coeff_mem _ _
theorem over_makers {α : Type} [AddCommMonoid α] (f : ZMod 512 → Fin 3 → α) :
    ∑ j ∈ roles.D, f (byPlace roles.D draws.turn j) j = f 5 0 + f 300 1 + f 411 2 := Fin.sum_univ_three _
theorem over_signers {α : Type} [AddCommMonoid α] (f : ZMod 512 → Fin 3 → α) :
    ∑ j ∈ roles.S, f (byPlace roles.S draws.spin j) j = f 77 0 + f 509 2 := sum_pair (show (0 : Fin 3) ≠ 2 by decide)
attribute [local irreducible] sampleInBall Ball Common.weight
theorem values {H : Bytes → Out} (hc : challenge roles H draws = sampleInBall calmOut) :
    size (centred (response roles H draws)) < 524092 ∧ size (centred (commitment roles draws - near roles H draws)) < 261888 ∧
    Common.weight (signature roles H draws).h = 45 ∧ 100000 ≤ size (centred (response roles H draws)) := by
  have h := check_true
  rw [check, prog, tab_eq] at h
  have hA := is_matrix.cut
  generalize cut 30 matrixN = A at h hA
  have h11 : 0 < 2 ^ 11 ∧ 2 ^ 11 ≤ 2 ^ 23 := by decide
  obtain ⟨x0, hx0, h⟩ := tab_is (v := modq (draws.x (0 : Fin 3)).1) (is_rows _ 0) h
  obtain ⟨x1, hx1, h⟩ := tab_is (v := modq (draws.x (1 : Fin 3)).1) (is_rows _ 4096) h
  obtain ⟨x2, hx2, h⟩ := tab_is (v := modq (draws.x (2 : Fin 3)).1) (is_rows _ 8192) h
  obtain ⟨t, ht, h⟩ := tab_is (v := key roles draws) (by
    rw [key, over_makers fun g j => rot g (image draws.a.2 (draws.x j))]
    exact (((is_image hA hx0 (is_rows _ 1280)).rot hq 5).add hq ((is_image hA hx1 (is_rows _ 5376)).rot hq 300)).add hq
      ((is_image hA hx2 (is_rows _ 9472)).rot hq 411)) h
  obtain ⟨y0, hy0, h⟩ := tab_is (v := modq (draws.y (0 : Fin 3)).1) (is_rows _ 12288) h
  obtain ⟨y2, hy2, h⟩ := tab_is (v := modq (draws.y (2 : Fin 3)).1) (is_rows _ 20480) h
  obtain ⟨W, hW, h⟩ := tab_is (v := nonces roles draws) (by
    show Is q 6 _ (dec (∑ j ∈ roles.S, rot (byPlace roles.S draws.spin j) (enc 11 (image draws.a.2 (draws.y j)))))
    rw [over_signers fun g j => rot g (enc 11 (image draws.a.2 (draws.y j)))]
    exact ((((is_image hA hy0 (is_rows _ 13568)).enc (by decide)).rot h11 77).add h11
      (((is_image hA hy2 (is_rows _ 21760)).enc (by decide)).rot h11 509)).dec) h
  have hκ : pickN 50205 A W = (shift roles draws).val :=
    (hA.pick hW 50205).trans (ZMod.val_cast_of_lt ((Fin.isLt _).trans (by decide))).symm
  rw [now_eq, now_eq, hκ] at h
  have hb := has_ball
  generalize ballN = c at h hb
  rw [← hc] at hb
  obtain ⟨V, hV, h⟩ := tab_is (v := commitment roles draws) (hW.add hq (hA.column.rot hq _)) h
  obtain ⟨z, hz, h⟩ := tab_is (v := response roles H draws) (by
    rw [response, over_signers fun g j => rot g (modq (draws.y j).1), over_makers fun g j => rot g (modq (draws.x j).1)]
    exact (((hy0.rot hq 77).add hq (hy2.rot hq 509)).add hq
      ((((hx0.rot hq 5).add hq (hx1.rot hq 300)).add hq (hx2.rot hq 411)).scale hq hb)).add hq (is_single.rot hq _)) h
  obtain ⟨w, hw, h⟩ := tab_is (v := near roles H draws) (Is.sub hq (hA.app hz) (ht.up.scale hq hb)) h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  have hh := (hw.hints hV).trans h.1.2
  exact ⟨(hz.small (by decide)).2 h.1.1.1, ((hV.sub hq hw).small (by decide)).2 h.1.1.2, by dsimp only [signature]; exact hh,
    not_lt.1 fun l => h.2.ne' ((hz.small (by decide)).1 l)⟩
set_option linter.constructorNameAsVariable false in
/-- A session at typical draws passes, and the honest run of the full game can output it. -/
theorem typical : Typical := by
  have ok : roles.Ok := (meets.1 true).1
  have pos : Possible roles draws := ⟨fun _ _ => drawn_mem _ _ _, fun _ _ => drawn_mem _ _ _⟩
  refine ⟨ok, pos, calmOut, ball_of _ calm_count, ⟨fun
    | .inl _ => calmOut | .inr (.turn _) => draws.turn | .inr (.spin ..) => draws.spin | .inr x => x.law.support_nonempty.some,
    rfl, rfl, rfl⟩, fun g ⟨hH, words⟩ => ?_⟩
  have hc : challenge roles g.H draws = sampleInBall calmOut := by
    rw [challenge, hH]
  obtain ⟨a, b, c, d⟩ := values hc
  have pass : Passes roles g.H draws := ⟨by rw [hc]; exact calm_low, a, b, c.trans_le (by decide)⟩
  refine ⟨pass, c, d, fun full L hL S blank Λ drawn => ?_⟩
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hL.ne'
  exact reaches _ _ (Rows.fit true 3 2 3 ∅ (by decide) (by decide) (by decide)) _ _ S roles blank g Λ draws ok
    (drawn.work _) pos words pass
end Flurry.Wit.Full
