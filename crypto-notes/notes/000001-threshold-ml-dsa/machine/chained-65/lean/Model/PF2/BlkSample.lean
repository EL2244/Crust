import Model.PF2.BlkSampleA
import Model.PF2.BlkAt
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog E2E.LF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws dtLaw Lighter.Row.blockLaw Lighter.Row.rounded prodF tab List.range

theorem snoc_cases {α : Type} {l : List α} {a x : α} {b : Nat} (h : (l ++ [a])[b]? = some x) :
    (b < l.length ∧ l[b]? = some x) ∨ (b = l.length ∧ x = a) := by
  rcases get_snoc h with c | c
  · exact .inl ⟨(List.getElem?_eq_some_iff.1 c).1, c⟩
  · exact .inr c
theorem tab_congr' {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g := by
  unfold tab; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem rel_sample {E : Env} {k : FKey} {w : Nat → Int} {n : Nat} {s : S3 × (PSt × Tb)} {s' : SW × Lighter.StS} (h : Rel E k w n s s') {f : Nat}
    {H : List Id} {xk : Nat → FP} (ok : SampleOk n f 32 s.1.2.1 H (s.1.1.bats.map (·.K))) (d : BatchDraw) (y : Nat → Nat → Int)
    (hy : ∀ a, a < 32 → SameQ (y a) (HBat.yb ⟨f, 32, H, xk, d, fun _ => 0⟩ a)) :
    Rel E k w n (({ s.1.1 with bats := s.1.1.bats ++ [⟨f, 32, H, xk, d, fun _ => 0⟩] }, s.1.2), s.2)
      (({ s'.1.1 with bats := s'.1.1.bats ++ [⟨32, H, wsOf E k ⟨f, 32, H, xk, d, fun _ => 0⟩⟩] }, s'.1.2),
        { s'.2 with blocks := s'.2.blocks + 1
                    nonce := fun j => if j.1 = s'.2.blocks ∧ j.2 < 32 then some ⟨rowL, rowL.nonce d.x j.2, y j.2, true⟩ else s'.2.nonce j }) := by
  obtain ⟨_, _, _, _, hH, _, hc⟩ := ok
  rw [h.sum] at hc
  refine { h with
    nb := by simp only [List.length_append, h.nb]; rfl
    bats := fun b B W h1 h2 => ?_
    cap := by simp only [List.length_append, List.length_singleton]; omega
    inb := fun φ hφ => by have := h.inb φ hφ; simp only [List.length_append]; omega
    blocks := by simp only [List.length_append, List.length_singleton, h.blocks]
    non := fun b B h1 a ha => ?_ }
  · rcases snoc_cases h1 with ⟨c, e⟩ | ⟨c, rfl⟩ <;> rcases snoc_cases h2 with ⟨c', e'⟩ | ⟨c', rfl⟩
    · exact h.bats b B W e e'
    · have := h.nb; omega
    · have := h.nb; omega
    · exact ⟨rfl, rfl, rfl, rfl, hH⟩
  · rcases snoc_cases h1 with ⟨c, e⟩ | ⟨c, rfl⟩
    · obtain ⟨N, a1, a2⟩ := h.non b B e a ha
      exact ⟨N, (if_neg fun x => by have := h.blocks; have := x.1; dsimp only at this; omega).trans a1, a2⟩
    · exact ⟨_, if_pos ⟨c.trans h.blocks.symm, ha⟩, rfl, rfl, hy a ha, fun _ => rfl⟩

theorem step_sample (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (f K : Nat) (H : List Id) (xk : Nat → FP) :
    StepAt E k w n (.sample f K H xk) := fun s s' h g g' hg h0 => by
  unfold wrap
  rw [E_map, E_map]
  simp only [fun3W, reduceCtorEq, false_and, if_false]
  by_cases ok : SampleOk n f K s.1.2.1 H (s.1.1.bats.map (·.K))
  · have e32 : K = 32 := ok.2.2.1
    subst e32
    have ok' : SampleOk n f 32 s'.1.2.2.2 H (s'.1.1.bats.map (·.K)) := by
      unfold SampleOk at ok ⊢; rw [h.ks, h.kr.e]; exact ok
    have r0 : KL.rows[0]? = some rowL := rfl
    simp only [fun3, funW, ok, ok', not_true_eq_false, if_false, run, E_bind, E_pure, stF, Lighter.Layer.stepS, r0, ok.1, ok.2.1, and_self,
      if_true, E_map, batchDraw]
    refine E_mono _ fun sh => E_mono _ fun x => ?_
    refine round_le f (rowL.nonce x) _ (fun _ => h0 _) fun dt y hy => E_le_const _ (h0 _) fun nonceKit _ => E_le_const _ (h0 _) fun ex _ => ?_
    have R := hg (.drawn sh (wsOf E k ⟨f, 32, H, xk, ⟨sh, x, dt, nonceKit, ex⟩, fun _ => 0⟩)) _ _ (rel_sample h ok ⟨sh, x, dt, nonceKit, ex⟩ y hy)
    have ew : ((List.range 32).flatMap fun a => tab 1536 fun m =>
        ((if a < 32 then KL.abar (cutA (E.xa k.rho)) (y a) else fun _ => 0) (m / 256)).coeff (m % 256)) =
        wsOf E k ⟨f, 32, H, xk, ⟨sh, x, dt, nonceKit, ex⟩, fun _ => 0⟩ :=
      Sig.Encode.flatMap_congr' fun a ha => tab_congr' fun m hm => by
        have ha := List.mem_range.1 ha
        rw [if_pos ha, show KL.abar (cutA (E.xa k.rho)) (y a) = _ from abar_cut _ _]
        dsimp only
        rw [if_pos (by omega), abar_mod _ (hy a ha) (by omega)]
        rfl
    rw [ew]
    exact R
  · simp only [fun3, ok, not_false_eq_true, if_true, E_run_fail]
    exact E_nonneg _ fun _ => h0 _

end E2E.PF2.Bk
