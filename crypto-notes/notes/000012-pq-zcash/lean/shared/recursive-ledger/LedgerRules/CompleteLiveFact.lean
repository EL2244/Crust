import LedgerRules.ClosedEndStatements
/-! Complete, from the relation R: a true V fact under hQuad with any number n of read rows, and a child proof that passes H, fill the V file; its rows meet the child's relation. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
def cutW (k : Nat) (w : VWit W N B) : VWit W N B := { w with hist := w.hist.take k }
theorem cutQuad_split {o : LedgerRules.Ops W4} {P Au two cv d m n n' x w l} (r : R o P (hQuad P two cv d m n) Au (.v x) (.v [] w) = some l) : let u := cutW (m + P.C) w
    VIn.shape P (cutQuad P two cv d m n').out (x, u) = true ∧ P.ok (V (val o) P (cutQuad P two cv d m n').out x u) = true ∧
      P.ok (innerQuad (val o) P cv d w.hr (w.hist.take m) (w.hist.drop (m + P.C))) = true := by
  rw [R_v] at r; split at r; swap; cases r
  rename_i k; simp only [VIn.shape, VWit.shape, V, hQuad, chkQuad, ok_app, Bool.and_eq_true, beq_iff_eq] at k
  refine ⟨?_, ?_, k.2.2.2⟩
  · simp only [VIn.shape, VWit.shape, cutQuad, cutW, hQuad, List.map_take, k.1.1, k.1.2.1.1, k.1.2.1.2, k.1.2.2, ← List.append_assoc]
    rw [List.take_left' (by simp)]; simp
  · simp only [V, cutQuad, hQuad, ok_app, Bool.and_eq_true]
    refine ⟨k.2.1, ?_⟩
    have l : ∀ {α β} (a : List α) (b : List β), a.length = P.C → a.zip (b.take P.C) = a.zip b := fun a b e => by rw [← e, List.zip_eq_zip_take_min (l₂ := b), List.zip_eq_zip_take_min (l₂ := b.take _)]; simp [List.take_take]
    simp only [cutW, List.take_take, Nat.le_add_right, Nat.min_eq_left, List.drop_take, Nat.add_sub_cancel_left]
    rw [l _ _ (by simp [VPub.on, k.1.1, k.1.2.1.1])]; exact k.2.2.1
theorem Cfg.complete_h {c : Cfg} {I} (F : c.Fit I) {c0 ex p L gh a n x w l σ} (k : c.checkP c0 ex p L gh a = true) (r : LedgerRules.ChainCircuits.R I.o c.P (hQuad c.P (c.two == 1) (c.ts == 1) c.dQuad c.m n) c.Au (.v x) (.v [] w) = some l)
    (m : c.H.Met realC (limbsW (wordsQuad (val I.o) w.hr (w.hist.take c.m))) σ) (id X) : ∃ v, Fills ex 8192 id (encW (itemV (val I.o) x)) X v :=
  have s := cutQuad_split (n' := c.K) r
  Cfg.complete_p F k (x, cutW _ w) s.1 s.2.1 (σ := σ) (by simpa only [Cfg.cut, Cfg.cutP, cutQuad, cutW, List.take_take, Nat.le_add_right, Nat.min_eq_left] using m) id X
#print axioms Cfg.complete_h
end CompiledCircuits
