import RecursiveVerifier.WideShapeCounts
/-! Tagged layouts of the wide shapes, and one step for narrow and wide shapes together. -/
namespace RecursiveVerifier
open TowerProofs TowerField TowerProofs.Rows Tag
def Shw.sh (w : Shw) (dm : ℕ) : Sh := let s := w.s; let S := fun n => List.replicate n (6, false); let l := w.l0 :: w.ls
  ⟨dm, [(8, false), (4, true)] ++ S (s.nb + 5) ++ [(21, false), (2295, false)] ++ List.replicate (s.nb + 4) (9, false) ++ [(21, false)] ++ S 8 ++ [(192, false)] ++ S w.l0.R ++ w.ls.flatMap (fun n => [(4, true), (4, false)] ++ S n.R) ++
    [(4, true), (2 ^ s.mm * s.H + s.r + 1, false)] ++ S (s.kk + s.mm) ++ [(3 * s.H, false), (2 ^ s.mm * (s.H + 3), false)] ++ S (s.li + s.mq),
    ((l.map (·.t) ++ [s.t1]).getD · 0), ((l.map (·.d) ++ [s.d1]).getD · 0), ((s.R :: w.ls.map (fun n : Ln => 3 * 2 ^ n.R) ++ [3 * 2 ^ s.kk]).getD · 0)⟩
theorem sw0 : ∀ i, ((sw i).sh 0).ok ∧ ((sw i).sh 0).okShape ∧ ((sw i).sh 0).okClosed := by decide +kernel
/-- words of a proof: messages after x, then openings -/
def Tag.Sh.words (s : Sh) : ℕ := (s.sg.tail.map (·.1)).sum + ((List.range 3).map fun l => s.t l * (s.w l + 4 * s.d l)).sum
-- bytes of the three small proofs; bytes and challenges of the two wide ones
#guard ((List.finRange 3).map fun i => 8 * (135 + ((sp i).sh 0).words), (List.finRange 2).map fun i => (8 * ((sw i).sh 0).words, ((sw i).sh 0).cs.length)) ==
  ([80624, 95056, 60776], [(412448, 788), (137696, 681)])
variable (dm : Fin 3 ⊕ Fin 2 → Fin 256) (i : Function.Injective dm) {r : ℕ} (hr : r < 256) (key : D)
def sh5 (y : Fin 3 ⊕ Fin 2) : Sh := y.elim (fun j => (sp j).sh (dm y)) fun j => (sw j).sh (dm y)
@[reducible] def lay5 : Tag.Lay := builtIop (sh5 dm) (by rintro (y | y); exacts [⟨(dm _).2, (sh0 y).1.2⟩, ⟨(dm _).2, (sw0 y).1.2⟩]) (by rintro (x | x) (y | y) e <;> exact i (Fin.ext e)) hr key
/-- The step at rank r for the three narrow and the two wide shapes on one layout, all Q calls -/
theorem step_wide {k} (h : ProductDecider.kOk k = true) (G : Fin 3 ⊕ Fin 2 → List K → ℕ → ℕ → Lc) (hG : ∀ y x q r, ∀ e ∈ G y x q r, let s := y.elim sp fun j => (sw j).s; e.1 + 256 * s.zb < 2 ^ (s.nb + 8)) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (bun (xo r)).ideal.Rare (¬ (lay5 dm i hr key).Know (fun y => y.elim (fun j => (sp j).VL (ProductDecider.kr k) (G y)) fun j => (sw j).VL (kw k) (G y)) (fun y => y.elim (fun j => (sp j).Dec (ProductDecider.kr k) (G y)) fun j => (sw j).Dec (kw k) (G y)) ·) ∅ Q
      (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  @Tag.Lay.rare _ (lay5 dm i hr key) _ _ _ (by rintro (y | y); exacts [Shp.sound_rows (sp_ok y) (ProductDecider.hk h) (hG (.inl y)), sw_rows h y (hG (.inr y))]) (by norm_num) _ q
#print axioms step_wide
end RecursiveVerifier
