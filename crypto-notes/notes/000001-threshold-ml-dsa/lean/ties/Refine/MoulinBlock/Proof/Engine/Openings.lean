import Refine.MoulinBlock.Proof.Engine.OpenNew
/-! # src/engine/openings.rs in long sessions -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.openings
/-- The 24 maps, the public sides and the lanes' totals of the scene. -/
def OpeningsAre (o : Openings) (D : Scene G) : Prop := Op.Are o D
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} {c : crs.Crs} {ph : Fin 656 → O}
theorem masks_spec (hH : Serves H) (d : engine.sample.Draws) : masks d ⦃ r => let dk := bytes d.val
    let cu (l : Fin 3) (k : Fin 8) := MoulinUnaided.Engine.interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + k)
    let ga (l : Fin 3) (k : Fin 8) := chain H dk 51 1642492255488433999629502841505270534891003 "lane" 0 (8 * l + k)
    Bigs r.1.val 24 (fun c => nth (nth cu (c / 8)) (c % 8)) ∧
      Bigs r.2.val 24 fun c => nth (nth (fun l => moved (cu l + ga l) 0) (c / 8)) (c % 8) ⦄ := Op.masks_spec hH d
theorem test_own_spec {iv own : Slice _} {x y} (hi : Bigs iv.val 24 x) (ho : Bigs own.val 24 y)
    (small : ∀ c < 24, |x c| < 2 ^ 170 ∧ |y c| < 2 ^ 170) : test_own iv own ⦃ r => Ends (fun _ _ => True) r
      (check .OwnTerms (∀ c < 24, Inner (9 * 2 ^ 152) (9 * 2 ^ 136) (x c + y c))) ⦄ := Op.test_own_spec hi ho small
theorem openings_new (hH : Serves H) (hP : InPlace P D) (hc : CrsIs P D c) (t) {p weigh} (hw : Weighed H D p (coinOf t) weigh)
    (lanes : D.lane = fun i : Fin 3 => weigh ((coinOf t).stream H (12 + i) 0)) {ct : Slice _} (hct : CtsAre ct.val D)
    {ms : Slice I64} (hm : Short ms.val 1 1 (fun _ => D.Ω 0) (2 ^ 50)) {l : Slice I64} (hp : PhasesAre l.val D ph) :
    Openings.new P.s c t p ct ms l ⦃ r => OpeningsAre r.1 D ∧
      Bigs r.2.val 24 (fun c => co (D.weigh (c / 8) (c % 8) (fun p => D.dot p ph ph) 0) 0) ∧
      ∀ c < 24, |co (D.weigh (c / 8) (c % 8) (fun p => D.dot p ph ph) 0) 0| < 2 ^ 150 ⦄ := Op.new_spec hP hc hct hp hH t hw lanes hm
theorem on_spec {o} (h : OpeningsAre o D) {l l' : Slice I64} {lk sk} (hl : Short l.val 1 1 (fun _ => lk) (2 ^ 57))
    (hs : Short l'.val 1 1 (fun _ => sk) (2 ^ 21)) : Openings.on o l l' ⦃ r =>
      Holds r .Q1 128 24 fun c => D.weigh (c / 8) (c % 8) (D.J sk fun _ => lk) fun k => -(D.s.a k * sk) ⦄ := Op.on_maps h.1 hl hs
omit X in
theorem OpeningsAre.later {o} (h : OpeningsAre o D) {V} (same : ∀ f : Field G, f.step ≤ 2 → V f = D.V f) :
    OpeningsAre o { D with V := V } := by
  have e1 : Scene.ct { D with V := V } = D.ct := funext fun k => congrArg ((π0 : ℤ) • ·) (same (.ct k) one_le_two)
  have e2 : Scene.Ω { D with V := V } = D.Ω := funext fun r => congrArg (fun x => rounded Γ (cen QK x)) (same (.line (.ko r)) le_rfl)
  have e3 : Op.mapAt { D with V := V } = Op.mapAt D := by unfold Op.mapAt Op.crossed; rw [e1]; rfl
  have e4 : Scene.J0 { D with V := V } = D.J0 := by unfold Scene.J0; rw [e1, e2]; rfl
  refine ⟨?_, ?_, h.2.2⟩
  · unfold Op.MapsAre; rw [e3]; exact h.1
  · rw [e1, e4]; exact h.2.1
/-- The reply to the commit step, which gives V, changes no term of the public side. -/
theorem test_spec {o} (h : OpeningsAre o D) {V} (same : ∀ f : Field G, f.step ≤ 2 → V f = D.V f) (l : Slice ring.residues.Residues)
    (hl : l.val.length = 24 ∧ ∀ c < 24, Holds l.val[c]! .Q1 128 1 fun _ => nth (fun c => V (.line (.cl c))) (12 + c))
    (n : Usize) (hn : n.val = D.T ∧ D.T ≤ 128) :
    Openings.test o l n ⦃ r => Ends (fun _ _ => True) r (check .Openings (Scene.E7 { D with V := V })) ⦄ := by
  obtain ⟨-, h1, h2⟩ := h.later same
  refine spec_mono (Op.test_sides h1 h2 hl (fun _ _ => rfl) (hn.1 ▸ hn.2)) fun r hr => ?_
  convert hr using 2
  have e (k d : ℕ) (hd : d < 8) (x y : O) : co (cen Q (x + y)) 0 = Int.bmod (co y 0 + co x 0) (value .Q1) := by
    rw [co_cen, Op.bmod_val _ (by rw [value_eq.1]; rfl), value_eq.1, co_add, add_comm]
  have at' (k d : ℕ) (hd : d < 8) : (8 * k + d) / 8 = k ∧ (8 * k + d) % 8 = d ∧ 12 + (8 * k + d) = 12 + 8 * k + d := by omega
  rw [Scene.E7, Nat.forall_lt_iff_fin]
  refine forall_congr' fun k => and_congr (forall₂_congr fun d hd => ?_) (Eq.congr (congrArg _ (sum_congr rfl fun d hd => ?_)) ?_)
  · beta_reduce
    rw [e k d hd, (at' k d hd).1, (at' k d hd).2.1, (at' k d hd).2.2, hn.1]; rfl
  · have hd := mem_range.1 hd
    beta_reduce
    rw [e k d hd, (at' k d hd).1, (at' k d hd).2.1, (at' k d hd).2.2]
  · simp [nth]
end Refine.MoulinBlock.Engine
