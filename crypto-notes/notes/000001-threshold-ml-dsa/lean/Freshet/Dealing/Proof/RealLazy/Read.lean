import Freshet.Dealing.Proof.RealLazy.Base
/-! # One read on both sides

The relation of the tables survives reads at shared points, and a read of any point but the coins gives one value in both
games or leaves the eager state bad. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α : Type} {A : Mat} {W : Fin G.U → Party G → Rec G} {T T' : Tb G} {t t' : ET G}
theorem RealHas.mono {κ i ρ} (h : RealHas A T κ i ρ) (hg : Grows T T') : RealHas A T' κ i ρ :=
  ⟨hg _ _ h.coins, fun b => hg _ _ (h.draw b), fun b => hg _ _ (h.commit b), fun b hb => hg _ _ (h.list b hb), h.unlisted,
    fun j => hg _ _ (h.salt j), fun j => hg _ _ (h.root j), hg _ _ h.header, hg _ _ h.weights, h.held, h.masks, h.scores⟩
theorem EagerHas.mono {κ i ρ} (h : EagerHas t κ i ρ) (hs : Same t.1 t'.1) (hg : Grows t.2 t'.2) : EagerHas t' κ i ρ :=
  ⟨fun b => hg _ _ (h.lot b), fun b => hg _ _ (h.seed b), fun h0 => hg _ _ (h.master h0),
    h.rows.imp fun _ hc => ⟨hg _ _ hc.1, hc.2⟩, hs.lots ▸ h.lots, hs.seeds ▸ h.seeds, hs.masters ▸ h.masters,
    hs.rows ▸ h.drawnRows⟩
theorem unshared_of_own {z : Point G} (h : z.Own) : z.unshared = true := by simp [Point.unshared, h]
theorem unshared_of_coins {z : Point G} (h : z.isCoins = true) : z.unshared = true := by simp [Point.unshared, h]
theorem unshared_eq_false {z : Point G} : z.unshared = false ↔ z.isCoins = false ∧ ¬ z.Own := by simp [Point.unshared]
theorem not_coins_of_own {z : Point G} (h : z.Own) : z.isCoins = false := by
  cases z <;> first | rfl | exact h.elim
theorem Unused.mono {κ i} (h : Unused T t κ i) (hs : Same t.1 t'.1) (hT : ∀ z : Point G, z.isCoins = true → T' z = T z)
    (ht : ∀ z : Point G, z.unshared = true → t'.2 z = t.2 z) : Unused T' t' κ i :=
  ⟨(hT _ rfl).trans h.coins, fun b => (ht _ (unshared_of_own (by exact trivial))).trans (h.lot b),
    fun b => (ht _ (unshared_of_own (by exact trivial))).trans (h.seed b), fun b => (ht _ (unshared_of_own (by exact trivial))).trans (h.master b),
    (ht _ rfl).trans h.rows, hs.lots ▸ h.lots, hs.seeds ▸ h.seeds, hs.masters ▸ h.masters, hs.rows ▸ h.drawnRows⟩
/-- **The relation of the tables survives** a growth of both tables that leaves the coins of the real one and the unshared
points of the eager one alone, keeps the shared points equal, and keeps the own points that are not pending equal. -/
theorem RelE.step (h : RelE A W T t) (hs : Same t.1 t'.1) (hg : Grows T T') (hg' : Grows t.2 t'.2)
    (hT : ∀ z : Point G, z.isCoins = true → T' z = T z) (ht : ∀ z : Point G, z.unshared = true → t'.2 z = t.2 z)
    (hsh : ∀ z : Point G, z.unshared = false → T' z = t'.2 z)
    (ho : ∀ z : Point G, z.Own → ¬ Pending t z → T' z = t'.1.own z) : RelE A W T' t' :=
  ⟨hs.pre.trans h.pre, hsh, fun z hz hp => ho z hz fun p => hp (p.mono hg' hs.sent hs.lots hs.masters hs.seeds),
    fun κ i snt e => (h.dealt κ i snt (hs.sent ▸ e)).imp_right fun r => r.imp_right fun r =>
      ⟨r.1.mono hg, r.2.mono hs hg'⟩,
    fun κ i hi e => (h.unused κ i hi (hs.sent ▸ e)).mono hs hT ht⟩
/-- **A program that reads shared points alone** gives one result on both sides and keeps the relation. -/
theorem RelE.shared_run (h : RelE A W T t) {p : O G α} (hp : p.Calls Point.unshared 0) :
    Cp (fun r r' => r.1 = r'.1 ∧ RelE A W r.2 (t.1, r'.2)) (lawWith orc p T) (lawWith orc p t.2) :=
  (RealLazy.shared_run hp h.shared).imp fun r r' ⟨e, hsh, ⟨g1, k1⟩, g2, k2⟩ =>
    ⟨e, h.step (t' := (t.1, r'.2)) (Same.refl _) g1 g2 (fun z hz => k1 z (unshared_of_coins hz)) k2 hsh
      fun z hz hp => (k1 z (unshared_of_own hz)).trans (h.own z hz hp)⟩
/-- **One read**, at any point but the coins. -/
theorem RelE.read (h : RelE A W T t) {z : Point G} (hz : z.isCoins = false) :
    Cp (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ RelE A W r.2 r'.2 ∧ Same t.1 r'.2.1)) (orc z T) (run (lRead z) t) := by
  by_cases ho : z.Own
  · by_cases hp : Pending t z
    · refine Coupled.of_forall _ fun r hr _ => Or.inl ?_
      obtain ⟨hs, hg, -, -, h5, -⟩ := mem_run_lRead hr
      exact ⟨hs.pre.trans h.pre, Or.inr ⟨z, hp.mono hg hs.sent hs.lots hs.masters hs.seeds, by rw [(h5 ho).1]; simp⟩⟩
    · have e := h.own z ho hp
      rcases hv : t.1.own z with _ | v
      · obtain ⟨f, hf, e'⟩ := run_lRead_none ho hv
        rw [e', show orc z T = _ from ro_none _ (e.trans hv)]
        refine Cp.maps _ fun v _ => Or.inr ⟨rfl, ?_, (hf v).1⟩
        refine h.step (t' := (f v, t.2)) (hf v).1 (Grows.update (e.trans hv) v) (Grows.refl _) (fun y hy => ?_)
          (fun _ _ => rfl) (fun y hy => ?_) fun y hy hq => ?_
        · exact update_of_ne (show y ≠ z by rintro rfl; simp [hz] at hy) _ _
        · rw [← h.shared y hy]; exact update_of_ne (show y ≠ z by rintro rfl; simp [unshared_of_own ho] at hy) _ _
        · show update T z (some v) y = (f v).own y
          rw [(hf v).2]
          by_cases ey : y = z
          · subst ey; simp
          · rw [update_of_ne ey, update_of_ne ey]; exact h.own y hy hq
      · rw [run_lRead_some ho hv, show orc z T = _ from ro_some _ (e.trans hv)]
        exact Coupled.pure (Or.inr ⟨rfl, h, Same.refl _⟩)
  · rw [run_lRead_shared ho, ← lawWith_call orc z T, ← lawWith_call orc z t.2]
    refine Cp.map_right ((h.shared_run (Prog.Calls.call_zero (unshared_eq_false.2 ⟨hz, ho⟩) 0)).imp ?_)
    exact fun r r' e => Or.inr ⟨e.1, e.2, Same.refl _⟩
/-- **A program that reads no coins**, run by the real oracles and by `lRun`. -/
theorem RelE.lRun (h : RelE A W T t) {p : O G α} (hp : p.Calls Point.isCoins 0) :
    Cp (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ RelE A W r.2 r'.2 ∧ Same t.1 r'.2.1)) (lawWith orc p T) (run (lRun p) t) := by
  rw [run_lRun]
  exact run_bad (Inv := fun T' t' => RelE A W T' t' ∧ Same t.1 t'.1) (o := Point.isCoins) (fun z T' t' hz hi => by
      rw [lServe_of_not_coins hz]
      exact (hi.1.read hz).imp fun r r' e => e.imp_right fun e => ⟨e.1, e.2.1, hi.2.trans e.2.2⟩)
    (fun z _ hb => bad_lServe z hb) hp ⟨h, Same.refl _⟩
end Freshet.Dealing.RealLazy
