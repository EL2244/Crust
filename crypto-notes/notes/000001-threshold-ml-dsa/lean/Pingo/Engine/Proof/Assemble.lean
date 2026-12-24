import Common.Tools.Given
import Pingo.Engine.Proof.Simulate
import Pingo.Engine.Proof.Potential
import Pingo.Engine.Proof.Middle
import Pingo.Engine.Proof.Ideal
/-! Theorem C for a general circuit, from the three hops. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


theorem links_bijective : (unif G.Table).bind (fun hid => (unif G.Table).map hid.links) = unif G.Table := by
  let e : G.Table × G.Table ≃ G.Table × G.Table :=
    ⟨fun p => (p.1.links p.2, p.2.links p.1), fun p => (p.1.links p.2, p.2.links p.1), fun _ => rfl, fun _ => rfl⟩
  refine ext_mean fun φ => ?_
  have h := mean_unif_equiv e fun p => φ p.1
  simp only [mean_unif_prod, mean_const] at h
  simp only [mean_bind, mean_map]
  exact h

theorem given_true {β : Type} (p : PMF β) {t : β → Prop} (h : ∀ b, t b) : given p t = p := by
  have : {x | t x} = Set.univ := Set.eq_univ_of_forall h
  have one : p.toOuterMeasure {x | t x} = 1 := by
    rw [this]; exact (PMF.toOuterMeasure_apply_eq_one_iff p _).2 (Set.subset_univ _)
  ext b
  rw [given_apply (by simp [one])]
  rw [one]; simp [h]

theorem toMiddle (ok : G.Ok) (hR : G.circ.Reads) {α : Type} (A : Prog G.Call (Call.Ans G) α) {Q N : ℕ}
    (hQ : A.Calls Call.hashes Q) (hN : A.Calls Call.draws N) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (G.real.law A) g ≤
      mean (unif G.Table) (fun hid => val (gen (midRules hid)) Inv g A (Mid.first G)) + .ofReal (G.bound Q N) := by
  have one : ∀ hid : G.Table, mean (behind hid (Mid.first G)) (val G.real.answer (fun _ => True) g A) ≤
      val (gen (midRules hid)) Inv g A (Mid.first G) + .ofReal (G.bound Q N) := fun hid => by
    obtain ⟨Φ, hΦ, h0⟩ := potential ok hR hid
    let Z := {s : Mid G // Inv s ∧ Truths s hid ∧ Alert s hid ∧ ∃ u, Matches s ((hid.links u).mix s.table)}
    have step : ∀ c (z : Z) m n, (Call.hashes c).toNat ≤ m → (Call.draws c).toNat ≤ n →
        Step G.real.answer (gen (midRules hid)) (fun _ => True) Inv (fun z : Z => behind hid z.1) (fun z => .pure z.1) c z
          (Φ z.1 m n) fun z' => Φ z'.1 (m - (Call.hashes c).toNat) (n - (Call.draws c).toNat) := by
      rintro c ⟨s, hs, ht, ha, hm⟩ m n hm' hn' u u' hu hz
      simp only [mean_pure, ind_pos trivial, one_mul] at hz ⊢
      refine (simulate ok hR hs ht ha hm c u hu).trans ?_
      refine le_trans ?_ (add_le_add_right (hΦ (midRules hid) c s m n hm' hn' hs ha) _)
      rw [← add_assoc, ← mean_add]
      refine add_le_add_left (mean_mono _ fun r hr => ?_) _
      split_ifs with hc
      · have hi := hs.step hr hc.1
        rw [ind_pos hi, one_mul]
        exact hz r.1 ⟨r.2, hi, ht.step hs hr hc.1, hc.2, matches_step ok hR hs ht ha hm hr hc.1 hc.2⟩
      · exact le_add_self
    have := link (Φ := fun z : Z => Φ z.1) step hg A hQ hN
      ⟨Mid.first G, Inv.first, ⟨fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩, Alert.first ok hid,
        hid, fun _ _ _ h => nomatch h⟩
    simp only [mean_pure] at this
    exact this.trans (add_le_add_right (h0 Q N) _)
  rw [← mean_add_const]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun hid _ => one hid)
  rw [Env.mean_law]
  simp only [← val_true]
  have : ∀ hid : G.Table, behind hid (Mid.first G) =
      (unif G.Table).map fun u => (⟨hid.links u, none, fun _ _ => .unused⟩, fun _ => none) := fun hid => by
    unfold behind post
    rw [given_true _ (t := fun u => Matches (Mid.first G) (tb hid (Mid.first G) u)) fun _ _ _ _ h => nomatch h]
    rfl
  simp only [this, mean_map]
  refine (mean_bind _ _ _).trans ?_
  conv_lhs => rw [← links_bijective]
  simp only [mean_bind, mean_map]
  refine mean_congr _ fun hid _ => mean_congr _ fun u _ => ?_
  exact (mean_map _ _ _).trans (mean_pure _ _)

theorem bound_nonneg (Q N : ℕ) : 0 ≤ G.bound Q N := by unfold bound; positivity

theorem realizesGeneral : RealizesGeneral := fun G ok good α A Q N hQ hN => by
  rw [statDist_le_iff (bound_nonneg Q N)]
  refine excess_le_of_means fun g hg => (toMiddle ok good.1 A hQ hN hg).trans ?_
  exact add_le_add_left ((middle ok good A hg).trans (toIdeal ok good A hg)) _

end Pingo.Engine.Proof
