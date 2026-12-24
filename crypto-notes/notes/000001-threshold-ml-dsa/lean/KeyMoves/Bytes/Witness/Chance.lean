import KeyMoves.Bytes.Witness.Run
import KeyMoves.Bytes.Proof.CoreEarly

/-! # From runs on fixed oracles to the chances of the claim, with the toy suites -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf)
variable {T : Sorts} {F : Frame T} {α : Type}

theorem mean_pos {p : PMF α} {g : α → ℝ≥0∞} {a} (h : a ∈ p.support) (hg : 0 < g a) : 0 < mean p g :=
  (ENNReal.mul_pos h hg.ne').trans_le (ENNReal.le_tsum (f := fun a => p a * g a) a)
theorem mem_each {n : ℕ} {f : Fin n → PMF α} {v : Fin n → α} : v ∈ (each n f).support ↔ ∀ i, v i ∈ (f i).support := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)⟩
  | succ n ih =>
    show v ∈ (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _).support ↔ _
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ih, Fin.forall_fin_succ]
    exact ⟨by rintro ⟨a, b, w, c, rfl⟩; exact ⟨b, c⟩, fun h => ⟨_, h.1, Fin.tail v, h.2, (Fin.cons_self_tail v).symm⟩⟩
theorem mem_eachOf {ι : Type} [Fintype ι] {f : ι → PMF α} {v : ι → α} : v ∈ (eachOf f).support ↔ ∀ i, v i ∈ (f i).support := by
  show v ∈ (PMF.map _ _).support ↔ _
  simp only [PMF.mem_support_map_iff, mem_each]
  exact ⟨by rintro ⟨w, h, rfl⟩ i; simpa using h (Fintype.equivFin ι i), fun h => ⟨fun k => v ((Fintype.equivFin ι).symm k), fun _ => h _, by simp⟩⟩

variable {keys : Keys F} {links : Links F} {coins : F.Slot → F.suite.Coins} {code : Public → Prog (Call F) Call.Ans Prop}
/-- A run of the real world that ends with a true result can occur. -/
theorem real_pos (hk : ∀ p, keys p ∈ F.suite.keygen.support) (hl : ∀ p, links p ∈ F.suite.linkgen.support) {t sign}
    (hs : ∀ p d, sign p d ∈ (signOf links p d).support)
    (h : ∃ r ∈ Fixed.run ⟨t, kemOf keys coins, (some <| coins ·), sign⟩ (pub keys links) false (code (pub keys links)) ([], []), r.1) : 0 < realChance code := by
  obtain ⟨r, e, w⟩ := h
  obtain ⟨G, m⟩ := Fixed.run_some hs e (G := fun _ => none) nofun
  rw [real_eq]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
  exact mean_pos (mem_eachOf.2 hk) (mean_pos (PMF.mem_support_uniformOfFintype coins) (mean_pos (mem_eachOf.2 hl) (mean_pos m (by simp [ind_pos w]))))
/-- With the true secrets for the uniform ones, the ideal KEM answers as the real one. -/
theorem idealKem_true (ok : Opens keys coins) : idealKem keys (fun x => (coins x, (F.suite.enc (keys x.host).1 (coins x)).2)) = kemOf keys coins := by
  have own {k c y} (e : GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host
      (ctOf keys fun x => (coins x, (F.suite.enc (keys x.host).1 (coins x)).2)) k c = some y) :
      (F.suite.enc (keys y.host).1 (coins y)).2 = F.suite.dec (keys k).2 c := by
    have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this; exact (ok y).symm
  have get {o : Option F.Slot} {f : F.Slot → GyreHelped.Links.Key} {a x} (h : ∀ y, o = some y → f y = a) (g : f x = a) : f (o.getD x) = a := by
    cases o; exacts [g, h _ rfl]
  have elim {o : Option F.Slot} {f : F.Slot → GyreHelped.Links.Key} {a} (h : ∀ y, o = some y → f y = a) : o.elim a f = a := by cases o; exacts [rfl, h _ rfl]
  funext a; rcases a with x | ⟨k, c⟩
  · exact Prod.ext rfl (get (f := fun x => (F.suite.enc (keys x.host).1 (coins x)).2) (fun _ e => (own e).trans (ok x)) rfl)
  · exact elim fun _ => own
/-- A run with strict signatures and no coins that ends with a true result can occur in the ideal game. -/
theorem ideal_pos (hk : ∀ p, keys p ∈ F.suite.keygen.support) (hl : ∀ p, links p ∈ F.suite.linkgen.support) (ok : Opens keys coins) {t sign}
    (hs : ∀ p d, sign p d ∈ (signOf links p d).support)
    (h : ∃ r ∈ Fixed.run ⟨t, kemOf keys coins, fun _ => none, sign⟩ (pub keys links) true (code (pub keys links)) ([], []), r.1) : 0 < idealChance code := by
  obtain ⟨r, e, w⟩ := h
  rw [← idealKem_true ok] at e
  obtain ⟨G, m⟩ := Fixed.run_some hs e (G := fun _ => none) nofun
  rw [ideal_eq]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
  exact mean_pos (mem_eachOf.2 hk) (mean_pos (mem_eachOf.2 hl) (mean_pos (PMF.mem_support_uniformOfFintype _) (mean_pos m (by simp [ind_pos w]))))

end KeyMoves.Bytes.Witness
