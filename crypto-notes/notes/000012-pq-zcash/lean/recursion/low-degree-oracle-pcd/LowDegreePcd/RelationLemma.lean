import LowDegreePcd.CellRemainingClauses
/-! The relation lemma, and the structures of Game.cell_pcd_extraction modulo App. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W A Dig N : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
  [AddCommGroup Y] [Module F Y]

/-- In a relation among Q, the points of App and points X off App, only App ∩ R(Q) occurs. So a value
determined by f|Q and H|App is determined by f|Q and H on App ∩ R(Q). -/
theorem Locator.relation (Lc : Locator F Φ W Pt) (Q : Finset Pt) (App X : Set W) (dj : Disjoint App X) {v : Φ}
    (hv : v ∈ spanPts F Lc.ev Q ⊔ Submodule.span F (Lc.e '' X)) {U : Submodule F Φ} (hU : U ≤ spanPts F Lc.ev Q)
    (h : v ∈ U ⊔ Submodule.span F (Lc.e '' App)) :
    v ∈ U ⊔ Submodule.span F (Lc.e '' (App ∩ Lc.R Q)) := by
  obtain ⟨u, hu, a, ha, rfl⟩ := Submodule.mem_sup.1 h
  refine Submodule.add_mem_sup hu ?_
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 ha
  refine (Finsupp.mem_span_image_iff_linearCombination F).2 ⟨l, fun w hw => ⟨hl hw, ?_⟩, rfl⟩
  by_contra c
  have e0 : w ∉ Lc.R' ∅ := by
    have := Lc.R'_card ∅ (by simp)
    rw [card_eq_zero.1 (Nat.le_zero.1 this)]; simp
  apply Lc.free Q ∅ w c e0
  refine (Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.1 hw)).1 ?_
  have e : l w • Lc.ev (Lc.cube w) = (u + Finsupp.linearCombination F Lc.e l) - u -
      Finsupp.linearCombination F Lc.e (l.erase w) := by
    conv_rhs => rw [add_sub_cancel_left, ← map_sub, Finsupp.erase_eq_sub_single, sub_sub_cancel,
      Finsupp.linearCombination_single]
    rfl
  rw [e]
  refine sub_mem (sub_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Submodule.span_mono (Set.image_mono
    fun x hx (c : x = w) => Set.disjoint_left.1 dj (hl hw) (c ▸ hx)))) hv)
    (Submodule.mem_sup_left (Submodule.mem_sup_left (hU hu)))) (Submodule.mem_sup_right ?_)
  exact (Finsupp.mem_span_image_iff_linearCombination F).2 ⟨_, fun x hx => by
    rintro rfl; simp at hx, rfl⟩

lemma exists_glue (U V : Submodule F Φ) (δ : Φ →ₗ[F] Y) (h : ∀ v ∈ U, v ∈ V → δ v = 0) :
    ∃ d : Φ →ₗ[F] Y, (∀ u ∈ U, d u = 0) ∧ ∀ v ∈ V, d v = δ v := by
  have c : ∀ (x : ((0 : Φ →ₗ[F] Y).toPMap U).domain) (y : (δ.toPMap V).domain), (x : Φ) = y →
      (0 : Φ →ₗ[F] Y).toPMap U x = δ.toPMap V y := fun x y e => (h y (e ▸ x.2) y.2).symm
  obtain ⟨d, hd⟩ := LinearMap.exists_extend (LinearPMap.sup _ _ c).toFun
  refine ⟨d, fun u hu => ?_, fun v hv => ?_⟩
  · exact (LinearMap.congr_fun hd ⟨u, Submodule.mem_sup_left hu⟩).trans
      ((LinearPMap.left_le_sup _ _ c).2 (x := ⟨u, hu⟩) rfl).symm
  · exact (LinearMap.congr_fun hd ⟨v, Submodule.mem_sup_right hv⟩).trans
      ((LinearPMap.right_le_sup _ _ c).2 (x := ⟨v, hv⟩) rfl).symm

/-- **Emulation.** The joint probability of a view after j steps (Programs allowed) and a table of H
on App depends on the table only on App ∩ R(Q j). As Q (j+1) is fixed by view j, each answer can be
sampled from H on the located points. -/
theorem LRun.emulate [Fintype Y] [Fintype (Φ →ₗ[F] Y)] {Lc : Locator F Φ W Pt} (R : LRun Y Lc) (App : Set W)
    (j : ℕ) (f0 g g' : Φ →ₗ[F] Y) (h : ∀ w ∈ App, w ∈ R.loc j f0 → g (Lc.e w) = g' (Lc.e w)) :
    R.M j (fun f => Agree (R.S j f0) f0 f ∧ ∀ w ∈ App, f (Lc.e w) = g (Lc.e w)) =
    R.M j (fun f => Agree (R.S j f0) f0 f ∧ ∀ w ∈ App, f (Lc.e w) = g' (Lc.e w)) := by
  obtain ⟨d, d1, d2⟩ := exists_glue (R.S j f0) (Submodule.span F (Lc.e '' App)) (g' - g) fun v a b => by
    have := Lc.relation (R.Q j f0) App ∅ (by simp) (v := v) (Submodule.mem_sup_left (R.S_eq j f0 ▸ a)) (U := ⊥)
      bot_le (Submodule.mem_sup_right b)
    rw [bot_sup_eq] at this
    refine (Submodule.span_le (p := LinearMap.ker (g' - g))).2 ?_ this
    rintro _ ⟨w, hw, rfl⟩
    simp [h w hw.1 hw.2]
  simp only [PRun.M_eq]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun f => @if_ctx_congr _ _ _ (_) (_) _ _ _ _ (and_congr
    (forall₂_congr fun u hu => by simp [d1 u hu]) (forall₂_congr fun w hw => ?_)) (fun a => ?_) fun _ => rfl
  · simp only [Equiv.coe_addRight, LinearMap.add_apply, d2 _ (Submodule.subset_span ⟨w, hw, rfl⟩), LinearMap.sub_apply]
    exact ⟨fun e => by rw [e]; abel, fun e => by rw [eq_sub_of_add_eq e]; abel⟩
  · rw [R.wt_meas j f0 _ a.1, R.wt_meas j f0 f fun u hu => by simpa [d1 u hu] using a.1 u hu]

def Locator.app (Lc : Locator F Φ (W ⊕ A) Pt) : Submodule F Φ := Submodule.span F (Set.range fun a => Lc.e (.inr a))
/-- the locator for the proof types, given H on all of App -/
def Locator.modApp (Lc : Locator F Φ (W ⊕ A) Pt) : Locator F (Φ ⧸ Lc.app) W Pt where
  ev z := Lc.app.mkQ (Lc.ev z)
  cube w := Lc.cube (.inl w)
  R Q := (Lc.R Q).toLeft
  R' Q := (Lc.R' Q).toLeft
  B := Lc.B
  B' := Lc.B'
  R_mono Q Q' h := toLeft_subset_toLeft (Lc.R_mono Q Q' h)
  R'_mono Q Q' h := toLeft_subset_toLeft (Lc.R'_mono Q Q' h)
  R_card Q h := card_toLeft_le.trans (Lc.R_card Q h)
  R'_card Q h := card_toLeft_le.trans (Lc.R'_card Q h)
  R_cube Q w := by rw [Lc.R_cube]; ext x; simp
  free Q J w a b m := by
    apply Lc.free Q J (.inl w) (by simpa using a) (by simpa using b)
    set V := spanPts F Lc.ev Q ⊔ spanPts F Lc.ev J ⊔ Submodule.span F ((fun w => Lc.ev (Lc.cube w)) '' {x | x ≠ .inl w})
    have le : Lc.app ≤ V := le_sup_of_le_right (Submodule.span_mono fun _ ⟨a, e⟩ => ⟨.inr a, by simp, e⟩)
    have : Lc.app.mkQ (Lc.ev (Lc.cube (.inl w))) ∈ V.map Lc.app.mkQ := by
      refine SetLike.le_def.1 (sup_le (sup_le ?_ ?_) ?_) m <;> refine Submodule.span_le.2 ?_ <;>
        rintro _ ⟨z, hz, rfl⟩ <;> refine Submodule.mem_map_of_mem ?_
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (mem_spanPts hz))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (mem_spanPts hz))
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨.inl z, by simpa using hz, rfl⟩)
    have := Submodule.mem_comap.2 this
    rwa [Submodule.comap_map_mkQ, sup_eq_right.2 le] at this

/-- oracles with a given table on U are the shifts of g by oracles on the quotient -/
def cosetEquiv (U : Submodule F Φ) (g : Φ →ₗ[F] Y) : ((Φ ⧸ U) →ₗ[F] Y) ≃ {f : Φ →ₗ[F] Y // Agree U g f} where
  toFun f := ⟨g + f ∘ₗ U.mkQ, fun u hu => by simp [(Submodule.Quotient.mk_eq_zero U).2 hu]⟩
  invFun f := U.liftQ (f.1 - g) fun u hu => by simp [f.2 u hu]
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

variable [Fintype Y] [Fintype Blk] [DecidableEq Blk]
/-- the IOP conditions hold given f on any subspace U -/
def IOPBlocks.cond {ev : Pt → Φ} (O : IOPBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt ev) (U : Submodule F Φ) (g : Φ →ₗ[F] Y) :
    IOPBlocks F (Φ ⧸ U) Y Ty Sym Blk Ix St Wit Cl C Pt fun z => U.mkQ (ev z) :=
  { O with
    tru := fun f => O.tru (g + f ∘ₗ U.mkQ)
    Valid := fun f => O.Valid (g + f ∘ₗ U.mkQ)
    gates := fun c => (O.gates c).map fun r => (r.1, fun y => r.2 (g (ev r.1) + y))
    gate_den := fun c r hr => by
      obtain ⟨r', h, rfl⟩ := List.mem_map.1 hr
      exact (P_equiv (Equiv.addLeft (g (ev r'.1))) r'.2).le.trans (O.gate_den c r' h)
    Bad := fun f => O.Bad (g + f ∘ₗ U.mkQ)
    Bad_meas := fun p f f' h => O.Bad_meas p _ _ fun u hu => by
      have : U.mkQ u ∈ spanPts F (fun z => U.mkQ (ev z)) (O.J p) := by
        refine Submodule.mem_comap.1 (SetLike.le_def.1 (Submodule.span_le.2 ?_) hu)
        rintro _ ⟨z, hz, rfl⟩
        exact mem_spanPts (e := fun z => U.mkQ (ev z)) hz
      simp only [LinearMap.add_apply, LinearMap.comp_apply, h _ this]
    Bad_den := fun f => O.Bad_den _
    sound := fun f ix x z p' p ρ a b c d e t => by
      obtain ⟨v, gt⟩ := O.sound _ ix x z p' p ρ a b c d e t
      refine ⟨v, fun r hr => ?_⟩
      obtain ⟨r', h, rfl⟩ := List.mem_map.1 hr
      exact gt r' h }

variable [PartialOrder Ty]
/-- the whole scheme given H on App: Game.cell_pcd_extraction applies to it with the same ε, u, u', δ -/
def PCDBlocks.modApp (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N) (Lc : Locator F Φ (W ⊕ A) Pt)
    (O : IOPBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt Lc.ev) (ht : O.tree = Z.O.tree)
    (hm : ∀ a q cv p f ρ, Z.mute a → Z.M.parseHeads q cv a = some p → ¬ O.Bad f p ρ)
    (hp : Z.plain → ∀ ix pos, O.enc ix pos = none) (g : Φ →ₗ[F] Y) :
    PCDBlocks F (Φ ⧸ Lc.app) Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N :=
  { Z with
    Lc := Lc.modApp
    O := O.cond Lc.app g
    o := fun w => Z.o w + g (Lc.e (.inl w))
    tree_kind := fun w h => Z.tree_kind w (ht ▸ h)
    mute_ok := fun a q cv p _ ρ => hm a q cv p _ ρ
    plain_ok := hp }
theorem PCDBlocks.modApp_val (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N) (Lc : Locator F Φ (W ⊕ A) Pt)
    (O) (ht hm hp) (g : Φ →ₗ[F] Y) (f w) :
    (Z.modApp Lc O ht hm hp g).val f w = Z.o w + (cosetEquiv Lc.app g f).1 (Lc.e (.inl w)) := add_assoc _ _ _
end LowDegreeOracle
#print axioms LowDegreeOracle.Locator.relation
#print axioms LowDegreeOracle.LRun.emulate
#print axioms LowDegreeOracle.Locator.modApp
#print axioms LowDegreeOracle.PCDBlocks.modApp_val
