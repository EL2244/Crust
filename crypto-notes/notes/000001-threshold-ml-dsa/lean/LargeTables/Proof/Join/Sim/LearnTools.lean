import LargeTables.Proof.Join.Sim.Defs

/-! # Points of refilled outputs, and filling in the field K and modulo q -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p} {C' : Finset p.Party}

section Named
variable {ρ : Rg} {ι β : Type} {use : ι → Prop} {at' : ι → F.setting.Pos ρ}
theorem named_own (v : ι → β) (inj : ∀ i i', use i → use i' → at' i = at' i' → i = i') {i} (hi : use i) : named use at' v (at' i) = some (v i) := by
  have h : ∃ i', use i' ∧ at' i' = at' i := ⟨i, hi, rfl⟩
  rw [named, dif_pos h, inj _ _ h.choose_spec.1 hi h.choose_spec.2]
theorem named_same {v v' : ι → β} (h : ∀ i, use i → v i = v' i) (a) : named use at' v a = named use at' v' a := by
  unfold named; split_ifs with e
  exacts [congrArg some (h _ e.choose_spec.1), rfl]
theorem mixed_same {v v' : ι → F.setting.V ρ} (h : ∀ i, use i → v i = v' i) (old) : mixed use at' v old = mixed use at' v' old := by
  funext z; simp only [mixed, named_same h]
theorem out_mixed (v : ι → F.setting.V ρ) (inj : ∀ i i', use i → use i' → at' i = at' i' → i = i') (old) {i} (hi : use i) :
    (F.kind ρ).out (mixed use at' v old (at' i).1) (at' i).2 = v i := by
  rw [mixed, Ring.out_inn]; exact congrArg (Option.getD · _) (named_own v inj hi)
end Named
theorem pos_short {a a' : F.σ × F.bits.Lane} (h : pos (F := F) .short a = pos .short a') : a = a' :=
  Prod.ext (Prod.ext_iff.1 h).1 (F.downS.lane.symm.injective (Prod.ext_iff.1 h).2)
theorem pos_long {a a' : F.σ × F.bits.Lane} (h : pos (F := F) .long a = pos .long a') : a = a' :=
  Prod.ext (Prod.ext_iff.1 h).1 (F.downL.lane.symm.injective (Prod.ext_iff.1 h).2)

section Refill
variable {f : F.setting.Func} {g : F.Dg} {P : F.setting.Program} {w y} (h : f.made g = some (P.outs C' w y))
  {new : (ρ : Rg) → (x : F.Wires ρ) → Option (F.σ → (F.kind ρ).P)} {ρ : Rg} {x : F.Wires ρ}
include h
theorem outs_eq (j : p.Party) : f.outs j g = P.outs C' w y j := by simp only [Func.outs, h, Option.map_some, Option.getD_some]
theorem point_refill (ho : P.output ρ x) {m} (hn : new ρ x = some m) (j : p.Party) :
    point (refill C' f g new j) ρ x = (F.kind ρ).fill (P.shape ρ x).used C' m (fun l => point (f.outs l g) ρ x) j := by
  have e : f.outs j g ρ x = some ((P.shape ρ x).used, (F.kind ρ).fill (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) j) := by
    rw [outs_eq h]; exact if_pos ho
  conv_lhs => rw [point, refill, e, hn]
  rfl
theorem point_refill_off (ho : ¬ P.output ρ x) (j : p.Party) : point (refill C' f g new j) ρ x = 0 := by
  have e : f.outs j g ρ x = none := by rw [outs_eq h]; exact if_neg ho
  rw [point, refill, e]; rfl
end Refill

theorem fill_single {H σ : Type} (k : Ring H σ) (s : σ) (B : Finset H) (m : σ → k.P) (y : H → k.P) (j : H) :
    k.fill {s} B m y j = k.pts.fill (k.slots.a s) B (m s) y j := by
  rw [Ring.fill, lagrange, sum_disjSum, sum_singleton, Points.fill]
  congr 1
  · rw [prod_congr (s₂ := (∅ : Finset σ).disjSum B) (by ext (a | a) <;> simp) fun _ _ => rfl, prod_disjSum]; simp [Points.phi]
  · refine sum_congr rfl fun l _ => ?_
    rw [prod_congr (s₂ := ({s} : Finset σ).disjSum (B.erase l)) (by ext (a | a) <;> simp) fun _ _ => rfl, prod_disjSum]; simp [Points.phi]

/-- Points of bits in the field K. -/
def intoK (F : Frame p) : F.bits.P →+* F.K := F.toK.toRingHom.comp (algebraMap _ _)
theorem intoK_phi (ok : F.Ok) {a : F.bits.P} {B : Finset p.Party} (ha : ∀ u ∈ B, IsUnit (a - F.bits.pts.x u)) (j : p.Party) :
    intoK F (F.bits.pts.phi a B (F.bits.pts.x j)) = F.ptsK.phi (intoK F a) B (F.ptsK.x j) := by
  have e (l) : intoK F (F.bits.pts.x l) = F.ptsK.x l := ok.check l
  rw [Points.phi, map_prod, Points.phi]
  refine prod_congr rfl fun u hu => ?_
  rw [map_mul, map_sub, Proof.map_ringInverse _ (ha u hu), map_sub, e, e]
/-- A map to K that is linear over the points commutes with filling. -/
theorem fill_intoK (ok : F.Ok) {ι : Type} (e : (ι → F.bits.P) →+ F.K) (lin : ∀ v c, e (fun t => v t * c) = e v * intoK F c) (B : Finset p.Party)
    (m : ι → F.bits.P) (y : p.Party → ι → F.bits.P) (j : p.Party) :
    e (fun t => F.bits.fill {F.base} B (fun _ => m t) (y · t) j) = F.ptsK.fill (intoK F (F.bits.slots.a F.base)) B (e m) (fun l => e (y l)) j := by
  have c (l) : intoK F (F.bits.pts.x l) = F.ptsK.x l := ok.check l
  have s : (fun t => F.bits.fill {F.base} B (fun _ => m t) (y · t) j) = (fun t => m t * F.bits.pts.phi (F.bits.slots.a F.base) B (F.bits.pts.x j)) +
      ∑ l ∈ B, fun t => y l t * ((F.bits.pts.x j - F.bits.slots.a F.base) * Ring.inverse (F.bits.pts.x l - F.bits.slots.a F.base) *
        F.bits.pts.phi (F.bits.pts.x l) (B.erase l) (F.bits.pts.x j)) := by
    funext t; rw [fill_single, Points.fill, Pi.add_apply, Finset.sum_apply]; congr!
  rw [s, map_add, map_sum, lin, intoK_phi ok (fun u _ => F.bits.slots.slot _ u), Points.fill]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [lin, map_mul, map_mul, map_sub, Proof.map_ringInverse _ ((F.bits.slots.slot F.base).symm l), map_sub, c, c,
    intoK_phi ok (fun u hu => F.bits.pts.apart l u (ne_of_mem_erase hu).symm), c]
  congr!
/-- The whole value of d wires, in K. -/
def wholeK (F : Frame p) : (Fin F.bits.d → F.bits.P) →+ F.K :=
  .mk' (fun v => F.toK (F.bits.glue v)) fun v v' => by simp [Kind.glue, add_smul, sum_add_distrib]
theorem wholeK_lin (v c) : wholeK F (fun t => v t * c) = wholeK F v * intoK F c := by
  show F.toK (F.bits.glue _) = F.toK (F.bits.glue v) * F.toK (algebraMap _ _ c)
  rw [← map_mul, Kind.glue, Kind.glue, sum_mul]
  exact congrArg _ (sum_congr rfl fun t _ => by rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring)
theorem wholeK_repr (v : F.K) : wholeK F (fun t => F.bits.whole.repr (F.toK.symm v) t) = v := by
  show F.toK (F.bits.glue _) = v
  rw [Kind.glue, F.bits.whole.sum_repr, RingEquiv.apply_symm_apply]
theorem fill_whole (ok : F.Ok) (B : Finset p.Party) (v : F.K) (y : p.Party → Fin F.bits.d → F.bits.P) (j : p.Party) :
    F.toK (F.bits.glue fun t => F.bits.fill {F.base} B (fun _ => F.bits.whole.repr (F.toK.symm v) t) (y · t) j) =
      F.ptsK.fill (F.toK (algebraMap _ _ (F.bits.slots.a F.base))) B v (fun l => F.toK (F.bits.glue (y l))) j := by
  have := fill_intoK ok (wholeK F) wholeK_lin B (fun t => F.bits.whole.repr (F.toK.symm v) t) y j
  rwa [wholeK_repr] at this
theorem fill_one (ok : F.Ok) (B : Finset p.Party) (m : F.bits.P) (y : p.Party → F.bits.P) (j : p.Party) :
    F.toK (algebraMap _ _ (F.bits.fill {F.base} B (fun _ => m) y j)) =
      F.ptsK.fill (F.toK (algebraMap _ _ (F.bits.slots.a F.base))) B (intoK F m) (fun l => F.toK (algebraMap _ _ (y l))) j :=
  fill_intoK ok (ι := Unit) ((intoK F).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ ())) (fun v c => map_mul (intoK F) (v ()) c) B (fun _ => m) (fun l _ => y l) j
theorem fill_toQ (ok : F.Ok) (B : Finset p.Party) (m : F.σ → Fq) (y : p.Party → F.res.P) (j : p.Party) :
    F.toQ (F.res.fill univ B (fun z => F.toQ.symm (m z)) y j) =
      lagrange (Sum.elim F.slotsQ.a F.ptsQ.x) (univ.disjSum B) (Sum.elim m fun l => F.toQ (y l)) (F.ptsQ.x j) := by
  have c (u : F.σ ⊕ p.Party) : F.toQ (Sum.elim F.res.slots.a F.res.pts.x u) = Sum.elim F.slotsQ.a F.ptsQ.x u := by
    rcases u with s | l; exacts [ok.residues.2.2.2 s, ok.residues.2.2.1 l]
  rw [Ring.fill, lagrange, lagrange, map_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [map_mul, map_prod]
  congr 1
  · rcases u with s | l <;> simp
  · refine prod_congr (by congr) fun v hv => ?_
    have := Proof.map_ringInverse F.toQ.toRingHom (F.res.nodes_apart (univ.disjSum B) u hu v (mem_of_mem_erase (by convert hv)) (ne_of_mem_erase (by convert hv)).symm)
    rw [map_mul, map_sub, c, ok.residues.2.2.1 j]
    exact congrArg _ (this.trans (by rw [map_sub]; exact congrArg₂ (fun a b => Ring.inverse (a - b)) (c u) (c v)))

end LargeTables.Run.Sim
