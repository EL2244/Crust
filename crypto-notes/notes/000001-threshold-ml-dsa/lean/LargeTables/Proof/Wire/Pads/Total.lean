import LargeTables.Proof.Wire.Pads.Message

/-! # The terms of all senders sum to the total -/
noncomputable section
namespace LargeTables.Wire.Pads
open Common Common.KeyOnly SeedEngine SeedEngine.Proof LargeTables.Wire.Sums Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} (J : Job R) (b : Blinds R)

/-- The keys of j among the keys k of all. -/
def own (j : p.Party) : (l : Label p) → l.Msg R → l.Msg R
  | .number _, k => Pi.single j (k j)
  | .release _, k => fun i => (Pi.single j ((k i).1 j), Pi.single j ((k i).2 j))
  | _, _ => 0
/-- Keys belong to honest signers. -/
def Keyed (C : Finset p.Party) : (l : Label p) → l.Msg R → Prop
  | .number v, k => ∀ l ∉ v.list.signers \ C, k l = 0
  | .release v, k => ∀ i, ∀ l ∉ v.list.signers \ C, (k i).1 l = 0 ∧ (k i).2 l = 0
  | _, _ => True
def Ready : Label p → Prop | .commit _ => True | l => #l.signers = p.T
theorem sum_single {S : Finset p.Party} {k : p.Party → R.K} {l : p.Party} (h : l ∉ S → k l = 0) : ∑ i ∈ S, (Pi.single i (k i) : p.Party → R.K) l = k l := by
  simp only [Pi.single_apply, sum_ite_eq]
  split_ifs with e
  exacts [rfl, (h e).symm]
theorem term_mem (hR : R.Ok) {j : p.Party} (hj : j ∈ C') : (l : Label p) → (∀ a, l ≠ .commit a) → ∀ O, (J.mine j).term j J.A 0 l O = J.term C' b j l O
  | .commit a, h, _ => (h a rfl).elim
  | .list l, _, O => by simp only [Mine.term, Job.term, Job.coinAt, Points.fill_mem hR.slotK _ _ hj]
  | .number v, _, O => by
    simp only [Mine.term, Job.term, Job.coinAt, Job.blindAt, ranked, AttemptPoints.blindOf, Points.fill_mem hR.slotK _ _ hj]; rfl
  | .release v, _, O => by
    simp only [Mine.term, Job.term, Job.bitAt, Job.blindAt, ranked, AttemptPoints.blindOf, Points.fill_mem hR.slotK _ _ hj]
theorem split_sum {A : Type} [AddCommMonoid A] (O : Finset p.Party) (g : p.Party → A) : ∑ i ∈ O \ C, g i + ∑ i ∈ O ∩ C, g i = ∑ i ∈ O, g i := by
  rw [add_comm, sum_inter_add_sum_sdiff]
theorem blind_shares (hR : R.Ok) (v : View p) (i : Fin 16) (O : Finset p.Party) (l : p.Party) :
    R.ptsK.Shares R.slotK Set.univ #C' (fun j => ranked (J.blindAt C' b v i j) O l) (ranked (b i) O l) :=
  Points.Shares.sum _ fun _ _ => Points.shares_fill hR.slotK _ _ _ _

theorem sum_commit (hp : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (a : MoulinTables.Name) (O : Finset p.Party) :
    entry O (.commit a) (∑ i ∈ O \ C, J.term C' b i (.commit a) O + ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 (.commit a) O) =
      entry O (.commit a) (J.sums C a) := by
  let w (j : p.Party) := weighted (R := R) O j (bundled (R := R) C' J.μ (fun c => ((J.mine c).attempt a).μ) j)
  have e : ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 (.commit a) O = ∑ i ∈ O ∩ C, ((-w i, J.A.app (w i)) : Vec 5 Fq × Vec 6 Fq) :=
    sum_congr rfl fun i hi => by
      have z₁ : modq (0 : Pair).1 = 0 := funext fun _ => Int.cast_zero
      have z₂ : modq (0 : Pair).2 = 0 := funext fun _ => Int.cast_zero
      simp only [Mine.term, w, weighted_mem O _ _ (hC (mem_inter.1 hi).2), z₁, z₂, zero_sub, zero_add]
  have μ (hO : p.f + Fintype.card R.σ ≤ #O) : ∑ j ∈ O, w j = J.μ := sum_weighted hR hf hO _ _
  rw [e]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs with h
  · have := congrFun (μ (by rw [← h, (hp.panels a).1]; exact hR.above _ (by simp))) i
    rw [Finset.sum_apply, ← split_sum (C := C)] at this
    simp only [Job.term, Job.sums, h, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, modq, Pi.neg_apply,
      sum_neg_distrib]
    rw [← this]; ring
  · rfl
  · have := congrFun (congrArg J.A.app (μ (by rw [← h, (hp.panels a).2]; exact hR.above _ (by simp)))) i
    rw [app_sum, Finset.sum_apply, ← split_sum (C := C)] at this
    simp only [Job.term, Job.sums, h, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, sum_add_distrib, modq]
    rw [← this]; ring
  · rfl

/-- **The terms and keys of all senders of an entry sum to the total.** -/
theorem sum_terms (hp : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (l : Label p) (h : Ready l) (k : l.Msg R) (hk : Keyed C l k) (O : Finset p.Party) :
    entry O l (∑ i ∈ O \ C, (J.term C' b i l O + own i l k) + ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 l O) = entry O l (J.total C b l k) := by
  have all (h₀ : ∀ a, l ≠ .commit a) : ∑ i ∈ O \ C, (J.term C' b i l O + own i l k) + ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 l O =
      ∑ i ∈ O, J.term C' b i l O + ∑ i ∈ O \ C, own i l k := by
    rw [sum_congr rfl fun i hi => term_mem J b hR (hC (mem_inter.1 hi).2) l h₀ O, sum_add_distrib, ← split_sum (C := C) O]; abel
  have f (x y) : R.ptsK.Shares R.slotK Set.univ #C' (R.ptsK.fill R.slotK C' x y) x := Points.shares_fill hR.slotK _ _ _ _
  have maj := hR.majority
  cases l with
  | commit a => simpa only [own, add_zero, Job.total] using sum_commit J b hp hR hC hf a O
  | list l =>
    rw [all (by simp)]
    simp only [entry]
    split_ifs with c
    · subst c
      refine congrArg _ ?_
      simp only [own, sum_const_zero, add_zero]
      exact (f _ _).interpolate (Set.subset_univ _) (by have : _ = p.T := h; omega)
    · rfl
  | number v =>
    rw [all (by simp)]
    simp only [entry]
    split_ifs with c
    · subst c
      refine congrArg _ (funext fun l => ?_)
      simp only [Pi.add_apply, Finset.sum_apply, own, Job.term, Job.total, mul_assoc]
      exact congrArg₂ (· + ·) (((blind_shares J b hR v 0 _ l).mul_two ((f _ _).sub_const _)).interpolate (Set.subset_univ _)
        (by have : _ = p.T := h; omega)) (sum_single (hk l))
    · rfl
  | release v =>
    rw [all (by simp)]
    simp only [entry]
    split_ifs with c
    · subst c
      have big : 2 * #C' < #(Label.release v).signers := by have : _ = p.T := h; omega
      refine congrArg _ (funext fun i => Prod.ext (funext fun l => ?_) (funext fun l => ?_)) <;>
        simp only [Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, own, Job.term, Job.total, mul_assoc]
      · exact congrArg₂ (· + ·) (((blind_shares J b hR v i _ l).mul_two ((Points.Shares.const _ _ _ _ 1).sub (f _ _))).interpolate
          (Set.subset_univ _) big) (sum_single fun e => (hk i l e).1)
      · exact congrArg₂ (· + ·) (((blind_shares J b hR v i _ l).mul_two (f _ _)).interpolate (Set.subset_univ _) big) (sum_single fun e => (hk i l e).2)
    · rfl

/-- The terms on the blinds and keys s and the pads w. -/
def plain (C C' : Finset p.Party) (J : Job R) (j : p.Party) (l : Label p) (s : Blinds R × l.Msg R) (w : Sym2 p.Party → l.Msg R) : l.Msg R :=
  l.gather j fun O => J.term C' s.1 j l O + own j l s.2 + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i))
theorem plain_congr (j l s) {w w' : Sym2 p.Party → l.Msg R} (h : ∀ e, j ∈ e → w e = w' e) : plain C C' J j l s w = plain C C' J j l s w' := by
  have e (i : p.Party) : w s(j, i) = w' s(j, i) := h _ (Sym2.mem_mk_left _ _)
  simp only [plain, e]
/-- The completing entry. -/
theorem completes (hp : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (l : Label p) (hl : Ready l) (s : Blinds R × l.Msg R) (hk : Keyed C l s.2)
    {O : Finset p.Party} {j : p.Party} (hj : j ∈ O \ C) (w : Sym2 p.Party → l.Msg R)
    (sent : p.Party → l.Msg R) (hs : ∀ i ∈ (O \ C).erase j, Signs i l ∧ sent i = plain C C' J i l s w) :
    entry O l (J.term C' s.1 j l O + own j l s.2 + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i))) =
      entry O l (J.total C s.1 l s.2 - ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 l O - ∑ i ∈ (O \ C).erase j, sent i) := by
  let y (i : p.Party) := J.term C' s.1 i l O + own i l s.2 + ∑ k ∈ (O \ C).erase i, signed i k (w s(i, k))
  have a : entry O l (∑ i ∈ (O \ C).erase j, sent i) = entry O l (∑ i ∈ (O \ C).erase j, y i) := by
    rw [map_sum, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(hs i hi).2, plain, entry_gather (hs i hi).1 (mem_sdiff.1 (mem_of_mem_erase hi)).1]
  have b : y j + ∑ i ∈ (O \ C).erase j, y i = ∑ i ∈ O \ C, (J.term C' s.1 i l O + own i l s.2) := by
    rw [add_sum_erase _ _ hj, sum_add_distrib, Pad.sum_signed, add_zero]
  show entry O l (y j) = _
  rw [map_sub, map_sub, a, ← sum_terms J s.1 hp hR hC hf l hl s.2 hk, ← b, map_add _ (y j + _), map_add _ (y j)]
  abel

end LargeTables.Wire.Pads
