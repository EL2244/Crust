import MoulinTables.Proof.Wire.Plan
import SeedEngine.Proof.SharingTools
import Common.Tools.Ring

/-! # Sums of weighted points and of blinded products

The weighted points of `f + 1` or more senders sum to the values, and the blinded terms of `2f + 1` or more to key plus blind times error. The
terms of holders in `C⁺` read the named points alone. `entry O` keeps the entries of a message whose senders are `O`. -/
noncomputable section
namespace MoulinTables.Wire.Sums
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-! ## The terms of `C⁺` -/
theorem masked_mem (hR : R.Ok ε) {j : p.Party} (hj : j ∈ C') (σ : Setting R) (v : View p) (o o' : Values R) (i : ℕ) :
    σ.masked C' v o i j = σ.masked C' v o' i j := by
  simp only [Setting.masked, masked, Points.fill_mem hR.zero.2.1 _ _ hj]
theorem response_mem (hR : R.Ok ε) {j : p.Party} (hj : j ∈ C') (σ : Setting R) (v : View p) (o o' : Values R) (i : ℕ) :
    σ.response C' v o i j = σ.response C' v o' i j := by
  funext t
  simp only [Setting.response, response, Points.fill_mem (hR.lanes _) _ _ hj]
/-- The term of a holder in `C⁺` reads no value and no secret. -/
theorem term_mem (hR : R.Ok ε) {j : p.Party} (hj : j ∈ C') (σ : Setting R) (o o' : Values R) (y : Pair) (s s' : Secrets R) (l : Label p)
    (O : Finset p.Party) : term C' σ o y s j l O = term C' σ o' y s' j l O := by
  cases l with
  | commit a =>
    have e : (σ.named (.attempt a)).atZero C' (o.μ a) j = (σ.named (.attempt a)).atZero C' (o'.μ a) j :=
      funext fun i => by simp only [Named.atZero, Points.fill_mem hR.zero.2.2 _ _ hj]
    simp only [term, e]
  | list l => simp only [term, Points.fill_mem hR.zero.1 _ _ hj]
  | step v =>
    simp only [term, Points.fill_mem hR.zero.1 _ _ hj, Points.fill_mem hR.zero.2.1 _ _ hj, Points.fill_mem (hR.slots _).1 _ _ hj,
      masked_mem hR hj σ v o o']

/-! ## Positions -/
theorem done_le (v : View p) : done v ≤ (v.steps.map (·.2)).sum := by
  rcases List.eq_nil_or_concat v.steps with e | ⟨l, a, e⟩ <;> simp [done, e]
theorem kit_injective {l : List Position} (h : (l.flatMap fun x => [Item.attempt x.attempt, Item.kit x.kit]).Nodup) {i k : ℕ}
    (hi : i < l.length) (hk : k < l.length) (e : (l.getD i ⟨0, 0, 0⟩).kit = (l.getD k ⟨0, 0, 0⟩).kit) : i = k := by
  have pw := (List.nodup_flatMap.1 h).2
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at e
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact (List.pairwise_iff_getElem.1 pw i k hi hk lt) (a := .kit l[i].kit) (by simp) (by simp [e])
  · exact (List.pairwise_iff_getElem.1 pw k i hk hi lt) (a := .kit l[i].kit) (by simp [e]) (by simp)
variable (J : Job R)
theorem notes_mask (M : Notes R) {v : View p} (h : v.list.items.Nodup) {i : ℕ} (hi : i < v.list.positions.length) :
    (J.notes C M (.step v)).mask (position v i).kit = J.number v i := by
  have ex : ∃ k < v.list.positions.length, (position v k).kit = (position v i).kit := ⟨i, hi, rfl⟩
  simp only [Job.notes, dif_pos ex]
  rw [kit_injective h ex.choose_spec.1 hi ex.choose_spec.2]
theorem shares_masked (hR : R.Ok ε) (v : View p) (i : ℕ) :
    R.ptsL.Shares 0 Set.univ #C' (J.setting.masked C' v J.values i) (R.up (J.number v i)) := by
  have f (x y) : R.ptsL.Shares 0 Set.univ #C' (R.ptsL.fill 0 C' x y) x := Points.shares_fill hR.zero.2.1 _ _ _ _
  refine (((Points.Shares.sum univ fun l _ => (f _ _).const_mul _).add (Points.Shares.sum univ fun l _ => (f _ _).const_mul _)).add
    (f _ _)).congr (fun j _ => rfl) ?_
  simp only [Job.number, map_add, map_sum, map_mul, map_intCast]

/-! ## Entries by their senders -/
/-- The entries that a view sends. -/
def keep (v : View p) : Terms R →+ Terms R where
  toFun m := let S := v.list.signers
    (fun l => if sent v = 0 ∧ 0 < done v ∧ l ∈ S then m.1 l else 0, fun i => if Masked v i then m.2.1 i else 0,
      fun l => if sent v < done v ∧ l ∈ keepers S then m.2.2.1 l else 0, fun i l => if Released v i ∧ l ∈ S then m.2.2.2 i l else 0)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
theorem keep_keep (v : View p) (m : Terms R) : keep v (keep v m) = keep v m := by
  ext <;> simp only [keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> rfl
/-- The entries of a message whose senders are `O`. -/
def entry (O : Finset p.Party) : (l : Label p) → l.Msg R →+ l.Msg R
  | .commit a => { toFun x := (fun i => if p.wide a i = O then x.1 i else 0, fun i => if p.narrow a i = O then x.2 i else 0)
                   map_zero' := by ext <;> simp
                   map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp }
  | .list l => if l.signers = O then .id _ else 0
  | .step v => if v.list.signers = O then keep v else 0
/-- The party is a signer of the list that the label names. -/
def Sender (j : p.Party) : Label p → Prop | .commit _ => True | .list l => j ∈ l.signers | .step v => j ∈ v.list.signers
theorem gather_eq {j : p.Party} {l : Label p} (hj : Sender j l) (g : Finset p.Party → l.Msg R) :
    l.gather j g = ∑ O with j ∈ O, entry O l (g O) := by
  cases l with
  | commit a =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [Label.gather, entry, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_ite_eq, mem_filter,
        mem_univ, true_and]
  | list l =>
    simp only [Label.gather, entry]
    rw [sum_eq_single_of_mem l.signers (mem_filter.2 ⟨mem_univ _, hj⟩) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
  | step v =>
    simp only [entry]
    rw [sum_eq_single_of_mem v.list.signers (mem_filter.2 ⟨mem_univ _, hj⟩) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
theorem entry_entry (O O' : Finset p.Party) (l : Label p) (x : l.Msg R) : entry O l (entry O' l x) = if O = O' then entry O l x else 0 := by
  cases l with
  | commit a => refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;>
      split_ifs <;> simp_all
  | list l => simp only [entry]; split_ifs <;> simp_all
  | step v => simp only [entry]; split_ifs <;> simp_all [keep_keep]
theorem entry_gather {j : p.Party} {l : Label p} (hj : Sender j l) {O : Finset p.Party} (hO : j ∈ O) (g : Finset p.Party → l.Msg R) :
    entry O l (l.gather j g) = entry O l (g O) := by
  rw [gather_eq hj, map_sum]
  simp only [entry_entry]
  rw [sum_ite_eq, if_pos (by simpa using hO)]
theorem sender_of_entry {j : p.Party} {l : Label p} {O : Finset p.Party} (hO : j ∈ O) : entry (R := R) O l = 0 ∨ Sender j l := by
  cases l with
  | commit a => exact .inr trivial
  | list l => by_cases h : l.signers = O
              exacts [.inr (by subst h; exact hO), .inl (if_neg h)]
  | step v => by_cases h : v.list.signers = O
              exacts [.inr (by subst h; exact hO), .inl (if_neg h)]

/-- What the sums under a label need of the job. -/
def Ready : Label p → Prop
  | .commit _ => True
  | .list l => #l.signers = p.T ∧ J.Fine l
  | .step v => #v.list.signers = p.T ∧ J.Fine v.list ∧ v.list.items.Nodup ∧ (v.steps.map (·.2)).sum ≤ v.list.positions.length

theorem sum_commit (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (s : Secrets R) (a : Name) (O : Finset p.Party) :
    entry O (.commit a) (∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) s i (.commit a) O +
      ∑ i ∈ O ∩ C, term C' J.setting J.values 0 s i (.commit a) O) = entry O (.commit a) (J.sums C a) := by
  have split {A : Type} [AddCommMonoid A] (g : p.Party → A) : ∑ i ∈ O \ C, g i + ∑ i ∈ O ∩ C, g i = ∑ i ∈ O, g i := by
    rw [add_comm, sum_inter_add_sum_sdiff]
  have μ (hO : p.f < #O) (i) : ∑ j ∈ O, R.ptsQ.weight 0 O j * (J.setting.named (.attempt a)).atZero C' (J.values.μ a) j i = J.values.μ a i :=
    (Points.shares_fill hR.zero.2.2 Set.univ C' _ _).interpolate (Set.subset_univ _) (by omega)
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs with h
  · have := μ (by rw [← h, (hp.panels a).1]; omega) i
    simp only [term, Job.sums, h, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, modq, Prod.fst_zero,
      Pi.zero_apply, Int.cast_zero, sum_const_zero]
    rw [← this, ← split]; ring
  · rfl
  · have hO : p.f < #O := by rw [← h, (hp.panels a).2]; omega
    have : ∑ j ∈ O, R.ptsQ.weight 0 O j * J.setting.A.app ((J.setting.named (.attempt a)).atZero C' (J.values.μ a) j) i =
        J.setting.A.app (J.values.μ a) i := by
      have e : J.values.μ a = ∑ j ∈ O, R.ptsQ.weight 0 O j • (J.setting.named (.attempt a)).atZero C' (J.values.μ a) j :=
        funext fun k => by rw [Finset.sum_apply]; exact (μ hO k).symm
      conv_rhs => rw [e, app_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [app_smul]; rfl
    simp only [term, Job.sums, h, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, sum_add_distrib, modq, Prod.snd_zero,
      Pi.zero_apply, Int.cast_zero, sum_const_zero]
    rw [← this, ← split]; ring
  · rfl

theorem sum_step (hR : R.Ok ε) (hf : #C' = p.f) (s : Secrets R) (v : View p) (h : Ready J (.step v)) (y : p.Party → Pair) :
    keep v (∑ i ∈ v.list.signers, term C' J.setting J.values (y i) s i (.step v) v.list.signers) = keep v (J.total C C' s (.step v)) := by
  obtain ⟨hT, ⟨toss, bits⟩, nd, len⟩ := h
  have big : 2 * #C' < #v.list.signers := by have := hR.majority; omega
  have k (a) (ha : R.ptsK.Slot a) (x y) : R.ptsK.Shares a Set.univ #C' (R.ptsK.fill a C' x y) x := Points.shares_fill ha _ _ _ _
  have l (x y) : R.ptsL.Shares 0 Set.univ #C' (R.ptsL.fill 0 C' x y) x := Points.shares_fill hR.zero.2.1 _ _ _ _
  have two : #C' ≤ 2 * #C' := by omega
  have num {i : ℕ} (hi : i < (v.steps.map (·.2)).sum) := notes_mask (C := C) J {} nd (hi.trans_le len)
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun g => ?_) (funext fun i => funext fun g => ?_))) <;>
    simp only [keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> refine ite_congr rfl (fun c => ?_) fun _ => rfl
  · simp only [term, Prod.fst_sum, Finset.sum_apply, Job.total, Notes.total]
    refine (((((k 0 hR.zero.1 _ _).mono two).add ((k 0 hR.zero.1 _ _).mul_two ((k 0 hR.zero.1 _ _).sub_const _))).add
      ((k 0 hR.zero.1 _ _).mul_two ((k 0 hR.zero.1 _ _).sub_const _))).interpolate (Set.subset_univ _) big).trans ?_
    simp [Job.notes, toss]
  · simp only [term, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Job.total, Notes.total, ← map_sum]
    rw [(shares_masked J hR v i).interpolate (Set.subset_univ _) (by omega), hR.back, num c.2]
  · rw [Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
    simp only [Job.total, Notes.total]
    refine ((((l _ _).mono two).add (Points.Shares.sum (univ.filter fun i : Fin 16 => Released v i) fun i _ =>
      (l (s.2 i g).2.2 _).mul_two ((shares_masked J hR v i).sub_const (R.up (reported v i))))).interpolate
      (Set.subset_univ _) big).trans (congrArg _ (sum_congr rfl fun i hi => ?_))
    rw [num ((mem_filter.1 hi).2.2.trans_le (done_le v)), map_sub]
  · simp only [term, Prod.snd_sum, Finset.sum_apply, Job.total]
    refine ((((k _ (hR.slots _).1 _ _).mono two).add ((k _ (hR.slots _).1 _ _).mul_two (k _ (hR.slots _).1 _ _))).interpolate
      (Set.subset_univ _) big).trans ?_
    rcases bits (position v i).kit (cellOf p (reported v i)) with e | e <;> simp [Job.Passes, e, Named.accept]

/-- **The terms of all senders of an entry sum to the total.** -/
theorem sum_terms (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (s : Secrets R) (l : Label p) (h : Ready J l) (O : Finset p.Party) :
    entry O l (∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) s i l O + ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O) =
      entry O l (J.total C C' s l) := by
  have e : ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O = ∑ i ∈ O ∩ C, term C' J.setting J.values 0 s i l O :=
    sum_congr rfl fun i hi => term_mem hR (hC (mem_inter.1 hi).2) _ _ _ _ _ _ _ _
  have split {A : Type} [AddCommMonoid A] (g : p.Party → A) : ∑ i ∈ O \ C, g i + ∑ i ∈ O ∩ C, g i = ∑ i ∈ O, g i := by
    rw [add_comm, sum_inter_add_sum_sdiff]
  rw [e]
  cases l with
  | commit a => exact (sum_commit J hp hR hf s a O).trans (by simp [Job.total, Notes.total, Job.notes])
  | list l =>
    simp only [entry]
    split_ifs with c
    · subst c
      have big : #C' < #l.signers := by have := hR.majority; have := h.1; omega
      have k (x y) := (Points.shares_fill (π := R.ptsK) hR.zero.1 Set.univ C' x y).interpolate (Set.subset_univ _) big
      refine congrArg _ ((split fun i => term C' J.setting J.values 0 s i (.list l) l.signers).trans (Prod.ext ?_ ?_)) <;>
        simp [term, Prod.fst_sum, Prod.snd_sum, k, Job.total, Notes.total, Job.notes, h.2.1]
    · rfl
  | step v =>
    simp only [entry]
    split_ifs with c
    · subst c
      exact (congrArg _ (split fun i => term C' J.setting J.values 0 s i (.step v) v.list.signers)).trans (sum_step J hR hf s v h fun _ => 0)
    · rfl

end MoulinTables.Wire.Sums
