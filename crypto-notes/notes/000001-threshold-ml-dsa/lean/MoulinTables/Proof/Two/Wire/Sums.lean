import MoulinTables.Proof.Two.Wire.Plan
import SeedEngine.Proof.SharingTools
import Common.Tools.Ring

/-! # Sums of weighted points and of products, in two rounds

The weighted points of `f + 1` or more senders sum to the values, and products of two points among `2f + 1` or more to the products of the values. The
terms of holders in `C⁺` read the named points alone. `entry O` keeps the entries of a message whose senders are `O`. -/
noncomputable section
namespace MoulinTables.Two.Wire.Sums
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-! ## The terms of `C⁺` -/
theorem masked_mem (hR : R.Ok ε) {j : p.Party} (hj : j ∈ C') (m : Named R) (u u' g g' r r' c) :
    m.masked C' u g r c j = m.masked C' u' g' r' c j := by
  funext i
  simp only [Named.masked, Points.fill_mem (hR.zero.2.2 i) _ _ hj]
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
      funext fun i => by simp only [Named.atZero, Points.fill_mem hR.zero.2.1 _ _ hj]
    simp only [term, e, Points.fill_mem (hR.slots _).1 _ _ hj]
  | list l => simp only [term, Points.fill_mem hR.zero.1 _ _ hj]
  | step v =>
    have e (n : ℕ) := masked_mem hR hj (σ.attempt v n) (o.second (attemptAt v n)) (o'.second (attemptAt v n)) (o.gram (attemptAt v n))
      (o'.gram (attemptAt v n)) (o.mask (attemptAt v n)) (o'.mask (attemptAt v n)) (σ.chals.getD n 0)
    simp only [term, Points.fill_mem hR.zero.1 _ _ hj, Points.fill_mem (hR.zero.2.2 _) _ _ hj, e]

/-! ## Values modulo a prime -/
/-- Reduction modulo one of the primes. -/
def down (p : Profile) (i : Fin 5) : Fm p.seeds →+* Res p i := ZMod.castHom (show primes p.seeds i ∣ modulus p.seeds from dvd_prod_of_mem _ (mem_univ i)) _
theorem down_eq (i : Fin 5) (x : Fm p.seeds) : ((x.val : ℕ) : Res p i) = down p i x := by
  rw [down, ZMod.castHom_apply, ZMod.natCast_val]
variable (J : Job R)
theorem shares_masked (hR : R.Ok ε) (m : Named R) (u g r c) (i : Fin 5) :
    (R.pts i).Shares 0 Set.univ #C' (fun j => m.masked C' u g r c j i) (residues (weigh c u g + r) i) := by
  have f (x y) : (R.pts i).Shares 0 Set.univ #C' ((R.pts i).fill 0 C' x y) x := Points.shares_fill (hR.zero.2.2 i) _ _ _ _
  refine (((Points.Shares.sum univ fun l _ => (f _ _).const_mul _).add (Points.Shares.sum univ fun l _ => (f _ _).const_mul _)).add
    (f _ _)).congr (fun j _ => rfl) ?_
  simp only [residues, down_eq, weigh, map_add, map_sum, map_mul, map_intCast]

/-! ## Entries by their senders -/
/-- The entries that a view sends. -/
def keep (v : View p) : (Label.step v).Msg R →+ (Label.step v).Msg R where
  toFun m := (fun l => if v.steps.length = 1 ∧ l ∈ v.list.signers then m.1 l else 0,
    fun i => if Released v i then ((m.2 i).1, fun l => if l ∈ R.garblers (attemptAt v i) then (m.2 i).2 l else 0) else 0)
  map_zero' := by
    refine Prod.ext (funext fun l => by simp) (funext fun i => ?_)
    dsimp only; split_ifs
    exacts [Prod.ext rfl (funext fun l => by simp), rfl]
  map_add' x y := by
    refine Prod.ext (funext fun l => ?_) (funext fun i => ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs
    · rfl
    · simp
    · exact Prod.ext rfl (funext fun l => by simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp)
    · simp
theorem keep_keep (v : View p) (m : (Label.step v).Msg R) : keep v (keep v m) = keep v m := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_) <;> simp only [keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs
  exacts [rfl, rfl, Prod.ext rfl (funext fun l => by dsimp only; split_ifs <;> rfl), rfl]
/-- The entries of a message whose senders are `O`. -/
def entry (O : Finset p.Party) : (l : Label p) → l.Msg R →+ l.Msg R
  | .commit a => { toFun x := (fun i => if p.wide a i = O then x.1 i else 0, fun i => if p.narrow a i = O then x.2.1 i else 0,
                     fun t l => if R.panel a = O ∧ l ∈ R.garblers a then x.2.2 t l else 0)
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
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun t => funext fun l => ?_)) <;>
      simp only [Label.gather, entry, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_ite_eq, mem_filter,
        mem_univ, true_and, ite_and]
  | list l =>
    simp only [Label.gather, entry]
    rw [sum_eq_single_of_mem l.signers (mem_filter.2 ⟨mem_univ _, hj⟩) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
  | step v =>
    simp only [entry]
    rw [sum_eq_single_of_mem v.list.signers (mem_filter.2 ⟨mem_univ _, hj⟩) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
theorem entry_entry (O O' : Finset p.Party) (l : Label p) (x : l.Msg R) : entry O l (entry O' l x) = if O = O' then entry O l x else 0 := by
  cases l with
  | commit a => refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun t => funext fun l => ?_)) <;>
      simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> simp_all
  | list l => simp only [entry]; split_ifs <;> simp_all
  | step v => simp only [entry]; split_ifs <;> first | exact keep_keep v x | simp_all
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
  | .commit _ => J.Bits
  | .list l => #l.signers = p.T ∧ J.values.toss l.coin = R.enc J.coin
  | .step v => #v.list.signers = p.T ∧ J.values.toss v.list.coin = R.enc J.coin

theorem sum_commit (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (s : Secrets R) (a : Name) (bits : J.Bits) (O : Finset p.Party) :
    entry O (.commit a) (∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) s i (.commit a) O +
      ∑ i ∈ O ∩ C, term C' J.setting J.values 0 s i (.commit a) O) = entry O (.commit a) (J.total C C' s (.commit a)) := by
  have split {A : Type} [AddCommMonoid A] (g : p.Party → A) : ∑ i ∈ O \ C, g i + ∑ i ∈ O ∩ C, g i = ∑ i ∈ O, g i := by
    rw [add_comm, sum_inter_add_sum_sdiff]
  have μ (hO : p.f < #O) (i) : ∑ j ∈ O, R.ptsQ.weight 0 O j * (J.setting.named (.attempt a)).atZero C' (J.values.μ a) j i = J.values.μ a i :=
    (Points.shares_fill hR.zero.2.1 Set.univ C' _ _).interpolate (Set.subset_univ _) (by omega)
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun t => funext fun g => ?_)) <;>
    simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs with h
  · have := μ (by rw [← h, (hp.panels a).1]; omega) i
    simp only [term, Job.total, Job.sums, h, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, modq,
      Prod.fst_zero, Pi.zero_apply, Int.cast_zero, sum_const_zero]
    rw [← this, ← split]; ring
  · rfl
  · have hO : p.f < #O := by rw [← h, (hp.panels a).2]; omega
    have : ∑ j ∈ O, R.ptsQ.weight 0 O j * J.setting.A.app ((J.setting.named (.attempt a)).atZero C' (J.values.μ a) j) i =
        J.setting.A.app (J.values.μ a) i := by
      have e : J.values.μ a = ∑ j ∈ O, R.ptsQ.weight 0 O j • (J.setting.named (.attempt a)).atZero C' (J.values.μ a) j :=
        funext fun k => by rw [Finset.sum_apply]; exact (μ hO k).symm
      conv_rhs => rw [e, app_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [app_smul]; rfl
    simp only [term, Job.total, Job.sums, h, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
      sum_add_distrib, modq, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, sum_const_zero]
    rw [← this, ← split]; ring
  · rfl
  · have big : 2 * #C' < #O := by have := (hR.roles a).2.2; rw [← h.1]; omega
    have k (x y) := Points.shares_fill (π := R.ptsK) (hR.slots (J.setting.named (.attempt a)).slot).1 Set.univ C' x y
    simp only [term, Job.total, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    refine (split _).trans (((((k _ _).mono (by omega)).add ((k _ _).mul_two (k _ _))).interpolate (Set.subset_univ _) big).trans ?_)
    rcases bits a t with e | e <;> simp [e, Named.seedAt]
  · rfl

theorem sum_step (hR : R.Ok ε) (hf : #C' = p.f) (s : Secrets R) (v : View p) (h : Ready J (.step v)) (y : p.Party → Pair) :
    keep v (∑ i ∈ v.list.signers, term C' J.setting J.values (y i) s i (.step v) v.list.signers) = keep v (J.total C C' s (.step v)) := by
  obtain ⟨hT, toss⟩ := h
  have big : 2 * #C' < #v.list.signers := by have := hR.majority; omega
  have k (x y) : R.ptsK.Shares 0 Set.univ #C' (R.ptsK.fill 0 C' x y) x := Points.shares_fill hR.zero.1 _ _ _ _
  have l (n x y) : (R.pts n).Shares 0 Set.univ #C' ((R.pts n).fill 0 C' x y) x := Points.shares_fill (hR.zero.2.2 n) _ _ _ _
  have two : #C' ≤ 2 * #C' := by omega
  refine congrArg _ (Prod.ext (funext fun g => ?_) (funext fun i => Prod.ext (funext fun n => ?_) (funext fun g => funext fun n => funext fun e => ?_)))
  · simp only [term, Prod.fst_sum, Finset.sum_apply, Job.total, Notes.total]
    refine (((((k _ _).mono two).add ((k _ _).mul_two ((k _ _).sub_const _))).add
      ((k _ _).mul_two ((k _ _).sub_const _))).interpolate (Set.subset_univ _) big).trans ?_
    simp [Job.notes, toss]
  · simp only [term, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Job.total]
    exact (shares_masked hR _ _ _ _ _ n).interpolate (Set.subset_univ _) (by omega)
  · simp only [term, Prod.snd_sum, Finset.sum_apply, Job.total]
    exact (((l n _ _).mono two).add ((shares_masked hR _ _ _ _ _ n).mul_two (l n _ _))).interpolate (Set.subset_univ _) big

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
  | commit a => exact sum_commit J hp hR hf s a h O
  | list l =>
    simp only [entry]
    split_ifs with c
    · subst c
      have big : #C' < #l.signers := by have := hR.majority; have := h.1; omega
      have k (x y) := (Points.shares_fill (π := R.ptsK) hR.zero.1 Set.univ C' x y).interpolate (Set.subset_univ _) big
      refine congrArg _ ((split fun i => term C' J.setting J.values 0 s i (.list l) l.signers).trans (Prod.ext ?_ ?_)) <;>
        simp [term, Prod.fst_sum, Prod.snd_sum, k, Job.total, h.2]
    · rfl
  | step v =>
    simp only [entry]
    split_ifs with c
    · subst c
      exact (congrArg _ (split fun i => term C' J.setting J.values 0 s i (.step v) v.list.signers)).trans (sum_step J hR hf s v h fun _ => 0)
    · rfl

end MoulinTables.Two.Wire.Sums
