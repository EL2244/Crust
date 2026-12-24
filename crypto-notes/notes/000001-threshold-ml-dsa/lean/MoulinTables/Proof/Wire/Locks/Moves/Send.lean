import MoulinTables.Proof.Wire.Locks.Moves.Apart

/-! # A message on both boards -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds coupled_left coupled_right)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B B' : Board R} {K K' : Cells R}
  {I : View p → Option (Inner R)} {S : Side R} {v : View p} {s : Secrets R} {j : p.Party} {J : Job R}

def padM (C C' : Finset p.Party) (J : Job R) (M : Notes R) (s : Secrets R) (j : p.Party) (l : Label p) (u : l.Msg R) : l.Msg R :=
  l.gather j fun O => if (O \ C).erase j ⊆ M.who l then
    J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
theorem padSend_eq (l : Label p) (M : Notes R) : padSend C C' j l J M =
    (do let s ← secretsO l; let u ← sample (uniform l); padTail C C' J M s j l (padM C C' J M s j l u)) := rfl
/-- What the last sender has to add. -/
def owed (C C' : Finset p.Party) (J : Job R) (M : Notes R) (s : Secrets R) (j : p.Party) (v : View p) : Terms R :=
  J.total C C' s (.step v) - theirs C C' J s v - ∑ i ∈ (v.list.signers \ C).erase j, M.sent (.step v) i
theorem padM_last {M : Notes R} (c : (v.list.signers \ C).erase j ⊆ M.who (.step v)) (u) :
    padM C C' J M s j (.step v) u = terms v (owed C C' J M s j v) (bodyOf (owed C C' J M s j v)) := by
  simp only [padM, Label.gather, if_pos c]; rfl
theorem padM_open {M : Notes R} (c : ¬ (v.list.signers \ C).erase j ⊆ M.who (.step v)) (u : Terms R) :
    padM C C' J M s j (.step v) u = terms v u (bodyOf u) := by simp only [padM, Label.gather, if_neg c]; rfl
theorem plainM_open {M : Notes R} (c : ¬ (v.list.signers \ C).erase j ⊆ M.who (.step v)) (u : Terms R) :
    plainM C C' J.setting (J.notes C M (.step v)) s j (.step v) u = terms v u (bodyOf u) := by
  simp only [plainM, Label.gather, who_notes, if_neg c]; rfl
theorem Tied.plainM_last (h : Tied C C' B B' S.opened K K' I) (f : Formed v J) (c : (v.list.signers \ C).erase j ⊆ B.who (.step v)) (u : Terms R) :
    plainM C C' J.setting (J.notes C B'.toNotes (.step v)) s j (.step v) u = terms v (owed C C' J B.toNotes s j v) (bodyOf u) := by
  have mk (M : Notes R) {i : ℕ} (hi : i < v.list.positions.length) := Sums.notes_mask (C := C) J M f.nodup hi
  have cl (l) : (B'.sent (.step v) l).1 = (B.sent (.step v) l).1 ∧ (B'.sent (.step v) l).2.1 = (B.sent (.step v) l).2.1 ∧
      (B'.sent (.step v) l).2.2.1 = (B.sent (.step v) l).2.2.1 := by obtain ⟨x, e⟩ := h.clear v l; rw [e]; exact ⟨rfl, rfl, rfl⟩
  simp only [plainM, Label.gather, who_notes, notes_sent, h.who, if_pos c, Label.hide, terms, Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, owed,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, cl, theirs]
  refine Prod.ext (by simp only [Job.total, Notes.total, Job.notes, update_self]) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun g => ?_) rfl))
  · dsimp only
    split_ifs with r
    swap; · rfl
    simp only [Pi.sub_apply, Job.total, Notes.total, mk _ (r.2.trans_le f.fits)]
  · dsimp only
    split_ifs with r
    swap; · rfl
    simp only [Pi.sub_apply, Job.total, Notes.total]
    congr 3
    refine sum_congr rfl fun i hi => ?_
    have := (mem_filter.1 hi).2.2.trans_le ((done_le_total v).trans f.fits)
    rw [mk _ this, mk _ this]
theorem sum_last {M : Notes R} (hj : j ∈ v.list.signers \ C) {i : Fin 16} {k} (r : Released v i) (hk : k ∈ v.list.signers) :
    bodyOf (J.total C C' s (.step v) - theirs C C' J s v - ∑ l ∈ v.list.signers \ C,
      update (M.sent (.step v)) j (terms v (owed C C' J M s j v) (bodyOf (owed C C' J M s j v))) l) i k = 0 := by
  rw [← add_sum_erase _ _ hj, update_self, sum_congr rfl fun l hl => update_of_ne (mem_erase.1 hl).1 _ _, body_sub, body_add, body_terms _ _ r hk]
  simp only [owed, body_sub]; ring
theorem mean_body (g : Inner R → ℝ≥0∞) : mean (unif (Terms R)) (fun u => g (bodyOf u)) = mean (unif (Inner R)) g := by
  simp only [mean_unif_prod, bodyOf, mean_const]
theorem mean_terms (g : Terms R → ℝ≥0∞) : mean (unif (Terms R)) (fun u => g (terms v u (bodyOf u))) =
    mean (unif (Terms R)) fun c => mean (unif (Inner R)) fun x => g (terms v c x) := by
  simp only [mean_unif_prod, bodyOf, terms, mean_const]

abbrev Sent (C C' : Finset p.Party) (B B' : Board R) (j : p.Party) (l : Label p) (J : Job R)
    (r : ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) × St R) (r' : (((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) × St R) × (View p → Option (Inner R))) : Prop :=
  Ends C C' B B' j l J r'.2 r r'.1
theorem lift_ends {l : Label p} {μ μ'} {I₂} (c : Coupled (Ends C C' B B' j l J I₂) 1 0 μ μ') :
    Coupled (Sent C C' B B' j l J) 1 0 μ (lawWith (ro innerLaw) (sample μ' : ICode R _) I₂) := by
  rw [lawWith_sample]
  exact fun φ φ' h1 hφ => by simpa only [mean_map] using c φ (fun r => φ' (r, I₂)) h1 fun r r' e => hφ r (r', I₂) e

theorem Tied.terms_step (F : Fine (R := R) C C' ε) (h : Tied C C' B B' S.opened K K' I) (a : B.Allows C (.send j (.step v) J)) (hs : Has K v s) :
    Coupled (Sent C C' B B' j (.step v) J) 1 0
      ((unif (Terms R)).bind fun u => lawWith (host C') (padTail C C' J B.toNotes s j (.step v) (padM C C' J B.toNotes s j (.step v) u)) (S, K))
      ((unif (Terms R)).bind fun u => lawWith (ro innerLaw) (adjust C C' true J B'.toNotes s j (.step v) u >>= fun u => sample (lawWith (host C')
        (tail C C' J (J.notes C B'.toNotes (.step v)) s j (.step v) (plainM C C' J.setting (J.notes C B'.toNotes (.step v)) s j (.step v) u)) (S, K'))) I) := by
  obtain ⟨fm, hj⟩ := h.inv.formed a
  by_cases c : (v.list.signers \ C).erase j ⊆ B.who (.step v)
  · have c' : (v.list.signers \ C).erase j ⊆ B'.who (.step v) := h.who ▸ c
    have full := subset_insert_iff.2 c
    simp only [padM_last c, h.plainM_last fm c, adjust, if_pos c']
    by_cases ap : Apart C' v.list.signers j
    · simp only [if_pos ap, pure_bind, PMF.bind_const]
      have := h.apart F a hs ap (owed C C' J B.toNotes s j v) _ (I₂ := I) (fun _ _ => rfl) (fun n => absurd full n) fun _ i k r hk => sum_last hj r hk
      intro φ φ' h1 hφ
      have := this φ (fun r => φ' (r, I)) h1 fun r r' e => hφ r (r', I) e
      simp only [mean_bind, lawWith_sample, mean_map] at this ⊢
      rwa [mean_body fun y => mean (lawWith (host C') (tail C C' J (J.notes C B'.toNotes (.step v)) s j (.step v)
        (terms v (owed C C' J B.toNotes s j v) y)) (S, K')) fun r => φ' (r, I)]
    obtain ⟨g, e⟩ := exists_apart F.card (S := v.list.signers) (by have := F.rings.majority; have := fm.card; omega)
    have ag : Apart C' v.list.signers g := (mem_filter.1 (e ▸ mem_singleton_self g : g ∈ {g ∈ v.list.signers | Apart C' v.list.signers g})).2
    have gm : g ∈ (v.list.signers \ C).erase j := mem_erase.2 ⟨fun e => ap (e ▸ ag), (Apart.honest F ag).1⟩
    obtain ⟨ι, hι, eι⟩ := (h.inner v g ag).2 (c gm) fun n => a.2.1 (n hj)
    refine coupled_binds _ fun u _ => ?_
    rw [if_neg ap, bind_map_left, lawWith_call_seq, ro_some _ hι, PMF.pure_bind]
    have em : terms v (owed C C' J B.toNotes s j v) (target C C' J B'.toNotes s j v - ι) =
        terms v (owed C C' J B.toNotes s j v) (bodyOf (owed C C' J B.toNotes s j v)) := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun k => if_congr Iff.rfl rfl rfl |>.trans ?_)))
      show (if _ then _ else _) = if _ then _ else _
      split_ifs with r
      swap; · rfl
      have e₁ : {i ∈ (v.list.signers \ C).erase j | ¬ Apart C' v.list.signers i} = ((v.list.signers \ C).erase j).erase g := by
        ext l
        rw [mem_filter, mem_erase (a := l) (b := g), and_comm]
        exact and_congr_left fun _ => not_congr ⟨(Apart.unique · ag), fun e => e ▸ ag⟩
      have e₂ : ∑ l ∈ ((v.list.signers \ C).erase j).erase g, B'.sent (.step v) l = ∑ l ∈ ((v.list.signers \ C).erase j).erase g, B.sent (.step v) l :=
        sum_congr rfl fun l hl => h.sent _ l fun _ e => by cases e; exact fun n => (mem_erase.1 hl).1 (Apart.unique n ag)
      show bodyOf (J.total C C' s (.step v) - theirs C C' J s v - ∑ i ∈ (v.list.signers \ C).erase j with ¬ Apart C' v.list.signers i,
        B'.sent (.step v) i) i k - ι i k = bodyOf (owed C C' J B.toNotes s j v) i k
      rw [e₁, e₂, owed, ← add_sum_erase _ _ gm, ← eι i k r.1 r.2]
      simp only [body_sub, body_add]; ring
    exact lift_ends (em ▸ h.tails F a hs ap _ (fun _ _ => rfl) (fun _ => rfl) fun _ i k r hk => em ▸ sum_last hj r hk)
  have c' : ¬ (v.list.signers \ C).erase j ⊆ B'.who (.step v) := h.who ▸ c
  have full : ¬ v.list.signers \ C ⊆ insert j (B.who (.step v)) := fun n => c (subset_insert_iff.1 n)
  simp only [padM_open c, plainM_open c', adjust, if_neg c', true_and]
  by_cases ap : Apart C' v.list.signers j
  swap
  · simp only [if_neg ap, pure_bind]
    exact coupled_binds _ fun u _ => lift_ends (h.tails F a hs ap _ (fun _ _ => rfl) (fun _ => rfl) fun n => absurd n full)
  simp only [if_pos ap, bind_assoc, pure_bind, lawWith_call_seq, ro_none _ ((h.inner v j ap).1 a.2.1), PMF.bind_map, comp_def]
  intro φ φ' h1 hφ
  simp only [mean_bind, lawWith_sample, mean_map, one_mul, add_zero]
  rw [mean_terms fun m => mean (lawWith (host C') (padTail C C' J B.toNotes s j (.step v) m) (S, K)) φ,
    mean_terms fun m => mean (unif (Inner R)) fun ι => mean (lawWith (host C') (tail C C' J (J.notes C B'.toNotes (.step v)) s j (.step v) m) (S, K'))
      fun r => φ' (r, update I v (some ι))]
  refine mean_mono _ fun u _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun X _ => ?_
  simpa only [mean_bind, one_mul, add_zero] using h.apart F a hs ap u X (I₂ := update I v (some X)) (fun _ n => update_of_ne n ..)
    (fun _ => update_self ..) (fun n => absurd n full) φ (fun r => φ' (r, update I v (some X))) h1 fun r r' e => hφ r (r', _) e

end MoulinTables.Wire.Locks
