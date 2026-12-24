import MoulinCores.Proof.Wire.Locks.Tools
import MoulinCores.Proof.Wire.Sums

/-! # Facts on keys, terms, wires and uniform draws -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-! ## The keeper apart -/
theorem apart_not_mem (F : Fine (R := R) C C' ε) (c : p.Crew) : R.keeper c (apart (R := R) C' c) ∉ C' := by
  have : ∃ n, R.keeper c n ∉ C' := by
    by_contra h
    push Not at h
    have := card_le_card_of_injOn (s := (univ : Finset (Fin (p.f + 1)))) (t := C') (R.keeper c) (fun n _ => h n)
      (R.keeper c).injective.injOn
    simp [F.card] at this
  rw [apart, dif_pos this]; exact this.choose_spec
theorem lone_mem (F : Fine (R := R) C C' ε) (J : Job R) : lone C' J ∈ crowd C J :=
  mem_sdiff.2 ⟨F.rings.keepers _ _, fun h => apart_not_mem F _ (F.sub h)⟩
theorem keys_merge (F : Fine (R := R) C C' ε) (c : p.Crew) (s : R.Secrets) (k β : Four R) (m : R.Marks) :
    R.keys C' c (merge (apart (R := R) C' c) s k β) m (apart (R := R) C' c) = k := funext fun t => by
  simp [Rings.keys, apart_not_mem F c, merge]
theorem keys_merge_ne {n n' : Fin (p.f + 1)} (h : n ≠ n') (c : p.Crew) (s : R.Secrets) (k β : Four R) (m : R.Marks) :
    R.keys C' c (merge n' s k β) m n = R.keys C' c s m n := funext fun t => by simp [Rings.keys, merge, update_of_ne h]
theorem merge_self (n : Fin (p.f + 1)) (s : R.Secrets) (k β : Four R) (t : Tested) : merge n s k β t n = (k t, β t) := update_self ..
theorem merge_ne {n n' : Fin (p.f + 1)} (h : n ≠ n') (s : R.Secrets) (k β : Four R) (t : Tested) : merge n' s k β t n = s t n :=
  update_of_ne h ..
/-- The wrap and lock of another keeper do not read the secrets of the keeper apart. -/
theorem cover_merge {Q : Type} {A : Q → Type} (J : Job R) (s : R.Secrets) (k β : Four R) {j : p.Party} (h : j ≠ lone C' J) (l : Label)
    (m : l.Msg R) : cover (A := A) C' J.setting (merge (apart (R := R) C' J.setting.crew) s k β) j l m = cover C' J.setting s j l m := by
  cases l with
  | release a v =>
    simp only [cover]
    split_ifs with e
    · rw [keys_merge_ne fun c => h (by rw [lone, ← c, e.choose_spec])]
    · rfl
  | _ => rfl
/-- The cover of the keeper apart. -/
theorem cover_lone {Q : Type} {A : Q → Type} (J : Job R) (s : R.Secrets) (a : Name) (v : View) (m : Last R) :
    let k := R.keys C' J.setting.crew s J.setting.marks (apart (R := R) C' J.setting.crew)
    cover (A := A) C' J.setting s (lone C' J) (.release a v) m = (do
      let w : Fin (p.f + 1) → R.Λ .pass ← look (.hash (wrapAt a v (lone C' J) k))
      let y : Vec 5 Fq ← look (.hash (.lock a v (lone C' J) k))
      pure (put m (hid m + (w, y)))) := by
  have e : ∃ n, R.keeper J.setting.crew n = lone C' J := ⟨_, rfl⟩
  have : e.choose = apart (R := R) C' J.setting.crew := (R.keeper _).injective e.choose_spec
  simp only [cover, dif_pos e]; rw [this]; rfl

/-! ## The parts of a message -/
@[simp] theorem hid_put (m : Last R) (h : Hid R) : hid (put m h) = h := by simp [hid, put]
@[simp] theorem put_hid (m : Last R) : put m (hid m) = m := by simp [hid, put]
@[simp] theorem put_put (m : Last R) (h h' : Hid R) : put (put m h) h' = put m h' := by simp [put]
theorem put_ne (m : Last R) (h : Hid R) {t : Tested} (ht : t ≠ .pass) : (put m h).1 t = m.1 t := update_of_ne ht ..
theorem put_congr {m m' : Last R} (e : ∀ t ≠ Tested.pass, m.1 t = m'.1 t) (h : Hid R) : put m h = put m' h := by
  refine Prod.ext (funext fun t => ?_) rfl
  by_cases c : t = .pass
  · subst c; simp [put]
  · rw [put_ne _ _ c, put_ne _ _ c, e t c]
theorem hid_add (m m' : Last R) : hid (m + m') = hid m + hid m' := rfl
theorem hid_sub (m m' : Last R) : hid (m - m') = hid m - hid m' := rfl
theorem hid_sum {ι : Type} (s : Finset ι) (m : ι → Last R) : hid (∑ i ∈ s, m i) = ∑ i ∈ s, hid (m i) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ h ih => rw [sum_insert h, sum_insert h, hid_add, ih]
theorem hide_eq (a : Name) (v : View) (m u : Last R) : Label.hide (.release a v) m u = put m (hid u) := rfl

/-! ## Uniform draws -/
/-- A draw that a family of bijections keeps uniform. -/
theorem unif_pair {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (f : α → β → γ)
    (g : γ → β → α × β) (e : Bijective fun x : γ × β => g x.1 x.2) (h : ∀ c b, f (g c b).1 (g c b).2 = c) :
    (unif α).bind (fun a => (unif β).map (f a)) = unif γ := ext_mean fun φ => by
  have := mean_unif_congr (Equiv.ofBijective _ e) fun x : α × β => φ (f x.1 x.2)
  simp only [Equiv.ofBijective_apply, h, mean_unif_prod, mean_const] at this
  simp only [mean_bind, mean_map, this]
/-- The last values of a uniform message may be drawn afresh. -/
theorem unif_put : (unif (Last R)).bind (fun m => (unif (Hid R)).map (put m)) = unif (Last R) :=
  unif_pair put (fun c b => (put c b, hid c)) (Involutive.bijective fun x => by simp) fun c b => by simp
theorem unif_hid : (unif (Last R)).map hid = unif (Hid R) := by
  rw [← unif_put, PMF.map_bind]
  simp only [PMF.map_comp, comp_def, hid_put]
  exact (PMF.bind_const _ _).trans (PMF.map_id _)
/-- The secrets of one keeper may be drawn afresh. -/
theorem unif_merge (n : Fin (p.f + 1)) :
    (unif (Four R)).bind (fun k => (unif (Four R)).bind fun β => (unif R.Secrets).map fun s => merge n s k β) = unif R.Secrets := by
  have := unif_pair (α := R.Secrets) (β := Four R × Four R) (fun s x => merge n s x.1 x.2)
    (fun c b => (merge n c b.1 b.2, fun t => (c t n).1, fun t => (c t n).2))
    (Involutive.bijective fun x => by refine Prod.ext (funext fun t => ?_) ?_ <;> simp [merge]) fun c b => by funext t; simp [merge]
  refine Eq.trans (ext_mean fun φ => ?_) this
  simp only [mean_bind, mean_map, mean_unif_prod]
  rw [mean_comm (unif R.Secrets)]
  exact congrArg _ (funext fun k => (mean_comm ..))

/-! ## Terms and wires -/
/-- The terms of corrupt signers read no secret. -/
theorem theirs_congr (F : Fine (R := R) C C' ε) (J : Job R) (s s' : R.Secrets) (χ : R.Weights) (a : Name) (v : View) :
    theirs C C' J (s, χ) a v = theirs C C' J (s', χ) a v :=
  sum_congr rfl fun _ hi => Sums.term_mem F.rings.slots (F.sub (mem_inter.1 hi).2) ..
theorem wire_pass (J : Job R) (χ : R.Weights) (v : View) : wiresOf J χ v .pass = if (J.verdict C v).isSome then 0 else 1 := by
  show (1 : R.Λ .pass) - J.values.passes v.mask = _
  simp only [Rings.Outputs.passes, Job.values, Job.verdict, sum_ite_eq', mem_filter, mem_univ, true_and]
  split_ifs <;> simp_all
theorem wire_mask (J : Job R) (χ : R.Weights) (v : View) : wiresOf J χ v .mask = R.upMask (J.masked v.chal - v.mask) := by
  show J.values.masked v.chal - R.upMask v.mask * 1 = _
  rw [Sums.values_masked, mul_one, map_sub]
theorem one_top (e) : (1 : R.Values).top e = 1 := rfl
theorem one_point (e) : (1 : R.Values).point e = 1 := rfl
theorem one_mask : (1 : R.Values).mask = 1 := rfl
theorem wire_low (J : Job R) (χ : R.Weights) (v : View) :
    wiresOf J χ v .low = ∑ i, R.weighLow χ i * R.upLow ((J.low v.chal - v.low) i) := by
  simp only [wiresOf, Rings.wires, Sums.values_low, one_point, mul_one, Pi.sub_apply, map_sub]
theorem wire_top (J : Job R) (χ : R.Weights) (v : View) : wiresOf J χ v .top = ∑ e, R.weighTop χ e *
    (R.upTop (R.digitsOf J.fixed.lead J.fixed.arc e) - R.upTop (R.digitsOf J.fixed.lead v.top e)) := by
  simp only [wiresOf, Rings.wires, one_top, mul_one, Job.values]
/-- On a true view the first three wires are zero. -/
theorem wires_true {J : Job R} {v : View} (h : J.True v) (χ : R.Weights) {t : Tested} (ht : t ≠ .pass) : wiresOf J χ v t = 0 := by
  cases t with
  | top => simp [wire_top, h.1]
  | low => simp [wire_low, h.2.1]
  | mask => simp [wire_mask, h.2.2]
  | pass => exact absurd rfl ht
theorem total_fst (J : Job R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) (t : Tested) (n : Fin (p.f + 1)) :
    (J.total C C' sχ (.release a v)).1 t n = R.keys C' J.setting.crew sχ.1 J.setting.marks n t + (sχ.1 t n).2 * wiresOf J sχ.2 v t := rfl
/-- The translator's sums for the first three wires, on the true values. -/
theorem notes_total (J : Job R) (hl : J.setting.lead = J.fixed.lead) (M : Notes R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View)
    {t : Tested} (ht : t ≠ .pass) :
    ((J.notes M (.release a v)).total C' J.setting sχ (.release a v)).1 t = (J.total C C' sχ (.release a v)).1 t := by
  funext n
  rw [total_fst]
  suffices h : R.wires sχ.2 J.setting.lead v ((J.notes M (.release a v)).opened J.setting.lead a) 1 t = wiresOf J sχ.2 v t by
    rw [← h]; rfl
  cases t with
  | top => rw [wire_top, hl]; simp only [Rings.wires, one_top, mul_one, Job.notes, Notes.opened, update_self]
  | low =>
    rw [wire_low]
    have : scale (n := 6) v.chal (0 : Place → R.Λ .low) = 0 := scale_zero _
    have e : ((J.notes M (.release a v)).opened J.setting.lead a).s₂ = 0 := rfl
    simp only [Rings.wires, one_point, Rings.Outputs.low, e, this, mul_zero, sub_zero, Pi.sub_apply, map_sub, mul_one]
    simp only [Notes.opened, Job.notes, update_self, Pi.zero_apply, sub_zero]
  | mask =>
    rw [wire_mask]
    have e : ((J.notes M (.release a v)).opened J.setting.lead a).product = 0 := rfl
    have e' : ((J.notes M (.release a v)).opened J.setting.lead a).gamma = 0 := rfl
    simp only [Rings.wires, one_mask, Rings.Outputs.masked, e, e', map_sub, mul_one, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
    simp only [Notes.opened, Job.notes, update_self]
  | pass => exact absurd rfl ht
theorem notes_total_plain (J : Job R) (hl : J.setting.lead = J.fixed.lead) (M : Notes R) (sχ sχ' : R.Secrets × R.Weights) (l : Label)
    (h : ∀ a v, l ≠ .release a v) : (J.notes M l).total C' J.setting sχ l = J.total C C' sχ' l := by
  cases l with
  | top a _ => simp [Job.notes, Notes.total, Job.total, hl]
  | stage a _ v => simp [Job.notes, Notes.total, Job.total]
  | release a v => exact absurd rfl (h a v)
/-- A uniform element meets a given one with chance at most `ε`. -/
theorem unif_le (F : Fine (R := R) C C' ε) (t : Tested) (y : R.Λ t) : mean (unif (R.Λ t)) (fun b => ind (b = y)) ≤ .ofReal ε := by
  simpa using F.rings.large t 1 y (F.rings.one t)

end MoulinCores.Wire.Locks
