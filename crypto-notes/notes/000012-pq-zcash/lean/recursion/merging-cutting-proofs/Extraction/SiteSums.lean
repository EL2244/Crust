import MainLines.Sites
/-! Sums over sites, candidates, and the bounds at one site. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
theorem pay_nonneg {Ω : Type} {cost : Ω → ℝ} (c0 : ∀ a, 0 ≤ cost a) (l : List Ω) (J : Finset ℕ) : 0 ≤ pay cost l J :=
  sum_nonneg fun _ _ => elim_nonneg _ c0
theorem le_pay {Ω : Type} {cost : Ω → ℝ} (c0 : ∀ a, 0 ≤ cost a) (l : List Ω) :
    (l.length : ℝ) ≤ pay (fun b => 1 + cost b) l (range l.length) := by
  refine le_trans (by simp) (sum_le_sum (f := fun _ => (1 : ℝ)) fun j hj => ?_)
  rw [List.getElem?_eq_getElem (mem_range.mp hj)]; exact le_add_of_nonneg_right (c0 _)
section
variable {Ω V : Type} (val : Ω → Option V) (pos : Ω → Finset ℕ)
theorem listed_eq {u u' : V} {l : List Ω} (h : u ∈ lst val 1 ∅ l) (h' : u' ∈ lst val 1 ∅ l) : u = u' :=
  card_le_one.mp (lst_card val 1 l) _ h _ h'
theorem listed_mono {u : V} {K : ℕ} {l l' : List Ω} (p : l <+: l') (h : u ∈ lst val K ∅ l) : u ∈ lst val K ∅ l' := by
  obtain ⟨x, rfl⟩ := p; rw [lst_append]; exact sub_lst _ _ _ _ h
def NewP (p : ℕ) (pre : List Ω) (b : Ω) : Prop :=
  ∃ u, val b = some u ∧ u ∈ lst val 1 ∅ pre ∧ p ∈ pos b ∧ p ∉ opened val pos u pre
theorem newP_count (p : ℕ) (l : List Ω) : #{j ∈ range l.length | NewAt (NewP val pos p) l j} ≤ 1 := by
  have key : ∀ i j, i < j → NewAt (NewP val pos p) l i → ¬ NewAt (NewP val pos p) l j := by
    rintro i j h ⟨b, hb, u, h1, h2, h3, -⟩ ⟨b', -, u', -, h2', -, h4⟩
    obtain rfl := listed_eq val (listed_mono val (List.take_prefix_take_left h.le) h2) h2'
    exact h4 ((mem_opened _ _ _ _ _).mpr ⟨b, List.mem_of_getElem? (by rw [List.getElem?_take, if_pos h, hb]), h1, h3⟩)
  refine card_le_one.mpr fun i hi j hj => ?_
  rcases lt_trichotomy i j with h | h | h
  exacts [absurd (mem_filter.mp hj).2 (key i j h (mem_filter.mp hi).2), h,
    absurd (mem_filter.mp hi).2 (key j i h (mem_filter.mp hj).2)]
variable [Fintype Ω] (μ : Law Ω) (cost : Ω → ℝ) (c0 : ∀ a, 0 ≤ cost a) (n : ℕ)
include c0
theorem filter_pay : μ.E (fun H => μ.Ex n fun l => (val H).elim 0 fun u => pay cost l (range (fReads val 1 u ∅ l))) ≤
    μ.E cost := by
  refine le_trans (le_of_eq (μ.E_congr fun H => congrArg _ (funext fun l => ?_))) ((exchange_cost μ (New val 1 fun _ => {0})
    (1 * 1) n (new_count val 1 (fun _ => {0}) 1 (by simp)) cost c0
    (fun H l => (val H).elim ∅ fun u => range (fReads val 1 u ∅ l)) fun H l j hj => ?_).trans_eq (by simp))
  · cases val H <;> simp [pay]
  · cases hv : val H with
    | none => simp [hv] at hj
    | some u => exact new_of_lt_fReads val 1 _ u H hv (singleton_nonempty _) l j (by simpa [hv] using hj)
/-- Open on probes that name a wanted position: each position is first covered once, each probe names at most t. -/
theorem wanted_pay (ℓ t : ℕ) (hpos : ∀ a, pos a ⊆ range ℓ) (ht : ∀ a, #(pos a) ≤ t) :
    μ.E (fun H => μ.Ex n fun l => (val H).elim 0 fun u => pay cost l {j ∈ Ico (fReads val 1 u ∅ l)
      (eReads val 1 pos u (pos H) l) | ∃ b, l[j]? = some b ∧ ∃ p ∈ pos b, p ∈ pos H ∧ p ∉ opened val pos u (l.take j)}) ≤
    t * μ.E cost := by
  have c1 := fun p b => mul_nonneg (ind_nonneg (p ∈ pos b)) (c0 b)
  refine (μ.E_mono fun H => μ.Ex_mono n (g := fun l => ∑ p ∈ range ℓ, pay (fun b => ind (p ∈ pos b) * cost b) l
    {j ∈ range l.length | NewP val pos p (l.take j) H}) fun l _ => ?_).trans ?_
  · cases hv : val H with
    | none => exact sum_nonneg fun p _ => pay_nonneg (c1 p) _ _
    | some u =>
      simp only [Option.elim_some, pay, sum_filter (s := range l.length)]
      rw [sum_comm]
      have nn : ∀ j, ∀ p ∈ range ℓ, 0 ≤ if NewP val pos p (l.take j) H then l[j]?.elim 0 fun b => ind (p ∈ pos b) * cost b
          else 0 := fun j p _ => by split_ifs; exacts [elim_nonneg _ (c1 p), le_rfl]
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        fun j _ _ => sum_nonneg (nn j))
      all_goals obtain ⟨h1, b, hb, p, h2, h3, h4⟩ := mem_filter.mp hj
      · have ps : filt val 1 u ∅ l = .pass := by
          by_contra c; rw [eReads, if_neg c] at h1; simp at h1
        refine le_trans (le_of_eq ?_) (single_le_sum (nn j) (hpos b h2))
        rw [if_pos ⟨u, hv, pass_take val 1 u l ∅ j ps (mem_Ico.mp h1).1, h3, h4⟩, hb]; simp [ind_pos h2]
      · exact mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1
  simp only [Law.Ex_sum, Law.E_sum]
  refine (sum_le_sum fun p _ => exchange_cost μ (NewP val pos p) 1 n (newP_count val pos p) _ (c1 p) _
    fun H l j hj => ⟨mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩).trans ?_
  simp only [Nat.cast_one, one_mul, ← Law.E_sum, ← Law.E_mul, ← sum_mul]
  refine μ.E_mono fun b => mul_le_mul_of_nonneg_right ?_ (c0 b)
  rw [sum_ind]; exact Nat.cast_le.mpr ((card_le_card fun p hp => (mem_filter.mp hp).2).trans (ht b))
end

namespace CompiledLine.Main
open Car Sys Space
variable {S : Sys} (M : Main S)
theorem draw_cond (s : M.Fork) (f : M.Run → ℝ) :
    M.law.E (fun H => ind (M.On s H) * f H) = M.reach s * (M.draw s).E f := by
  have := M.t.lift_draw S.oracle fun s' H => ind (s' = s) * f H
  rw [sum_eq_single s (fun s' _ h => by simp [ind_neg h, Law.E_const]) (by simp), ind_pos rfl] at this
  simp only [one_mul] at this
  rw [← this]; refine Law.E_congr _ fun H => ?_
  rw [← List.sum_toFinset _ (List.Nodup.of_map _ (List.Nodup.of_map _ (M.fresh H))), ← sum_mul]
  refine congrArg (· * f H) ?_
  by_cases h : M.On s H
  · obtain ⟨a, ha⟩ := h
    rw [ind_pos ⟨a, ha⟩, sum_eq_single (s, a) (fun e he ne => ind_neg fun e' => ne (uniq (List.mem_toFinset.mp he) ha
      (by rw [e']))) (fun h => absurd (List.mem_toFinset.mpr ha) h), ind_pos rfl]
  · rw [ind_neg h, sum_eq_zero fun e he => ind_neg fun e' => h ⟨e.2, e' ▸ List.mem_toFinset.mp he⟩]
abbrev G := M.Site → M.X → M.Tapes → ℝ
/-- Mean of a sum over needed items, and over the sites they occupy. -/
noncomputable def SI (n : ℕ) (g : M.X → M.Tapes → S.Item → ℝ) : ℝ := M.space.Mean n fun ω tp => ∑ a ∈ M.Need ω.1, g ω tp a
noncomputable def SS (n : ℕ) (wt : Wt S) (g : M.G) : ℝ :=
  M.SI n fun ω tp a => ∑ x, ind (M.At x ω.1 a) * (wt a.rc.id a.rc.hd a.c (M.rnd x.1) * g x ω tp)
noncomputable def loc (n : ℕ) (x : M.Site) (g : M.G) : ℝ :=
  (M.space.dr x).E fun ω => (M.space.tl n).E fun v => ind (M.occ x ω.1 ≠ none) * g x ω (un v)
theorem SS_eq (n : ℕ) (wt : Wt S) (g : M.G) : M.SS n wt g = ∑ x : M.Site, M.reach x.1 * (M.kw x wt * M.loc n x g) := by
  have pw : ∀ (ω : M.X) tp, ∑ a ∈ M.Need ω.1, ∑ x, ind (M.At x ω.1 a) * (wt a.rc.id a.rc.hd a.c (M.rnd x.1) * g x ω tp) =
      ∑ x : M.Site, ind (M.On x.1 ω.1) * (M.kw x wt * (ind (M.occ x ω.1 ≠ none) * g x ω tp)) := fun ω tp => by
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    simp only [← occ_eq]
    cases h : M.occ x ω.1 with
    | none => simp [ind]
    | some a => have h' := occ_eq.mp h; simp [ind, h'.1, h'.2.1, h'.kw]
  simp only [SS, SI, Mean, pw, Law.E_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [loc, space, Law.E_ext, Law.E_mul, draw_cond]
theorem SS_le (n : ℕ) (wt c1 c2 : Wt S) (g1 g2 : M.G) (w0 : ∀ id hd c i, 0 ≤ wt id hd c i)
    (h : ∀ x H a, M.At x H a → wt a.rc.id a.rc.hd a.c (M.rnd x.1) ≠ 0 → M.loc n x g1 ≤
      c1 a.rc.id a.rc.hd a.c (M.rnd x.1) + c2 a.rc.id a.rc.hd a.c (M.rnd x.1) * M.loc n x g2) :
    M.SS n wt g1 ≤ M.NN (fun id hd c i => wt id hd c i * c1 id hd c i) +
      M.SS n (fun id hd c i => wt id hd c i * c2 id hd c i) g2 := by
  simp only [SS_eq, NN, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (M.t.reach_nonneg _ _)
  by_cases ex : ∃ a H, M.At x H a
  · obtain ⟨a, H, h0⟩ := ex
    simp only [h0.kw, mul_assoc, ← mul_add]
    by_cases z : wt a.rc.id a.rc.hd a.c (M.rnd x.1) = 0
    · simp [z]
    · exact mul_le_mul_of_nonneg_left (h x H a h0 z) (w0 _ _ _ _)
  · simp [kw, dif_neg ex]
theorem SS_le' (n : ℕ) (wt c1 : Wt S) (g : M.G) (w0 : ∀ id hd c i, 0 ≤ wt id hd c i)
    (h : ∀ x H a, M.At x H a → M.loc n x g ≤ c1 a.rc.id a.rc.hd a.c (M.rnd x.1)) :
    M.SS n wt g ≤ M.NN fun id hd c i => wt id hd c i * c1 id hd c i :=
  (M.SS_le n wt c1 0 g g w0 fun x H a h0 _ => by simpa using h x H a h0).trans_eq (by simp [SS, SI, Mean, Law.E_const])
theorem SI_site (n : ℕ) (f : S.Ty → S.Hd → S.Sl → ℝ) (ι : S.Ty → ℕ) (g : M.G) :
    M.SI n (fun ω tp a => f a.rc.id a.rc.hd a.c * (M.site ω.1 a (ι a.rc.id)).elim 0 fun x => g x ω tp) =
    M.SS n (fun id hd c i => ind (i = ι id) * f id hd c) g := by
  simp only [SS, site_sum, mul_sum, mul_assoc, mul_left_comm]
theorem SI_mono (n : ℕ) {f g : M.X → M.Tapes → S.Item → ℝ}
    (h : ∀ ω tp, (∀ x, (tp x).length = n) → ∀ a ∈ M.Need ω.1, f ω tp a ≤ g ω tp a) : M.SI n f ≤ M.SI n g :=
  M.space.Mean_mono n fun ω tp l => sum_le_sum (h ω tp l)
theorem SI_add (n : ℕ) (f g : M.X → M.Tapes → S.Item → ℝ) :
    M.SI n (fun ω tp a => f ω tp a + g ω tp a) = M.SI n f + M.SI n g := by simp only [SI, sum_add_distrib, Mean_add]
theorem SI_div (n : ℕ) (f : M.X → M.Tapes → S.Item → ℝ) (c : ℝ) : M.SI n (fun ω tp a => f ω tp a / c) = M.SI n f / c := by
  simp only [SI, ← sum_div, Mean_div]
variable {M}
theorem loc_tape (n : ℕ) (x : M.Site) (f : M.Site → M.X → List M.X → ℝ) (f0 : ∀ ω l, 0 ≤ f x ω l) :
    M.loc n x (fun x ω tp => f x ω (tp x)) ≤ (M.space.dr x).E fun ω => (M.space.dr x).Ex n (f x ω) :=
  Law.E_mono _ fun ω => (Law.E_mono _ fun _ => mul_le_of_le_one_left (f0 _ _) (ind_le_one _)).trans_eq
    (M.space.E_un n x (f x ω))
theorem loc_pc (n : ℕ) (x : M.Site) : M.loc n x (fun x ω _ => M.pc x ω) = (M.space.dr x).E (M.pc x) :=
  Law.E_congr _ fun ω => (Law.E_const _ (ind (M.occ x ω.1 ≠ none) * M.pc x ω)).trans (by
    unfold pc; cases M.occ x ω.1 <;> simp [ind])
theorem rc_nonneg (H a) : 0 ≤ M.rc H a := elim_nonneg _ fun x => by
  unfold read; cases M.occ x H
  · exact le_rfl
  · simp only [Option.elim_some, readK]; split_ifs; exacts [RP.draws_nonneg .., le_rfl]
theorem oc_nonneg (H a) : 0 ≤ M.oc H a := elim_nonneg _ fun _ => rc_nonneg _ _
theorem pc_nonneg (x ω) : 0 ≤ M.pc x ω := elim_nonneg _ (oc_nonneg _)
variable {x : M.Site} {H : M.Run} {a : S.Item} (ok : S.OK) (h : M.At x H a) (n : ℕ)
include ok in
theorem pos_ne {ω u} (hv : M.val x ω = some u) : (M.posAt x ω).Nonempty := by
  obtain ⟨a, b, h, -⟩ := val_eq.mp hv
  rw [(prf_eq.mp h).1.pos]; exact ok.pos_ne _ _
theorem loc_dev : M.loc n x (fun x ω tp => M.devAt x ω (tp x)) ≤ 1 + 1 * M.loc n x fun x ω _ => M.pc x ω := by
  have c0 := fun b => add_nonneg zero_le_one (pc_nonneg x b)
  refine (loc_tape n x M.devAt fun _ _ => elim_nonneg _ fun _ => pay_nonneg c0 _ _).trans ((filter_pay _ _ _ c0 n).trans_eq ?_)
  rw [Law.E_add, Law.E_const, loc_pc, one_mul]
theorem colAt_nonneg (x ω l) : 0 ≤ M.colAt x ω l := elim_nonneg _ fun _ =>
  add_nonneg (add_nonneg (Nat.cast_nonneg _) (pay_nonneg (pc_nonneg x) _ _)) (pay_nonneg (pc_nonneg x) _ _)
include ok h
theorem At.posAt (ω : M.X) : M.posAt x ω ⊆ range (S.ℓ a.rc.id) ∧ #(M.posAt x ω) ≤ S.t a.rc.id := by
  unfold Main.posAt
  cases e : M.occ x ω.1 with
  | none => simp
  | some a' => rw [← (cands (occ_eq.mp e) h rfl).1]; exact ⟨ok.pos_sub _ _, ok.pos_card _ _⟩
theorem loc_col : M.loc n x (fun x ω tp => M.colAt x ω (tp x)) ≤
    S.ℓ a.rc.id + (S.t a.rc.id + 1) * M.loc n x fun x ω _ => M.pc x ω := by
  have a1 := cover_cost (M.space.dr x) (M.val x) 1 _ _ (fun ω => (h.posAt ok ω).1) (fun _ _ => pos_ne ok) n
  have a2 := filter_pay (M.val x) (M.space.dr x) _ (pc_nonneg x) n
  have a3 := wanted_pay (M.val x) _ (M.space.dr x) _ (pc_nonneg x) n _ _ (fun ω => (h.posAt ok ω).1) fun ω => (h.posAt ok ω).2
  refine (loc_tape n x M.colAt (colAt_nonneg x)).trans (le_trans (le_of_eq ?_) ((add_le_add (add_le_add a1 a2) a3).trans_eq
    (by rw [loc_pc]; push_cast; ring)))
  simp only [← Law.E_add, ← Law.Ex_add]
  refine Law.E_congr _ fun ω => congrArg _ (funext fun l => ?_)
  unfold colAt; cases M.val x ω <;> simp
theorem fill_pay (cost : M.X → ℝ) (c0 : ∀ b, 0 ≤ cost b) :
    (M.space.dr x).E (fun ω => (M.space.dr x).Ex n (M.fillPay x cost ω)) ≤ S.v a.rc.id * (M.space.dr x).E cost := by
  refine le_trans (le_of_eq (Law.E_congr _ fun ω => congrArg _ (funext fun l => ?_))) ((exchange_cost _
    (NewG (M.val x) 1 (M.posAt x) (S.v a.rc.id)) _ n (newG_count _ _ _ _) cost c0 (fun ω l => (M.prf x ω).elim ∅ fun z =>
      range (gReads (M.val x) 1 (M.posAt x) (z.2.τ (M.rnd x.1)) (S.v z.1.rc.id) (S.rpos z.1.rc) l))
        fun ω l j hj => ?_).trans_eq (by simp))
  · unfold fillPay; cases M.prf x ω <;> simp [pay]
  · rcases hp : M.prf x ω with _ | ⟨a', b⟩
    · simp [hp] at hj
    have h' := (prf_eq.mp hp).1
    simp only [hp, Option.elim_some, mem_range, (cands h' h rfl).1, ← h'.pos] at hj
    have hv := val_eq.mpr ⟨_, _, hp, rfl⟩
    exact (lt_gReads _ _ _ _ (Nat.zero_lt_of_lt (ok.ev _)) (pos_ne ok hv) l j hj).imp id fun r => ⟨_, hv, r⟩
theorem loc_fill : M.loc n x (fun x ω tp => M.fillPay x (fun b => 1 + M.pc x b) ω (tp x)) ≤
    S.v a.rc.id + S.v a.rc.id * M.loc n x fun x ω _ => M.pc x ω := by
  have c0 := fun b => add_nonneg zero_le_one (pc_nonneg x b)
  refine (loc_tape n x (fun x => M.fillPay x fun b => 1 + M.pc x b) fun _ _ => elim_nonneg _ fun _ =>
    pay_nonneg c0 _ _).trans ((fill_pay ok h n _ c0).trans_eq ?_)
  rw [Law.E_add, Law.E_const, loc_pc, mul_add, mul_one]
end CompiledLine.Main
end TapeTheorems
