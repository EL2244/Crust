import JointTest.Proof.Cells
import Common.Tools.OracleTable
import Common.KeyOnly.Proof.Fixed
/-! # Shares of a hidden value, and pads from pairwise masks

Uniform shares of a hidden value are uniform until the last one is read, and the last one completes the sum. The same holds for
signed sums of pairwise masks, with the sum zero. Labels and their member sets are named during the run. -/
noncomputable section
namespace JointTest.Shares
open Common Function Finset Classical
variable {L M Γ Q α : Type} {R : Q → Type} [AddCommGroup Γ] [Fintype Γ]

/-- Uniform shares for the members of `S` with the sum `v`, and zero elsewhere. -/
def split (S : Finset M) (v : Γ) : PMF (M → Γ) :=
  (given (Common.unif (S → Γ)) fun u => ∑ i, u i = v).map fun u i => if h : i ∈ S then u ⟨i, h⟩ else 0
/-- A member reads its share under a label. The first call under a label fixes the members and the distribution of the value, and
later calls must name the same members. -/
structure Read (L M Γ : Type) where (label : L) (members : Finset M) (value : PMF Γ) (who : M)
/-- All shares of a label are drawn at its first call. -/
def dealt : (x : Read L M Γ ⊕ Q) → (L → Option (Finset M × (M → Γ))) →
    Prog Q R (Two (fun _ => Option Γ) R x × (L → Option (Finset M × (M → Γ))))
  | .inl x, s => if x.who ∉ x.members then pure (none, s) else match s x.label with
    | some e => pure (if e.1 = x.members then some (e.2 x.who) else none, s)
    | none => (fun u => (some (u x.who), update s x.label (some (x.members, u)))) <$> sample (x.value.bind (split x.members))
  | .inr x, s => (·, s) <$> call x
/-- What the late dealer keeps of a label: members, the distribution of the value, and the shares read so far. -/
structure Open (M Γ : Type) where (members : Finset M) (value : PMF Γ) (read : M → Option Γ)
/-- The distribution of a share that is read for the first time. -/
def Open.next (e : Open M Γ) (i : M) : PMF Γ :=
  if ∀ j ∈ e.members, j ≠ i → e.read j ≠ none then e.value.map (· - ∑ j ∈ e.members.erase i, (e.read j).getD 0) else Common.unif Γ
/-- Each share is drawn when it is first read: uniform, unless it is the last of its label. -/
def late : (x : Read L M Γ ⊕ Q) → (L → Option (Open M Γ)) → Prog Q R (Two (fun _ => Option Γ) R x × (L → Option (Open M Γ)))
  | .inl x, s => let e := (s x.label).getD ⟨x.members, x.value, fun _ => none⟩
    if x.who ∉ x.members ∨ e.members ≠ x.members then pure (none, s) else match e.read x.who with
      | some u => pure (some u, s)
      | none => (fun u => (some u, update s x.label (some { e with read := update e.read x.who (some u) }))) <$> sample (e.next x.who)
  | .inr x, s => (·, s) <$> call x

/-! ## Uniform shares -/
/-- The vector is zero outside `S` and sums to `v` on `S`. -/
def Sums (S : Finset M) (v : Γ) (f : M → Γ) : Prop := (∀ j ∉ S, f j = 0) ∧ ∑ j ∈ S, f j = v
/-- All mass lies on such vectors, and evenly. -/
def Flat (S : Finset M) (v : Γ) (μ : PMF (M → Γ)) : Prop :=
  (∀ f ∈ μ.support, Sums S v f) ∧ ∀ f f', Sums S v f → Sums S v f' → μ f = μ f'
theorem pmf_eq_of_le {β : Type} {p p' : PMF β} (h : ∀ b, p b ≤ p' b) : p = p' := by
  refine PMF.ext fun b => le_antisymm (h b) (not_lt.1 fun c => ?_)
  have := ENNReal.tsum_lt_tsum (p.tsum_coe.trans_ne ENNReal.one_ne_top) h c
  rw [p.tsum_coe, p'.tsum_coe] at this
  exact lt_irrefl _ this
omit [Fintype Γ] in
theorem Flat.eq {S : Finset M} {v : Γ} {μ μ' : PMF (M → Γ)} (h : Flat S v μ) (h' : Flat S v μ') : μ = μ' := by
  obtain ⟨f₀, h₀⟩ := μ.support_nonempty
  have g₀ := h.1 f₀ h₀
  have key {ν ν' : PMF (M → Γ)} (a : Flat S v ν) (a' : Flat S v ν') (l : ν f₀ ≤ ν' f₀) : ν = ν' :=
    pmf_eq_of_le fun f => by
      by_cases c : Sums S v f
      · rw [a.2 f f₀ c g₀, a'.2 f f₀ c g₀]; exact l
      · rw [(PMF.apply_eq_zero_iff ..).2 fun m => c (a.1 f m)]; exact zero_le
  rcases le_total (μ f₀) (μ' f₀) with l | l
  exacts [key h h' l, (key h' h l).symm]
theorem sum_mass {S : Finset M} (hS : S.Nonempty) (v : Γ) : (Common.unif (S → Γ)).toOuterMeasure {u | ∑ i, u i = v} =
    (Common.unif (S → Γ)).toOuterMeasure {u | ∑ i, u i = 0} := by
  obtain ⟨j, hj⟩ := hS
  rw [← mean_ind, ← mean_ind, ← mean_unif_equiv (Equiv.addRight (Pi.single (⟨j, hj⟩ : S) v))]
  refine mean_congr _ fun u _ => ind_congr ?_
  simp [sum_add_distrib]
theorem sum_mass_ne {S : Finset M} (hS : S.Nonempty) (v : Γ) : (Common.unif (S → Γ)).toOuterMeasure {u | ∑ i, u i = v} ≠ 0 := by
  rw [sum_mass hS]
  exact event_ne_zero_iff.2 ⟨0, by simp, by simp [unif_apply]⟩
theorem split_support {S : Finset M} (hS : S.Nonempty) (v : Γ) : ∀ f ∈ (split S v).support, Sums S v f := by
  intro f hf
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
  refine ⟨fun j hj => dif_neg hj, ?_⟩
  rw [← given_passes (sum_mass_ne hS v) hu, ← sum_coe_sort S]
  exact sum_congr rfl fun i _ => dif_pos i.2
/-- The mass of each vector of shares. -/
def even (S : Finset M) (Γ : Type) [AddCommGroup Γ] [Fintype Γ] : ENNReal :=
  (Fintype.card (S → Γ) : ENNReal)⁻¹ * ((Common.unif (S → Γ)).toOuterMeasure {u | ∑ i, u i = 0})⁻¹
theorem split_apply {S : Finset M} (hS : S.Nonempty) {v : Γ} {f : M → Γ} (hf : Sums S v f) : split S v f = even S Γ := by
  rw [split, PMF.map_apply, tsum_eq_single (fun i : S => f i), if_pos, given_apply (sum_mass_ne hS v), if_pos, unif_apply,
    sum_mass hS, even]
  · rw [← hf.2, ← sum_coe_sort S]
  · funext j
    split_ifs with c
    exacts [rfl, hf.1 j c]
  · exact fun u hu => if_neg fun e => hu (funext fun i => by rw [e]; simp)
theorem split_flat {S : Finset M} (hS : S.Nonempty) (v : Γ) : Flat S v (split S v) :=
  ⟨split_support hS v, fun _ _ a b => (split_apply hS a).trans (split_apply hS b).symm⟩
theorem split_single (i : M) (v : Γ) : split {i} v = PMF.pure (Pi.single i v) := by
  refine (split_flat (singleton_nonempty i) v).eq ⟨fun f hf => ?_, fun f f' a b => ?_⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hf]
    exact ⟨fun j hj => Pi.single_eq_of_ne (by simpa using hj) _, by simp⟩
  · refine congrArg _ (funext fun j => ?_)
    by_cases c : j = i
    · subst c; simpa using a.2.trans b.2.symm
    · rw [a.1 j (by simpa using c), b.1 j (by simpa using c)]
theorem split_peel {S : Finset M} {i : M} (hi : i ∈ S) (hS : (S.erase i).Nonempty) (v : Γ) :
    split S v = (Common.unif Γ).bind fun x => (split (S.erase i) (v - x)).map (update · i x) := by
  have mass {f : M → Γ} (hf : Sums S v f) : ((Common.unif Γ).bind fun x => (split (S.erase i) (v - x)).map (update · i x)) f =
      (Fintype.card Γ : ENNReal)⁻¹ * even (S.erase i) Γ := by
    have hs : Sums (S.erase i) (v - f i) (update f i 0) := by
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases c : j = i
        · rw [c, update_self]
        · rw [update_of_ne c]; exact hf.1 j fun m => hj (mem_erase.2 ⟨c, m⟩)
      · rw [← hf.2, ← add_sum_erase _ _ hi, add_sub_cancel_left]
        exact sum_congr rfl fun j hj => update_of_ne (ne_of_mem_erase hj) ..
    rw [PMF.bind_apply, tsum_eq_single (f i), unif_apply, PMF.map_apply, tsum_eq_single (update f i 0), if_pos (by simp),
      split_apply hS hs]
    · intro u hu
      split_ifs with e
      · refine (PMF.apply_eq_zero_iff ..).2 fun m => hu ?_
        rw [e, update_idem, ← (split_support hS _ u m).1 i (notMem_erase i S), update_eq_self]
      · rfl
    · intro x hx
      refine mul_eq_zero_of_right _ ((PMF.apply_eq_zero_iff ..).2 fun m => ?_)
      obtain ⟨u, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
      exact hx (by rw [← e, update_self])
  refine (split_flat ⟨i, hi⟩ v).eq ⟨fun f hf => ?_, fun f f' a b => (mass a).trans (mass b).symm⟩
  obtain ⟨x, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
  have s := split_support hS _ u hu
  refine ⟨fun j hj => ?_, ?_⟩
  · have c : j ≠ i := fun e => hj (e ▸ hi)
    rw [update_of_ne c]; exact s.1 j fun m => hj (mem_of_mem_erase m)
  · rw [← add_sum_erase _ _ hi, update_self, sum_congr rfl fun j hj => update_of_ne (ne_of_mem_erase hj) x u, s.2, add_sub_cancel]

/-! ## One label -/
def dealtCell (x : Read L M Γ) (c : Option (Finset M × (M → Γ))) : PMF (Option Γ × Option (Finset M × (M → Γ))) :=
  if x.who ∉ x.members then .pure (none, c) else match c with
    | some e => .pure (if e.1 = x.members then some (e.2 x.who) else none, c)
    | none => (x.value.bind (split x.members)).map fun u => (some (u x.who), some (x.members, u))
def lateCell (x : Read L M Γ) (c : Option (Open M Γ)) : PMF (Option Γ × Option (Open M Γ)) :=
  let e := c.getD ⟨x.members, x.value, fun _ => none⟩
  if x.who ∉ x.members ∨ e.members ≠ x.members then .pure (none, c) else match e.read x.who with
    | some u => .pure (some u, c)
    | none => (e.next x.who).map fun u => (some u, some { e with read := update e.read x.who (some u) })
theorem dealt_cells (x : Read L M Γ ⊕ Q) (s) : (dealt (R := R) x s).Same (Cells.onCells (·.label) dealtCell x s) := by
  intro τ g u
  rcases x with x | x
  · simp only [dealt, Cells.onCells, dealtCell, lawWith_map, lawWith_sample, PMF.map_comp]
    split_ifs
    · rcases e : s x.label with _ | c
      · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [lawWith_pure, PMF.pure_map, comp_apply, ← e, update_eq_self]
    · simp only [lawWith_pure, PMF.pure_map, comp_apply, update_eq_self]
  · rfl
theorem late_cells (x : Read L M Γ ⊕ Q) (s) : (late (R := R) x s).Same (Cells.onCells (·.label) lateCell x s) := by
  intro τ g u
  rcases x with x | x
  · simp only [late, Cells.onCells, lateCell, lawWith_map, lawWith_sample, PMF.map_comp]
    split_ifs
    · simp only [lawWith_pure, PMF.pure_map, comp_apply, update_eq_self]
    · split
      · simp only [lawWith_pure, PMF.pure_map, comp_apply, update_eq_self]
      · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rfl
/-- The members that have not read their share. -/
def Open.unread (e : Open M Γ) : Finset M := e.members.filter (e.read · = none)
/-- All shares, given those that were read. -/
def Open.whole (e : Open M Γ) : PMF (M → Γ) :=
  if e.unread = ∅ then .pure fun j => (e.read j).getD 0 else
    e.value.bind fun v => (split e.unread (v - ∑ j ∈ e.members, (e.read j).getD 0)).map fun u j => (e.read j).getD (u j)
theorem whole_read (e : Open M Γ) {i : M} {x : Γ} (h : e.read i = some x) : ∀ u ∈ e.whole.support, u i = x := by
  intro u hu
  unfold Open.whole at hu
  split_ifs at hu
  · rw [(PMF.mem_support_pure_iff ..).1 hu]; simp only [h, Option.getD_some]
  · obtain ⟨v, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    simp only [h, Option.getD_some]
theorem whole_next (e : Open M Γ) {i : M} (hi : i ∈ e.members) (h : e.read i = none) :
    e.whole = (e.next i).bind fun x => Open.whole { e with read := update e.read i (some x) } := by
  have mem : i ∈ e.unread := mem_filter.2 ⟨hi, h⟩
  have un (x : Γ) : Open.unread { e with read := update e.read i (some x) } = e.unread.erase i := by
    ext j
    by_cases c : j = i
    · subst c; simp [Open.unread]
    · simp [Open.unread, c]
  have sums (x : Γ) : ∑ j ∈ e.members, (update e.read i (some x) j).getD 0 = x + ∑ j ∈ e.members.erase i, (e.read j).getD 0 := by
    rw [← add_sum_erase _ _ hi, update_self]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  have old : ∑ j ∈ e.members, (e.read j).getD 0 = ∑ j ∈ e.members.erase i, (e.read j).getD 0 := by
    rw [← add_sum_erase _ _ hi, h]; exact zero_add _
  simp only [Open.whole, un, sums, old, if_neg (ne_empty_of_mem mem), Open.next]
  by_cases last : ∀ j ∈ e.members, j ≠ i → e.read j ≠ none
  · have one : e.unread = {i} := eq_singleton_iff_unique_mem.2 ⟨mem, fun j hj => by_contra fun c =>
      last j (mem_filter.1 hj).1 c (mem_filter.1 hj).2⟩
    simp only [if_pos last, one, erase_singleton, if_true, split_single, PMF.pure_map, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun v => congrArg _ (funext fun j => ?_))
    by_cases c : j = i
    · subst c; simp [h]
    · simp [c]
  · have more : (e.unread.erase i).Nonempty := by
      push Not at last
      obtain ⟨j, a, b, c⟩ := last
      exact ⟨j, mem_erase.2 ⟨b, mem_filter.2 ⟨a, c⟩⟩⟩
    simp only [if_neg last, if_neg more.ne_empty, split_peel mem more, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun x => congrArg _ (funext fun v => ?_))
    rw [sub_sub, add_comm x]
    refine congrArg (PMF.map · _) (funext fun u => funext fun j => ?_)
    by_cases c : j = i
    · subst c; simp [h]
    · simp [c]
theorem whole_new {S : Finset M} (hS : S.Nonempty) (p : PMF Γ) : Open.whole ⟨S, p, fun _ => none⟩ = p.bind (split S) := by
  have : Open.unread (⟨S, p, fun _ => none⟩ : Open M Γ) = S := by simp [Open.unread]
  simp only [Open.whole, this, if_neg hS.ne_empty, Option.getD_none, sum_const_zero, sub_zero]
  exact congrArg _ (funext fun v => PMF.map_id _)
/-- The cell of the dealer, given the cell of the late dealer. -/
def spread (c : Option (Open M Γ)) : PMF (Option (Finset M × (M → Γ))) :=
  c.elim (.pure none) fun e => e.whole.map fun u => some (e.members, u)
theorem spread_step (x : Read L M Γ) (c : Option (Open M Γ)) :
    (spread c).bind (dealtCell x) = (lateCell x c).bind fun a => (spread a.2).map (a.1, ·) := by
  have fresh (e : Open M Γ) (hi : x.who ∈ e.members) (h : e.read x.who = none) :
      e.whole.map (fun u => (some (u x.who), some (e.members, u))) = ((e.next x.who).map fun u =>
        (some u, some { e with read := update e.read x.who (some u) })).bind fun a => (spread a.2).map (a.1, ·) := by
    rw [whole_next e hi h, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun y => ?_)
    simp only [comp_apply, spread, Option.elim_some, PMF.map_comp]
    exact bind_congr_support _ fun u hu => by
      have := whole_read { e with read := update e.read x.who (some y) } (i := x.who) (x := y) (by simp) u hu
      simp only [comp_apply, this]
  unfold dealtCell lateCell
  by_cases hx : x.who ∈ x.members
  · rcases c with _ | e
    · simp only [spread, Option.elim_none, PMF.pure_bind, hx, not_true, if_false, Option.getD_none, ne_eq, or_self]
      rw [← whole_new ⟨_, hx⟩]
      exact fresh ⟨x.members, x.value, fun _ => none⟩ hx rfl
    · simp only [hx, not_true, if_false, Option.getD_some, false_or]
      rw [spread, Option.elim_some, PMF.bind_map]
      by_cases m : e.members = x.members
      · simp only [m, ne_eq, not_true, if_false, comp_def, if_true]
        rcases h : e.read x.who with _ | y
        · have := fresh e (m ▸ hx) h
          simp only [m] at this
          exact this
        · simp only [PMF.pure_bind, spread, Option.elim_some, PMF.map_comp, m]
          exact bind_congr_support _ fun u hu => by rw [whole_read _ h u hu]; rfl
      · simp only [m, ne_eq, not_false_iff, if_true, comp_def, if_false, PMF.pure_bind, spread, Option.elim_some, PMF.map_comp]
        rfl
  · simp only [hx, not_false_iff, if_true, true_or, PMF.pure_bind]
    rfl
theorem cells_same (p : Prog (Read L M Γ ⊕ Q) (Two (fun _ => Option Γ) R) α) :
    (Prod.fst <$> p.serve (Cells.onCells (·.label) dealtCell) fun _ => none).Same
      (Prod.fst <$> p.serve (Cells.onCells (·.label) lateCell) fun _ => none) :=
  Cells.same (K := fun _ => spread) (Inv := fun _ _ => True) (fun _ => rfl) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun x c _ => spread_step x c) p
/-- **Shares may be drawn late.** -/
theorem same (p : Prog (Read L M Γ ⊕ Q) (Two (fun _ => Option Γ) R) α) :
    (Prod.fst <$> p.serve dealt fun _ => none).Same (Prod.fst <$> p.serve late fun _ => none) :=
  ((Prog.Same.serve_host p dealt_cells _).map _).trans ((cells_same p).trans ((Prog.Same.serve_host p late_cells _).map _).symm)

/-! ## Pairwise masks -/
variable [LinearOrder M]
/-- The cells of masks, one for each label and pair `i < j`, as calls of a random oracle. The pad of `i` among `H` adds the masks
toward greater members and subtracts those toward lesser ones. -/
def pad (H : Finset M) (i : M) : Prog (M × M) (fun _ => Γ) Γ :=
  (fun l : List Γ => l.sum) <$> (H.sort.filter (· ≠ i)).mapM fun j => if i < j then call (i, j) else (- ·) <$> call (j, i)
/-- Pads from a private random oracle. The state remembers the members of each label. -/
def masked : (x : (L × Finset M × M) ⊕ Q) → (L → Option (Finset M)) →
    Prog (Q ⊕ L × M × M) (Two R fun _ => Γ) (Two (fun _ => Option Γ) R x × (L → Option (Finset M)))
  | .inl (ℓ, H, i), s => if i ∈ H ∧ (s ℓ).getD H = H then
      (fun u => (some u, update s ℓ (some H))) <$> (pad H i).via fun z => call (R := Two R fun _ => Γ) (.inr (ℓ, z))
    else pure (none, s)
  | .inr x, s => (·, s) <$> call (R := Two R fun _ => Γ) (.inl x)
/-- The same calls, as reads of shares of zero. -/
def asReads : (x : (L × Finset M × M) ⊕ Q) → Prog (Read L M Γ ⊕ Q) (Two (fun _ => Option Γ) R) (Two (fun _ => Option Γ) R x)
  | .inl (ℓ, H, i) => call (R := Two (fun _ => Option Γ) R) (.inl ⟨ℓ, H, pure 0, i⟩)
  | .inr x => call (R := Two (fun _ => Option Γ) R) (.inr x)
/-- The pad under a table of masks. -/
def padOf (H : Finset M) (m : M × M → Γ) (i : M) : Γ := ∑ j ∈ H, if i < j then m (i, j) else if j < i then -m (j, i) else 0
omit [Fintype Γ] in
theorem fixed_pad (H : Finset M) (m : M × M → Γ) (i : M) : fixed (V := fun _ => Γ) m (pad H i) = .pure (padOf H m i) := by
  have list (l : List M) : fixed (V := fun _ => Γ) m (l.mapM fun j => if i < j then call (i, j) else (- ·) <$> call (j, i)) =
      .pure (l.map fun j => if i < j then m (i, j) else -m (j, i)) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.mapM_cons]
      split_ifs with c <;> simp only [KeyOnly.fixed_bind, ih, c, KeyOnly.fixed_map, KeyOnly.fixed_call, KeyOnly.fixed_pure,
        PMF.pure_bind, PMF.pure_map, List.map_cons, if_true, if_false]
  rw [pad, KeyOnly.fixed_map, list, PMF.pure_map]
  congr 1
  rw [padOf, ← sum_filter_add_sum_filter_not H (· ≠ i), sum_eq_zero (s := H.filter fun j => ¬ j ≠ i) fun j hj => by
    obtain rfl := not_not.1 (mem_filter.1 hj).2; simp, add_zero, ← List.sum_toFinset _ ((H.sort_nodup _).filter _)]
  refine sum_congr (by ext j; simp) fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_filter.1 hj).2 with c | c
  · simp [c, c.not_gt]
  · simp [c]
omit [Fintype Γ] in
theorem sum_padOf (H : Finset M) (m : M × M → Γ) : ∑ i ∈ H, padOf H m i = 0 := by
  have e (i j : M) : (if i < j then m (i, j) else if j < i then -m (j, i) else 0) =
      (if i < j then m (i, j) else 0) - (if j < i then m (j, i) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  simp only [padOf, e, sum_sub_distrib]
  rw [sum_comm (s := H) (t := H) (f := fun i j => if j < i then m (j, i) else 0), sub_self]
/-- All pads of a label. -/
def padsOf (H : Finset M) (m : M × M → Γ) (i : M) : Γ := if i ∈ H then padOf H m i else 0
omit [Fintype Γ] in
theorem padsOf_add (H : Finset M) (m e : M × M → Γ) : padsOf H (m + e) = padsOf H m + padsOf H e := by
  funext i
  simp only [padsOf, padOf, Pi.add_apply]
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [add_comm]
  · simp
omit [Fintype Γ] in
theorem padsOf_onto {H : Finset M} {r : M} (hr : r ∈ H) {d : M → Γ} (hd : Sums H 0 d) : ∃ e, padsOf H e = d := by
  refine ⟨fun c => if c.2 = r then d c.1 else if c.1 = r then -d c.2 else 0, funext fun i => ?_⟩
  rw [padsOf]
  split_ifs with hi
  · by_cases c : i = r
    · subst c
      have := hd.2
      rw [← add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg, ← sum_neg_distrib] at this
      rw [this, padOf, ← add_sum_erase _ _ hi]
      simp only [lt_irrefl, if_false, zero_add]
      refine sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with a | a
      · simp [a, a.not_gt]
      · simp [a, a.ne']
    · rw [padOf, sum_eq_single_of_mem r hr fun j _ hj => by simp [hj, c]]
      rcases lt_or_gt_of_ne c with a | a
      · simp [a]
      · simp [a, a.not_gt, c]
  · exact (hd.1 i hi).symm
theorem padsOf_law [Fintype M] {H : Finset M} (hH : H.Nonempty) : (Common.unif (M × M → Γ)).map (padsOf H) = split H 0 := by
  refine Flat.eq ⟨fun f hf => ?_, fun f f' a b => ?_⟩ (split_flat hH 0)
  · obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
    exact ⟨fun j hj => if_neg hj, (sum_congr rfl fun j hj => if_pos hj).trans (sum_padOf H m)⟩
  · obtain ⟨e, he⟩ := padsOf_onto hH.choose_spec (d := f - f') ⟨fun j hj => by simp [a.1 j hj, b.1 j hj], by
      simp [sum_sub_distrib, a.2, b.2]⟩
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight e)]
    refine mean_congr _ fun m _ => ind_congr ?_
    rw [Equiv.coe_addRight, padsOf_add, he]
    exact ⟨fun h => by rw [eq_sub_of_add_eq h]; abel, fun h => by rw [h]; abel⟩

/-! ## Masks drawn whole at the first call of a label -/
section Whole
variable [Fintype M]
/-- A table of masks that agrees with those drawn so far. -/
def complete {C : Type} [Fintype C] [DecidableEq C] (T : C → Option Γ) : PMF (C → Γ) := (Common.unif (C → Γ)).map fun m c => (T c).getD (m c)
omit [LinearOrder M] [Fintype M] in
theorem complete_new {C : Type} [Fintype C] [DecidableEq C] {T : C → Option Γ} {c : C} (h : T c = none) :
    complete T = (Common.unif Γ).bind fun x => complete (update T c (some x)) := by
  refine ext_mean fun φ => ?_
  simp only [complete, mean_bind, mean_map]
  have e (x : Γ) : mean (Common.unif (C → Γ)) (fun m => φ fun d => (T d).getD (m d)) =
      mean (Common.unif (C → Γ)) fun m => φ fun d => (T d).getD ((m + Pi.single c x : C → Γ) d) :=
    (mean_unif_equiv (Equiv.addRight (Pi.single c x : C → Γ)) fun m => φ fun d => (T d).getD (m d)).symm
  rw [← mean_const (Common.unif Γ) (mean _ _), mean_congr _ fun x _ => e x, mean_comm, mean_comm (Common.unif Γ)]
  refine mean_congr _ fun m _ => ?_
  rw [← mean_unif_equiv (Equiv.addLeft (m c)) fun x => φ fun d => (update T c (some x) d).getD (m d)]
  refine mean_congr _ fun x _ => congrArg φ (funext fun d => ?_)
  by_cases a : d = c
  · subst a; simp [h]
  · simp [a]
omit [LinearOrder M] [Fintype M] in
theorem complete_run {C β : Type} [Fintype C] [DecidableEq C] (p : Prog C (fun _ => Γ) β) (T : C → Option Γ) :
    ((complete T).bind fun m => (fixed m p).map (·, m)) =
      (lawWith (ro fun _ => Common.unif Γ) p T).bind fun a => (complete a.2).map (a.1, ·) := by
  induction p generalizing T with
  | ret a => simp only [fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
  | draw l k ih =>
    simp only [fixed, lawWith, PMF.map_bind, PMF.bind_bind, ← ih]
    exact PMF.bind_comm ..
  | ask c k ih =>
    simp only [fixed, lawWith, PMF.bind_bind, ← ih]
    have known {T : C → Option Γ} {x : Γ} (h : T c = some x) : ((complete T).bind fun m => (fixed m (k (m c))).map (·, m)) =
        (complete T).bind fun m => (fixed m (k x)).map (·, m) := bind_congr_support _ fun m hm => by
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
      simp only [h, Option.getD_some]
    rcases h : T c with _ | x
    · rw [ro_none _ h, PMF.bind_map, complete_new h, PMF.bind_bind]
      refine congrArg _ (funext fun x => (known (update_self ..)).trans ?_)
      simp only [comp_apply]; congr!
    · rw [ro_some _ h, PMF.pure_bind, known h]
/-- One label with its masks in a random oracle. -/
def tableCell (x : L × Finset M × M) (c : Option (Finset M) × (M × M → Option Γ)) :
    PMF (Option Γ × Option (Finset M) × (M × M → Option Γ)) :=
  if x.2.2 ∈ x.2.1 ∧ c.1.getD x.2.1 = x.2.1 then
    (lawWith (ro fun _ => Common.unif Γ) (pad x.2.1 x.2.2) c.2).map fun r => (some r.1, some x.2.1, r.2)
  else .pure (none, c)
/-- One label with all masks drawn at its first call. -/
def wholeCell (x : L × Finset M × M) (c : Option (Finset M × (M × M → Γ))) : PMF (Option Γ × Option (Finset M × (M × M → Γ))) :=
  if x.2.2 ∉ x.2.1 then .pure (none, c) else match c with
    | some e => .pure (if e.1 = x.2.1 then some (padOf e.1 e.2 x.2.2) else none, c)
    | none => (Common.unif _).map fun m => (some (padOf x.2.1 m x.2.2), some (x.2.1, m))
def fillCell (c : Option (Finset M) × (M × M → Option Γ)) : PMF (Option (Finset M × (M × M → Γ))) :=
  c.1.elim (.pure none) fun H => (complete c.2).map fun m => some (H, m)
theorem fill_step (x : L × Finset M × M) (c : Option (Finset M) × (M × M → Option Γ)) (hc : c.1 = none → c.2 = fun _ => none) :
    (fillCell c).bind (wholeCell x) = (tableCell x c).bind fun a => (fillCell a.2).map (a.1, ·) := by
  obtain ⟨ℓ, H, i⟩ := x
  obtain ⟨c, T⟩ := c
  have run (T : M × M → Option Γ) := congrArg (PMF.map fun r : Γ × (M × M → Γ) => (some r.1, some (H, r.2))) (complete_run (pad H i) T)
  simp only [fixed_pad, PMF.map_bind, PMF.pure_map, PMF.map_comp, comp_def] at run
  unfold wholeCell tableCell
  by_cases hi : i ∈ H
  · rcases c with _ | H'
    · obtain rfl : T = fun _ => none := hc rfl
      simp only [fillCell, Option.elim_none, PMF.pure_bind, hi, not_true, if_false, Option.getD_none, and_self, if_true,
        PMF.bind_map, comp_def, Option.elim_some, PMF.map_comp, ← run]
      simp only [complete, Option.getD_none, PMF.bind_map, comp_def]; rfl
    · by_cases e : H' = H
      · subst e
        simp only [fillCell, Option.elim_some, hi, not_true, if_false, Option.getD_some, and_self, if_true,
          PMF.bind_map, comp_def, PMF.map_comp, ← run]
      · simp only [fillCell, Option.elim_some, hi, not_true, if_false, Option.getD_some, e, and_false, PMF.bind_map, comp_def,
          PMF.pure_bind, PMF.map_comp]
        rfl
  · simp only [hi, not_false_iff, if_true, false_and, if_false, PMF.pure_bind]
    rfl
/-- The dealer of shares of zero, on the calls for pads. -/
def zeroCell (x : L × Finset M × M) := dealtCell (⟨x.1, x.2.1, pure 0, x.2.2⟩ : Read L M Γ)
theorem zero_step (x : L × Finset M × M) (c : Option (Finset M × (M × M → Γ))) :
    (PMF.pure (c.map fun e => (e.1, padsOf e.1 e.2))).bind (zeroCell x) =
      (wholeCell x c).bind fun a => (PMF.pure (a.2.map fun e => (e.1, padsOf e.1 e.2))).map (a.1, ·) := by
  obtain ⟨ℓ, H, i⟩ := x
  unfold zeroCell dealtCell wholeCell
  by_cases hi : i ∈ H
  · rcases c with _ | e
    · simp only [PMF.pure_bind, hi, not_true, if_false, Option.map_none, PMF.bind_map, comp_def, PMF.pure_map, Option.map_some]
      rw [show ((pure 0 : PMF Γ).bind (split H)) = split H 0 from PMF.pure_bind .., ← padsOf_law ⟨i, hi⟩, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun m => by simp [padsOf, hi])
    · simp only [PMF.pure_bind, hi, not_true, if_false, Option.map_some, PMF.pure_map]
      split_ifs with c
      · simp [padsOf, c, hi]
      · rfl
  · simp only [PMF.pure_bind, hi, not_false_iff, if_true, PMF.pure_map]
end Whole

/-- The masks of one label in the table of all masks. -/
def slice (T : L × M × M → Option Γ) (ℓ : L) (c : M × M) : Option Γ := T (ℓ, c)
omit [LinearOrder M] in
theorem serve_slice {τ β : Type} (g : (x : Q) → τ → PMF (R x × τ)) (ℓ : L) (q : Prog (M × M) (fun _ => Γ) β)
    (T : L × M × M → Option Γ) (u : τ) :
    (lawWith g ((q.via fun z => call (R := Two R fun _ => Γ) (.inr (ℓ, z))).serve (keeps fun _ => Common.unif Γ) T) u).map
        (fun r => (r.1.1, slice r.1.2, r.2)) =
      (lawWith (ro fun _ => Common.unif Γ) q (slice T ℓ)).map fun r => (r.1, update (slice T) ℓ r.2, u) := by
  induction q generalizing T with
  | ret a => simp only [Prog.via, Prog.serve, lawWith, PMF.pure_map, update_eq_self]
  | draw l k ih => simp only [Prog.via, Prog.serve, lawWith, PMF.map_bind, ih]
  | ask c k ih =>
    have e : (Prog.ask c k).via (fun z => call (R := Two R fun _ => Γ) (.inr (ℓ, z))) =
      .ask (.inr (ℓ, c)) fun r => (k r).via fun z => call (R := Two R fun _ => Γ) (.inr (ℓ, z)) := rfl
    rw [e, Prog.serve, ← bind_eq, lawWith_seq, lawWith, PMF.map_bind, PMF.map_bind]
    rcases h : T (ℓ, c) with _ | x
    · rw [ro_none _ (show slice T ℓ c = none from h), PMF.bind_map]
      simp only [keeps, h, lawWith_map, lawWith_sample, PMF.bind_map, comp_def, ih]
      refine congrArg _ (funext fun x => ?_)
      have s (i : DecidableEq (L × M × M)) (i' : DecidableEq (M × M)) : slice (@update _ _ i T (ℓ, c) (some x)) =
          update (slice T) ℓ (@update _ _ i' (slice T ℓ) c (some x)) := by
        funext ℓ' c'
        by_cases a : ℓ' = ℓ
        · subst a
          by_cases b : c' = c
          · subst b; simp [slice]
          · simp [slice, b]
        · simp [slice, a]
      simp only [s _ fun _ _ => propDecidable _, update_self, update_idem]
    · rw [ro_some _ (show slice T ℓ c = some x from h), PMF.pure_bind]
      simp only [keeps, h]
      erw [lawWith_pure, PMF.pure_bind]
      exact ih x T
theorem masked_cells {τ : Type} (g : (x : Q) → τ → PMF (R x × τ)) (p : Prog ((L × Finset M × M) ⊕ Q) (Two (fun _ => Option Γ) R) α)
    (s : L → Option (Finset M)) (T : L × M × M → Option Γ) (u : τ) [Fintype M] :
    Store.served g (keeps fun _ => Common.unif Γ) (Prod.fst <$> p.serve masked s) T u =
      Store.served g (Cells.onCells (·.1) tableCell) p (fun ℓ => (s ℓ, slice T ℓ)) u := by
  induction p generalizing s T u with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s T u)
  | ask x k ih =>
    have e : Store.served g (keeps fun _ => Common.unif Γ) (Prod.fst <$> (Prog.ask x k).serve masked s) T u =
        (lawWith g ((masked x s).serve (keeps fun _ => Common.unif Γ) T) u).bind fun r =>
          Store.served g (Cells.onCells (·.1) tableCell) (k r.1.1.1) (fun ℓ => (r.1.1.2 ℓ, slice r.1.2 ℓ)) r.2 := by
      simp only [← ih]
      simp only [Store.served, Prog.serve, ← bind_eq, map_bind, serve_seq, lawWith_seq]
    rw [e, Store.served_ask]
    rcases x with ⟨ℓ, H, i⟩ | x
    · simp only [masked, Cells.onCells, tableCell, lawWith_map, lawWith_sample, PMF.bind_map, comp_def]
      split_ifs with c
      · have := congrArg (PMF.bind · fun r : Γ × (L → M × M → Option Γ) × τ => Store.served g (Cells.onCells (·.1) tableCell)
          (k (some r.1)) (fun ℓ' => (update s ℓ (some H) ℓ', r.2.1 ℓ')) r.2.2) (serve_slice g ℓ (pad H i) T u)
        simp only [PMF.bind_map, comp_def] at this
        simp only [serve_map, lawWith_map, PMF.bind_map, comp_def]
        refine this.trans (congrArg _ (funext fun r => congrArg (Store.served g _ _ · u) (funext fun ℓ' => ?_)))
        by_cases a : ℓ' = ℓ
        · subst a; simp
        · simp [a]
      · simp only [serve_pure, lawWith_pure, PMF.pure_bind, update_eq_self]
    · simp only [masked, Cells.onCells, serve_map, serve_call, keeps, lawWith_map, lawWith_call, PMF.bind_map, comp_def]
theorem reads_cells (p : Prog ((L × Finset M × M) ⊕ Q) (Two (fun _ => Option Γ) R) α) (s) [Fintype M] :
    ((p.via asReads).serve dealt s).Same (p.serve (Cells.onCells (·.1) zeroCell) s) := by
  rw [serve_via]
  refine Prog.Same.serve_host p (fun x s => ?_) s
  rcases x with ⟨ℓ, H, i⟩ | x
  · rw [asReads, serve_call]; exact dealt_cells _ s
  · rw [asReads, serve_call]; rfl
/-- **Pads are shares of zero.** -/
theorem pads [Fintype M] (p : Prog ((L × Finset M × M) ⊕ Q) (Two (fun _ => Option Γ) R) α) :
    (aside (fun _ => Common.unif Γ) (Prod.fst <$> p.serve masked fun _ => none)).Same
      (Prod.fst <$> (p.via asReads).serve late fun _ => none) := by
  have a : (aside (fun _ => Common.unif Γ) (Prod.fst <$> p.serve masked fun _ => none)).Same
      (Prod.fst <$> p.serve (Cells.onCells (·.1) tableCell) fun _ => (none, fun _ => none)) :=
    fun _ g u => masked_cells g p _ _ u
  have b := Cells.same (lab := fun x : L × Finset M × M => x.1) (r := wholeCell) (l := tableCell) (K := fun _ => fillCell)
    (x₀ := none) (y₀ := (none, fun _ => none)) (Inv := fun _ c => c.1 = none → c.2 = fun _ => none) (fun _ => rfl) (fun _ _ => rfl)
    (fun x c hc r hr => by
      unfold tableCell at hr
      split_ifs at hr
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact fun e => nomatch e
      · exact (PMF.mem_support_pure_iff ..).1 hr ▸ hc)
    (fun x c hc => fill_step x c hc) p
  have c := Cells.same (lab := fun x : L × Finset M × M => x.1) (r := zeroCell) (l := wholeCell)
    (K := fun _ c => PMF.pure (c.map fun e => (e.1, padsOf e.1 e.2))) (x₀ := none) (y₀ := none) (Inv := fun _ _ => True)
    (fun _ => rfl) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun x c _ => zero_step x c) p
  exact a.trans (b.symm.trans (c.symm.trans (((reads_cells p _).map _).symm.trans (same _))))
end JointTest.Shares
