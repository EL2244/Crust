import ExactSeeds.SlotRuns.Proof.Sched
import ExactSeeds.Proof.LinesSlot
import ExactSeeds.SlotRuns.Proof.Parts
/-! True replies as the ideal engine gives them, and rows on values. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup.Truth
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {V : X.Vals} {k : Check} {c : Rg}

/-! ## Bits, residues and the table of Mark -/

theorem bits_iff (g : Fin 4 → ZMod 2) (w : ZMod 16) :
    ∑ i : Fin 4, 2 ^ i.val * ((g i).val : ZMod 16) = w ↔ ∀ b, g b = bitOf w b := by
  revert g w; decide +kernel
theorem both_cast (w : Fq) : ((both w : ℤ) : Fq) = 4190208 - 16 * w := by
  unfold both
  simp only
  split_ifs with h
  · have e := congrArg (Int.cast : ℤ → Fq) h
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at e
    rw [e, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, Int.cast_neg]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
theorem mixed_nodup (v : Fp) : (mixed v).Nodup := List.nodup_range.filter _
theorem mixed_toFinset (v : Fp) : (mixed v).toFinset = {h ∈ range 34 | tableRow v h ≠ ∅ ∧ tableRow v h ≠ range 32} := by
  ext h
  simp only [mixed, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_filter, mem_range]
/-- At most three rows of the table are not constant. -/
theorem mixed_length (v : Fp) : (mixed v).length ≤ 3 := by
  rw [← List.toFinset_card_of_nodup (mixed_nodup v), mixed_toFinset]
  refine (card_le_card fun h hh => ?_).trans (ExactSeeds.Proof.table_rows v)
  obtain ⟨h34, hne, hall⟩ := mem_filter.1 hh
  refine mem_filter.2 ⟨h34, ?_⟩
  by_contra hn
  have same (l : ℕ) (hl : l < 32) : Table (((32 * h + l : ℕ) : Fp) + v) ↔ Table (32 * (h : ℕ) + v) := by
    by_contra hx
    refine hn ⟨l, hl, fun e => hx ?_⟩
    push_cast
    exact e
  by_cases t : Table (32 * (h : ℕ) + v)
  · exact hall (filter_true_of_mem fun l hl => (same l (mem_range.1 hl)).2 t)
  · exact hne (filter_false_of_mem fun l hl e => t ((same l (mem_range.1 hl)).1 e))
theorem sum_three {α R : Type} [AddCommMonoid R] (f : α → R) : ∀ l : List α, l.length ≤ 3 →
    ∑ i : Fin 3, (l[i.val]?.map f).getD 0 = (l.map f).sum
  | [], _ => by simp
  | [_], _ => by simp [Fin.sum_univ_three]
  | [_, _], _ => by simp [Fin.sum_univ_three]
  | [_, _, _], _ => by simp [Fin.sum_univ_three, add_assoc]
  | _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega
/-- The form of Mark on values. -/
def markValue (A B : ℕ → ZMod 2) (lam : ZMod 2) (v : Fp) : ZMod 2 :=
  ∑ i : Fin 3, ((mixed v)[i.val]?.map fun h => A h * ∑ l ∈ tableRow v h, B l).getD 0 +
    (lam + ∑ h ∈ range 34 with tableRow v h = range 32, A h)
theorem markValue_eq (x : Slot) (v : Fp) (hot : ∃ l < 32, x.B = unit (some l)) : markValue x.A x.B x.lam v = x.mark v := by
  obtain ⟨l₀, hl, hB⟩ := hot
  have one : ∑ l ∈ range 32, x.B l = 1 := by
    rw [hB, sum_eq_single_of_mem l₀ (mem_range.2 hl)]
    · exact if_pos rfl
    · exact fun l _ n => if_neg fun e => n (Option.some.inj e).symm
  rw [markValue, sum_three _ _ (mixed_length v), ← List.sum_toFinset _ (mixed_nodup v), mixed_toFinset, Slot.mark, add_left_comm,
    sum_filter, sum_filter, ← sum_add_distrib]
  refine congrArg (x.lam + ·) (sum_congr rfl fun h _ => ?_)
  have row : ∑ l ∈ range 32, x.A h * x.B l * (if Table (((32 * h + l : ℕ) : Fp) + v) then 1 else 0) =
      x.A h * ∑ l ∈ tableRow v h, x.B l := by
    rw [tableRow, sum_filter, mul_sum]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [row]
  by_cases full : tableRow v h = range 32
  · rw [if_neg fun n => n.2 full, if_pos full, full, one, mul_one, zero_add]
  · rw [if_neg full, add_zero]
    by_cases none : tableRow v h = ∅
    · rw [if_neg fun n => n.1 none, none, sum_empty, mul_zero]
    · rw [if_pos ⟨none, full⟩]

/-! ## Forms on values -/

theorem pr_up (c : Rg) (v : c.V) : X.G.pr c (X.G.up c v) = v := by
  cases c
  · exact X.fits.engine.bits v
  · rfl
  · rfl
theorem mark_up (s : X.G.Seen) (e : Bool) (x : Seat X.Γ.σ) :
    formOn X.A s (V.flat s) e .two (.mark x) =
      X.G.bit (markValue (fun h => V.val .two (.rows (s.owner x.1) x.1 x.2 h)) (fun l => V.val .two (.columns (s.owner x.1) x.1 x.2 l))
        (V.val .two (.lam (s.owner x.1) x.1 x.2)) (s.got (.plain .short (.shift x)))) := by
  refine ((sub_zero _).trans (add_zero _)).trans ?_
  rw [markValue, map_add, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
  simp only [Seen.markPair]
  cases (mixed (s.got (.plain .short (.shift x))))[i.val]? with
  | none => simp
  | some h =>
    simp only [Option.map_some, Option.getD_some, map_mul, map_sum]
    rfl
/-- On values, a form less its mask is a value of its ring. -/
theorem form_up (s : X.G.Seen) (e : Bool) : ∀ (c : Rg) (x : Place X.Γ.σ c), ∃ v, formOn X.A s (V.flat s) e c x = X.G.up c v
  | .two, .top i b => ⟨V.val .two (.top s.name i b), by
      show (0 : X.G.E) + X.G.bit _ + 0 - 0 = X.G.bit _
      rw [zero_add, add_zero, sub_zero]⟩
  | .two, .mark x => ⟨_, mark_up s e x⟩
  | .short, _ => ⟨_, rfl⟩
  | .long, _ => ⟨_, rfl⟩
/-- A row is zero exactly if the form that reads the kept wires gives the reply. -/
theorem row_iff (s : X.G.Seen) (c : Rg) (x : Place X.Γ.σ c) : ∑ n, s.row X.A (V.hand s) c x n = 0 ↔
    X.G.pr c (formOn X.A s (V.flat s) false c x) = s.got (.plain c x) := by
  obtain ⟨v, hv⟩ := form_up (V := V) s false c x
  rw [Vals.row_eq, hv, pr_up, sub_eq_zero]
  exact ⟨fun h => by simpa only [pr_up] using congrArg (X.G.pr c) h, fun h => congrArg _ h⟩
/-- If Fetch got true replies on a test slot, both forms of Shift agree. -/
theorem cross_shift (s : X.G.Seen) (u : X.G.Hand) (e : Bool) (x : Seat X.Γ.σ) (h : ∀ n : Fin x.1.height,
    s.inner u x n + 0 + 0 - u.mask (.plain .short (.fetch x n)) = s.got (.plain .short (.fetch x n))) :
    s.cross u e .short (.shift x) = s.cross u false .short (.shift x) := by
  cases e
  · rfl
  · refine sum_congr rfl fun n _ => congrArg _ ?_
    show s.inner u x n = s.fetched u x n
    rw [Seen.fetched, ← h n]; ring
theorem covers_fetch {short : Bool} {x : Seat X.Γ.σ} (h : Covers short k .short (.shift x)) (n : Fin x.1.height) :
    Covers short k .short (.fetch x n) := by
  cases k <;> exact h
/-- Rows are zero exactly if the replies under the check are true. -/
theorem rows_iff (s : X.G.Seen) (one short : Bool) : V.Rows s short k c ↔
    ∀ x, Covers short k c x → V.truth s one (.plain c x) = s.got (.plain c x) := by
  simp only [Vals.Rows, row_iff, Vals.truth_plain]
  have key (e e' : Bool) (h : ∀ x, Covers short k c x → X.G.pr c (formOn X.A s (V.flat s) e c x) = s.got (.plain c x)) (x)
      (w : Covers short k c x) : X.G.pr c (formOn X.A s (V.flat s) e' c x) = s.got (.plain c x) := by
    rw [← h x w]
    match c, x, h, w with
    | .two, .top .., _, _ => rfl
    | .two, .mark _, _, _ => rfl
    | .short, .fetch .., _, _ => rfl
    | .long, _, _, _ => rfl
    | .short, .shift y, h, w =>
      have f := fun n => h (.fetch y n) (covers_fetch w n)
      rw [formOn, formOn, cross_shift s _ e y f, cross_shift s _ e' y f]
  exact ⟨key false X.Γ.fast, key X.Γ.fast false⟩
/-- In a slot with no product the left vector of the claim is zero at each level. -/
theorem folded_idle (s : X.G.Seen) (u : X.G.Hands) (one : Bool) {n} (h : ¬ s.lay.1.Busy X.Γ.σ c n) :
    ∀ t, (s.folded X.A u one c t).X n = 0
  | 0 => funext fun i => sum_eq_zero fun p hp => by
      have := (mem_filter.1 hp).2.1
      cases p
      exacts [(h this).elim, (h ⟨_, this⟩).elim]
  | t + 1 => funext fun i => by
      simp only [Seen.folded, SeedEngine.Triple.next, SeedEngine.fold, folded_idle s u one h t, Pi.zero_apply, mul_zero, sum_const_zero]
/-- Open in a slot with no product has the true reply zero. -/
theorem truth_idle (s : X.G.Seen) (one : Bool) {n} (h : ¬ s.lay.1.Busy X.Γ.σ c n) : V.truth s one (.opened c n) = 0 := by
  show ∑ a, s.term X.A (V.hand s) one (.opened c n) a = 0
  simp only [Seen.term, folded_idle s _ one h, Pi.zero_apply, ite_self, sum_const_zero]
/-- Four bits give a value of the high bits back. -/
theorem tops_iff (s : X.G.Seen) (w : Tops) : s.tops = w ↔ ∀ i b, s.got (.plain .two (.top i b)) = bitOf (w i) b :=
  funext_iff.trans (forall_congr' fun i => bits_iff (fun b => s.got (.plain .two (.top i b))) (w i))

/-! ## The values of the ideal engine -/

theorem truth_band (s : X.G.Seen) (one : Bool) (i) : (X.vals μ m st).truth s one (.plain .long (.band i)) =
    if i ∈ s.doubt then ((st.values.gate s.gate i : ℤ) : Fq) else 0 := by
  rw [Vals.truth_plain]
  show (0 : Fq) + (if i ∈ s.doubt then ((st.values.gate s.gate i : ℤ) : Fq) else 0) + 0 - 0 = _
  rw [zero_add, add_zero, sub_zero]
theorem shifts_eq (s : X.G.Seen) (P : Part) (h i : ℕ) : s.shifts ((X.vals μ m st).flat s) P h i = shiftsOf X.s s.c P h i := by
  have e₁ : (scale s.c fun i => ((X.vals μ m st).flat s).wire .short (.key₁ i)) = fun i => ((scale s.c X.s.1 i : ℤ) : Fp) :=
    funext fun i => (cast_scale (F := Fp) s.c X.s.1 i).symm
  have e₂ : (scale s.c fun i => ((X.vals μ m st).flat s).wire .short (.key₂ i)) = fun i => ((scale s.c X.s.2 i : ℤ) : Fp) :=
    funext fun i => (cast_scale (F := Fp) s.c X.s.2 i).symm
  cases P <;> simp only [Seen.shifts, shiftsOf, pick, entry, keptOf, freshOf, e₁, e₂]
section Ideal
variable (s : X.G.Seen) (one : Bool) (p : st.values.parts s.name = (s.kept, s.fresh))
theorem truth_top (i b) : (X.vals μ m st).truth s one (.plain .two (.top i b)) = bitOf (X.topOf s.name st.values i) b := by
  rw [Vals.truth_plain]
  show X.G.prE (0 + X.G.bit (bitOf (X.topOf s.name st.values i) b) + 0 - 0) = _
  rw [zero_add, add_zero, sub_zero]
  exact X.fits.engine.bits _
include p
theorem slots_eq (P : Part) : st.values.slots s.name P = st.values.slot (s.owner P) P := by
  cases P <;> simp only [Held.slots, Seen.owner, p]
theorem nonce_eq : s.nonce ((X.vals μ m st).flat s) = modq (st.values.nonce s.name) := by
  funext i
  simp only [Seen.nonce, Seen.nonceWire, modq, Held.nonce, p, join]
  split_ifs <;> rfl
theorem truth_shift (x : Seat X.Γ.σ) (δ : ℕ → Fp) (d : ∀ h : Fin x.1.height, δ h = if X.Γ.fast then 0 else
      s.got (.plain .short (.fetch x h)) - (X.vals μ m st).truth s one (.plain .short (.fetch x h))) :
    (X.vals μ m st).truth s one (.plain .short (.shift x)) = (st.values.slots s.name x.1 x.2).shift x.1 (shiftsOf X.s s.c x.1) δ := by
  rw [slots_eq s p, Slot.shift, sum_range, Vals.truth_plain]
  show (∑ h : Fin x.1.height, (st.values.slot (s.owner x.1) x.1 x.2).a h *
    (if X.Γ.fast then s.inner ((X.vals μ m st).flat s) x h else s.fetched ((X.vals μ m st).flat s) x h)) +
      (st.values.slot (s.owner x.1) x.1 x.2).zeta + 0 - 0 = _
  rw [sub_zero, add_zero, add_comm]
  refine congrArg _ (sum_congr rfl fun h _ => congrArg _ ?_)
  have inner : s.inner ((X.vals μ m st).flat s) x h =
      ∑ i ∈ range x.1.width, (st.values.slot (s.owner x.1) x.1 x.2).b i * shiftsOf X.s s.c x.1 h i :=
    sum_congr rfl fun i _ => congrArg _ (shifts_eq s _ _ _)
  have fetch : (X.vals μ m st).truth s one (.plain .short (.fetch x h)) = s.inner ((X.vals μ m st).flat s) x h + 0 + 0 -
    ((X.vals μ m st).flat s).mask (.plain .short (.fetch x h)) := Vals.truth_plain ..
  rw [Slot.fetch, d h, ← inner, fetch, Seen.fetched]
  split_ifs <;> ring
theorem truth_mark (x : Seat X.Γ.σ) (hot : ∃ l < 32, (st.values.slots s.name x.1 x.2).B = unit (some l)) :
    (X.vals μ m st).truth s one (.plain .two (.mark x)) = (st.values.slots s.name x.1 x.2).mark (s.got (.plain .short (.shift x))) := by
  rw [← markValue_eq _ _ hot, slots_eq s p, Vals.truth_plain, mark_up]
  exact X.fits.engine.bits _
theorem truth_low (i) : (X.vals μ m st).truth s one (.plain .long (.low i)) =
    ((both (X.A.app (modq (st.values.nonce s.name)) i) : Fq) - (s.tops i).val) * (16 : Fq)⁻¹ + (scale s.c X.s.2 i : ℤ) +
      (st.values.gate s.gate i : ℤ) := by
  rw [Vals.truth_plain]
  show (0 : Fq) + ((if X.G.direct then 4190208 - 16 * X.A.app (modq (st.values.nonce s.name)) i
      else -16 * X.A.app (s.nonce ((X.vals μ m st).flat s)) i) * (16 : Fq)⁻¹ +
    scale s.c (fun k => ((X.s.2 k : ℤ) : Fq)) i + ((st.values.gate s.gate i : ℤ) : Fq)) +
    ((if X.G.direct then 0 else 4190208) - (s.tops i).val) * (16 : Fq)⁻¹ - 0 = _
  rw [nonce_eq s p, both_cast, cast_scale]
  split_ifs <;> ring
theorem truth_release (i) : (X.vals μ m st).truth s one (.plain .long (.release i)) =
    (modq (st.values.nonce s.name) + scale s.c (modq X.s.1)) i := by
  rw [Vals.truth_plain]
  show (0 : Fq) + (s.nonce ((X.vals μ m st).flat s) i + scale s.c (modq X.s.1) i) + 0 - 0 = _
  rw [zero_add, add_zero, sub_zero, nonce_eq s p, Pi.add_apply]
end Ideal
end ExactSeeds.SlotRuns.Proof.Setup.Truth
