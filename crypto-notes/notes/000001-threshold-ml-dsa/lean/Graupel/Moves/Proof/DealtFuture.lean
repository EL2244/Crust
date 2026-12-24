import Graupel.Moves.Proof.DealtRecord
import Graupel.Moves.Proof.DealtAlg
/-! # What the calls to come fix: the shifts that are still owed, and the order of corruptions -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common
open Graupel.Tamper (away)
variable {L : Line} (x : RQ) (n : Digest) (ρ : Request L) (β : Party → Values)

/-- The value at 0 that the lists of a run still hold beyond the added points, for the blinds β. -/
def rest (p : Pub L) (v : Table × Weights) : Values := slope v.1 v.2 (x, 0) + ∑ j ∈ honest p.2 ρ, β j
/-- The shift of the blinds of dealer j at party k when the machine m is corrupted. -/
def gift (p : Pub L) (m : Seat L) (j k : Party) : Values :=
  if p.2.runs n = none then 0
  else if m.1 = ρ.old ∧ m.2 ∈ ρ.signers then (if j = m.2 then away (p.2.fallen ρ.new) k • β j else 0)
  else (weighed p n).elim 0 fun v => if m.1 = ρ.new ∧ j = least p.2 ρ then
    (away (p.2.fallen ρ.new) k - away (insert m.2 (p.2.fallen ρ.new)) k) • rest x ρ β p v else 0
/-- The shifts to come, and the blind of a dealer that is never corrupted. -/
def owed : List (Sums.Box.Call L) → Pub L → Party → Party → Values
  | [], p, j, k => if j ∈ p.2.fallen ρ.old then 0 else away (p.2.fallen ρ.new) k • β j
  | y :: l, p, j, k => owed l (next y p) j k + (fell y p).elim 0 fun m => gift x n ρ β p m j k
variable {x n ρ β} {p : Pub L} {l : List (Sums.Box.Call L)} {y : Sums.Box.Call L} {m : Seat L} {j k : Party}
theorem owed_still (h : fell y p = none) : owed x n ρ β (y :: l) p = owed x n ρ β l (next y p) := by
  funext j k; simp [owed, h]
theorem owed_fell (h : fell y p = some m) (j k) : owed x n ρ β (y :: l) p j k = owed x n ρ β l (p.1, p.2.fall m) j k + gift x n ρ β p m j k := by
  simp [owed, h, (fell_some h).2.2]
theorem owed_new (h : k ∈ p.2.fallen ρ.new) : owed x n ρ β l p j k = 0 := by
  induction l generalizing p with
  | nil => simp [owed, away_mem h]
  | cons y l ih =>
    rw [owed, ih ((grows_next y p).fallen _ h), zero_add]
    cases fell y p
    · rfl
    · cases e : weighed p n <;> simp [gift, e, away_mem h, away_mem (mem_insert_of_mem h)]
theorem owed_old (s : Sound p) (a : ρ.Admits) (h : j ∈ p.2.fallen ρ.old) : owed x n ρ β l p j k = 0 := by
  induction l generalizing p with
  | nil => simp [owed, h]
  | cons y l ih =>
    rw [owed, ih (s.next y) ((grows_next y p).fallen _ h), zero_add]
    cases e : fell y p with
    | none => rfl
    | some m =>
      have one (u : m.1 = ρ.old) : j ≠ m.2 := fun v => (fell_some e).2.1.1 (u ▸ v ▸ h)
      have two : j ≠ least p.2 ρ := fun v => (mem_sdiff.1 (s.least a)).2 (v ▸ h)
      by_cases u : m.1 = ρ.old ∧ m.2 ∈ ρ.signers
      · simp [gift, u, one u.1]
      · cases e : weighed p n <;> simp [gift, u, e, two]
theorem fall_own (r : Record L) (m : Seat L) : (r.fall m).fallen m.1 = insert m.2 (r.fallen m.1) := update_self ..
theorem fall_off {r : Record L} {c} (h : m.1 ≠ c) : (r.fall m).fallen c = r.fallen c := update_of_ne h.symm ..
theorem mem_fall {r : Record L} {c} : j ∈ (r.fall m).fallen c ↔ m = (c, j) ∨ j ∈ r.fallen c := by
  by_cases h : m.1 = c
  · subst h; simp [fall_own, Prod.ext_iff, eq_comm]
  · simp [fall_off h, Prod.ext_iff, h]
theorem fits_zero {T : ℕ} : Fits T (0 : Values) fun _ => 0 := fun _ => sum_eq_zero fun o _ => by cases o <;> simp
theorem owed_fits (z : Sums.Sized L) (s : Sound p) (a : ρ.Admits) (live : p.2.runs n ≠ none) (h : j ∈ honest p.2 ρ) :
    Fits (L.t ρ.new) (β j) (owed x n ρ β l p j) := by
  have most : L.t ρ.new ≤ 128 := (z _).2.1.trans (z _).2.2
  induction l generalizing p with
  | nil => simpa only [funext fun k => show owed x n ρ β [] p j k = _ from if_neg (mem_sdiff.1 h).2] using fits_away (s.few _) most _
  | cons y l ih =>
    have live' : (next y p).2.runs n ≠ none := by
      obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 live
      obtain ⟨r', e', -⟩ := (grows_next y p).runs n r e
      simp [e']
    cases e : fell y p with
    | none => exact owed_still e ▸ ih (s.next y) live' (by rwa [honest, fell_none e])
    | some m =>
      obtain ⟨-, f, u⟩ := fell_some e
      have s' := s.next y
      rw [u] at s' live'
      rw [funext (owed_fell e j)]
      by_cases o : m = (ρ.old, j)
      · subst o
        simpa [owed_old s' a (mem_fall.2 (.inl rfl)), gift, live, (mem_sdiff.1 h).1] using fits_away (s.few _) most (β j)
      have := (ih s' live' (mem_sdiff.2 ⟨(mem_sdiff.1 h).1, fun v => (mem_fall.1 v).elim o (mem_sdiff.1 h).2⟩)).add
        (v' := 0) (f' := gift x n ρ β p m j) (by
          unfold gift
          by_cases c : m.1 = ρ.old ∧ m.2 ∈ ρ.signers
          · simpa [c, show j ≠ m.2 from fun v => o (Prod.ext c.1 v.symm)] using fits_zero
          cases weighed p n with
          | none => simpa [c] using fits_zero
          | some v =>
            by_cases d : m.1 = ρ.new ∧ j = least p.2 ρ
            · have := (fits_away (s.few ρ.new) most (rest x ρ β p v)).add (fits_away (C := insert m.2 (p.2.fallen ρ.new))
                (by simpa [← d.1, fall_own] using s'.few m.1) most (-rest x ρ β p v))
              simpa only [if_neg live, if_neg c, Option.elim, if_pos d, sub_smul, add_neg_cancel, smul_neg, ← sub_eq_add_neg] using this
            · simpa only [if_neg live, if_neg c, Option.elim, if_neg d] using fits_zero)
      rwa [add_zero] at this
theorem weighed_on {v} (h : weighed p n = some v) : p.2.runs n ≠ none := fun e => by simp [weighed, e] at h
theorem honest_own {r : Record L} (u : m.1 = ρ.old) : honest (r.fall m) ρ = (honest r ρ).erase m.2 := by
  rw [honest, ← u, fall_own, honest, ← u, sdiff_insert]
theorem honest_off {r : Record L} (u : ¬ (m.1 = ρ.old ∧ m.2 ∈ ρ.signers)) : honest (r.fall m) ρ = honest r ρ := by
  by_cases c : m.1 = ρ.old
  · rw [honest_own c, erase_eq_of_notMem fun v => u ⟨c, (mem_sdiff.1 v).1⟩]
  · rw [honest, fall_off c]
/-- The shifts of all dealers at one corruption are what the lists lose. -/
theorem gift_sum (s : Sound p) (a : ρ.Admits) {v} (h : weighed p n = some v) (f : p.2.Falls m) (k) :
    away ((p.2.fall m).fallen ρ.new) k • rest x ρ β (p.1, p.2.fall m) v + ∑ j ∈ ρ.signers, gift x n ρ β p m j k =
      away (p.2.fallen ρ.new) k • rest x ρ β p v := by
  simp only [gift, if_neg (weighed_on h), h, Option.elim]
  by_cases c : m.1 = ρ.old ∧ m.2 ∈ ρ.signers
  · simp only [if_pos c, sum_ite_eq', if_pos c.2, rest, honest_own c.1, fall_off (c.1.trans_ne a.2.2.ne)]
    rw [← smul_add, add_assoc, sum_erase_add _ _ (mem_sdiff.2 ⟨c.2, c.1 ▸ f.1⟩)]
  simp only [if_neg c, rest, honest_off c]
  by_cases d : m.1 = ρ.new
  · simp only [d, true_and, sum_ite_eq', if_pos (mem_sdiff.1 (s.least a)).1]
    rw [← d, fall_own, ← add_smul, add_sub_cancel]
  · simp [d, fall_off d]
theorem owed_sum (s : Sound p) (a : ρ.Admits) {v} (h : weighed p n = some v) (k) :
    ∑ j ∈ ρ.signers, owed x n ρ β l p j k + away ((run l p).2.fallen ρ.new) k • slope v.1 v.2 (x, 0) =
      away (p.2.fallen ρ.new) k • rest x ρ β p v := by
  induction l generalizing p with
  | nil =>
    simp only [owed, run, List.foldl_nil, rest, smul_add, smul_sum, honest, sdiff_eq_filter, sum_filter, add_comm, ite_not, smul_ite, smul_zero]
  | cons y l ih =>
    have := ih (s.next y) ((grows_next y p).weighed h)
    cases e : fell y p with
    | none => rw [owed_still e]; exact this.trans (by rw [rest, rest, honest, fell_none e])
    | some m =>
      rw [(fell_some e).2.2] at this
      simp only [owed_fell e, sum_add_distrib]
      rw [add_right_comm, show run (y :: l) p = run l (next y p) from rfl, (fell_some e).2.2, this, gift_sum s a h (fell_some e).2.1]

/-! ## The order of corruptions -/
/-- The honest parties of a committee in the order in which they are corrupted, and then those that never are. -/
def line (c : L.Place) : List (Sums.Box.Call L) → Pub L → List Party
  | [], p => (List.finRange 128).filter (· ∉ p.2.fallen c)
  | y :: l, p => ((fell y p).elim [] fun m => if m.1 = c then [m.2] else []) ++ line c l (next y p)
/-- The honest signers in this order. -/
def order (ρ : Request L) (l : List (Sums.Box.Call L)) (p : Pub L) : List Party := (line ρ.old l p).filter (· ∈ ρ.signers)
/-- The same at the first list of the run n. -/
def heads (n : Digest) (ρ : Request L) : List (Sums.Box.Call L) → Pub L → List Party
  | [], _ => []
  | y :: l, p => if weighed (next y p) n = none then heads n ρ l (next y p) else order ρ l (next y p)
theorem line_spec {c} : (line c l p).Nodup ∧ ∀ j, j ∈ line c l p ↔ j ∉ p.2.fallen c := by
  induction l generalizing p with
  | nil => exact ⟨(List.nodup_finRange _).filter _, by simp [line]⟩
  | cons y l ih =>
    obtain ⟨a, b⟩ := @ih (next y p)
    rw [line]
    cases e : fell y p with
    | none => exact ⟨a, fell_none e ▸ b⟩
    | some m =>
      obtain ⟨-, f, u⟩ := fell_some e
      rw [u] at a b ⊢
      by_cases o : m.1 = c
      · subst o
        simp only [Option.elim, if_pos, List.singleton_append, List.nodup_cons, List.mem_cons, a, b, fall_own, mem_insert]
        exact ⟨by simp, fun j => ⟨fun v => v.elim (· ▸ f.1) fun v w => v (.inr w), fun v => by tauto⟩⟩
      · simpa [o, fall_off o, a] using b
theorem order_nodup : (order ρ l p).Nodup := line_spec.1.filter _
theorem mem_order : j ∈ order ρ l p ↔ j ∈ honest p.2 ρ := by simp [order, line_spec.2, and_comm]
theorem order_length : (order ρ l p).length = #(honest p.2 ρ) := by
  rw [← List.toFinset_card_of_nodup order_nodup]; congr 1; ext j; simp only [List.mem_toFinset, mem_order]
theorem order_still (h : fell y p = none) : order ρ (y :: l) p = order ρ l (next y p) := by simp [order, line, h]
theorem order_fell (h : fell y p = some m) : order ρ (y :: l) p =
    if m.1 = ρ.old ∧ m.2 ∈ ρ.signers then m.2 :: order ρ l (next y p) else order ρ l (next y p) := by
  by_cases a : m.1 = ρ.old <;> by_cases b : m.2 ∈ ρ.signers <;> simp [order, line, h, a, b]
theorem heads_spec : (heads n ρ l p).Nodup ∧ ∀ j ∈ heads n ρ l p, j ∈ honest p.2 ρ := by
  induction l generalizing p with
  | nil => simp [heads]
  | cons y l ih =>
    have sub := sdiff_subset_sdiff (subset_refl ρ.signers) ((grows_next y p).fallen ρ.old)
    rw [heads]
    split_ifs
    exacts [⟨ih.1, fun j u => sub (ih.2 j u)⟩, ⟨order_nodup, fun j u => sub (mem_order.1 u)⟩]
end Graupel.Reshare.Moves.Deal
