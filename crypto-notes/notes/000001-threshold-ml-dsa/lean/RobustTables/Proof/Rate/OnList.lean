import RobustTables.Proof.Rate.Plan
import Common.Tools.OracleTable
import Common.Tools.Encoding

/-! # A fresh coin, and tools for code that reads cells -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open Moulin (Digits)
open scoped ENNReal
variable {p : Profile} {α β : Type}

/-! ## Calls and results -/
section
variable {Q : Type} {R : Q → Type} {t : Q → Prop}
theorem Only.bind {c : Prog Q R α} {k : α → Prog Q R β} (h : Only t c) (hk : ∀ a, Only t (k a)) : Only t (c >>= k) := by
  induction c with
  | ret a => exact hk a
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {c : Prog Q R α} (f : α → β) (h : Only t c) : Only t (f <$> c) := h.bind fun _ => trivial
theorem Only.call {x : Q} (h : t x) : Only t (call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem Only.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only t (f i)) : Only t (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.mono {t' : Q → Prop} (e : ∀ x, t x → t' x) {c : Prog Q R α} (h : Only t c) : Only t' c := by
  induction c with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem leaves_bind {u : β → Prop} (c : Prog Q R α) {k : α → Prog Q R β} (hk : ∀ a, Leaves u (k a)) : Leaves u (c >>= k) := by
  induction c with
  | ret a => exact hk a
  | draw l f ih => exact ih
  | ask x f ih => exact ih
theorem leaves_map {u : α → Prop} {v : β → Prop} {f : α → β} (e : ∀ a, u a → v (f a)) {c : Prog Q R α} (h : Leaves u c) : Leaves v (f <$> c) := by
  induction c with
  | ret a => exact e a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun r => ih r (h r)
/-- Points that the code does not call keep their entries. -/
theorem Only.stays (ν : (x : Q) → PMF (R x)) {c : Prog Q R α} (h : Only t c) (T : Tab R) :
    ∀ r ∈ (lawWith (ro ν) c T).support, ∀ z, ¬ t z → r.2 z = T z := by
  induction c generalizing T with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l f ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b) T r hr
  | ask x f ih =>
    intro r hr z hz
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih a.1 (h.2 _) a.2 r hr z hz, (mem_ro ν ha).1, update_of_ne (by rintro rfl; exact hz h.1)]
end
theorem only_pickAt (A : Mat) (l l' : Listing p) (κ : Toss) (mu : Bytes) (i : ℕ) (w : Digits) : Only (Look.In l') (pickAt A l κ mu i w) :=
  (Only.call trivial).bind fun _ => Only.map _ (.each fun _ => Only.map _ ((Only.call trivial).bind fun _ => (Only.call trivial).bind fun _ => trivial))
theorem only_onList (key : Key) (l : Listing p) {f : Toss → Bytes → Reader p β} (h : ∀ κ mu, Only (Look.In l) (f κ mu)) : Only (Look.In l) (onList key l f) :=
  ⟨rfl, fun κ => ⟨trivial, fun _ => ⟨trivial, fun _ => h κ _⟩⟩⟩
theorem leaves_onList (key : Key) (l : Listing p) {u : β → Prop} {f : Toss → Bytes → Reader p β} (h : ∀ κ mu, Leaves u (f κ mu)) : Leaves u (onList key l f) :=
  leaves_bind _ fun κ => leaves_bind _ (h κ)

/-! ## Means -/
variable (key : Key) (s : Faces p) (T : Tab (Cell.Val (p := p)))
theorem expect_eq (c : Reader p ℝ≥0∞) : expect key s T c = mean (lawWith (ro Cell.law) (c.via (fromCells key s)) T) (·.1) := by
  rw [expect, lazy_eq_lawWith, mean_map]; rfl
theorem expect_pure (a : ℝ≥0∞) : expect key s T (pure a) = a := mean_pure _ _
theorem expect_bind (c : Reader p α) (k : α → Reader p ℝ≥0∞) :
    expect key s T (c >>= k) = mean (lawWith (ro Cell.law) (c.via (fromCells key s)) T) fun r => expect key s r.2 (k r.1) := by
  simp only [expect_eq, via_bind, mean_lawWith_seq]
theorem expect_add (a : ℝ≥0∞) (c : Reader p ℝ≥0∞) : expect key s T ((a + ·) <$> c) = a + expect key s T c := by
  simp only [expect_eq, via_map, mean_lawWith_map]
  rw [mean_add, mean_const]
theorem expect_le {M : ℝ≥0∞} {c : Reader p ℝ≥0∞} (h : Leaves (· ≤ M) c) : expect key s T c ≤ M := by
  rw [expect_eq, lawWith_via]; exact mean_le _ (lawWith_leaves h T)
theorem bits_eq (n : ℕ) : ENNReal.ofReal (bits n) = 1 / 2 ^ n := by
  rw [Honest.bits_nat, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]

/-- Few coins have a shift in the table. -/
theorem few_coins {N : ℕ} (hT : Tab.size T ≤ N) (l : Listing p) :
    mean (unif Toss) (fun κ => ind (∃ i, T (.shift κ l i) ≠ none)) ≤ .ofReal (N * bits 512) := by
  let g : Cell p → Toss := fun | .shift κ .. => κ | _ => 0
  refine (mean_ind_mono _ (E' := fun κ => κ ∈ g '' Tab.dom T) fun κ _ ⟨i, h⟩ => ⟨_, h, rfl⟩).trans
    ((mean_unif_set _ N ((Set.encard_image_le ..).trans hT)).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, show (512 : ℝ) = (512 : ℕ) by norm_num, bits_eq, mul_one_div]
  exact congrArg _ card_Dig
/-- **A fresh coin.** The code after the coin and the digest finds no shift under this coin, but for a small chance. -/
theorem onList_le {N : ℕ} {l : Listing p} {f : Toss → Bytes → Reader p ℝ≥0∞} {b M : ℝ≥0∞} (hT : Tab.size T ≤ N) (hc : l.coin ∈ s.coins)
    (h0 : T (.coin l.coin) = none) (top : ∀ κ mu, Leaves (· ≤ M) (f κ mu))
    (fresh : ∀ κ mu (T' : Tab (Cell.Val (p := p))), mu.length = 64 → Tab.size T' ≤ (N + 3 : ℕ) → (∀ i, T' (.shift κ l i) = none) →
      (∀ z, (∀ x, z ≠ .hash x) → z ≠ .coin l.coin → T' z = T z) → expect key s T' (f κ mu) ≤ b) :
    expect key s T (onList key l f) ≤ b + M * .ofReal (N * bits 512) := by
  rw [onList, expect_bind, see, via_call, fromCells, if_pos hc, cell, lawWith_call, ro_none _ h0, mean_map]
  refine le_trans (mean_mono _ (g' := fun κ => b + M * ind (∃ i, T (.shift κ l i) ≠ none)) fun κ _ => ?_) ?_
  swap
  · rw [mean_add, mean_const, mean_mul]
    exact add_le_add_right (mul_le_mul_right (few_coins T hT l) _) _
  by_cases g : ∃ i, T (.shift κ l i) ≠ none
  · rw [ind_pos g, mul_one]
    exact le_add_left (expect_le _ _ _ (leaves_bind _ (top κ)))
  rw [expect_bind, via_digest']
  refine le_add_right (mean_le _ fun r hr => ?_)
  have calls : Law.Calls (fun _ => true) (digest (fun x => (see (.hash x)).via (fromCells key s)) key.pub.pk l.msg) 2 :=
    ⟨one_le_two, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩
  have only : Only (fun z => ∃ x, z = Cell.hash x) (digest (fun x => (see (.hash x)).via (fromCells key s)) key.pub.pk l.msg) :=
    ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩
  have len : Leaves (·.length = 64) (digest (fun x => (see (.hash x)).via (fromCells key s)) key.pub.pk l.msg) := fun _ _ => length_take64 _
  have same (z) (a : ∀ x, z ≠ .hash x) (c : z ≠ .coin l.coin) : r.2 z = T z := by
    rw [only.stays _ _ r hr z fun ⟨x, e⟩ => a x e]; exact update_of_ne c ..
  refine fresh κ _ _ (lawWith_leaves len _ r hr) ?_ (fun i => (same (.shift κ l i) nofun nofun).trans (by_contra fun e => g ⟨i, e⟩)) same
  refine (ro_table_grows _ calls (fun _ => rfl) _ r hr).trans ?_
  refine (add_le_add_left ((Tab.size_update_le ..).trans (add_le_add_left hT _)) _).trans (le_of_eq ?_)
  push_cast; ring

end RobustTables.Rate
