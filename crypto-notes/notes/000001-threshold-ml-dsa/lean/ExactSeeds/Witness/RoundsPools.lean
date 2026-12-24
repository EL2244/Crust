import ExactSeeds.Proof.RoundsPools
import ExactSeeds.Witness.RoundsViews
/-! # Witnesses at the pools of the specification: they meet `Pooled`, and miss `Stocked` -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Batch ExactSeeds.Proof ExactSeeds.Proof.Batch
open Common hiding law

theorem pool_sizes : longLines 1280 = 1502 ∧ longLines 512 = 610 ∧ shortLines 116 = 137 := by
  have e {n j : ℕ} (h : j * j ≤ n ∧ n < (j + 1) * (j + 1)) : n.sqrt = j := (Nat.eq_sqrt.2 h).symm
  rw [longLines, longLines, shortLines, e (j := 35) (by norm_num), e (j := 22) (by norm_num), e (j := 10) (by norm_num)]
  norm_num
/-- Control: a pool of nonce lines, also with 30 more lines to fill a group, is below the margins of `Stocked` for all of its places. -/
theorem poolsMissStocks (n e : ℕ) (pos : 0 < n) (few : e ≤ 30) : ¬ Covers [(1196, 92), (1162, 214), (1151, 456)] (longLines n + e) n := by
  have a := Nat.sqrt_le n
  simp only [Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  unfold longLines
  generalize n.sqrt = j at *
  have b (c : ℕ) : 2 * c * j ≤ n + c * c := by nlinarith [sq_nonneg ((j : ℤ) - c)]
  have := b 10
  have := b 28
  have := b 62
  omega
/-- The lines of the pools for a request. -/
def poolLines {N : ℕ} (r : BatchReq N) : ℕ := longLines (768 * r.kept + 512 * r.fresh)
def poolDigits {N : ℕ} (r : BatchReq N) (u : Use) : ℕ := shortLines ((layouts u.1).slots * made r u.1)
/-- For any pieces of the corrupt dealers there are a session and true entries that meet the premises of `SignsAtPools` for `k` attempts and
those of `CarriedAtPools`. The two batches of the carried part have 1,502 and 610 nonce lines, and no batch meets `Stocked` for all its parts. -/
def AtPools {Γ : Profile} {G : Program Γ.N} (Δ : Dealing G) (C : Finset (Fin Γ.N)) (k : ℕ) : Prop :=
  ∀ (a : Rho × Mat) (s : Pair) (msg : Bytes) (p p' : Δ.Pieces), size s.1 ≤ 4 → size s.2 ≤ 4 → ∃ x, x.msg = msg ∧ Γ.σ = design ∧
    (∃ e, e.pieces = p ∧ Honest C s x (x.first k k) e ∧ Pooled G (x.first k k) ∧ ¬ Stocked G (x.first k k) k) ∧
    ∃ e e' : Entering Δ, e.pieces = p ∧ e'.pieces = p' ∧ Honest C s x (x.first 1 1) e ∧ e'.True (second x) ∧ Γ.carry = true ∧
      Pooled G (x.first 1 1) ∧ Pooled G (second x) ∧ G.lines (x.first 1 1) = 1502 ∧ G.lines (second x) = 610 ∧ ¬ Stocked G (second x) 1
theorem atPools_of {f k c : ℕ} {Δ : Dealing (onCodes (allOnline f).N f c poolLines poolDigits)} {C : Finset (Fin (allOnline f).N)}
    (h : Suits (allOnline f) (onCodes _ f c poolLines poolDigits)) (hC : #C ≤ f) (pos : 0 < k) (few : k ≤ 64)
    (ties : ∀ r p F D, ∃ y, Δ.Tie r p F y D) : AtPools (Γ := allOnline f) Δ C k := fun a s msg p p' h1 h2 => by
  obtain ⟨x₀, rfl, F⟩ := fits_met (ρ := Δ.rule) h.1 (⟨a.2, 0, ⟨∅, none, 0, 0, 0, []⟩, p, fun _ => none, .blank⟩, .blank) hC h1 h2 msg
  let x : Completes.Session (allOnline f) Δ.rule := { x₀ with named := (Δ.known p).named }
  choose y hy using ties
  let e (r p) : Entering Δ := ⟨p, fun F o => y r p F (if F = .round then o.diff else 0)⟩
  have hon (r) : Honest C s x r (e r p) := ⟨⟨F.1, F.2, F.3, fun g i => let r := named_range (Δ.known p) g i
    ⟨r.1, r.2.trans_eq (by rw [h.2.2.2])⟩, F.5⟩, h, fun _ _ => hy .., rfl⟩
  have size (k P) : made (x.first k k) P = k := by cases P <;> simp [made, Completes.Session.first]
  refine ⟨x, rfl, rfl, ⟨e _ p, rfl, hon _, ⟨fun P => (size k P).trans_le few, le_rfl, fun _ => le_rfl⟩, fun c => ?_⟩, e _ p, e _ p', rfl, rfl,
    hon _, fun _ _ => hy .., rfl, ⟨fun P => (size 1 P).trans_le (by norm_num), le_rfl, fun _ => le_rfl⟩,
    ⟨fun P => by cases P <;> simp [made, second], le_rfl, fun _ => le_rfl⟩, pool_sizes.1, pool_sizes.2.1, fun c => ?_⟩
  · exact poolsMissStocks (768 * k + 512 * k) 0 (by omega) (by omega) (by simpa [poolLines, Completes.Session.first] using c.1)
  · exact poolsMissStocks 512 0 (by omega) (by omega) (by simpa [poolLines, second] using c.1)
/-- Among nine holders with any four corrupt, and among seventeen with any eight, on the circulant codes, for 1 to 64 attempts. -/
theorem poolsMet (k : ℕ) (pos : 0 < k) (few : k ≤ 64) :
    (∀ groups (C : Finset (Fin 9)) (h : #C ≤ 4), AtPools (Γ := allOnline 4)
      ((nine C h).dealing (lines := poolLines) (digits := poolDigits) (by norm_num) groups) C k) ∧
    ∀ groups (C : Finset (Fin 17)) (h : #C ≤ 8), AtPools (Γ := allOnline 8)
      ((codedSeventeen C h).dealing (lines := poolLines) (digits := poolDigits) (by norm_num) groups) C k :=
  ⟨fun _ _ h => atPools_of ⟨allOnline_valid (by norm_num), onCodes_sound _ (by norm_num) (by norm_num) .., rfl, rfl⟩ h pos few (codedTies _ _ _),
    fun _ _ h => atPools_of ⟨allOnline_valid (by norm_num), onCodes_sound _ (by norm_num) (by norm_num) .., rfl, rfl⟩ h pos few
      (codedTies _ _ _)⟩
end ExactSeeds.Witness
