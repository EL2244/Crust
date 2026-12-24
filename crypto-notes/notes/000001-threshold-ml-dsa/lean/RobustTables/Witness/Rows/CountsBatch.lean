import RobustTables.Statement.Progress
import RobustTables.Witness.Rows.CountsCost

/-! # What the orders of the coordinator cost -/
noncomputable section
namespace RobustTables.Witness.Counts
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p}

/-- The cost of a word to the cheaters, of a call of `H`, of a call of another oracle or a test on a key, and of another move. -/
structure Price where (c u v t : ℕ)
/-- A word, and one move for each holder. -/
def Price.r (k : Price) (p : Profile) : ℕ := k.c + p.N * k.t
/-- A bound on the moves of an honest party in a round. -/
def answers : X.Round → ℕ | .opens b _ => 1 + 3 * (X.items b).length | .sums K _ => #K | .sign .. => 2 | _ => 1
/-- A bound on the moves of an honest party at a notice. -/
def follows : X.Notice → ℕ | .ready b => 1 + (X.items b).length | _ => 1
/-- What the network spends on an order. -/
def fee (X : Firm p) (k : Price) : Bytes ⊕ X.Order → ℕ
  | .inl _ => k.u
  | .inr .key => 2 * k.c + 2 * k.t
  | .inr (.plus ..) | .inr (.pads ..) => k.t
  | .inr (.early _) | .inr (.late _) | .inr (.hash _) => k.v
  | .inr (.make b) => (X.items b).length * (3 * k.c + 2 * k.t)
  | .inr (.settle ..) | .inr (.pair ..) => k.c + k.t
  | .inr (.round _ r) => k.c + answers r * (p.N * k.t)
  | .inr (.notice _ x) => k.c + follows x * (p.N * k.t)
  | .inr (.account ..) => k.r p
variable {k : Price}

theorem order_takes (x : X.Order) {a : ℕ} (h : fee X k (.inr x) = a) : Takes (fee X k) (order x) a := h ▸ Cost.call (Sum.inr x)
theorem hashed_takes (z : Bytes) : Takes (fee X k) (hashed z) k.u := Cost.call (w := fee X k) (Sum.inl z)
theorem early_takes (z) : Takes (fee X k) (order (.early z)) k.v := order_takes _ rfl
theorem late_takes (z) : Takes (fee X k) (order (.late z)) k.v := order_takes _ rfl
theorem hash_takes (z) : Takes (fee X k) (order (.hash z)) k.v := order_takes _ rfl
theorem one (k : Price) : k.c + 1 * (p.N * k.t) = k.r p := by rw [one_mul, Price.r]
theorem orders_pays (x : X.Order) {a : ℕ} (h : fee X k (.inr x) = a) : Pays (fee X k) (orders x) a fun _ _ => True := .lift (order_takes x h)
theorem does_pays {α : Type} {x : X.Office α} {a : ℕ} (h : Takes (fee X k) x a) : Pays (fee X k) (does x) a fun _ _ => True := .lift h
theorem raise_pays (e : Event p) : Pays (fee X k) (raise e) 0 fun _ _ => True := by
  unfold raise; split; exacts [.throw _, .pure trivial]
theorem raise_last (e : Event p) (n : ℕ) : Pays (fee X k) (raise e) n fun _ _ => True := (raise_pays e).mono (Nat.zero_le _)
theorem round_pays (S : Finset p.Party) (r : X.Round) {a : ℕ} (h : fee X k (.inr (.round S r)) = a) :
    Pays (fee X k) (Firm.round S r) a fun _ _ => True :=
  .step (orders_pays _ h) le_rfl fun _ => .step (raise_pays _) (Nat.zero_le _) fun _ => .pure trivial
theorem verdicts_takes (S : Finset p.Party) (c) : Takes (fee X k) (verdicts S c) (k.r p) := .map (order_takes _ rfl)
theorem accounts_pays (S : Finset p.Party) (c) : Pays (fee X k) (accounts S c) (k.r p) fun _ _ => True :=
  .step (.lift (verdicts_takes S c)) le_rfl fun _ => raise_last ..
theorem settle_pays (b K) : Pays (fee X k) (settle b K) (k.c + k.t) fun _ _ => True :=
  .step (orders_pays _ rfl) le_rfl fun r => by cases r; exacts [.pure trivial, .throw _]

/-! ## A batch -/
theorem examine_pays (S K s a slot c y) : Pays (fee X k) (examine S K s a slot c y) (k.v + 3 * k.r p) fun _ _ => True := by
  unfold examine
  refine .step (.lift (early_takes _)) (by omega) fun w => ?_
  extract_lets said rest
  have last (n) (h : 2 * k.r p ≤ n) : Pays (fee X k) (rest ()) n fun _ _ => True := by
    refine .step (raise_pays _) (Nat.zero_le _) fun _ => ?_
    split
    · refine .step (round_pays _ _ (one k)) (by omega) fun z => ?_
      dsimp only
      split
      exacts [.step (accounts_pays ..) (by omega) fun _ => raise_last .., raise_last ..]
    · exact .pure trivial
  split
  exacts [.step (accounts_pays ..) (by omega) fun _ => last _ (by omega), last _ (by omega)]
theorem remake_takes (A a j c) : Takes (fee X k) (remake (fun z => order (.early z)) A a j c) (k.v + p.N * k.v) :=
  .seq (early_takes _) fun _ => .step (.each fun _ => by split; exacts [early_takes _, .pure trivial]) le_rfl fun _ => .pure trivial
theorem attempts_le (b) : (X.attempts b).length ≤ (X.items b).length := List.length_filterMap_le ..
theorem leaves_le (b j) : (X.leaves b j).length ≤ (X.items b).length := (List.length_filter_le ..).trans (attempts_le b)
theorem rootOf_takes (A b K j o) : Takes (fee X k) (rootOf A b K j o) ((X.items b).length * (2 * k.v + p.N * k.v) + k.v) := by
  refine .seq ((Cost.mapM (fun a => ?_) _).mono (Nat.mul_le_mul_right _ (leaves_le b j))) fun _ => early_takes _
  split
  exacts [.step (remake_takes ..) (by omega) fun _ => (early_takes _).mono (by omega), (early_takes _).mono (by omega)]
theorem card_subsets {A K : Finset ℕ} {n : ℕ} (h : K ∈ (subsets A n).support) : #K ≤ #A := by
  unfold subsets at h
  split at h
  · exact card_le_card (mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff ..).1 h)).1
  · rw [(PMF.mem_support_pure_iff ..).1 h]; exact Nat.zero_le _
/-- The cost of a batch of at most `β` items. -/
def Price.batch (k : Price) (N β : ℕ) : ℕ := (7 * β + 6) * k.c + (β * (N + 1) ^ 2 + N) * k.v + (β * (9 * N + 2) + 3 * N + 2) * k.t
theorem prepare_pays (A b size) {β : ℕ} (h : (X.items b).length ≤ β) : Pays (fee X k) (prepare A b size) (k.batch p.N β) fun _ _ => True := by
  obtain ⟨I, hI⟩ : ∃ I, (X.items b).length = I := ⟨_, rfl⟩
  have e : k.batch p.N I =
      I * (3 * k.c + 2 * k.t) + 2 * (k.c + k.t) + k.r p + (k.c + (1 + I) * (p.N * k.t)) + (k.c + (1 + 3 * I) * (p.N * k.t)) + (k.c + I * (p.N * k.t)) +
        I * (k.v + 3 * k.r p) + p.N * (I * (2 * k.v + p.N * k.v) + k.v) + I * k.r p := by
    simp only [Price.batch, Price.r]; ring
  refine Pays.mono (a := k.batch p.N I) ?_ (by rw [← hI]; unfold Price.batch; gcongr)
  rw [e, prepare]
  refine .step (orders_pays _ (a := I * (3 * k.c + 2 * k.t)) (hI ▸ rfl)) (by omega) fun _ => ?_
  refine .step (settle_pays ..) (by omega) fun _ => ?_
  refine .step (round_pays _ _ (one k)) (by omega) fun _ => ?_
  refine .step (orders_pays _ (a := k.c + (1 + I) * (p.N * k.t)) (hI ▸ rfl)) (by omega) fun _ => .bind (.lift (.sample fun K hK => ?_))
  have c : #K ≤ I := (card_subsets hK).trans ((List.toFinset_card_le _).trans ((attempts_le b).trans hI.le))
  have c₁ := Nat.mul_le_mul_right (p.N * k.t) c
  have c₂ := Nat.mul_le_mul_right (k.v + 3 * k.r p) (K.length_toList.trans_le c)
  have c₃ := Nat.mul_le_mul_right (k.r p) ((List.length_filter_le (fun a => decide (a ∉ K)) _).trans ((attempts_le (X := X) b).trans hI.le))
  refine .step (settle_pays ..) (by omega) fun _ => ?_
  refine .step (round_pays _ _ (a := k.c + (1 + 3 * I) * (p.N * k.t)) (hI ▸ rfl)) (by omega) fun _ => .bind (.lift (.sample fun _ _ => ?_))
  refine .step (round_pays _ _ (a := k.c + #K * (p.N * k.t)) rfl) (by omega) fun _ => ?_
  refine .step (.forM (fun _ => examine_pays ..) _) (by omega) fun _ => ?_
  refine .step (does_pays (.each (a := I * (2 * k.v + p.N * k.v) + k.v) fun _ => hI ▸ rootOf_takes ..)) (by omega) fun _ => ?_
  refine .step (raise_pays _) (Nat.zero_le _) fun _ => ?_
  refine .mono (.mapM (a := k.r p) (fun _ => ?_) _) (by omega)
  exact .step (orders_pays _ (one k)) le_rfl fun _ => .pure trivial

end RobustTables.Witness.Counts
