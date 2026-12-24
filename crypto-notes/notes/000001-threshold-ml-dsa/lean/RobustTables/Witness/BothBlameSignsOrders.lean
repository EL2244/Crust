import RobustTables.Witness.Rows.CountsList

/-! # The orders of the coordinator at which an honest holder may sign

These are the orders for accounts, the first half of (D3) and the run for `u`. A list has at most two of them, and a batch has at most one and two more for each audited attempt. -/
noncomputable section
namespace RobustTables.Witness.Signing
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Counts
section General
variable {Q α β σ ι ε : Type} {R : Q → Type} {w : Q → ℕ} {n : ℕ}
theorem free_all (c : Prog Q R α) : Takes (fun _ => 0) c 0 := by
  induction c with
  | ret x => exact .pure trivial
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨le_rfl, ih⟩
theorem skip {c : Prog Q R α} {f : α → Prog Q R β} {P} (h : Takes w c 0) (hf : ∀ x, Cost w (f x) n P) : Cost w (c >>= f) n P := .step h (Nat.zero_le _) hf
theorem skip' {c : ExceptT ε (Prog Q R) α} {f : α → ExceptT ε (Prog Q R) β} {P} (h : Pays w c 0 fun _ _ => True) (hf : ∀ x, Pays w (f x) n P) : Pays w (c >>= f) n P :=
  .step h (Nat.zero_le _) hf
theorem free_each {k : ℕ} {f : Fin k → Prog Q R α} (hf : ∀ i, Takes w (f i) 0) : Takes w (each k f) 0 := Cost.each hf
theorem free_mapM {f : ι → Prog Q R α} (hf : ∀ i, Takes w (f i) 0) (l : List ι) : Takes w (l.mapM f) 0 := Cost.mapM hf l
theorem free_forM {f : ι → Prog Q R Unit} (hf : ∀ i, Takes w (f i) 0) (l : List ι) : Takes w (l.forM f) 0 := Cost.forM hf l
theorem free_foldlM {f : σ → ι → Prog Q R σ} (hf : ∀ s i, Takes w (f s i) 0) (l : List ι) (s : σ) : Takes w (l.foldlM f s) 0 := Cost.foldlM hf l s
end General
variable {p : Profile} {X : Firm p} {r : ℕ}

/-- The weight `r` lies on the orders at which an honest holder may sign. -/
def mark (X : Firm p) (r : ℕ) : Bytes ⊕ X.Order → ℕ
  | .inr (.account ..) | .inr (.round _ (.sign ..)) | .inr (.settle _ (some _)) => r
  | _ => 0
theorem order_takes (x : X.Order) {a : ℕ} (h : mark X r (.inr x) = a) : Takes (mark X r) (order x) a := h ▸ Cost.call (Sum.inr x)
theorem hashed_free (z : Bytes) : Takes (mark X r) (hashed z) 0 := Cost.call (w := mark X r) (Sum.inl z)
theorem orders_pays (x : X.Order) {a : ℕ} (h : mark X r (.inr x) = a) : Pays (mark X r) (orders x) a fun _ _ => True := .lift (order_takes x h)
theorem does_pays {α : Type} {x : X.Office α} {a : ℕ} (h : Takes (mark X r) x a) : Pays (mark X r) (does x) a fun _ _ => True := .lift h
theorem raise_pays (e : Event p) (n : ℕ) : Pays (mark X r) (raise e) n fun _ _ => True := by
  unfold raise; split; exacts [.throw _, .pure trivial]
theorem round_pays (S : Finset p.Party) (x : X.Round) {a : ℕ} (h : mark X r (.inr (.round S x)) = a) : Pays (mark X r) (Firm.round S x) a fun _ _ => True :=
  .step (orders_pays _ h) le_rfl fun _ => skip' (raise_pays _ _) fun _ => .pure trivial
theorem verdicts_takes (S : Finset p.Party) (c) : Takes (mark X r) (verdicts S c) r := .map (order_takes _ rfl)
theorem accounts_pays (S : Finset p.Party) (c) : Pays (mark X r) (accounts S c) r fun _ _ => True := .step (.lift (verdicts_takes S c)) le_rfl fun _ => raise_pays ..
theorem settle_pays (b K) {a : ℕ} (h : mark X r (.inr (.settle b K)) = a) : Pays (mark X r) (settle b K) a fun _ _ => True :=
  .step (orders_pays _ h) le_rfl fun r => by cases r; exacts [.pure trivial, .throw _]

/-! ## A batch -/
theorem examine_pays (S K s a slot c y) : Pays (mark X r) (examine S K s a slot c y) (2 * r) fun _ _ => True := by
  unfold examine
  refine skip' (orders_pays _ rfl) fun w => ?_
  extract_lets said rest
  have last (n) (h : r ≤ n) : Pays (mark X r) (rest ()) n fun _ _ => True := by
    refine skip' (raise_pays _ _) fun _ => ?_
    split
    · refine skip' (round_pays _ _ rfl) fun z => ?_
      dsimp only
      split
      exacts [.step (accounts_pays ..) h fun _ => raise_pays .., raise_pays ..]
    · exact .pure trivial
  split
  exacts [.step (accounts_pays ..) (by omega) fun _ => last _ (by omega), last _ (by omega)]
theorem rootOf_free (A b K j o) : Takes (mark X r) (rootOf A b K j o) 0 := by
  refine skip (free_mapM (fun a => ?_) _) fun _ => order_takes _ rfl
  split
  · refine skip (skip (order_takes _ rfl) fun _ => skip (free_each fun _ => ?_) fun _ => .pure trivial) fun _ => order_takes _ rfl
    split
    exacts [order_takes _ rfl, .pure trivial]
  · exact order_takes _ rfl
theorem card_audited {A K : Finset ℕ} {n : ℕ} (h : K ∈ (subsets A n).support) : #K ≤ n := by
  unfold subsets at h
  split at h
  · exact (mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff ..).1 h)).2.le
  · rw [(PMF.mem_support_pure_iff ..).1 h]; exact Nat.zero_le _
theorem prepare_pays (A b size) : Pays (mark X r) (prepare A b size) (r + size * (2 * r)) fun _ _ => True := by
  rw [prepare]
  refine skip' (orders_pays _ rfl) fun _ => skip' (settle_pays _ _ rfl) fun _ => skip' (round_pays _ _ rfl) fun _ => skip' (orders_pays _ rfl) fun _ =>
    .bind (.lift (.sample fun K hK => ?_))
  have c := Nat.mul_le_mul_right (2 * r) (K.length_toList.trans_le (card_audited hK))
  refine .step (settle_pays _ _ (a := r) rfl) (by omega) fun _ => skip' (round_pays _ _ rfl) fun _ => .bind (.lift (.sample fun _ _ => ?_))
  refine skip' (round_pays _ _ rfl) fun _ => .step (.forM (fun _ => examine_pays ..) _) (by omega) fun _ => ?_
  refine skip' (does_pays (free_each fun _ => rootOf_free ..)) fun _ => skip' (raise_pays _ _) fun _ => ?_
  exact .mono (.mapM (a := 0) (fun _ => skip' (orders_pays _ rfl) fun _ => .pure trivial) _) (Nat.zero_le _)

/-! ## A list -/
attribute [local irreducible] Cost Pays
theorem dispute_pays (W : X.Walk) : Pays (mark X r) (dispute W) (2 * r) fun _ _ => True := by
  unfold dispute
  refine skip' (round_pays _ _ rfl) fun ψ => ?_
  extract_lets rest
  have last (n) (h : r ≤ n) : Pays (mark X r) (rest ()) n fun _ _ => True := (accounts_pays ..).mono h
  split
  · split
    refine .step (round_pays _ _ (a := r) rfl) (by omega) fun _ => skip' (orders_pays _ rfl) fun _ => ?_
    refine skip' (does_pays (Cost.map (free_mapM (fun _ => Cost.map (order_takes _ rfl)) _))) fun _ => skip' (orders_pays _ rfl) fun _ => ?_
    exact skip' (raise_pays _ _) fun _ => last _ (by omega)
  · exact last _ (by omega)
theorem laneTest_takes (v i c key S ok) : Takes (mark X r) (laneTest v i c key S ok) r := by
  unfold laneTest
  refine .bind (.sample fun _ _ => skip (order_takes _ rfl) fun _ => skip (order_takes _ rfl) fun _ => ?_)
  dsimp only
  split
  exacts [.pure trivial, .step (verdicts_takes ..) le_rfl fun _ => .pure trivial]
theorem rescue_takes (v i c key Z) : Takes (mark X r) (rescue v i c key Z) (2 * r) := by
  unfold rescue
  refine .step (laneTest_takes ..) (by omega) fun _ => ?_
  split
  · exact .pure trivial
  refine skip (order_takes _ rfl) fun _ => ?_
  dsimp only
  split
  exacts [.pure trivial, .step (laneTest_takes ..) (by omega) fun _ => .pure trivial]
variable (pk : Public) (sumOf : Name → Vec 5 Fq)
theorem candidates_free (l toss i) : Takes (mark X r) (candidates pk l toss i) 0 :=
  skip (order_takes _ rfl) fun _ => skip (.digest hashed_free ..) fun _ => skip (free_each fun _ => .challengeOf hashed_free ..) fun _ => .pure trivial
theorem assembled_free (v i z) : Takes (mark X r) (assembled pk sumOf v i z) 0 := skip (candidates_free ..) fun _ => .pure trivial
theorem met_free (v i key t) : Takes (mark X r) (met v i key t) 0 := skip (free_each fun _ => order_takes _ rfl) fun _ => .pure trivial
/-- Accounts and disputes are paid only if the list ends. -/
theorem release_pays (m) (l : List ℕ) (W : X.Walk) : Pays (mark X r) (release pk sumOf m l W) (2 * r) fun y n => ∀ W', y = .inl W' → 2 * r ≤ n := by
  induction l generalizing W with
  | nil => exact .pure fun _ _ => le_rfl
  | cons n rest ih =>
    rw [release]
    refine skip' (does_pays (free_each fun _ => order_takes _ rfl)) fun b => ?_
    extract_lets inner total W₁
    refine skip' (does_pays (met_free ..)) fun _ => skip' (does_pays (met_free ..)) fun _ => ?_
    split
    · exact ih _
    split
    · refine skip' (does_pays (free_each fun _ => order_takes _ rfl)) fun _ => ?_
      refine skip' (does_pays (assembled_free ..)) fun _ => skip' (does_pays (.accepts hashed_free ..)) fun _ => ?_
      split
      · exact skip' (orders_pays _ rfl) fun _ => .pure nofun
      refine .step (does_pays (rescue_takes ..)) le_rfl fun _ => ?_
      split
      exacts [.pure nofun, skip' (does_pays (assembled_free ..)) fun _ => .pure nofun]
    · exact .step (dispute_pays W₁) le_rfl fun _ => skip' (raise_pays _ _) fun _ => .pure nofun
theorem rounds_pays (toss) (plan : List ℕ) (D) (W : X.Walk) : Pays (mark X r) (Firm.rounds pk sumOf toss plan D W) (2 * r) fun _ _ => True := by
  induction plan generalizing D W with
  | nil => exact .pure trivial
  | cons more plan ih =>
    rw [Firm.rounds]
    refine skip' (does_pays (free_mapM (fun _ => Cost.map (candidates_free ..)) _)) fun _ => ?_
    split
    · exact .step (dispute_pays W) le_rfl fun _ => .pure trivial
    extract_lets v
    refine skip' (round_pays _ _ rfl) fun m => ?_
    extract_lets t all W₁ rest
    have last (fit) : Pays (mark X r) (rest fit) (2 * r) fun _ _ => True := by
      simp only [rest]
      split
      · refine .bind ((release_pays pk sumOf m _ W₁).imp fun y n hy => ?_)
        cases y with
        | inr e => exact .pure trivial
        | inl W' => exact (ih _ W').mono (hy W' rfl)
      · exact .step (dispute_pays W₁) le_rfl fun _ => skip' (raise_pays _ _) fun _ => .pure trivial
    split
    exacts [skip' (does_pays (met_free ..)) fun _ => last _, last _]
theorem serve_takes (l : Listing p) (plan : List ℕ) : Takes (mark X r) (Firm.serve pk sumOf l plan) (2 * r) := by
  rw [Firm.serve]
  refine .step (a := 2 * r) (Pays.run (P := fun _ _ => True) (skip' (round_pays _ _ rfl) fun m => ?_)) le_rfl fun _ => skip (order_takes _ rfl) fun _ => .pure trivial
  dsimp only
  split
  exacts [rounds_pays .., .step (dispute_pays _) le_rfl fun _ => .pure trivial]

/-! ## A session -/
variable {Q c : ℕ} {next : Books p → Turn p} (two : 2 ≤ c) (few : ∀ B b a, next B = .batch b a → 2 * a + 1 ≤ c)
include two few
theorem session_takes (n : ℕ) (B : Books p) : Takes (mark X r) (session pk Q next n B) (n * (c * r)) := by
  induction n generalizing B with
  | zero => exact .pure trivial
  | succ n ih =>
    have rest (B) : Takes (mark X r) (session pk Q next n B) (n * (c * r) + c * r) := (ih B).mono (Nat.le_add_right ..)
    rw [Nat.add_one_mul, session]
    dsimp only
    split
    · split
      · rename_i b a e
        refine .step (.map ((prepare_pays _ _ _).run.mono (n := c * r) ?_)) (by omega) fun _ => (ih _).mono (by omega)
        exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_right r (few _ _ _ e))
      · exact .step (.map ((serve_takes pk _ _ _).mono (n := c * r) (Nat.mul_le_mul_right r two))) (by omega) fun _ => (ih _).mono (by omega)
      · exact .bind (.pure (rest _))
    · exact .bind (.pure (rest _))
theorem coordinator_takes (n : ℕ) : Takes (mark X r) (coordinator X Q next n) (n * (c * r)) :=
  skip (order_takes _ rfl) fun y => by cases y; exacts [.pure trivial, session_takes _ two few n _]

end RobustTables.Witness.Signing
