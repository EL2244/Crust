import Seed.Proof.SessionUniqueMask
import Seed.Proof.UniqueHit
/-! # A field that opens another value holds a key that fits falsely -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable (σ r D) in
/-- The pad and mask that the true table asks at the address (j, h). -/
def target (v : V) (j h : F) : p.Pair v := if h = 0 then (truth σ r D j 0).1 v else
  column σ r D j h v - (((D.2 h).bind (· j)).map (·.2 v)).getD 0
variable (z σ r D) in
/-- The key κ fits its entry of the true table and gives a false point. -/
def Falsely (v : V) (j h : F) (κ : K) : Prop :=
  Spoils v (z.pad r v j h κ - target σ r D v j h) (trueTable σ r D).coin
variable (r D) in
def placesOf (j : F) : Finset F := if j ∈ dom (p := p) r.1 D.1 then {0} else dom (p := p) r.1 D.2

theorem column_congr (h : truth σ' r D = truth σ r D) : column σ' r D = column σ r D := by
  funext j x
  unfold column
  rw [h]
theorem Falsely.congr (h : truth σ' r D = truth σ r D) {v j i κ} (hf : Falsely z σ' r D v j i κ) :
    Falsely z σ r D v j i κ := by
  unfold Falsely target trueTable at hf ⊢
  dsimp only at hf ⊢
  rwa [column_congr h, h] at hf
theorem poly_col (v : V) (j : F) : Poly (p.f r.1 + 1) fun x => (column σ r D j x v).1 :=
  (poly_through_of (y := fun i x => (truth σ r D i x).1) _ (fun i => (poly_truth i).map (LinearMap.fst F _ _)) j).map
    ((LinearMap.fst F _ _).comp (LinearMap.proj (R := F) (φ := fun v => p.Pair v) v))
theorem poly_value (hw : w.Ok N B ε η) (hs : Settled r σ D) (v : V) : Poly (p.T r.1) (value σ r D v) := by
  have := (poly_through (w.base.low (p.T r.1) (dom (p := p) r.1 D.1)) fun i => (truth σ r D i 0).1).map
    ((LinearMap.fst F _ _).comp (LinearMap.proj (R := F) (φ := fun v => p.Pair v) v))
  rwa [(hw.low _ _ hs.1).2] at this

/-- A key that fits, and not falsely, gives the true point. -/
theorem gives_true (hw : w.Ok N B ε η) {v j h κ} (hj : j ∈ p.committee r.1) (hh : h ∈ placesOf r D j)
    (h1 : tag (trueTable σ r D).coin (z.pad r v j h κ) = ((trueTable σ r D).entry v j h).2)
    (h2 : ¬ Falsely z σ r D v j h κ) :
    (z.pad r v j h κ).1 + ((trueTable σ r D).entry v j h).1 = (column σ r D j h v).1 := by
  have key : tag (trueTable σ r D).coin (target σ r D v j h) = ((trueTable σ r D).entry v j h).2 ∧
      (target σ r D v j h).1 + ((trueTable σ r D).entry v j h).1 = (column σ r D j h v).1 := by
    unfold placesOf at hh
    split_ifs at hh with hd
    · obtain rfl := mem_singleton.1 hh
      simp only [target, trueTable, if_true, if_pos hd, value, true_and]
      abel
    · have h0 : h ≠ 0 := fun e => hw.zero r.1 (e ▸ (mem_dom.1 hh).1)
      simp only [target, trueTable, if_neg h0, if_pos (mem_sdiff.2 ⟨hj, hd⟩), tag_sub, true_and, Prod.fst_sub]
      abel
  have e : (z.pad r v j h κ - target σ r D v j h).1 = 0 := by
    by_contra e
    exact h2 ⟨(tag_sub _ _ _).trans (by rw [h1, key.1, sub_self]), e⟩
  rw [← key.2, sub_eq_zero.1 e]

/-- Outside Split, another value needs a key that was asked and fits falsely, at a place of a settled record. -/
theorem falsely_of_other (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) (h : OtherValue z (after rule z xs)) :
    ∃ r D ys v j h κ, ys <:+ xs ∧ (after rule z ys).record r = some D ∧ #((after rule z ys).C r) ≤ p.f r.1 ∧
      j ∈ p.committee r.1 ∧ h ∈ placesOf r D j ∧ (r, v, j, h, κ) ∈ (after rule z xs).book.asked ∧
      Falsely z (after rule z xs) r D v j h κ := by
  obtain ⟨t, ht, v, signers, J, ks, h1, h2, h3, h4⟩ := h
  obtain ⟨D, ys, a1, a2, a3, a4, a5⟩ := fixed_true hw hf ht
  generalize t.run = r at a2 a3 a4 a5 h3 h4
  subst a5
  by_contra hn
  refine h4 ⟨D, (le_after a1).record _ _ a2, ?_⟩
  have hs := a4.mono (inv_after hw) (le_after a1)
  have hr : ∀ j ∈ signers, Table.read (τ := w.τ) (trueTable (after rule z xs) r D) z.pad v j (J j) (ks j) =
      value (after rule z xs) r D v j := fun j hj => by
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := h3 j hj
    refine (through_congr (fun h hh => gives_true hw (h1 hj) (b1 hh) (b3 h hh) fun e =>
      hn ⟨r, D, ys, v, j, h, _, a1, a2, a3, h1 hj, b1 hh, b4 h hh, e⟩) 0).trans ?_
    by_cases hd : j ∈ dom (p := p) r.1 D.1
    · have e1 : J j ⊆ {0} := b1.trans (if_pos hd).le
      have e2 : #(J j) = 1 := b2.trans (if_pos hd)
      rw [eq_of_subset_of_card_le e1 (by simp [e2]), through_singleton]
      rfl
    · exact through_poly (poly_col v j) (b2.trans (if_neg hd)).ge 0
  exact (through_congr hr 0).trans (through_poly (poly_value hw hs v) h2.ge 0)

/-- The calls of H(pad; ·) on a path. -/
def padCalls : List w.Call → Finset (w.τ.Run × V × F × F × K)
  | [] => ∅
  | .hashPad r v j h κ :: xs => insert (r, v, j, h, κ) (padCalls xs)
  | _ :: xs => padCalls xs
theorem mem_padCalls {r v j h κ} : (r, v, j, h, κ) ∈ padCalls xs ↔ Call.hashPad r v j h κ ∈ xs := by
  induction xs with
  | nil => simp [padCalls]
  | cons x xs ih => cases x <;> simp [padCalls, ih]
theorem asked_subset : (bookAfter rule xs).asked ⊆ padCalls xs := by
  induction xs with
  | nil => exact Subset.refl _
  | cons x xs ih =>
    have e : bookAfter rule (x :: xs) = (bookAfter rule xs).step rule x := rfl
    rw [e, Book.step]
    split_ifs
    · cases x
      case hashPad => exact insert_subset_insert _ ih
      case tail => simp only [Book.move]; split_ifs <;> exact ih
      case testTail => simp only [Book.move]; split_ifs <;> exact ih
      all_goals exact ih
    · cases x
      case hashPad => exact ih.trans (subset_insert _ _)
      all_goals exact ih
theorem first_call {x : w.Call} (h : x ∈ xs) : ∃ ys, x :: ys <:+ xs ∧ x ∉ ys := by
  induction xs with
  | nil => cases h
  | cons y xs ih =>
    by_cases e : x ∈ xs
    · obtain ⟨ys, a, b⟩ := ih e
      exact ⟨ys, a.trans (List.suffix_cons _ _), b⟩
    · obtain rfl := (List.mem_cons.1 h).resolve_right e
      exact ⟨xs, List.suffix_rfl, e⟩

/-- The record of a member that has fixed its dealers is settled while at most f parties are exposed. -/
theorem settled_member (hw : w.Ok N B ε η) (hi : Inv z σ) {π : Pr} (h5 : 5 ≤ (σ.mem π).rank)
    (hc : #(σ.C (σ.run π)) ≤ p.f (w.attempt π)) : Settled (σ.run π) σ ((σ.mem π).counted, (σ.mem π).files) := by
  refine ⟨(hi.good π).dealers h5, fun i d hd => ?_⟩
  obtain ⟨⟨o, ho⟩, J, -, h2, h3⟩ := (hi.good π).counted i d hd
  refine ⟨((hi.good π).held i d o ho).1, J \ σ.C (σ.run π), ?_, fun j hj =>
    (h3 j (mem_sdiff.1 hj).1).resolve_left (mem_sdiff.1 hj).2⟩
  have := le_card_sdiff (σ.C (σ.run π)) J
  have := (hw.quorum (w.attempt π)).1
  change p.f (w.attempt π) + 1 ≤ _
  omega
/-- The call that sets a record is the round in which a member passes the echo. -/
theorem sets_record (hw : w.Ok N B ε η) {x : w.Call} (h0 : (after rule z xs).record r = none)
    (h1 : (after rule z (x :: xs)).record r = some D) : ∃ π i, x = .round π i ∧ (after rule z xs).run π = r ∧
      ((after rule z xs).mem π).last = some .echo ∧ (out z (after rule z xs) π i).isSome ∧
      D = (((after rule z xs).mem π).counted, ((after rule z xs).mem π).files) := by
  have hi : Inv z (after rule z xs) := inv_after hw
  have hi' : Inv z (after rule z (x :: xs)) := inv_after hw
  rw [after_cons] at h1 hi'
  generalize after rule z xs = σ at *
  cases x
  case round π i =>
    simp only [step] at h1 hi'
    split at h1
    · rename_i m y ho
      simp only [ho] at hi'
      dsimp only at h1
      split_ifs at h1 with hc
      · have g := ((hi'.good π).passed).1 (by simpa using hc.1)
        simp only [Function.update_self] at g
        have hl : (σ.mem π).last = some .echo := by
          by_cases h7 : (σ.mem π).rank < 7
          · unfold out at ho
            split_ifs at ho
            exact round_passes ho h7 g
          · refine absurd ?_ (hi.recorded π (not_lt.1 h7))
            rw [State.run, ← (out_ext ho).1.joins (by omega), ← hc.2.1, h0]
        have em : m = { σ.mem π with last := some .coin, passed := true } := by
          unfold out at ho
          split_ifs at ho
          exact round_echo hl ho
        subst em
        exact ⟨π, i, rfl, hc.2.1.symm, hl, by rw [ho]; rfl, (Option.some.inj h1).symm⟩
      · rw [h0] at h1; cases h1
    · rw [h0] at h1; cases h1
  case fix =>
    simp only [step] at h1
    split_ifs at h1 <;> (rw [h0] at h1; cases h1)
  all_goals (simp only [step] at h1; rw [h0] at h1; cases h1)
theorem first_record (h : (after rule z xs).record r = some D) : ∃ x ys, x :: ys <:+ xs ∧
    (after rule z ys).record r = none ∧ (after rule z (x :: ys)).record r = some D := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases e : (after rule z xs).record r with
    | none => exact ⟨x, xs, List.suffix_rfl, e, h⟩
    | some D' =>
      obtain rfl : D' = D := Option.some.inj (((le_step x).record _ _ e).symm.trans h)
      obtain ⟨y, ys, a, b⟩ := ih e
      exact ⟨y, ys, a.trans (List.suffix_cons _ _), b⟩
end Seed.Session.Frame
