import Seed.Proof.SessionUniqueAlg
/-! # The shift of one dealer's part of the coin, before a run's record is set -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable (r) in
/-- Dealer i₀'s sharing of its part of the coin gains the polynomial that is ξ at 0 and 0 on Z. -/
def coinShift (i₀ : F) (Z : Finset F) (ξ : p.Coin) : w.Shift := fun r' i x =>
  if r' = r ∧ i = i₀ then (0, through (insert 0 Z) (fun x => if x = 0 then ξ else 0) x) else 0
variable {i₀ : F} {Z : Finset F} {ξ ξ' : p.Coin}
theorem coinShift_fst (r' : w.τ.Run) (i x : F) : (coinShift r i₀ Z ξ r' i x).1 = 0 := by
  unfold coinShift
  split_ifs <;> rfl
theorem coinShift_other {r' : w.τ.Run} (h : r' ≠ r) (i x : F) : coinShift r i₀ Z ξ r' i x = 0 :=
  if_neg fun e => h e.1
theorem coinShift_add : coinShift r i₀ Z ξ + coinShift r i₀ Z ξ' = coinShift r i₀ Z (ξ + ξ') := by
  funext r' i x
  simp only [Pi.add_apply, coinShift]
  split_ifs
  · rw [Prod.mk_add_mk, add_zero, ← through_add]
    exact congrArg _ (through_congr (fun y _ => by split_ifs <;> simp) x)
  · exact add_zero _
theorem coinShift_zero : coinShift r i₀ Z 0 = 0 := by
  funext r' i x
  simp only [coinShift, ite_self, through_zero]
  split_ifs <;> rfl
theorem coinShift_shape (h0 : (0 : F) ∉ Z) (hZ : #Z ≤ p.f r.1) : Shape (coinShift r i₀ Z ξ) := by
  refine ⟨fun r' i => ?_, fun r' x => ⟨0, fun i => by simp [coinShift_fst]⟩⟩
  by_cases e : r' = r ∧ i = i₀
  · obtain ⟨rfl, rfl⟩ := e
    have := ((through_spike h0 ξ).2.2.mono (Nat.add_le_add_right hZ 1)).map (LinearMap.inr F (Pairs p) p.Coin)
    convert this using 2
    simp [coinShift]
  · exact ⟨0, fun x => by simp [coinShift, if_neg e]⟩
theorem coinShift_spares {b : w.Book} (h0 : (0 : F) ∉ w.exposedIn b.exposed r) (hi : i₀ ∉ w.exposedIn b.exposed r) :
    Spares (coinShift r i₀ (w.exposedIn b.exposed r) ξ) b := by
  refine ⟨fun r' i a x => if_neg ?_, fun r' h a i => ?_, fun r' h _ v => by rw [coinShift_fst]; rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact hi a
  · unfold coinShift
    split_ifs with e
    · rw [(through_spike h0 ξ).2.1 h (e.1 ▸ a)]
      rfl
    · rfl
theorem coinShift_sum (h0 : (0 : F) ∉ Z) {M : Finset F} (hi : i₀ ∈ M) :
    ∑ i ∈ M, (coinShift r i₀ Z ξ r i 0).2 = ξ := by
  rw [sum_eq_single_of_mem i₀ hi fun i _ e => by simp [coinShift, e]]
  simp only [coinShift, and_self, if_true, (through_spike h0 ξ).1]

/-- Before a run's record is set, none of its processes has posted a point of the coin. -/
theorem coinShift_quiet (hw : w.Ok N B ε η) (h0 : (after rule z xs).record r = none) (hr : ∃ j, r.2 j ≠ none)
    (x : w.Call) (ys : List w.Call) (hx : x :: ys <:+ xs) : Quiet z (after rule z ys) (coinShift r i₀ Z ξ) x := by
  cases x
  case round π i =>
    refine fun m y ho => ⟨fun hl => sum_eq_zero fun j _ => ?_, fun _ g _ j v => by simp [coinShift_fst, tag]⟩
    rw [coinShift_other]
    · rfl
    intro e
    have hi : Inv z (after rule z ys) := inv_after hw
    have hi' : Inv z (after rule z (.round π i :: ys)) := inv_after hw
    have em : (after rule z (.round π i :: ys)).mem π = m := by simp [after_cons, step, ho]
    by_cases h2 : ((after rule z ys).mem π).rank < 2
    · obtain ⟨j, hj⟩ := hr
      exact hj (by rw [← e, State.run, (hi.good π).joins0 h2])
    · have := hi'.recorded π (by rw [em]; simp [Member.rank, hl, Step.rank])
      rw [State.run, em, (out_ext ho).1.joins (not_lt.1 h2)] at this
      obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 this
      have := (le_after hx).record _ _ hD
      rw [show (w.attempt π, ((after rule z ys).mem π).joins) = r from e, h0] at this
      cases this
  all_goals trivial

variable {δ : w.Shift}
/-- A shift that is zero in a run leaves its true values alone. -/
theorem column_other (h : ∀ i x, δ r i x = 0) : column (shiftS σ δ) r D = column σ r D := by
  have hf : ∀ i d, family (shiftS σ δ) r i d = family σ r i d := fun i d => by
    have e : ∀ π, (w.attempt π, (σ.mem π).joins) = r → ((shiftS σ δ).mem π).held i = (σ.mem π).held i := fun π a => by
      have a' : σ.run π = r := a
      simp only [shiftS, shiftM, a', h, add_zero]
      cases (σ.mem π).held i <;> simp
    exact family_congr (fun _ => rfl) e
  have ht : truth (shiftS σ δ) r D = truth σ r D := by
    funext i x
    simp only [truth, hf]
  exact column_congr ht
/-- The calls that read P_v(0). -/
def readsValue : w.Call → Bool | .tail .. | .testSeed .. | .testTail .. | .tailPoint .. => true | _ => false
theorem reply_value (real : Bool) (hc : ∀ r D, σ.record r = some D → column (shiftS σ δ) r D = column σ r D)
    {x : w.Call} (hv : readsValue x = true) :
    reply (shiftZ z δ) (shiftS σ δ) real (shiftS σ' δ) x = reply z σ real σ' x := by
  have h : ∀ r D, σ.record r = some D → value (shiftS σ δ) r D = value σ r D := fun r D hD => by
    funext v j
    simp only [value, hc r D hD]
  have e1 : (shiftS σ δ).record = σ.record := rfl
  have e2 : (shiftS σ' δ).book = σ'.book := rfl
  have e3 : (shiftZ z δ).seed = z.seed := rfl
  have e4 : (shiftZ z δ).freshSeed = z.freshSeed := rfl
  have e5 : (shiftZ z δ).freshTail = z.freshTail := rfl
  cases x
  case tail r v =>
    simp only [reply, e1, e2]
    exact Option.bind_congr fun D hD => by rw [h r D hD]
  case testSeed r v =>
    simp only [reply, e1, e2, e3, e4]
    exact Option.bind_congr fun D hD => by rw [h r D hD]
  case testTail r v =>
    simp only [reply, e1, e2, e5]
    exact Option.bind_congr fun D hD => by rw [h r D hD]
  case tailPoint r j =>
    simp only [reply, e1]
    exact Option.bind_congr fun D hD => by rw [hc r D hD]; rfl
  all_goals cases hv
theorem counts_shift (π : Pr) (j : F) (b : Body p w.τ) :
    Counts (shiftZ z δ) (shiftS σ δ) π j b = Counts z σ π j b := by
  unfold Counts Signed context
  rfl
theorem out_echo {π : Pr} (hl : (σ.mem π).last = some .echo) (i : Inbox p w.τ) : (out z σ π i).isSome ↔
    (p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ π ∉ σ.book.wiped) ∧
      ¬ #{j ∈ w.membersOf (σ.run π) | ∃ a, (i j).filter (fun y => Counts z σ π j y.1) = some (.echo, a)} <
        p.T (w.attempt π) := by
  unfold out round
  simp only [hl, reduceCtorEq, Option.some.injEq, or_false]
  split_ifs with h
  · unfold coin plain
    split_ifs with h'
    · exact ⟨nofun, fun a => absurd h' a.2⟩
    · exact ⟨fun _ => ⟨h, h'⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨h, h'⟩, fun _ => rfl⟩
  · exact ⟨nofun, fun a => absurd a.1 h⟩

variable (rule z ys) in
/-- The round of π on the posts i sets its run's record, beside at most f exposed parties and outside Split. -/
structure Ready (π : Pr) (i : Inbox p w.τ) : Prop where
  last : ((after rule z ys).mem π).last = some .echo
  goes : (out z (after rule z ys) π i).isSome
  unset : (after rule z ys).record ((after rule z ys).run π) = none
  few : #((after rule z ys).C ((after rule z ys).run π)) ≤ p.f (w.attempt π)
  fit : Fit (after rule z ys)
variable (σ) in
def recordOf (π : Pr) : w.Record := ((σ.mem π).counted, (σ.mem π).files)
variable (σ) in
/-- A counted dealer that is not exposed. -/
def pick (π : Pr) : F :=
  if h : ∃ i ∈ dom (p := p) (w.attempt π) (σ.mem π).counted, i ∉ σ.C (σ.run π) then h.choose else 0
variable (σ) in
def shiftBy (π : Pr) (ξ : p.Coin) : w.Shift := coinShift (σ.run π) (pick σ π) (σ.C (σ.run π)) ξ
variable (σ) in
def coinOf (π : Pr) : p.Coin := (trueTable σ (σ.run π) (recordOf σ π)).coin

variable {π : Pr} {i : Inbox p w.τ}
theorem zero_notMem_C (hw : w.Ok N B ε η) : (0 : F) ∉ σ.C r := fun e => hw.zero r.1 (mem_filter.1 e).1
namespace Ready
variable (hw : w.Ok N B ε η) (h : Ready rule z ys π i)
include hw h
theorem rank : ((after rule z ys).mem π).rank = 6 := by simp [Member.rank, h.last, Step.rank]
theorem settled : Settled ((after rule z ys).run π) (after rule z ys) (recordOf (after rule z ys) π) :=
  settled_member hw (inv_after hw) (by rw [h.rank hw]; omega) h.few
theorem pick_spec : pick (after rule z ys) π ∈ dom (p := p) (w.attempt π) ((after rule z ys).mem π).counted ∧
    pick (after rule z ys) π ∉ (after rule z ys).C ((after rule z ys).run π) := by
  have : ∃ i ∈ dom (p := p) (w.attempt π) ((after rule z ys).mem π).counted,
      i ∉ (after rule z ys).C ((after rule z ys).run π) :=
    exists_mem_notMem_of_card_lt_card (h.few.trans_lt ((hw.lt _).trans_le (h.settled hw).1))
  unfold pick
  rw [dif_pos this]
  exact this.choose_spec
theorem shape (ξ : p.Coin) : Shape (shiftBy (after rule z ys) π ξ) := coinShift_shape (zero_notMem_C hw) h.few
theorem spares (ξ : p.Coin) : Spares (shiftBy (after rule z ys) π ξ) (bookAfter rule ys) := by
  rw [← book_after (z := z)]
  exact coinShift_spares (zero_notMem_C hw) (h.pick_spec hw).2
theorem quiet (ξ : p.Coin) (x : w.Call) (xs : List w.Call) (hx : x :: xs <:+ ys) :
    Quiet z (after rule z xs) (shiftBy (after rule z ys) π ξ) x := by
  refine coinShift_quiet hw h.unset ⟨w.point π, ?_⟩ x xs hx
  have := (((inv_after hw : Inv z (after rule z ys)).good π).joins (by rw [h.rank hw]; omega)).1
  exact fun e => by simp [State.run, this] at e
theorem after_eq (ξ : p.Coin) : after rule (shiftZ z (shiftBy (after rule z ys) π ξ)) ys =
    shiftS (after rule z ys) (shiftBy (after rule z ys) π ξ) :=
  after_shift hw (h.shape hw ξ) (h.spares hw ξ) (h.quiet hw ξ)
theorem shifted (ξ : p.Coin) : Ready rule (shiftZ z (shiftBy (after rule z ys) π ξ)) ys π i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [h.after_eq hw]
  · exact h.last
  · rw [out_echo (by exact h.last)]
    simp only [counts_shift]
    exact (out_echo h.last i).1 h.goes
  · exact h.unset
  · exact h.few
  · exact fit_shift (h.shape hw ξ) h.fit
theorem coin_eq (ξ : p.Coin) :
    coinOf (shiftS (after rule z ys) (shiftBy (after rule z ys) π ξ)) π = coinOf (after rule z ys) π + ξ :=
  (coin_shift hw (inv_after hw) (h.shape hw ξ) h.fit (h.settled hw)).trans
    (congrArg _ (coinShift_sum (zero_notMem_C hw) (h.pick_spec hw).1))
theorem target_eq (ξ : p.Coin) (v : V) (j l : F) :
    target (shiftS (after rule z ys) (shiftBy (after rule z ys) π ξ)) ((after rule z ys).run π)
        (recordOf (after rule z ys) π) v j l =
      target (after rule z ys) ((after rule z ys).run π) (recordOf (after rule z ys) π) v j l := by
  unfold target
  split_ifs
  · cases e : (recordOf (after rule z ys) π).1 j with
    | none => simp only [truth, e, Option.map_none]
    | some d =>
      rw [truth_shift (inv_after hw) (h.shape hw ξ) h.fit (h.settled hw) (by rw [e]; rfl), Prod.fst_add, shiftBy,
        coinShift_fst, add_zero]
  · rw [column_shift hw (inv_after hw) (h.shape hw ξ) h.fit (h.settled hw), shiftBy, coinShift_fst, add_zero]
theorem rep_eq (ξ : p.Coin) (real : Bool) (x : w.Call) (xs : List w.Call) (hx : x :: xs <:+ ys) :
    rep rule real (shiftZ z (shiftBy (after rule z ys) π ξ)) xs x = rep rule real z xs x := by
  by_cases hv : readsValue x = true
  swap
  · exact rep_shift hw (h.shape hw ξ) (h.spares hw ξ) (h.quiet hw ξ) real hx
      (fun _ _ _ _ _ _ _ _ => by rw [shiftBy, coinShift_fst]; rfl) (by cases x <;> exact hv)
  have hs : ∀ zs, zs <:+ ys → after rule (shiftZ z (shiftBy (after rule z ys) π ξ)) zs =
      shiftS (after rule z zs) (shiftBy (after rule z ys) π ξ) := fun zs hz => by
    have l := le_after (rule := rule) (z := z) hz
    have s := h.spares hw ξ
    rw [← book_after (z := z)] at s
    refine after_shift hw (h.shape hw ξ) ?_ fun x xs hx => h.quiet hw ξ x xs (hx.trans hz)
    rw [← book_after (z := z)]
    exact ⟨fun r i a => s.dealer r i (exposedIn_mono l.exposed a),
      fun r i a => s.holder r i (exposedIn_mono l.exposed a),
      fun r i a => s.tail r i (exposedIn_mono l.exposedTail a)⟩
  have hx' := (List.suffix_cons x xs).trans hx
  have hval : ∀ r D, (after rule z xs).record r = some D →
      column (shiftS (after rule z xs) (shiftBy (after rule z ys) π ξ)) r D = column (after rule z xs) r D :=
    fun r D hD => column_other (coinShift_other fun e => by
      have := (le_after hx').record _ _ hD
      rw [e, h.unset] at this
      cases this)
  unfold rep
  rw [hs _ hx, hs _ hx']
  exact reply_value real hval hv
end Ready
theorem pad_shiftBy (ξ : p.Coin) : (shiftZ z (shiftBy σ π ξ)).pad = z.pad := by
  funext r v j h κ
  simp [shiftZ, shiftBy, coinShift_fst]
end Seed.Session.Frame
