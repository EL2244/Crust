import KeyMoves.Bytes.Witness.CostsSteps

/-! # Short environments meet the premises on counts

* `counted`: in a frame with committees of at most `a` lines and forests of at most `ν` tops, `m` short moves cause at most `m * cost a ν` calls in each world,
  and at most `m * (2 a + 1)` of them are for encapsulations.
* `short_moves`: `m` short moves weigh at most `m * 2 ^ 19`, and each count of moves is at most `m`. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {M : Meter F} {a ν m : ℕ} {α σ : Type}

/-- A bound on the calls of one short move. -/
def cost (a ν : ℕ) : ℕ := work a ν + (2 * a + 1)
theorem pays_step (W : Within F a ν) {P x ev k} {st : State (On T)} (h : Small a st.place) (hx : shortAct a x = true) :
    Pays M (step P (picks F P) k x ev st) (M.u * work a ν + (2 * a + 1)) fun r => Small a r.2.2.place := pays_steps W h (plus_subset F P) hx ev
theorem pays_ideal (W : Within F a ν) {P x ev k} {z : State (On T) × Named (On T)} (h : Small a z.1.place) (hx : shortAct a x = true) :
    Pays M (idealStep P (picks F P) k x ev z) (M.u * work a ν + (2 * a + 1)) fun r => Small a r.2.2.1.place := by
  cases x
  case point | piece | stream | link => exact (pays_late W h (plus_subset F P) hx ev z.2).2 rfl
  all_goals exact .map (pays_step W h hx)
variable {f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)} {I : σ → Prop} {c : ℕ}
theorem spent_world (hf : ∀ k x ev s, I s → shortAct a x = true → Pays M (f k x ev s) c fun r => I r.2.2) (hc : 2 * M.u ≤ c) {x : @Move T}
    (hx : shortMove a x = true) {z} (h : I z.1) : Spent M.o (world f x z) c fun r => I r.2.1 := by
  have one (y : Call F) (e : y.encaps = false) {β} (g : y.Ans → β) : Spent M.o ((fun v => (g v, z)) <$> call (R := Call.Ans) y) c fun r => I r.2.1 :=
    ⟨(M.other y e).trans (by omega), fun _ => h⟩
  cases x
  case act x ev =>
    simp only [world]; split
    · exact Spent.bind (n' := 0) (hf _ x ev _ h (Bool.and_eq_true_iff.1 hx).1) fun | none, _ => h | some r, e => e r rfl
    · exact h
  case str o => cases o <;> first | exact h | exact one _ rfl _
  case check => exact .le (Spent.bind (n' := 0) (costs_signed ..) fun _ _ => h) hc
  all_goals exact one _ rfl _
theorem serve_calls (hf : ∀ k x ev s, I s → shortAct a x = true → Pays M (f k x ev s) c fun r => I r.2.2) (hc : 2 * M.u ≤ c)
    {B : Prog (@Move T) (fun _ => @Answer T) α} (hB : Short a B m) {z} (h : I z.1) : Spent M.o (B.serve (world f) z) (m * c) fun _ => True := by
  induction B generalizing m z with
  | ret x => trivial
  | draw p k ih => exact fun b => ih b (hB b) h
  | ask x k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hB.2.1
    exact ((spent_world hf hc hB.1 h).bind fun r e => ih r.1 (hB.2.2 r.1) e).le (by simp [Nat.add_mul, Nat.add_comm])
theorem counted_of {code : Public → Prog (Call F) Call.Ans Prop} (h : ∀ (M : Meter F) P, (code P).Calls M.o (m * (M.u * work a ν + (2 * a + 1)))) :
    Counted code (m * cost a ν) (m * (2 * a + 1)) := fun P =>
  ⟨by simpa [cost] using h ⟨Call.isOracle, 1, fun _ _ => Bool.toNat_le _⟩ P, by simpa using h ⟨Call.encaps, 0, fun _ e => by simp [e]⟩ P⟩
theorem two_le (M : Meter F) : 2 * M.u ≤ M.u * work a ν + (2 * a + 1) := by
  have : 2 ≤ work a ν := by unfold work; nlinarith [Nat.zero_le ((a + 1) ^ 3), Nat.zero_le (a * (a + ν))]
  nlinarith
theorem real_calls (W : Within F a ν) {A : @Network T α} (h : ∀ P, Short a (A P) m) (M : Meter F) (P) :
    ((A P).serve (world (step (F := F) P (picks F P))) ({}, 0)).Calls M.o (m * (M.u * work a ν + (2 * a + 1))) :=
  (serve_calls (I := fun st => Small a st.place) (fun _ _ _ _ => pays_step W) (two_le M) (h P) small_start).calls
/-- **The counts of calls,** for each short environment in the real and in the ideal world. -/
theorem counted (W : Within F a ν) {A : @Network T Prop} (h : ∀ P, Short a (A P) m) :
    Counted (realCode (F := F) (picks F) A) (m * cost a ν) (m * (2 * a + 1)) ∧ Counted (idealCode (F := F) (picks F) A) (m * cost a ν) (m * (2 * a + 1)) :=
  ⟨counted_of fun M P => (real_calls W h M P).map, counted_of fun M P =>
    (serve_calls (I := fun z : State (On T) × Named (On T) => Small a z.1.place) (fun _ _ _ _ => pays_ideal W) (two_le M) (h P) small_start).calls.map⟩
theorem counted_lost (W : Within F a ν) {A : @Network T Unit} (h : ∀ P, Short a (A P) m) :
    Counted (lostCode (F := F) (picks F) A) (m * cost a ν) (m * (2 * a + 1)) :=
  counted_of fun M P => (real_calls W h M P).map

theorem weight_le {x : @Move T} (h : shortMove a x = true) : x.weight ≤ 2 ^ 19 := by
  rcases x with ⟨x, ev⟩ | o | _ | _ | _ <;> simp only [shortMove, Move.weight, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;> try omega
  have : x.strings.length ≤ 2 ^ 14 := by
    have := h.2
    split at this
    · simp [Act.strings, List.length_flatMap, lines]
    · simpa using this
  omega
theorem Weighs.mono {Q : Type} {R : Q → Type} {w : Q → ℕ} {B : Prog Q R α} {n n'} (h : Weighs w B n) (l : n ≤ n') : Weighs w B n' := by
  induction B generalizing n n' with
  | ret x => trivial
  | draw p k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Short.weighs {B : Prog (@Move T) (fun _ => @Answer T) α} (h : Short a B m) : Weighs Move.weight B (m * 2 ^ 19) := by
  induction B generalizing m with
  | ret x => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have := weight_le h.1; have := h.2.1
    exact ⟨by omega, fun r => Weighs.mono (ih r (h.2.2 r)) (by omega)⟩
theorem Short.calls {B : Prog (@Move T) (fun _ => @Answer T) α} (h : Short a B m) (o) : B.Calls o m := by
  induction B generalizing m with
  | ret x => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have := Bool.toNat_le (o x); have := h.2.1
    exact ⟨by omega, fun r => (ih r (h.2.2 r)).mono (by omega)⟩
/-- **The weight and the three counts of moves.** -/
theorem short_moves {B : Prog (@Move T) (fun _ => @Answer T) α} (h : Short a B m) : Weighs Move.weight B (m * 2 ^ 19) ∧
    B.Calls (Move.marks Act.opensCoin) m ∧ B.Calls Move.weighs m ∧ B.Calls (Move.marks Act.tests) m := ⟨h.weighs, h.calls _, h.calls _, h.calls _⟩
/-- A short environment meets all premises, in a frame whose suite and rings meet theirs. -/
theorem premises [Countable T.Prof] (W : Within F a ν) {e₁ e₂ e₃ γ} (hγ : F.suite.Spread γ) (hR : ∀ π, (F.rings π).Ok e₁ e₂ e₃) {A : @Network T Prop}
    (h : ∀ P, Short a (A P) m) : Premises F (picks F) A e₁ e₂ e₃ γ (m * cost a ν) (m * (2 * a + 1)) (m * 2 ^ 19) m m m :=
  ⟨‹_›, hγ, hR, picks_ok F, (counted W h).1, (counted W h).2, fun P => short_moves (h P)⟩

end KeyMoves.Bytes.Witness
