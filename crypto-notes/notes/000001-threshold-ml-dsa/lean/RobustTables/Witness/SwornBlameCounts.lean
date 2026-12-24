import RobustTables.Statement.Sworn.Blame
import RobustTables.Witness.Rows.Counts
import RobustTables.Proof.Sworn.Shapes

/-! # The premise on counts is met with accounts as messages

The coordinator, its clerks and cheaters with a bound on their calls for each word have explicit counts together. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTools (Checks)
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-- Calls of the cheaters on oracles beside `H` and `H₊`, and tests on keys. -/
def SwornTries : Y.Peep C → Bool | .peep x => PeepTries x | .ask _ => true | _ => false
/-- For each word the cheaters make at most `c` calls of `H`, `c'` calls of other oracles or tests on keys, and `c''` other calls. -/
def EachSworn (Z : Y.Cheats C) (c c' c'' : ℕ) : Prop := ∀ w s, Law.Calls Sum.isLeft (Z.act w s) c ∧
  Law.Calls (fun | .inr x => SwornTries x | _ => false) (Z.act w s) c' ∧ Law.Calls (fun | .inr x => !SwornTries x | _ => false) (Z.act w s) c''

namespace SwornCounts
open Counts
variable {k : Price} {α : Type}
/-- The cost of a call against the honest holders. -/
def due (k : Price) : Bytes ⊕ Y.Deed C → ℕ | .inl _ => k.u | .inr x => if x.Tries then k.v else k.t
/-- The cost of a call of the cheaters. -/
def sight (k : Price) : Bytes ⊕ Y.Peep C → ℕ | .inl _ => k.u | .inr x => if SwornTries x then k.v else k.t
/-- The cost of a verdict. -/
def judging (Y : X.Ledger) (k : Price) : ℕ := (Y.deep + 5) * k.v + (p.N + 1) * k.t + k.c
/-- A price under which the orders of the coordinator cover all that the clerks do. -/
def wider (Y : X.Ledger) (k : Price) : Price := ⟨2 * k.c + (p.N + 1) * (k.t + k.v) + p.N * judging Y k, k.u, k.v, k.t + k.v⟩
theorem passed_takes {c : X.Player α} {a : ℕ} (h : Takes (toll X k) c a) : Takes (due k) (Ledger.passed (Y := Y) (C := C) c) a := by
  induction c generalizing a with
  | ret x => exact .pure trivial
  | draw μ f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with z | x
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · refine ⟨h.1, fun r => ?_⟩
      cases r with
      | none => exact .pure trivial
      | some r => exact ih r (h.2 r)
attribute [local irreducible] Cost Pays
theorem does_takes (x : Y.Deed C) {a : ℕ} (h : due k (.inr x) = a) : Takes (due k) (Ledger.does x) a := h ▸ Cost.call (Sum.inr x)
theorem signers_takes' (x : Call p) : Takes (due k) (Ledger.signers (Y := Y) (C := C) x) k.t := .map (passed_takes (signers_takes x))
theorem peep_takes' (N x T) : Takes (due k) (Ledger.peep (Y := Y) (C := C) N x T) (sight k x) := by
  rcases x with z | (x | z | _ | _ | _)
  · exact .map (Cost.call (w := due k) (Sum.inl z))
  · exact .map (passed_takes (peep_takes _ (.inr x) _))
  · cases z
    case name => refine .map ?_; split; exacts [does_takes _ rfl, .pure trivial]
    all_goals exact .map (does_takes _ rfl)
  all_goals exact .map (does_takes _ rfl)
theorem gather_takes {β : Type} {Z : Y.Cheats C} {S h w} {a b : ℕ} (hh : ∀ j, Takes (due k) (h j) a) (hw : ∀ x, Takes (due k) (w x) b) :
    Takes (due k) (Ledger.gather (β := β) Z S h w) (p.N * a + b) :=
  .seq (.each fun j => by split; exacts [hh j, .pure trivial]) fun _ => .step (hw _) le_rfl fun _ => .pure trivial
theorem talk_takes (S : Y.Statement) (next : (Y.accounting C).Talk → (Y.accounting C).Part) (n d t) : Takes (due k) (Checks.talk (G := (Y.accounting C).toChecks) S
    (fun r g e => Ledger.does (.ask (.step r g e))) (fun t => pure (next t)) n d t) (n * k.v) := by
  induction n generalizing d t with
  | zero => exact .pure trivial
  | succ n ih =>
    rw [Checks.talk, pure_bind, Nat.succ_mul]
    refine .step (does_takes _ (a := k.v) rfl) (by omega) fun _ => ?_
    split
    exacts [.pure trivial, (ih _ _).mono (by omega)]
/-- The statement costs one call, and has at most `deep` levels. -/
theorem statement_takes {C' ε} (fine : X.Fine C C' ε) (ok : Y.Ok C) (F j c) {n : ℕ} (h : k.v ≤ n) :
    Cost (due k) ((·.getD fun c => Ledger.plain c []) <$> Ledger.passed (Y := Y) (C := C)
      (Ledger.statement (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) F j c)) n
      fun S m => Checks.depth (G := (Y.accounting C).toChecks) S ≤ Y.deep ∧ n - k.v ≤ m := by
  have hT : p.T - p.f ≤ 128 := by
    have := fine.ok.holders
    have := fine.ok.profile.sizes.1
    omega
  have deep {S : Y.Statement} (f : ∀ r, Sworn.Shaping.Fair Y r (S r)) : Checks.depth (G := (Y.accounting C).toChecks) S ≤ Y.deep :=
    Finset.sup_le fun r _ => (f r).deep
  have one {x : X.Move} (e : x.Tries = true) (φ : x.Reply → Y.Statement) (f : ∀ y r, Sworn.Shaping.Fair Y r (φ y r)) :
      Cost (due k) ((·.getD fun c => Ledger.plain c []) <$> Ledger.passed (Y := Y) (C := C) (φ <$> Firm.play x)) n
        fun S m => Checks.depth (G := (Y.accounting C).toChecks) S ≤ Y.deep ∧ n - k.v ≤ m := by
    have v : due k (.inr (.move x) : Bytes ⊕ Y.Deed C) = k.v := by simp [due, Ledger.Deed.Tries, e]
    have z : Ledger.passed (Y := Y) (C := C) (φ <$> Firm.play x) = Option.map φ <$> Ledger.does (.move x) :=
      congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
    rw [z, Functor.map_map]
    refine .map (.frame (does_takes _ v) h fun r => ⟨?_, le_rfl⟩)
    cases r
    exacts [deep (Sworn.Shaping.fair_nil ok), deep (f _)]
  rcases c with (_ | _) | _ | _
  · exact one (x := .ask _) rfl _ fun _ => Sworn.Shaping.fair_sums ok _ _ _
  · exact .pure ⟨deep (Sworn.Shaping.fair_keys ok _ _), Nat.sub_le ..⟩
  · exact one (x := .late (.ask _)) rfl _ fun _ => Sworn.Shaping.fair_lanes ok hT _ _ _ _
  · exact one (x := .late (.ask _)) rfl _ fun _ => Sworn.Shaping.fair_row ok _ _ _ _ _ _
variable {Z : Y.Cheats C} (hZ : ∀ w s, Takes (sight k) (Z.act w s) k.c)
include hZ
theorem tell_takes' (w N) : Takes (due k) (Ledger.tell Z w N) k.c := .map (.serve (peep_takes' _) (hZ _ _) _)
theorem aloud_takes' (x N) : Takes (due k) (Ledger.aloud Z x N) (k.t + k.c) :=
  .seq (signers_takes' _) fun _ => .step (tell_takes' hZ ..) le_rfl fun _ => .pure trivial
theorem naming_takes' (y N) : Takes (due k) (Ledger.naming Z y N) (k.c + k.t) :=
  .seq (tell_takes' hZ ..) fun _ => .step (does_takes _ rfl) le_rfl fun _ => .pure trivial
theorem making_takes' (y N) : Takes (due k) (Ledger.making Z y N) (k.c + (k.t + k.c)) := by
  cases y
  exacts [.seq (tell_takes' hZ ..) fun _ => .map (aloud_takes' hZ ..), .seq (tell_takes' hZ ..) fun _ => .map (aloud_takes' hZ ..),
    .map ((aloud_takes' hZ ..).mono (Nat.le_add_left ..))]
variable {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C)
include fine ok
theorem verdict_takes (j c m N) : Takes (due k) (Ledger.verdict Z j c m N) (judging Y k) := by
  have e : judging Y k = k.v + k.v + (Y.deep + 2) * k.v + k.v + k.t + (p.N * k.t + k.c) := by unfold judging; ring
  rw [e, Ledger.verdict]
  split
  · exact .pure trivial
  refine .bind ((statement_takes fine ok _ _ _ (by omega)).imp fun S n ⟨deep, hn⟩ => ?_)
  have := Nat.mul_le_mul_right k.v (Nat.add_le_add_right deep 2)
  refine .step (does_takes _ (a := k.v) rfl) (by omega) fun _ => .step (talk_takes ..) (by omega) fun t => ?_
  cases t
  · exact .pure trivial
  refine .step (does_takes _ (a := k.v) rfl) (by omega) fun _ => .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => ?_
  split
  · exact .step (gather_takes (a := k.t) (fun _ => does_takes _ rfl) fun _ => tell_takes' hZ ..) (by omega) fun _ => .pure trivial
  · exact .pure trivial
theorem network_takes' (x N) : Takes (due k) (Ledger.network Z x N) (fee X (wider Y k) x) := by
  have hC : C.toList.length * k.t ≤ p.N * k.t := Nat.mul_le_mul_right _ (by simpa using card_le_univ C)
  have wc : (wider Y k).c = 2 * k.c + (p.N * k.t + p.N * k.v + k.t + k.v) + p.N * judging Y k := by simp only [wider]; ring
  have wt : (wider Y k).t = k.t + k.v := rfl
  rcases x with z | (_ | _ | _ | _ | _ | b | _ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := due k) (Sum.inl z))
  · simp only [fee, wc, wt]
    refine .step (aloud_takes' hZ ..) (by omega) fun _ => .step ((Cost.forM (a := k.t) (fun _ => .map (does_takes _ rfl)) _).mono hC) (by omega) fun _ => ?_
    refine .step (tell_takes' hZ ..) (by omega) fun _ => .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => ?_
    exact .step (naming_takes' hZ ..) (by omega) fun _ => .pure trivial
  · exact .map ((signers_takes' _).mono (Nat.le_add_right ..))
  iterate 3 exact .map (does_takes _ rfl)
  · exact .foldlM (fun _ _ => .step (making_takes' hZ ..) (by omega) fun _ => .step (naming_takes' hZ ..) (by omega) fun _ => .pure trivial) _ _
  · refine .step (tell_takes' hZ ..) (by simp only [fee]; omega) fun _ => ?_
    dsimp only
    split
    exacts [.step (does_takes _ (a := k.t) rfl) (by simp only [fee]; omega) fun _ => .pure trivial, .pure trivial]
  · have all : Takes (due k) (do
        let (a, N) ← Ledger.gather Z S (fun j => Option.join <$> Ledger.passed (r.honest j)) fun a => Ledger.tell Z (.word (.round S r a)) N
        pure (a, Ledger.noted r a N)) (fee X (wider Y k) (.inr (.round S r))) := by
      have : p.N * (answers r * k.t) ≤ answers r * (p.N * (k.t + k.v)) := by nlinarith [Nat.zero_le (answers r * (p.N * k.v))]
      exact .step (gather_takes (fun _ => .map (passed_takes (honest_takes ..))) fun _ => tell_takes' hZ ..) (by simp only [fee, wt]; omega) fun _ => .pure trivial
    cases r
    case sign =>
      simp only [fee, wc]
      refine .step (gather_takes (a := k.t) (fun _ => does_takes _ rfl) fun _ => tell_takes' hZ ..) (by omega) fun _ => ?_
      exact .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => .step (.each (a := k.v) fun _ => does_takes _ rfl) (by omega) fun _ => .pure trivial
    all_goals exact all
  · have : p.N * (follows x * k.t) ≤ follows x * (p.N * (k.t + k.v)) := by nlinarith [Nat.zero_le (follows x * (p.N * k.v))]
    refine .step ((Cost.forM (fun j => .map (passed_takes (notice_takes ..))) _).mono
      (Nat.mul_le_mul_right _ (show _ ≤ p.N by simpa using card_le_univ (S \ C)))) (by simp only [fee, wt]; omega) fun _ => ?_
    exact (tell_takes' hZ ..).mono (by simp only [fee, wt]; omega)
  · have : S.toList.length * judging Y k ≤ p.N * judging Y k := Nat.mul_le_mul_right _ (by simpa using card_le_univ S)
    simp only [fee, Price.r, wc]
    refine .step (gather_takes (a := k.t) (fun _ => .map (does_takes _ rfl)) fun _ => tell_takes' hZ ..) (by omega) fun y => ?_
    refine (Cost.foldlM (a := judging Y k) (fun _ j => ?_) _ _).mono (by omega)
    cases y.1 j
    exacts [.pure trivial, .map (verdict_takes hZ fine ok ..)]
  · simp only [fee, wc]
    exact .step (gather_takes (a := k.t) (fun _ => does_takes _ rfl) fun _ => tell_takes' hZ ..) (by omega) fun _ => .pure trivial
  · exact .map ((does_takes _ (a := k.v) rfl).mono (Nat.le_add_left ..))
/-- The cost of a whole run. -/
def total (Y : X.Ledger) (k : Price) (n β : ℕ) : ℕ := 2 * (wider Y k).c + 2 * (wider Y k).t + n * (wider Y k).turn p.N β
theorem together_takes' {Q β : ℕ} {next : Books p → Turn p} (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β) (n : ℕ) :
    Takes (due k) (Ledger.together Z Q next n) (total Y k n β) := .serve (network_takes' hZ fine ok) (coordinator_takes hβ n) _
end SwornCounts
open Counts SwornCounts

/-- **The counts are met.** Let each batch that the rule names have at most `β` items, and let the cheaters make at most `c`, `c'` and `c''` calls of the three kinds for each
word. Then all three counts of `n` steps have explicit bounds. -/
theorem sworn_counts_met {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C) (Z : Y.Cheats C) (Q : ℕ) (next : Books p → Turn p) (n β c c' c'' : ℕ)
    (hZ : EachSworn Z c c' c'') (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β) :
    (Ledger.together Z Q next n).Calls (total Y ⟨c, 1, 0, 0⟩ n β) (total Y ⟨c', 0, 1, 0⟩ n β) (total Y ⟨c'', 0, 0, 1⟩ n β) := by
  have one (k : Price) {o : Bytes ⊕ Y.Peep C → Bool} {o' : Bytes ⊕ Y.Deed C → Bool} (a : ∀ x, sight k x ≤ (o x).toNat) (b : ∀ x, (o' x).toNat ≤ due k x)
      (h : ∀ w s, Law.Calls o (Z.act w s) k.c) : Law.Calls o' (Ledger.together Z Q next n) (total Y k n β) :=
    Cost.calls.1 ((together_takes' (fun w s => (Cost.calls.2 (h w s)).lighter a) fine ok hβ n).lighter b)
  refine ⟨?_, ?_, ?_⟩
  · exact one ⟨c, 1, 0, 0⟩ (by rintro (_ | x) <;> simp [sight]) (by rintro (_ | x) <;> simp [due]) fun w s => (hZ w s).1
  · exact one ⟨c', 0, 1, 0⟩ (by rintro (_ | x); exacts [le_rfl, by cases e : SwornTries x <;> simp [sight, e]])
      (by rintro (_ | x); exacts [le_rfl, by cases e : x.Tries <;> simp [due, e]]) fun w s => (hZ w s).2.1
  · exact one ⟨c'', 0, 0, 1⟩ (by rintro (_ | x); exacts [le_rfl, by cases e : SwornTries x <;> simp [sight, e]])
      (by rintro (_ | x); exacts [le_rfl, by cases e : x.Tries <;> simp [due, e]]) fun w s => (hZ w s).2.2
/-- **In numbers.** Among at most 25 holders, with two levels of folds, batches of at most 200 items, at most `2^20` calls of each kind for each word and at most `2^25` steps, all
three counts are at most `2^61`. -/
theorem sworn_counts_in_numbers {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C) (Z : Y.Cheats C) (Q : ℕ) (next : Books p → Turn p) (n : ℕ)
    (hN : p.N ≤ 25) (hd : Y.deep ≤ 2) (hn : n ≤ 2 ^ 25) (hZ : EachSworn Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
    (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ 200) : (Ledger.together Z Q next n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) := by
  obtain ⟨a, b, c⟩ := sworn_counts_met fine ok Z Q next n 200 _ _ _ hZ hβ
  have up {o : Bytes ⊕ Y.Deed C → Bool} {u v t : ℕ} (h : Law.Calls o (Ledger.together Z Q next n) (total Y ⟨2 ^ 20, u, v, t⟩ n 200)) (hu : u ≤ 1) (hv : v ≤ 1)
      (ht : t ≤ 1) : Law.Calls o (Ledger.together Z Q next n) (2 ^ 61) := by
    refine Cost.calls.1 ((Cost.calls.2 h).mono ?_)
    have w : (wider Y ⟨2 ^ 20, u, v, t⟩).c ≤ 2 * 2 ^ 20 + (25 + 1) * (1 + 1) + 25 * ((2 + 5) * 1 + (25 + 1) * 1 + 2 ^ 20) := by
      simp only [wider, judging]; gcongr
    have w' : (wider Y ⟨2 ^ 20, u, v, t⟩).t ≤ 2 := show t + v ≤ 2 by omega
    have w₁ : (wider Y ⟨2 ^ 20, u, v, t⟩).u ≤ 1 := hu
    have w₂ : (wider Y ⟨2 ^ 20, u, v, t⟩).v ≤ 1 := hv
    unfold SwornCounts.total Price.turn
    generalize wider Y ⟨2 ^ 20, u, v, t⟩ = k at w w' w₁ w₂
    refine le_trans (by gcongr) (show 2 * _ + 2 * 2 + 2 ^ 25 * ((7 * 200 + 39) * _ + 616 * 1 + (200 * (25 + 1) ^ 2 + 81 * 25 + 2) * 1 +
      (200 * (9 * 25 + 2) + 39 * 25 + 50) * 2) ≤ _ from ?_)
    all_goals first | exact w | (norm_num; omega)
  exact ⟨up a le_rfl (Nat.zero_le _) (Nat.zero_le _), up b (Nat.zero_le _) le_rfl (Nat.zero_le _), up c (Nat.zero_le _) (Nat.zero_le _) le_rfl⟩

end RobustTables.Witness
