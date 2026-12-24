import RobustTables.Statement.Both.Blame
import RobustTables.Witness.SwornBlameCounts
import RobustTables.Proof.Both.RowsCount

/-! # The premise on counts is met with accounts and the run for `u` as messages

The coordinator, its clerks and cheaters with a bound on their calls for each word have explicit counts together. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTools (Checks)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- Calls of the cheaters on oracles beside `H` and `H₊`, and tests on keys. -/
def BothTries : J.Peep C → Bool | .peep x => PeepTries x | .ask _ | .chain _ => true | _ => false
/-- For each word the cheaters make at most `c` calls of `H`, `c'` calls of other oracles or tests on keys, and `c''` other calls. -/
def EachBoth (Z : J.Cheats C) (c c' c'' : ℕ) : Prop := ∀ w s, Law.Calls Sum.isLeft (Z.act w s) c ∧
  Law.Calls (fun | .inr x => BothTries x | _ => false) (Z.act w s) c' ∧ Law.Calls (fun | .inr x => !BothTries x | _ => false) (Z.act w s) c''
omit [Fintype X.R.R₁] in
theorem rounds_le (ok : J.R.Ok) (b : Name) : 1 ≤ Course.Sight.rounds J.R b ∧ Course.Sight.rounds J.R b ≤ J.R.deep + 2 := by
  have := ok.blocks b
  rw [Course.Sight.rounds]
  cases c : J.R.blocks b <;> simp only [c, Option.elim] at this ⊢ <;> omega

namespace BothCounts
open Counts
open SwornCounts (judging)
variable {k : Price} {α : Type}
/-- The cost of a call against the honest holders. -/
def due (k : Price) : Bytes ⊕ J.Deed C → ℕ | .inl _ => k.u | .inr x => if x.Tries then k.v else k.t
/-- The cost of a call of the cheaters. -/
def sight (k : Price) : Bytes ⊕ J.Peep C → ℕ | .inl _ => k.u | .inr x => if BothTries x then k.v else k.t
/-- The cost of a round of a run, with the calls of the clerk. -/
def lap (p : Profile) (k : Price) : ℕ := k.c + (p.N * k.t + p.N * k.v + k.t + k.v)
/-- A price under which the orders of the coordinator cover all that the clerks do. -/
def wider (J : X.Joint) (ρ : ℕ) (k : Price) : Price := ⟨ρ * lap p k + 5 * lap p k + p.N * judging J.Y k, k.u, k.v, k.t + k.v⟩
theorem passed_takes {c : X.Player α} {a : ℕ} (h : Takes (toll X k) c a) : Takes (due k) (Joint.passed (J := J) (C := C) c) a := by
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
/-- A part that leaves a fact may be followed by a part that uses it. -/
theorem more {Q : Type} {R : Q → Type} {w : Q → ℕ} {c : Prog Q R α} {P : α → Prop} {P' : α → ℕ → Prop} {a b : ℕ} (h : Cost w c a fun r _ => P r)
    (f : ∀ r, P r → P' r b) : Cost w c (a + b) P' := by
  induction c generalizing a with
  | ret x => obtain ⟨_, -, h⟩ := h; exact ⟨b, Nat.le_add_left .., f x h⟩
  | draw q c ih => exact fun y hy => ih y (h y hy)
  | ask x c ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
attribute [local irreducible] Cost Pays
theorem does_takes (x : J.Deed C) {a : ℕ} (h : due k (.inr x) = a) : Takes (due k) (Joint.does x) a := h ▸ Cost.call (Sum.inr x)
theorem chain_takes (z : J.R.Extra C) : Takes (due k) (Joint.chain z) k.v := .map (does_takes _ rfl)
theorem signers_takes' (x : Call p) : Takes (due k) (Joint.signers (J := J) (C := C) x) k.t := .map (passed_takes (signers_takes x))
theorem peep_takes' {σ : Type} (N : J.Net σ) (x T) : Takes (due k) (Joint.peep (C := C) N x T) (sight k x) := by
  rcases x with z | (x | z | _ | _ | _ | _)
  · exact .map (Cost.call (w := due k) (Sum.inl z))
  · exact .map (passed_takes (peep_takes _ (.inr x) _))
  · cases z
    case name => refine .map ?_; split; exacts [does_takes _ rfl, .pure trivial]
    all_goals exact .map (does_takes _ rfl)
  all_goals exact .map (does_takes _ rfl)
theorem gather_takes {β : Type} {Z : J.Cheats C} {S h w} {a b : ℕ} (hh : ∀ j, Takes (due k) (h j) a) (hw : ∀ x, Takes (due k) (w x) b) :
    Takes (due k) (Joint.gather (β := β) Z S h w) (p.N * a + b) :=
  .seq (.each fun j => by split; exacts [hh j, .pure trivial]) fun _ => .step (hw _) le_rfl fun _ => .pure trivial
theorem talk_takes (S : J.Statement) (next : (J.accounting C).Talk → (J.accounting C).Part) (n d t) : Takes (due k) (Checks.talk (G := (J.accounting C).toChecks) S
    (fun r g e => Joint.does (.ask (.step r g e))) (fun t => pure (next t)) n d t) (n * k.v) := by
  induction n generalizing d t with
  | zero => exact .pure trivial
  | succ n ih =>
    rw [Checks.talk, pure_bind, Nat.succ_mul]
    refine .step (does_takes _ (a := k.v) rfl) (by omega) fun _ => ?_
    split
    exacts [.pure trivial, (ih _ _).mono (by omega)]
/-- The account of a run on this matter is admitted. -/
def Short (j : p.Party) : J.Matter → Prop | .inl _ => True | .inr y => Joint.Admitted C (Joint.onRun y.1 j y.2)
/-- The statement costs one call, and has at most `deep` levels. -/
theorem claimed_takes {C' ε} (fine : X.Fine C C' ε) (ok : J.Ok C) (F j) {c : J.Matter} (short : Short (C := C) j c) {n : ℕ} (h : k.v ≤ n) :
    Cost (due k) (Joint.claimed (C := C) F j c) n fun S m => Checks.depth (G := (J.accounting C).toChecks) S ≤ J.Y.deep ∧ n - k.v ≤ m := by
  rcases c with c | y
  swap
  · exact .pure ⟨short.2.2.1, Nat.sub_le ..⟩
  have hT : p.T - p.f ≤ 128 := by
    have := fine.ok.holders
    have := fine.ok.profile.sizes.1
    omega
  have deep {S : J.Y.Statement} (f : ∀ r, Sworn.Shaping.Fair J.Y r (S r)) : Checks.depth (G := (J.accounting C).toChecks) (Joint.wider S) ≤ J.Y.deep :=
    Finset.sup_le fun r _ => (f r).deep
  have one {x : X.Move} (e : x.Tries = true) (φ : x.Reply → J.Y.Statement) (f : ∀ y r, Sworn.Shaping.Fair J.Y r (φ y r)) :
      Cost (due k) ((fun S : Option J.Y.Statement => Joint.wider (S.getD fun c => Ledger.plain c [])) <$> Joint.passed (J := J) (C := C) (φ <$> Firm.play x)) n
        fun S m => Checks.depth (G := (J.accounting C).toChecks) S ≤ J.Y.deep ∧ n - k.v ≤ m := by
    have v : due k (.inr (.move (.inl x)) : Bytes ⊕ J.Deed C) = k.v := if_pos e
    have z : Joint.passed (J := J) (C := C) (φ <$> Firm.play x) = Option.map φ <$> Joint.does (.move (.inl x)) :=
      congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
    rw [z, Functor.map_map]
    refine .map (.frame (does_takes _ v) h fun r => ⟨?_, le_rfl⟩)
    cases r
    exacts [deep (Sworn.Shaping.fair_nil ok.ledger), deep (f _)]
  rcases c with (_ | _) | _ | _
  · exact one (x := .ask _) rfl _ fun _ => Sworn.Shaping.fair_sums ok.ledger _ _ _
  · exact .pure ⟨deep (Sworn.Shaping.fair_keys ok.ledger _ _), Nat.sub_le ..⟩
  · exact one (x := .late (.ask _)) rfl _ fun _ => Sworn.Shaping.fair_lanes ok.ledger hT _ _ _ _
  · exact one (x := .late (.ask _)) rfl _ fun _ => Sworn.Shaping.fair_row ok.ledger _ _ _ _ _ _
variable {Z : J.Cheats C} (hZ : ∀ w s, Takes (sight k) (Z.act w s) k.c)
include hZ
theorem tell_takes' (w N) : Takes (due k) (Joint.tell Z w N) k.c := .map (.serve (peep_takes' _) (hZ _ _) _)
theorem aloud_takes' (x N) : Takes (due k) (Joint.aloud Z x N) (k.t + k.c) :=
  .seq (signers_takes' _) fun _ => .step (tell_takes' hZ ..) le_rfl fun _ => .pure trivial
theorem naming_takes' (y N) : Takes (due k) (Joint.naming Z y N) (k.c + k.t) :=
  .seq (tell_takes' hZ ..) fun _ => .step (does_takes _ rfl) le_rfl fun _ => .pure trivial
theorem making_takes' (y N) : Takes (due k) (Joint.making Z y N) (k.c + (k.t + k.c)) := by
  cases y
  exacts [.seq (tell_takes' hZ ..) fun _ => .map (aloud_takes' hZ ..), .seq (tell_takes' hZ ..) fun _ => .map (aloud_takes' hZ ..),
    .map ((aloud_takes' hZ ..).mono (Nat.le_add_left ..))]
/-- The dossier holds `n` rounds of messages. -/
def Holds {σ : Type} (n : ℕ) (r : (Event p ⊕ J.Dossier C) × σ) : Prop := ∀ y, r.1 = .inr y → y.said.length = n
omit hZ in
theorem onward_costs {β : Type} [Inhabited β] {b h w} {f : (p.Party → β) → J.Net Z.σ → J.Player C ((Event p ⊕ J.Dossier C) × J.Net Z.σ)} {a n l : ℕ}
    (hh : ∀ j, Takes (due k) (h j) k.t) (hw : ∀ x, Takes (due k) (w x) k.c) (le : p.N * k.t + k.c + a ≤ n)
    (hf : ∀ m N, Cost (due k) (f m N) a fun r _ => Holds l r) : Cost (due k) (Joint.onward Z b h w f) n fun r _ => Holds l r := by
  refine .step (gather_takes hh hw) (by omega) fun r => ?_
  dsimp only
  split
  exacts [.pure nofun, (hf _ _).mono (by omega)]
theorem reveals_costs (b u said h N) : Cost (due k) (Joint.reveals Z b u said h N) (lap p k) fun r _ => Holds said.length r := by
  unfold lap
  refine .step (chain_takes _) (by omega) fun ρ => onward_costs (a := p.N * k.v) (fun _ => .map (does_takes _ rfl)) (fun _ => tell_takes' hZ ..) (by omega) fun E N => ?_
  refine .step (.each fun _ => chain_takes _) le_rfl fun g => .pure ?_
  rintro y e
  dsimp only at e
  split_ifs at e
  cases e; rfl
theorem talks_costs (b K n u said m N) : Cost (due k) (Joint.talks Z b K n u said m N) ((n + 2) * lap p k) fun r _ => Holds (said.length + n + 1) r := by
  induction n generalizing u said m N with
  | zero =>
    have e : (0 + 2) * lap p k = lap p k + (k.c + (p.N * k.t + p.N * k.v + k.t + k.v)) := by unfold lap; ring
    rw [Joint.talks, e]
    refine .step (chain_takes _) (by omega) fun a => onward_costs (a := lap p k) (fun _ => .map (does_takes _ rfl)) (fun _ => tell_takes' hZ ..) (by omega) fun h N => ?_
    simpa using reveals_costs hZ b _ (said ++ [(u, m)]) h N
  | succ n ih =>
    have e : (n + 1 + 2) * lap p k = (n + 2) * lap p k + (k.c + (p.N * k.t + p.N * k.v + k.t + k.v)) := by unfold lap; ring
    rw [Joint.talks, e]
    refine .step (chain_takes _) (by omega) fun a => onward_costs (a := (n + 2) * lap p k) (fun _ => .map (does_takes _ rfl)) (fun _ => tell_takes' hZ ..) (by omega) fun h N => ?_
    have := ih { u with last := a.1, said := u.said ++ [(Joint.replyTo b K u m, a.2)] } (said ++ [(u, m)]) h N
    rwa [List.length_append, List.length_singleton, show said.length + 1 + n + 1 = said.length + (n + 1) + 1 by omega] at this
variable {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : J.Ok C) {ρ : ℕ} (few : ∀ b, Course.Sight.rounds J.R b ≤ ρ)
include ok few in
theorem opening_costs (b K x N) : Cost (due k) (Joint.opening Z b K x N) (ρ * lap p k + 2 * lap p k) fun r _ => Holds (Course.Sight.rounds J.R b) r := by
  obtain ⟨a, -⟩ := rounds_le ok.course b
  have c := few b
  have le : (Course.Sight.rounds J.R b - 1 + 2) * lap p k ≤ ρ * lap p k + lap p k := by
    rw [← add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have e : lap p k = k.c + (p.N * k.t + p.N * k.v + k.t + k.v) := rfl
  refine onward_costs (a := ρ * lap p k + lap p k + k.v) (fun _ => .map (does_takes _ rfl)) (fun _ => tell_takes' hZ ..) (by omega) fun m N => ?_
  refine .step (chain_takes _) (by omega) fun g => ((talks_costs hZ b K _ _ [] m N).mono (by omega)).imp fun r _ h => ?_
  rwa [show ([] : List (J.R.Sight × (p.Party → J.R.Msg))).length + (Course.Sight.rounds J.R b - 1) + 1 = Course.Sight.rounds J.R b by simp; omega] at h
include fine ok
theorem verdict_takes (j) {c} (short : Short (C := C) j c) (m N) : Takes (due k) (Joint.verdict Z j c m N) (judging J.Y k) := by
  have e : judging J.Y k = k.v + k.v + (J.Y.deep + 2) * k.v + k.v + k.t + (p.N * k.t + k.c) := by unfold judging; ring
  rw [e, Joint.verdict]
  split
  · exact .pure trivial
  refine .bind ((claimed_takes fine ok _ _ short (by omega)).imp fun S n ⟨deep, hn⟩ => ?_)
  have := Nat.mul_le_mul_right k.v (Nat.add_le_add_right deep 2)
  refine .step (does_takes _ (a := k.v) rfl) (by omega) fun _ => .step (talk_takes ..) (by omega) fun t => ?_
  cases t
  · exact .pure trivial
  refine .step (does_takes _ (a := k.v) rfl) (by omega) fun _ => .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => ?_
  split
  · exact .step (gather_takes (a := k.t) (fun _ => does_takes _ rfl) fun _ => tell_takes' hZ ..) (by omega) fun _ => .pure trivial
  · exact .pure trivial
theorem accounts_takes (S) {c} (short : ∀ j, Short (C := C) j (c j)) (N) : Takes (due k) (Joint.accounts Z S c N) (p.N * k.t + k.c + p.N * judging J.Y k) := by
  have : S.toList.length * judging J.Y k ≤ p.N * judging J.Y k := Nat.mul_le_mul_right _ (by simpa using card_le_univ S)
  refine .step (gather_takes (a := k.t) (fun _ => .map (does_takes _ rfl)) fun _ => tell_takes' hZ ..) (by omega) fun y => ?_
  refine (Cost.foldlM (a := judging J.Y k) (fun _ j => ?_) _ _).mono (by omega)
  cases y.1 j
  exacts [.pure trivial, .map (verdict_takes hZ fine ok _ (short j) ..)]
variable (room : Rowing.Roomy J)
include room few
theorem run_takes (b K N) : Takes (due k) (Joint.run Z b K N) (wider J ρ k).c := by
  have e : lap p k = k.c + (p.N * k.t + p.N * k.v + k.t + k.v) := rfl
  have hS : (X.crew b \ C).toList.length * k.t ≤ p.N * k.t := Nat.mul_le_mul_right _ (by simpa using card_le_univ (X.crew b \ C))
  simp only [wider]
  refine .step (tell_takes' hZ ..) (by omega) fun o => .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => ?_
  refine .bind (Cost.mono (a := ρ * lap p k + 2 * lap p k + (2 * lap p k + p.N * judging J.Y k)) ?_ (by omega))
  refine more (opening_costs hZ ok few b K _ _) fun r h => ?_
  obtain ⟨_ | y, N⟩ := r
  · exact .pure trivial
  refine .step ((Cost.forM (a := k.t) (fun _ => .map (does_takes _ rfl)) _).mono hS) (by omega) fun _ => ?_
  split
  · exact .pure trivial
  refine .step (accounts_takes hZ fine ok _ (fun j => ?_) _) (by omega) fun _ => .pure trivial
  exact Rowing.roomyAdmitted p X J C b j _ ok room (by simpa [Joint.Dossier.record, h y rfl] using (rounds_le ok.course b).2)
theorem network_takes' (x N) : Takes (due k) (Joint.network Z x N) (fee X (wider J ρ k) x) := by
  have hC : C.toList.length * k.t ≤ p.N * k.t := Nat.mul_le_mul_right _ (by simpa using card_le_univ C)
  have wc : (wider J ρ k).c = ρ * lap p k + 5 * (k.c + (p.N * k.t + p.N * k.v + k.t + k.v)) + p.N * judging J.Y k := rfl
  have wt : (wider J ρ k).t = k.t + k.v := rfl
  rcases x with z | (_ | _ | _ | _ | _ | b | ⟨b, _ | K⟩ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := due k) (Sum.inl z))
  · simp only [fee, wc, wt]
    refine .step (aloud_takes' hZ ..) (by omega) fun _ => .step ((Cost.forM (a := k.t) (fun _ => .map (does_takes _ rfl)) _).mono hC) (by omega) fun _ => ?_
    refine .step (tell_takes' hZ ..) (by omega) fun _ => .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => .step (does_takes _ (a := k.t) rfl) (by omega) fun _ => ?_
    exact .step (naming_takes' hZ ..) (by omega) fun _ => .pure trivial
  · exact .map ((signers_takes' _).mono (Nat.le_add_right ..))
  iterate 3 exact .map (does_takes _ rfl)
  · exact .foldlM (fun _ _ => .step (making_takes' hZ ..) (by omega) fun _ => .step (naming_takes' hZ ..) (by omega) fun _ => .pure trivial) _ _
  · refine .step (tell_takes' hZ ..) (by simp only [fee]; omega) fun _ => ?_
    dsimp only
    split
    exacts [.step (does_takes _ (a := k.t) rfl) (by simp only [fee]; omega) fun _ => .pure trivial, .pure trivial]
  · exact (run_takes hZ fine ok few room ..).mono (Nat.le_add_right ..)
  · have all : Takes (due k) (do
        let (a, N) ← Joint.gather Z S (fun j => Option.join <$> Joint.passed (r.honest j)) fun a => Joint.tell Z (.word (.round S r a)) N
        pure (a, Joint.noted r a N)) (fee X (wider J ρ k) (.inr (.round S r))) := by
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
  · exact (accounts_takes hZ fine ok S (c := fun j => .inl (c j)) (fun _ => trivial) N).mono (by simp only [fee, Price.r, wc]; omega)
  · simp only [fee, wc]
    exact .step (gather_takes (a := k.t) (fun _ => does_takes _ rfl) fun _ => tell_takes' hZ ..) (by omega) fun _ => .pure trivial
  · exact .map ((does_takes _ (a := k.v) rfl).mono (Nat.le_add_left ..))
/-- The cost of a whole run. -/
def total (J : X.Joint) (ρ : ℕ) (k : Price) (n β : ℕ) : ℕ := 2 * (wider J ρ k).c + 2 * (wider J ρ k).t + n * (wider J ρ k).turn p.N β
theorem together_takes' {Q β : ℕ} {next : Books p → Turn p} (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β) (n : ℕ) :
    Takes (due k) (Joint.together Z Q next n) (total J ρ k n β) := .serve (network_takes' hZ fine ok few room) (coordinator_takes hβ n) _
end BothCounts
open Counts BothCounts

/-- **The counts are met.** Let the caps have room for the account of each run, let each run have at most `ρ` replies and each batch that the rule names at most `β` items, and let the cheaters make at most `c`, `c'` and
`c''` calls of the three kinds for each word. Then all three counts of `n` steps have explicit bounds. -/
theorem both_counts_met {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : J.Ok C) (room : Rowing.Roomy J) (Z : J.Cheats C) (Q : ℕ) (next : Books p → Turn p)
    (n β ρ c c' c'' : ℕ) (few : ∀ b, Course.Sight.rounds J.R b ≤ ρ) (hZ : EachBoth Z c c' c'') (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β) :
    (Joint.together Z Q next n).Calls (total J ρ ⟨c, 1, 0, 0⟩ n β) (total J ρ ⟨c', 0, 1, 0⟩ n β) (total J ρ ⟨c'', 0, 0, 1⟩ n β) := by
  have one (k : Price) {o : Bytes ⊕ J.Peep C → Bool} {o' : Bytes ⊕ J.Deed C → Bool} (a : ∀ x, sight k x ≤ (o x).toNat) (b : ∀ x, (o' x).toNat ≤ due k x)
      (h : ∀ w s, Law.Calls o (Z.act w s) k.c) : Law.Calls o' (Joint.together Z Q next n) (total J ρ k n β) :=
    Cost.calls.1 ((together_takes' (fun w s => (Cost.calls.2 (h w s)).lighter a) fine ok few room hβ n).lighter b)
  refine ⟨?_, ?_, ?_⟩
  · exact one ⟨c, 1, 0, 0⟩ (by rintro (_ | x) <;> simp [sight]) (by rintro (_ | x) <;> simp [due]) fun w s => (hZ w s).1
  · exact one ⟨c', 0, 1, 0⟩ (by rintro (_ | x); exacts [le_rfl, by cases e : BothTries x <;> simp [sight, e]])
      (by rintro (_ | x); exacts [le_rfl, by cases e : x.Tries <;> simp [due, e]]) fun w s => (hZ w s).2.1
  · exact one ⟨c'', 0, 0, 1⟩ (by rintro (_ | x); exacts [le_rfl, by cases e : BothTries x <;> simp [sight, e]])
      (by rintro (_ | x); exacts [le_rfl, by cases e : x.Tries <;> simp [due, e]]) fun w s => (hZ w s).2.2
/-- **In numbers.** Among at most 25 holders, with 11 levels in accounts and 6 replies in runs, batches of at most 200 items, at most `2^20` calls of each kind for each word and at most `2^25`
steps, all three counts are at most `2^61`. -/
theorem both_counts_in_numbers {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : J.Ok C) (room : Rowing.Roomy J) (Z : J.Cheats C) (Q : ℕ) (next : Books p → Turn p)
    (n : ℕ) (hN : p.N ≤ 25) (hd : J.Y.deep ≤ 11) (hr : ∀ b, Course.Sight.rounds J.R b ≤ 6) (hn : n ≤ 2 ^ 25) (hZ : EachBoth Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
    (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ 200) : (Joint.together Z Q next n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) := by
  obtain ⟨a, b, c⟩ := both_counts_met fine ok room Z Q next n 200 6 _ _ _ hr hZ hβ
  have up {o : Bytes ⊕ J.Deed C → Bool} {u v t : ℕ} (h : Law.Calls o (Joint.together Z Q next n) (total J 6 ⟨2 ^ 20, u, v, t⟩ n 200)) (hu : u ≤ 1) (hv : v ≤ 1)
      (ht : t ≤ 1) : Law.Calls o (Joint.together Z Q next n) (2 ^ 61) := by
    refine Cost.calls.1 ((Cost.calls.2 h).mono ?_)
    have w : (wider J 6 ⟨2 ^ 20, u, v, t⟩).c ≤ 6 * (2 ^ 20 + (25 * 1 + 25 * 1 + 1 + 1)) + 5 * (2 ^ 20 + (25 * 1 + 25 * 1 + 1 + 1)) +
        25 * ((11 + 5) * 1 + (25 + 1) * 1 + 2 ^ 20) := by
      simp only [wider, SwornCounts.judging, lap]; gcongr
    have w' : (wider J 6 ⟨2 ^ 20, u, v, t⟩).t ≤ 2 := show t + v ≤ 2 by omega
    have w₁ : (wider J 6 ⟨2 ^ 20, u, v, t⟩).u ≤ 1 := hu
    have w₂ : (wider J 6 ⟨2 ^ 20, u, v, t⟩).v ≤ 1 := hv
    unfold BothCounts.total Price.turn
    generalize wider J 6 ⟨2 ^ 20, u, v, t⟩ = k at w w' w₁ w₂
    refine le_trans (by gcongr) (show 2 * _ + 2 * 2 + 2 ^ 25 * ((7 * 200 + 39) * _ + 616 * 1 + (200 * (25 + 1) ^ 2 + 81 * 25 + 2) * 1 +
      (200 * (9 * 25 + 2) + 39 * 25 + 50) * 2) ≤ _ from ?_)
    all_goals first | exact w | (norm_num; omega)
  exact ⟨up a le_rfl (Nat.zero_le _) (Nat.zero_le _), up b (Nat.zero_le _) le_rfl (Nat.zero_le _), up c (Nat.zero_le _) (Nat.zero_le _) le_rfl⟩

end RobustTables.Witness
