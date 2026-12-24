import RobustTables.Witness.SwornOpens
import RobustTables.Witness.SwornRunFirst
import RobustTables.Witness.SwornLedger
import RobustTables.Witness.Controls.LabelPrepare
import RobustTables.Witness.Controls.Met

/-! # (D3) with one honest end, from the first state -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTables.Sworn (Fns Keys low more keysIn Told)
open RobustTables.Sworn.Blinding (routes)
open RobustTables.Witness.Controls (prepare oneList Threes)
namespace Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {α β : Type} {Q : ℕ} {key : Key} {g : Fns Y C} {t : Y.Streams C} {ε : ℝ}

/-- A program of moves of the game below, in the game with accounts. It stops at a call of the hash and at a move that is gone. -/
def carry : X.Player α → Y.Player C (Option α)
  | .ret a => pure (some a)
  | .draw l k => .draw l fun b => carry (k b)
  | .ask (.inl _) _ => pure none
  | .ask (.inr x) k => play' x >>= fun r => r.elim (pure none) fun r => carry (k r)
/-- All calls are moves that stand in both games. -/
def Stays : X.Player α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Stays (k b)
  | .ask (.inl _) _ => False
  | .ask (.inr x) k => (¬ Gone x ∧ trimmed x = x) ∧ ∀ r, Stays (k r)
theorem Stays.seq {A : X.Player α} {f : α → X.Player β} (h : Stays A) (h' : ∀ a, Stays (f a)) : Stays (A >>= f) := by
  induction A with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl z => exact h.elim
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem stays_act {x : X.Move} (h : ¬ Gone x) (e : trimmed x = x) : Stays (Controls.act x) := ⟨⟨h, e⟩, fun _ => trivial⟩
theorem stays_name (y) : Stays (Controls.act (X := X) (.name y {} 0)) := stays_act id (by simp only [trimmed, Pi.zero_apply, map_zero]; rfl)
/-- Such a program ends as in the game below. -/
theorem carry_ends {A : X.Player α} (h : Stays A) {P : α → X.State → Prop} {s O} {b : Keys Y} (e : Controls.Ends {} C C' Q (fixOf g) key P A s) :
    Ends C' Q key g t (fun r u b' => (∃ a, r = some a ∧ P a u.1) ∧ u.2 = O ∧ b' = b) (carry A) (s, O) b := by
  induction A generalizing s with
  | ret a => exact ends_pure ⟨⟨a, rfl, e (a, s) ((PMF.mem_support_pure_iff _ _).2 rfl)⟩, rfl, rfl⟩
  | draw l k ih =>
    intro y hy
    rw [run_eq] at hy
    obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih c (h c) (fun z hz => e z ((PMF.mem_support_bind_iff ..).2 ⟨c, hc, hz⟩)) y ((run_eq ..).symm ▸ hy)
  | ask x k ih => cases x with
    | inl z => exact h.elim
    | inr x =>
      refine on_move h.1.1 ?_
      rw [h.1.2]
      intro r hr v hv
      obtain rfl := eq_of_heq hv
      refine ih r.1 (h.2 _) fun z hz => e z ((Controls.mem_seq (A := Controls.act x) (f := k)).2 ⟨r, ?_, hz⟩)
      rwa [Controls.run_act, Controls.moveBy_all, fixOf_all]

/-- The dispute at the height 0 after List. -/
def first (S : Finset p.Party) (msg : Bytes) (dl : p.Party → X.Opens) : X.Dispute := ⟨{ list := oneList S msg }, [], 0, dl⟩
/-- Party `j` prepares, sends List and answers this dispute. -/
def answered (j : p.Party) (S : Finset p.Party) (msg : Bytes) (dl : p.Party → X.Opens) : X.Player (Option (X.Opens × (p.Party → X.Both))) := do
  prepare [j]
  let _ ← Controls.plain (.list j (oneList S msg))
  Controls.late (.dispute j 0 0 dl (0, [], []))
/-- Then `j` signs its sketch toward `l`, who signs this value plus 1. -/
def accusing (v j l : p.Party) (S : Finset p.Party) (msg : Bytes) (dl : p.Party → X.Opens) : Y.Player C (Option (X.R.K × X.Both)) := do
  call' (.fix {} 0)
  let r := ((← carry (answered j S msg dl)).bind id).getD 0
  disputing v j l (first S msg dl) r.1 r.2 (r.2 l + 1)
theorem stays_answered (j : p.Party) (S msg dl) : Stays (answered (X := X) j S msg dl) := by
  simp only [answered, prepare, Controls.joining, Controls.naming, Controls.passing, Controls.holding, Controls.plain, Controls.late]
  repeat' first | exact stays_name _ | exact stays_act id rfl | exact trivial | refine Stays.seq ?_ fun _ => ?_
theorem answered_ends (ok : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hQ : 0 < Q) {j l S msg dl} (hj : j ∉ C) (ne : l ≠ j) (hS : #S = p.T ∧ j ∈ S ∧ l ∈ S) :
    Controls.Ends {} C C' Q (fixOf g) key (fun r s => ∃ mine ψ, r = some (mine, ψ) ∧ Told s j (.inr (.row (first S msg dl) mine ψ)) ∧
      ∃ a ∈ s.2.1.answered j 0, (j, 0) ∈ s.2.1.holds ∧ l ∈ a.1.view.list.signers.erase j) (answered j S msg dl) ({}, {}, {}) := by
  refine Controls.ends_then (Controls.prepare_ends ok three hk hQ (by simp) (by simp [hj])) fun _ F W V ⟨h, did⟩ => ?_
  dsimp only at h did
  have la := Controls.may_list ok three hS.1 hS.2.1 msg h.took (did j (by simp))
  refine Controls.on_list h.keyed la.1 la.2 fun _ W₁ m₁ _ _ => ?_
  rw [← bind_pure (Controls.late _)]
  refine Controls.late_gives trivial (Controls.dispute_gives (o := { view := { list := oneList S msg } }) (by simp [m₁.seen, oneList])
    ⟨by simp [m₁.holds, oneList], by simp [m₁.rest, h.quiet], Nat.zero_le _⟩ fun _ => .inl rfl) (Controls.ends_pure ⟨_, _, rfl, ?_, ?_⟩)
  · simp [Told, first]
  · simp [m₁.holds, oneList, ne, hS.2.2]
end Giving
open Giving

variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ}
/-- **(D3) is played from the first state with one honest end.** On the setting of the controls, with batches of three items, the honest party `j` prepares, sends List, answers a dispute at the
height 0 and signs its sketch toward the corrupt signer `l`. The adversary signs another value under the key of `l`. Under all fixed oracles, streams and keys, for a key that passes its
test and signers whose signatures pass, each honest holder sends its true points of the pair key and of the mask. -/
theorem point_accused (fine : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hQ : 0 < Q) (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) {v j l : p.Party}
    {S : Finset p.Party} (msg : Bytes) (dl : p.Party → X.Opens) (hv : v ∉ C) (hj : j ∉ C) (hl : l ∈ C) (hS : #S = p.T ∧ j ∈ S ∧ l ∈ S) (signs : Signs b j ∧ Signs b l) :
    ∀ z ∈ (run C' Q key g t (accusing v j l S msg dl) (({}, {}, {}), {}) b).support, z.1.1 = some (truePoints C' g {} (first S msg dl) s(j, l) v) := by
  refine ends_then (P := fun r _ _ => r = some (truePoints C' g {} (first S msg dl) s(j, l) v)) (fix_ends {} 0) ?_
  rintro _ _ b ⟨rfl, rfl⟩
  refine ends_then (carry_ends (stays_answered j S msg dl) (answered_ends fine three hk hQ hj (fun e => hj (e ▸ hl)) hS)) ?_
  rintro _ ⟨s, _⟩ b ⟨⟨_, rfl, mine, ψ, rfl, told, holds⟩, rfl, rfl⟩
  exact point_given g t b s _ (k := ({}, 0)) hv hj hl rfl told holds (by simp) signs
open Controls Ledgers SeedEngine.Witness in
/-- **The premises of the runs with at most one corrupt end are met** among four holders with party 3 corrupt, with a stock key and on a ledger that meets the premises on accounts, for each scheme. Some
scheme accepts all texts and signatures, and its signers give signatures. -/
theorem points_met : ∃ (X : Firm four) (key : Key), X.Fine {3} {3} (MoulinCores.bits 256) ∧ Threes X ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    (∀ Γ, ∃ Y : X.Ledger, Y.Ok {3} ∧ Y.Γ = Γ) ∧
    ∃ Γ : Adaptive.Records.Scheme, (∀ k m σ, Γ.checks k m σ) ∧ ∀ k m, ∀ s ∈ (Γ.sign k m).support, s ≠ none := by
  obtain ⟨R, hR, text, res, ⟨o⟩⟩ := rings_over four 8 256 0 (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ok := threes_ok four_ok ⟨rfl, rfl, rfl⟩ hR fun _ => ⟨fun _ => rfl, fun _ => rfl, .inl Subset.rfl⟩
  obtain ⟨-, key, -, -, -, -, a, b, -⟩ := MoulinTables.Witness.steady_met
  refine ⟨threes R, key, ⟨ok, Subset.rfl, rfl⟩, threes_threes R, a, b, fun Γ => ?_,
    ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => True⟩, fun _ _ _ => trivial, fun _ _ s hs => by rw [(PMF.mem_support_pure_iff _ _).1 hs]; nofun⟩
  let w : (threes R).Words := Over.words' (X := threes R) o
  have few (c : Ring) : 15 ≤ residues (w.carrier c) := by
    cases c
    · exact ((residues_field R.K).trans text.fields.1).ge.trans' (by norm_num)
    · exact ((residues_field R.L).trans text.fields.2).ge.trans' (by norm_num)
    · exact ((residues_field (threes R).F).trans (Nat.card_eq_fintype_card.symm.trans (GaloisField.card Common.q 11 (by norm_num)))).ge.trans' (by norm_num)
    · exact o.large.ge.trans' (by norm_num)
  choose node nodes _ using fun c => exists_nodes _ (few c)
  obtain ⟨code, inj⟩ := exists_code (X := threes R) (Fin 64 → Fin 256) (Fin 64 → Fin 256)
  obtain ⟨away, far⟩ := exists_away (p := four) (C := {3}) (C' := {3}) Subset.rfl rfl (by norm_num)
  refine ⟨{ w with
      A _ := Fin 32, B _ := Fin 32, node := node, pair _ k := (.ofNat 32 (k / 32), .ofNat 32 k), cap := 1024, wide := 0, deep := 2, most := 1
      blocks _ := [5, 5], Dg := Fin 64 → Fin 256, Sm := Fin 64 → Fin 256, Γ := Γ, code := code, away := away },
    ⟨⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), nodes c, fun a ha b hb e => ?_⟩, RobustTools.Proof.allHide four.Party four.f {3} le_rfl (by decide),
      fun c => ⟨?_, fun _ => rfl⟩⟩, o.words, res,
      ⟨by norm_num, ?_, le_rfl, fun k hk _ => ⟨by simp, by show k < 5 * (5 * 1); omega, le_rfl⟩⟩, inj, far⟩, rfl⟩
  · have ha : a < 1024 := ha
    have hb : b < 1024 := hb
    have e₁ : a / 32 % 32 = b / 32 % 32 := congrArg (·.1.val) e
    have e₂ : a % 32 = b % 32 := congrArg (·.2.val) e
    omega
  · cases c
    · exact hR.zero.1
    · exact hR.zero.2.1
    · exact fun j => by simpa [Ledger.points, Ledger.base] using (ok.rings.zero.2.2 j).map (threes R).emb
    · exact o.isSlot
  · show Fintype.card (four.Party ⊕ Sym2 four.Party) ≤ 1024
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]
    decide

end RobustTables.Witness
