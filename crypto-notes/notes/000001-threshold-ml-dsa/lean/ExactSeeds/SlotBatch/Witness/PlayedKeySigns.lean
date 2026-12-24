import ExactSeeds.SlotBatch.Witness.PlayedKeyIssues
import ExactSeeds.SlotBatch.Witness.PlayedKeySignsRate
/-! # A key is made among 25 holders, and a signature comes out under it -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite
open SlotBatch.Witness SlotBatch.Witness.Join

namespace Signing
theorem keeps_mono {Γ : Profile} {G : SlotRuns.Engine Γ} {S : Suite Γ G} {α : Type} {B : S.Caller α} {b n b' n' : ℕ}
    (h : Suite.Keeps B ⟨b, b, b, b, 1⟩ ⟨⟨n, n, n, n, 1⟩, n, n, n, n⟩) (hb : b ≤ b') (hn : n ≤ n') :
    Suite.Keeps B ⟨b', b', b', b', 1⟩ ⟨⟨n', n', n', n', 1⟩, n', n', n', n'⟩ :=
  ⟨h.1.mono hb, h.2.mono hb, h.3.mono hb, h.4.mono hb, h.5, h.6.mono hn, h.7.mono hn, h.8.mono hn, h.9.mono hn, h.10, h.11.mono hn,
    h.12.mono hn, h.13.mono hn, h.14.mono hn⟩
variable (z : Choice) (e : Rho → Mat) (H : Bytes → Out) (msg : Bytes) {C : Finset (Fin 25)} {U : SeedEngine.Sets (Fin 25) 8} (lead : Fin 25)
variable (C U) in
/-- The coordinator: key generation, and the session on the known streams `κ`. -/
def leads (κ : (kid : ((calm z e).under C U).Kid) → kid.J.E.Table × (toward (engine nobody z.lever z.brief) U).Streams)
    (k : ((calm z e).under C U).Kid × (Fin 25 → (toward (engine nobody z.lever z.brief) U).Wires) → Fin 25 →
      (toward (engine nobody z.lever z.brief) U).Wires) : ((calm z e).under C U).Forger :=
  maker z e C U lead >>= second (S := (calm z e).under C U) C (sessions z e C U msg) lead (fun _ => .part H _ 36 36) κ k
theorem rest_calls (within : C ⊆ U.1) (a) :
    (rest (S := (calm z e).under C U) C (sessions z e C U msg) lead (fun _ => .part H _ 36 36) a).Calls (fun _ => true) (2 ^ 26) := by
  have prep := prepare_calls C { sessions z e C U msg (e a.1.2.1) with key := a.2 } lead (fun _ => Classical.arbitrary _) (L := 142)
    fun ν y h => shapes z within _ _ y h
  have all : (Setup.Session.signBeside H C a.1.pk { sessions z e C U msg (e a.1.2.1) with key := a.2 } lead
      fun _ => Classical.arbitrary _).Calls (fun _ => true) _ := prep.bind (b := (10 + 36 * (4 + 7)) * (25 + 1)) fun p => by
    cases p
    exacts [Prog.Calls.pure _ _, runBeside_calls (G := toward (engine nobody z.lever z.brief) U) H C a.1.pk
      { sessions z e C U msg (e a.1.2.1) with key := a.2 } (l := 4) (fun one => levels_le nobody z.lever z.brief one) ..]
  rw [whole_eq, sign_eq] at all
  exact (all.2 .done).mono ((Nat.sub_le ..).trans (count nobody z.lever z.brief (e a.1.2.1) msg))
theorem both_keeps (within : C ⊆ U.1) (κ k) : Suite.Keeps (leads z e H msg C U lead κ k) fewKeys fewUnder :=
  keeps_mono (both_keep (maker_keeps z e lead within) (maker_apart z e lead) (fun _ _ => rfl) (rest_calls z e H msg lead within))
    (by norm_num) (by norm_num)
theorem whole_gets (within : C ⊆ U.1) (rid rho) (s : Pair) (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Odd (S := (calm z e).under C U) H (rid, rho, image (e rho) s) msg) :
    0.132 ≤ gets (S := (calm z e).under C U) H C (sessions z e C U msg) lead (fun _ => .part H _ 36 36) rho s t u y :=
  (delivers z e msg within H rid rho t u y h₁ h₂ even lead _).trans_eq
    (gets_whole (S := (calm z e).under C U) H C (sessions z e C U msg) lead rfl rfl)
/-- Among honest holders the chances hold on all known streams. -/
theorem leads_any (none : C = ∅) (κ₀ κ) :
    1 - 1 / 2 ^ 60 ≤ keysChance H ∅ (onKnown κ₀ κ (leads z e H msg C U 0 (fun _ => Classical.arbitrary _) fun _ => 0))
      (Stored (S := (calm z e).under C U) ∅) ∧
    1 / 8 ≤ keysChance H ∅ (onKnown κ₀ κ (leads z e H msg C U 0 (fun _ => Classical.arbitrary _) fun _ => 0))
      (Answered (S := (calm z e).under C U) H ∅ msg) := by
  subst none
  rw [leads, onKnown_eq (maker_apart z e 0) fun _ _ => rfl]
  exact (after_first (notMem_empty _) (maker_any z e 0 rfl H κ₀) (c := 0.132) (by norm_num) (fun _ => rfl)
    (fun _ c => (notMem_empty _ c).elim) (whole_gets z e H msg 0 (empty_subset _))).imp_right (le_trans (by norm_num))
end Signing
open Signing

theorem exists_lead {C : Finset (Fin 25)} {U : SeedEngine.Sets (Fin 25) 8} (within : C ⊆ U.1) : ∃ lead, lead ∉ C := by
  have few : #C < #(univ : Finset (Fin 25)) := ((card_le_card within).trans_eq U.2).trans_lt (by decide : 8 < #(univ : Finset (Fin 25)))
  exact (exists_mem_notMem_of_card_lt_card few).imp fun _ h => h.2
theorem moved_of {Γ : Profile} {G : SlotRuns.Engine Γ} {S : Suite Γ G} {e lever brief again} (h : S.Full e lever brief again) {C U}
    (w : C ⊆ U.1) : S.Moved e C U (SlotRuns.Engine.least brief) :=
  ⟨Proof.Moved.fits_move h.2.1.fits w, fun A => Proof.Deploy.fits_move (h.2.1.batches A).fits.1 w, Proof.Deploy.runs_move h.1.fits w⟩
theorem keySigns : KeySigns := fun lever brief again => by
  let z : Choice := ⟨lever, brief, again⟩
  refine ⟨profile lever, Join.wide lever, fun e => ⟨_, calm z e, calm_full z e, fun H msg C U within => ?_⟩⟩
  obtain ⟨lead, out⟩ := exists_lead within
  have made := maker_fails (C := C) (U := U) z e lead within H
  have both := after_first (S := (calm z e).under C U) (x := sessions z e C U msg) (k := fun a => a.2) out made
    (c := 0.132) (by norm_num) (fun _ => rfl)
    (fun _ _ _ => rfl) (whole_gets z e H msg lead within)
  exact ⟨moved_of (calm_full z e) within, leads z e H msg C U lead _ fun a => a.2, both_keeps z e H msg lead within _ _, both.1,
    le_trans (by norm_num) both.2,
    issues_after (S := (calm z e).under C U) (x := sessions z e C U msg) out made (by norm_num) (fun _ => rfl) (fun _ _ _ => rfl)
      (whole_gets z e H msg lead within)⟩
/-- **One deployment signs beside each corrupt set,** in the moved game for one key, for keys that are not odd. -/
theorem deployed_signs (lever brief : Bool) : ∃ Γ : Profile, Wide Γ ∧ ∃ P : Deployment Γ, P.Ok (SlotRuns.Engine.least brief) ∧ RunsMet P.G ∅ lever brief ∧
    (∀ A, (P.J A).Met A ∅ lever brief) ∧ ∃ n : Counts, (∀ A, n.Capped (P.J A) brief) ∧ ∀ C U, C ⊆ U.1 → ∀ A msg, ∃ x : (P.under C U A).Session,
      x.msg = msg ∧ x.Fits ∅ 36 ∧ x.O = univ ∧ (∀ H pk lead salt, Setup.Keeps (Setup.Session.signBeside (J := P.under C U A) H C pk x lead salt) n) ∧
      ∀ (H : Bytes → Out) rho (s : Pair) lead salt, size s.1 ≤ 4 → size s.2 ≤ 4 → Further.Regular (9 * 1023) A →
        (∀ mu, digest (LowerBounds.Exact.fixedHash H) (.of (rho, A) (image A s)) msg = pure mu → 3 / 4 ≤ Further.calm H (image A s) mu) →
        0.132 ≤ Setup.Session.deliversBeside (J := P.under C U A) H C x (rho, A) s lead salt := by
  let z : Choice := ⟨lever, brief, false⟩
  refine ⟨profile lever, Join.wide lever, Signing.deployment z, Signing.deployment_ok z, runs_met nobody lever brief, setup_met nobody lever brief,
    flat ((142 + 6) * ((25 + 1) * (2 + 25 * 465)) + (10 + 36 * (4 + 7)) * (25 + 1)), fun A => flat_capped nobody lever brief A (by norm_num),
    fun C U within A msg => ⟨Moving.moved (J := (Signing.deployment z).J A) C U (session nobody lever brief A msg), rfl,
      Moving.moved_fits C U _ (session_fits nobody lever brief A msg) (fun r m => read_write nobody lever A _ r m), rfl, fun H pk lead salt => ?_, ?_⟩⟩
  · have k := beside_keeps (J := (Signing.deployment z).under C U A) H C pk
      (Moving.moved (J := (Signing.deployment z).J A) C U (session nobody lever brief A msg)) lead salt (L := 142) (l := 4)
      (fun ν y h => Signing.shapes_of (Signing.deployment z) (Signing.deployment_ok z) within (batch_rounds nobody lever brief _) _ y h)
      (levels_le nobody lever brief)
    have e₁ : stepCalls ((Signing.deployment z).under C U A) = 2 + 25 * 465 :=
      (by decide : 2 + Fintype.card (Fin 25) * SeedEngine.parts 30 = 2 + 25 * 465)
    rw [e₁] at k
    exact k
  intro H rho s lead salt h₁ h₂ r c
  exact Signing.delivers_of (Signing.deployment z) (Signing.deployment_ok z) within (batch_rounds nobody lever brief _) r rfl
    (session nobody lever brief A msg) (session_fits nobody lever brief A msg)
    (fun r m => read_write nobody lever A _ r m) (short_small nobody lever brief A msg) (levels_le nobody lever brief)
    (loss_small nobody lever brief A msg ((count nobody lever brief A msg).trans (by norm_num))) H rho _ _ _ h₁ h₂ c lead salt
end ExactSeeds.SlotBatch.Joined.Witness
