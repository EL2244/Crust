import Potluck.Checks.Win
import Potluck.Checks.Textbook
import Potluck.Threshold.Lagrange
import Faest.Proof.CSMain
import Faest.Proof.Padm
/-! The propositions of `Potluck/Spec/Sanity.lean` (`textbookIsSpecialCase` and `vidValues` are in `Textbook.lean`,
`plansExist` in `Combine.lean`). -/
namespace Faest.Checks
open Prog hiding pure bind
open Ctx

theorem interp {G : Group} (hC : G.C.OK) (ht : 1 ≤ G.t) (hn : G.n < 2 ^ G.C.P.lam) : Interp G := by
  have := hC.field
  intro _ x r _ hl hk c hc
  exact Thr.Shamir.sumL_weight hn ht hl hk x r c hc

/-- What the proofs use about a parameter set; `ε` bounds the probability that no counter works. -/
structure Fine (C : Ctx) (ε : Rat) : Prop where
  ok : C.OK
  fails : (1 - C.padm) ^ 2 ^ 32 ≤ ε
  tau : C.P.tau + 1 ≤ 2 ^ 32
  nmult : 2 * C.P.nmult ≤ 2 ^ 32

theorem allSets {P : Ctx → Prop} (h : ∀ C, Fine C ((1 / 2) ^ 4096) → P C) : AllSets P := fun s T b hT =>
  h _ ⟨faest_OK s T b hT, padm_pow_le s T b,
    by show s.params.tau + 1 ≤ _; clear hT T; cases s <;> decide,
    by show 2 * s.params.nmult ≤ _; clear hT T; cases s <;> decide⟩

theorem allGroups {P : Group → Prop} (h : ∀ G : Group, Fine G.C ((1 / 2) ^ 4096) → Interp G → P G) : AllGroups P :=
  allSets fun C hC n t f b ht hn => h ⟨C, n, t, f, b⟩ hC (interp hC.ok ht hn)

variable {C : Ctx} {ε : Rat}

theorem Fine.sign (h : Fine C ε) {k pk} (hk : C.validKey pk k = true) (msg rho) :
    Works ε pk msg (C.sign' k pk msg rho) := ⟨signs_sign h.ok hk _ _, by rw [sign_fails]; exact h.fails⟩

theorem Fine.late (h : Fine C ε) {k pk} (hk : C.validKey pk k = true) (msg) :
    Works ε pk msg (lateSign C k pk msg) := ⟨signs_late h.ok hk _, by rw [late_fails]; exact h.fails⟩

theorem prob_isNone {α : Type} (p : Prog C.O (Option α)) :
    probROM (do pure (← p).isNone) = wp p [] fun r => ind (r.1 = none) := by
  simp only [probROM_eq, bind_eq, pure_eq, wp_bind, wp_pure, Option.isNone_iff_eq_none]

theorem signaturesVerify : SignaturesVerify := allSets fun C h msg rho =>
  ⟨same_valid (p := fun k pk => C.sign' k pk msg rho) fun _ _ hk => signs_sign h.ok hk _ _,
    same_valid (p := fun k pk => lateSign C k pk msg) fun _ _ hk => signs_late h.ok hk _⟩

theorem signingSucceeds : SigningSucceeds := allSets fun _ h _ _ _ _ => by
  rw [prob_isNone, prob_isNone, sign_fails, late_fails]; exact ⟨h.fails, h.fails⟩

theorem sameDistribution : SameDistribution := allGroups fun _ _ hI _ _ hp hu _ _ _ _ => same_of_wp fun _ => by
  rw [bind_eq, bind_eq, wp_bind, wp_bind, wp_thresholdSign hI hp hu]

theorem protocolWorks : ProtocolWorks := allGroups fun _ h hI p msg hp =>
  protocol_works hI (fun _ _ hk => h.late hk msg) p hp

theorem gamesWinnable : GamesWinnable := fun strong =>
  ⟨allSets fun C h => pre_winnable (p := fun pk => C.sign' (C.findKey pk) pk [] 0)
      (fun _ _ hk => h.sign (findKey_valid hk) _ _) (fun _ _ => count_sign h.tau h.nmult _ _ _ _ _) strong,
    allGroups fun G h _ => group_winnable (p := fun pk => G.C.sign' (G.C.findKey pk) pk [] 0)
      (fun _ _ hk => h.sign (findKey_valid hk) _ _) (fun _ _ => count_sign h.tau h.nmult _ _ _ _ _) strong⟩

theorem thresholdSharp : ThresholdSharp := allGroups fun _ h hI hf strong v hn =>
  thief_wins hI (fun _ _ hk => h.sign hk _ _) hf strong v hn

end Faest.Checks
