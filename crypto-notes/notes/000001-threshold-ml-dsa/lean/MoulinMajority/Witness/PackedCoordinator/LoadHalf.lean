import MoulinMajority.Witness.PackedCoordinator.LoadPass
import MoulinMajority.Witness.Runs.BatchNfRun
import MoulinMajority.Witness.Runs.Load2
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (key : KeyInfo) (L : ℕ) (T : Table G) (δ : Row → ℕ → Pair)
  (P : List (SessionId G × (Party G → OutputShares))) (s₀ : State G)

def ldQ' (j : Party G) : PostCommit G (Option ReadyBatch) := if j ∈ t.signers then ldQ g t key L T δ j else .fail

theorem ldQ_fly (j : Party G) : ∃ F k, ldQ g t key L T δ j = .send F k ∧ F.spread = true ∧
    (∀ o, F.body o = { toCoordinator := cut (2816, 0) (o Output.key - o Output.keyMask), entry := (fun j' => if j' ∈ (ta t key).parties then codeword (ta t key).f (cut (2816, 0) (o Output.key - o Output.keyMask)) (G.point j') else 0) }) ∧
    ∀ r l, k r l = some <$> ((fitted (ta t key).parties (ta t key).f l >>= spreadRest (ta t key) j (2816, 0) 0) >>=
      loadTail (ta t key) key ((ldD₀ g t key L T δ).reply 4).word (κF g t key L T δ).revealed) :=
  batchQ_shape _ _ _ _ j

theorem lq_zero' {j : Party G} (hj : j ∈ t.signers) :
    lq g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) 0 j = ldQ g t key L T δ j := by
  obtain ⟨F, k, h, -⟩ := ldQ_fly g t key L T δ j
  rw [lq_zero_of_fly g _ _ _ _ (show ldQ' g t key L T δ j = .send F k by simp only [ldQ', if_pos hj, h]), h]

theorem ldRun_eq {j : Party G} (hj : j ∈ t.signers) : ldRun g t key L T δ P s₀ j =
    lrun g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldNo g t key L T δ P) (ldD₀ g t key L T δ) (ldQ' g t key L T δ) 0 j := by
  simp only [lrun, lq_zero' g t key L T δ P s₀ hj]; rfl

theorem ldHalf0 {s : State G} (hs : LdAt g t key L T δ P s₀ G.n s) (hb : More.below (ta t key) G.n = t.signers) :
    LHalf g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldNo g t key L T δ P) (ldD₀ g t key L T δ)
      (ldQ' g t key L T δ) (ldIdx t key s₀) 0 ∅ s := by
  refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i hi m hm key' sh hmem => ?_, fun i hi m hm key' hmem => ?_⟩
  · rw [if_neg (notMem_empty j), ← ldRun_eq g t key L T δ P s₀ hj]
    exact hs.runs j (hb ▸ hj)
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    rw [lq_zero' g t key L T δ P s₀ hi] at hf
    apply hs.tags i (hb ▸ hi)
    unfold batchTags
    rw [show batchQ (ta t key) key (ldD₀ g t key L T δ) (κF g t key L T δ).revealed i = .send f k from hf]
    simp only [if_pos hie]
    exact List.mem_singleton_self _
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨F, k, h, -⟩ := ldQ_fly g t key L T δ i
    simp [lateAt, ldQ', if_pos hi, h, servedLog] at hmem
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨F, k, h, -⟩ := ldQ_fly g t key L T δ i
    simp [lateAt, ldQ', if_pos hi, h, servedLog] at hmem

theorem ldCalm (hnf : ∀ n < 2, ∀ j ∈ t.signers,
      lq g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) n j ≠ .fail) :
    LCalm g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) 2 := by
  have hq : ∀ j, EveryL (Calm1L (ta t key)) Witness.Served (ldQ' g t key L T δ j) := fun j => by
    unfold ldQ'; split
    · exact EveryL.map _ (everyL_loading _ j _ _ _)
    · trivial
  have hks : ∀ j, Witness.Kinds [((ta t key).parties, true), ((ta t key).parties, false)] (ldQ' g t key L T δ j) := fun j => by
    unfold ldQ'; split
    · exact Kinds.map _ (kinds_loading _ j _ _ _)
    · trivial
  exact lcalm_ofQ (ta t key) g (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) 2 hq
    (fun n hn j hj => fly_of_nofailQ (ta t key) g _ _ _ hq hks _ (by simpa using hn) j (hnf n hn j hj))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofQ (ta t key) g _ _ _ hq hks _ n i j hi hj)
end MoulinMajority.Packed.CoordinatorWitness.Run
