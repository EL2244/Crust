import MoulinHelped.Witness.Packed.PassK
import MoulinHelped.Witness.PackedCoordinator.RunLock2
open Common.Hop MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem enter_batchE (g : Oracles) (e : Entry G) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (he : e.transcript.task = .batch S key K)
    (s : State G) : ∃ f k, batchQ (.batch S key K) key e.transcript e.revealed e.party = .send f k ∧
      (.sent (f.body (update e.out .key (cut (2944, 1280) ((s.share (.batch S key K) e.party).getD 0)))),
        enteredBatch S key K e (update e.out .key (cut (2944, 1280) ((s.share (.batch S key K) e.party).getD 0))) s) ∈
      (fixed g (State.enter realHooks e s)).support := by
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := e
  simp only at he; subst he
  obtain ⟨f, k, hf, -⟩ := batchQ_fly (.batch S key K) key ⟨.batch S key K, past⟩ told seat
  refine ⟨f, k, hf, ?_⟩
  simp only [State.enter]
  rw [fixed_bind, fixed_pure, PMF.pure_bind]
  have hq : (some <$> openMaskedKey (.batch S key K) seat key (Transcript.reply ⟨.batch S key K, past⟩ 4).word told : PostCommit G (Option ReadyBatch)) =
      .send f k := hf
  dsimp only
  rw [hq, late_fly g _ _ ⟨seat, ⟨.batch S key K, past⟩,
    (no, update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0))), [], none, none⟩ (by simp) f k]
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp [Run.send, enteredBatch, batchRun0, batchTags, hf, settleRun, List.set_append_right]

variable (g : Oracles) (t : Task G) (key : KeyInfo) (L : ℕ) (T : Table G) (δ : Row → ℕ → Pair)
  (P : List (SessionId G × (Party G → OutputShares))) (s₀ : State G)

abbrev hvF : ℕ → View G := hv t (rF g t key L T δ) T δ
abbrev κF : PrepResult G := ended t (DK t (hvF g t key L T δ) 18).reply
def keptOf : Task G → Finset ℕ | .batch _ _ K => K.signers | _ => ∅
abbrev ta : Task G := .batch t.holders key ⟨4, 0, 0, keptOf t⟩
def ldP : List (SessionId G × (Party G → OutputShares)) := passedAfter P (ridK t (hvF g t key L T δ))
def ldE (j : Party G) : Entry G := entryAtK t T δ (hvF g t key L T δ) (ldP g t key L T δ P) 17 j (κF g t key L T δ)
def ldOwn (j : Party G) : OutputShares := update (ldE g t key L T δ P j).out .key (cut (2944, 1280) ((s₀.share (ta t key) j).getD 0))
def ldNo (j : Party G) : ℕ := (ldE g t key L T δ P j).runNo
def ldD₀ : Transcript G := (DK t (hvF g t key L T δ) 18).afterCommit
def ldQ (j : Party G) : PostCommit G (Option ReadyBatch) := batchQ (ta t key) key (ldD₀ g t key L T δ) (κF g t key L T δ).revealed j
def ldIdx (j : Party G) : ℕ := s₀.runs.length + #(More.below (ta t key) j)
def ldRun (j : Party G) : OnlineRun G :=
  batchRun0 (ta t key) key (ldD₀ g t key L T δ) (κF g t key L T δ).revealed (ldNo g t key L T δ P j) (ldOwn g t key L T δ P s₀ j) j
def ldEnter (j : Party G) (s : State G) : State G :=
  enteredBatch t.holders key ⟨4, 0, 0, keptOf t⟩ (ldE g t key L T δ P j)
    (update (ldE g t key L T δ P j).out .key (cut (2944, 1280) ((s.share (ta t key) j).getD 0))) s

theorem ldE_dg (htA : t.afterCommit = ta t key) (j : Party G) : (ldE g t key L T δ P j).transcript.task = ta t key := by
  rw [← htA]; exact entryAtK_t _ _ _ _

theorem ldEnter_eq {j : Party G} {s : State G} (hs : s.stored = s₀.stored) : ldEnter g t key L T δ P j s =
    ⟨s.runs ++ [ldRun g t key L T δ P s₀ j], batchTags (ta t key) key (ldD₀ g t key L T δ) (κF g t key L T δ).revealed
      (ldOwn g t key L T δ P s₀ j) j s.tags, s.stored, s.reports, s.sessions, s.attemptsSpent, s.fast⟩ := by
  have hsh : s.share (ta t key) j = s₀.share (ta t key) j := by unfold State.share; rw [hs]
  simp only [ldEnter, enteredBatch, ldRun, ldOwn, ldNo, hsh]
  rfl
end MoulinHelped.Packed.CoordinatorWitness.Run
