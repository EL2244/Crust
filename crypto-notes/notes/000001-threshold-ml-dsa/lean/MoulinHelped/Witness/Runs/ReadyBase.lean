import MoulinHelped.Witness.Runs.LateLock
import MoulinHelped.Witness.Runs.ReadyTables
open Common.Hop Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem tables_runs {g : Oracles} {xs : List (Move G)} {z : Play G} (h : Path Task.plan g Play.init xs z) :
    ∀ I ∈ z.1.tables.map (·.1), ∃ a ∈ z.1.runs, a.transcript.sid = some I :=
  tables_path h fun I hI => by simp [Play.init, World.empty] at hI

def batchQ (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Fp)) (j : Party G) : PostCommit G (Option ReadyBatch) :=
  some <$> openMaskedKey t j key (D₀.reply 4).word told

theorem batchQ_fly (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Fp)) (j : Party G) :
    ∃ f k, batchQ t key D₀ told j = .send f k ∧ f.echo = t.parties := ⟨_, _, rfl, rfl⟩

def batchRun0 (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Fp)) (no : ℕ) (o : OutputShares) (j : Party G) : OnlineRun G :=
  settleRun ⟨j, D₀, (no, o), [], none, none⟩ (batchQ t key D₀ told j)

def batchTags (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Fp)) (o : OutputShares) (j : Party G) (tags : List (Tag G)) :
    List (Tag G) := match batchQ t key D₀ told j with
  | .send f _ => if j ∈ f.echo then (j, D₀, (f.body o).entry) :: tags else tags
  | _ => tags

def enteredBatch (S : Finset (Party G)) (key : KeyInfo) (K : Size) (e : Entry G) (o : OutputShares) (s : State G) : State G :=
  { s with runs := s.runs ++ [batchRun0 (.batch S key K) key e.transcript e.revealed e.runNo o e.party],
           tags := batchTags (.batch S key K) key e.transcript e.revealed o e.party s.tags }

theorem enter_batch (e : Entry G) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (he : e.transcript.task = .batch S key K) (s : State G) :
    ∃ said, (said, enteredBatch S key K e (update e.out .key (cut (2944, 1280) ((s.share (.batch S key K) e.party).getD 0))) s) ∈
      (fixed g (State.enter realHooks e s)).support := by
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := e
  simp only at he; subst he
  obtain ⟨f, k, hf, -⟩ := batchQ_fly (.batch S key K) key ⟨.batch S key K, past⟩ told seat
  refine ⟨.sent (f.body (update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0)))), ?_⟩
  simp only [State.enter]
  rw [fixed_bind, fixed_pure, PMF.pure_bind]
  have hq : (some <$> openMaskedKey (.batch S key K) seat key (Transcript.reply ⟨.batch S key K, past⟩ 4).word told : PostCommit G (Option ReadyBatch)) =
      .send f k := hf
  dsimp only
  rw [hq, late_fly g _ _ ⟨seat, ⟨.batch S key K, past⟩, (no, update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0))), [], none, none⟩
    (by simp) f k]
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp [Run.send, enteredBatch, batchRun0, batchTags, hf, settleRun, List.set_append_right]
end MoulinHelped.Witness
