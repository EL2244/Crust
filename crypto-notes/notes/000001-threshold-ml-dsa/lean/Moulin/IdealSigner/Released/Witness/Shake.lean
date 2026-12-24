import Moulin.IdealSigner.Proof.Released.Steps
import Moulin.IdealSigner.Released.Witness.Proof
import Moulin.IdealSigner.Witness.Shake
/-! # The games with late approval on streams can be played and won -/
noncomputable section
namespace Moulin.IdealSigner.Released.Shake.Witness
open Common Classical Function IdealSigner.Witness
open ExpandA (widen)
open IdealSigner.Shake (Plain typed)
open IdealSigner.Shake.Witness (onStreams carried calls_onStreams)
open Released.Witness (finisher)
open Moulin.Witness (key)
open Hop (calls_via chance_on)

/-- The caller that runs an attempt to its rejection computes its matrix from streams, meets the premises of `Shake.Classical`
and can win. The whole game can be won on a message that was committed to and left. `IdealSigner.Shake.Witness.Probes` meets the premises of `Shake.Quantum`. -/
def Plays : Prop := (∀ k, let A := fun i => (finisher k false i).via onStreams
    (∀ i, Law.Calls IdealSigner.Shake.mark (A i) (30 * 35)) ∧ Sends IdealSigner.Shake.mark A 7 ∧
    ∀ new, 0 < (widen (game ⟨0, 1, 1⟩ new) Plain typed).chance A) ∧
  ∀ new, 0 < (widen (gameSampled ⟨0, 1, 1⟩ new) Plain typed).chance fun i => (IdealSigner.Witness.forger [] i).via onStreams

theorem stepSampled {C x σ B} {k : x.Reply → Prog Call Call.Reply Output} {l : Output × Pair × State × Book → Prog Oracle Oracle.Answer Bool}
    (r : x.Reply × State) (h : r ∈ (fixed table (answerSampled C key x σ)).support) :
    let H (x : Call) (σ : Pair × State × Book) :=
      (fun y : x.Reply × State => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answerSampled C σ.1 x σ.2.1
    true ∈ (fixed table ((k r.1).serve H (key, r.2, B.note r.2.log.head? x r.1) >>= l)).support →
    true ∈ (fixed table ((Prog.ask x k).serve H (key, σ, B) >>= l)).support := fun h' => by
  change true ∈ (fixed table (((_ <$> answerSampled C key x σ) >>= _) >>= l)).support
  rw [LawfulMonad.bind_assoc, bind_map_left]
  exact mem_bind r h h'
attribute [local irreducible] ranked offsetBy pick digest in
theorem left_wins (new) : 0 < (gameSampled ⟨0, 1, 1⟩ new).chance (IdealSigner.Witness.forger []) := by
  rw [gameSampled, chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (sampled (5 * 256)).support_nonempty
  refine mem_draw key key_mem (stepSampled (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩)
    (by rw [answerSampled, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)) ?_)
  refine stepSampled (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], []⟩)
    (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine stepSampled (some (testBits key, IdealSigner.Witness.opened), made) (mem_draw (fun _ => 1) (PMF.mem_support_uniformOfFintype _) ?_) ?_
  · simp only [table, show maskedImage 0 key (fun _ => 1) = IdealSigner.Witness.opened from rfl, if_pos kept]; exact here _
  obtain ⟨d, hd⟩ := (each 4 fun _ => Size.small.dither).support_nonempty
  let τ (j : Fin 4) := Attempt.make .small (still.nonce j) noise.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, .small), τ)] }
  have g0 : σ.attempt (0, .small) 0 = some (τ 0) := by simp [σ, State.attempt]
  refine stepSampled (_, σ) (by
    rw [show ∀ σ, answerSampled ⟨0, 1, 1⟩ key (.block (0, .small) 0) σ = answer ⟨0, 1, 1⟩ key (.block (0, .small) 0) σ from fun _ => rfl,
      answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (noise, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  obtain ⟨mu, hmu⟩ := (fixed table (digest (call <| Oracle.hash ·) pub.1 [])).support_nonempty
  refine stepSampled (_, { σ.setAttempt (0, .small) 0 _ with log := [([], mu)] }) (by
    rw [show ∀ σ, answerSampled ⟨0, 1, 1⟩ key (.commit (0, .small) 0 [] 0 0) σ = answer ⟨0, 1, 1⟩ key (.commit (0, .small) 0 [] 0 0) σ
      from fun _ => rfl, answer, g0]
    exact mem_bind mu hmu (mem_bind _ ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) new
    ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, []⟩)).support
  exact Released.Witness.open_win new _ _ _
attribute [local irreducible] finisher onStreams in
theorem plays : Plays := by
  refine ⟨fun k => ?_, fun new => carried (slots_sampled _ _) (left_wins new)⟩
  obtain ⟨-, a, b, -⟩ := Released.Witness.meets k false
  refine ⟨fun i => calls_via (a i) (calls_onStreams id 30 (by decide) (by omega)), fun i => ?_,
    fun new => carried (slots _ _) (Released.Witness.rejected k new)⟩
  exact Law.calls_mono (calls_via (b i) (calls_onStreams (!·) 1 (by decide) le_rfl)) (by omega)
end Moulin.IdealSigner.Released.Shake.Witness
