import Moulin.IdealSigner.Proof.Shake
import Moulin.IdealSigner.Witness.Proof
/-! # The games on streams can be played and won -/
noncomputable section
namespace Moulin.IdealSigner.Shake.Witness
open Common ExpandA Classical Function IdealSigner.Witness
open Moulin.Witness (key)
open Hop (calls_via calls_each calls_add calls_one chance_on)

/-- A call for a matrix becomes 30 calls of SHAKE128, and each other call is sent on. -/
def onStreams (c : Call) : Prog (Ask Plain) (Ask.Reply Call.Reply) c.Reply :=
  if h : Plain c then .ask (.send c h) .ret else match c with
    | .oracle (.expandA rho) => expandA (fun p => .ask (.x p) .ret) rho
    | .oracle (.hash y) => .ask (.send (.oracle (.hash y)) nofun) .ret
    | .oracle (.weights s w) => .ask (.send (.oracle (.weights s w)) nofun) .ret
    | .mask .. | .seed _ | .sums _ | .publish | .block .. | .commit .. | .test .. | .release .. => pure none
/-- A caller that makes a key and hands in a fixed signature on the empty message. -/
def guesser : Adversary := fun _ => .ask (.mask 0 0) fun _ => .ask (.seed 0) fun _ => .ask .publish fun _ =>
  .ret ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩
/-- The caller that signs computes its matrix from streams, meets the premises of `Shake.Classical`, and has a response released.
The game on `μ` and the whole game can be won by a forgery. -/
def Plays : Prop := (∀ k, let A := fun i => (signer k none i).via onStreams
    (∀ i, Law.Calls mark (A i) (30 * 35)) ∧ Sends mark A 7 ∧ 0 < (widen (game ⟨0, 1, 1⟩ .message) Plain typed).chance A) ∧
  0 < (widen (game ⟨0, 0, 0⟩ .mu) Plain typed).chance (fun i => (Witness.forger [0] i).via onStreams) ∧
  0 < (widen (gameSampled ⟨0, 0, 0⟩ .message) Plain typed).chance fun i => (guesser i).via onStreams
/-- An adversary with one quantum call of SHAKE128, on a register for two points. -/
def probing : Quantum.Attacker Unit (Ask Plain) (Ask.Reply Call.Reply) Output where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask (.x (0, if x then 1 else 0, 0)) fun o => .ret ((o 0).val : ZMod 2)) (.ret ⟨none, []⟩)
/-- It meets the premises of `Shake.Quantum`. -/
def Probes : Prop := Range ⟨0, 0, 0⟩ 2 ∧ probing.Caps mark 1 1 1 0 ∧ Sends mark probing.shadow 0

theorem carried {Γ : Game Unit Call.Reply Output} {τ σ} (s : Slots Γ Call.isOracle Plain τ (.oracle <| .expandA ·) (fun _ A => A) σ 1)
    {B : Adversary} (h : 0 < Γ.chance B) : 0 < (widen Γ Plain τ).chance fun i => (B i).via onStreams := by
  refine carries _ _ _ _ _ _ _ _ _ _ _ _ s _ (fun x => ?_) (fun rho back _ _ hr => ?_) B h
  · by_cases p : Plain x
    · exact .inl ⟨p, dif_pos p⟩
    · exact .inr (by simpa [Plain, eq_comm] using p)
  · obtain rfl : back = id := funext hr
    exact (dif_neg fun p : Plain _ => p rho rfl).trans (id_map _).symm
theorem calls_onStreams (c : Bool → Bool) (k : ℕ) (hk : (c true).toNat * 30 ≤ k * (c true).toNat) (h1 : 1 ≤ k) (x : Call) :
    Law.Calls (fun y => c (mark y)) (onStreams x) (k * (c x.isOracle).toNat) := by
  by_cases p : Plain x
  · rw [onStreams, dif_pos p]; exact ⟨Nat.le_mul_of_pos_left _ h1, fun _ => trivial⟩
  · obtain ⟨rho, rfl⟩ : ∃ rho, x = .oracle (.expandA rho) := by simpa [Plain] using p
    rw [onStreams, dif_neg p]
    refine Law.calls_mono (calls_each (n := 5 * (c true).toNat) fun _ => calls_each fun _ => ?_) (le_trans (by omega) hk)
    exact ⟨le_rfl, fun _ => trivial⟩
theorem stepSampled {C x σ} {k : x.Reply → Prog Call Call.Reply Output} {l : Output × Pair × State → Prog Oracle Oracle.Answer Bool}
    (r : x.Reply × State) (h : r ∈ (fixed table (answerSampled C key x σ)).support) :
    let H (x : Call) (σ : Pair × State) := (fun y : x.Reply × State => (y.1, σ.1, y.2)) <$> answerSampled C σ.1 x σ.2
    true ∈ (fixed table ((k r.1).serve H (key, r.2) >>= l)).support →
    true ∈ (fixed table ((Prog.ask x k).serve H (key, σ) >>= l)).support := fun h' => by
  change true ∈ (fixed table (((_ <$> answerSampled C key x σ) >>= _) >>= l)).support
  rw [LawfulMonad.bind_assoc, bind_map_left]
  exact mem_bind r h h'
theorem guesser_wins : 0 < (gameSampled ⟨0, 0, 0⟩ .message).chance guesser := by
  rw [gameSampled, chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (sampled (5 * 256)).support_nonempty
  refine mem_draw key key_mem (stepSampled (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩)
    (by rw [answerSampled, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)) ?_)
  refine stepSampled (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], []⟩)
    (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine stepSampled (some (testBits key, opened), made) (mem_draw (fun _ => 1) (PMF.mem_support_uniformOfFintype _) ?_) ?_
  · simp only [table, show maskedImage 0 key (fun _ => 1) = opened from rfl, if_pos kept]; exact here _
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) .message
    ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ made)).support
  rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [Common.weight]⟩, nofun⟩⟩
attribute [local irreducible] signer onStreams in
theorem plays : Plays := by
  refine ⟨fun k => ?_, carried (slots _ _) forges.2.1, carried (slots_sampled _ _) guesser_wins⟩
  obtain ⟨-, a, b, -, -, c⟩ := signs k
  refine ⟨fun i => calls_via (a i) (calls_onStreams id 30 (by decide) (by omega)), fun i => ?_, carried (slots _ _) c⟩
  exact Law.calls_mono (calls_via (b i) (calls_onStreams (!·) 1 (by decide) le_rfl)) (by omega)
theorem probes : Probes :=
  ⟨by norm_num [Range], ⟨by simp [Quantum.mass, probing, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
end Moulin.IdealSigner.Shake.Witness
