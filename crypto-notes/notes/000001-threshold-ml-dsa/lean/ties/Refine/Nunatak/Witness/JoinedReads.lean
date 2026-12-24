import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Witness.BatchSigns
/-!
# The adversary that tests for a forged MAC asks on some path

For an adversary that names run 0 and stops, forgedRun makes two asks on the path where both shares are given, so ForgedReads is
exact as a count over all replies at no call of a batch. After one call of join it makes at least four. The game does not give
these shares to an adversary that starts no run, so no control shows an ask, or a solver's query, in a played game. No control
reaches the factors 138 or 3. Sizes holds the figures of Statement.JoinedKmac's header as
arithmetic, at T / 2^256 a key and 181 bits, both of which are heuristics.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness.Reads
open Aeneas Aeneas.Std Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine _root_.Nunatak.Whole
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 1000000

/-- Names run 0 at once, then plays p. -/
def naming (B : Keygen.Hashes) (p : Second B Code.Output) : Adversary B := ⟨Unit, pure (0, ()), fun _ _ _ => p⟩
def joinBytes : Slice U8 := Whole.slice (Engine.planBytes Whole.once ++ Engine.b32Bytes 0)
/-- One call of join, and an empty output. -/
def joiner (B : Keygen.Hashes) : Second B Code.Output := .ask (.inr (.join 2 Witness.plan₁.roles joinBytes)) fun _ => .ret ⟨.new U8, .new U8⟩
/-- **forgedRun asks on some path**: twice with no call of a batch, and at least four times after one call of join. -/
def Asked : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F),
  (∀ c, (naming B (pure ⟨.new U8, .new U8⟩)).Makes 0 0 0 0 0 0 ∧
    ¬ (forgedRun D F c e e' h g 0 (naming B (pure ⟨.new U8, .new U8⟩))).Calls (· matches .inr (.batch ..)) 1) ∧
  (naming B (joiner B)).Makes 0 0 0 1 1 0 ∧
    ¬ (forgedRun D F 0 e e' h g 0 (naming B (joiner B))).Calls (· matches .inr (.batch ..)) 3
/-- **The figures.** The reads and their bytes under the cap on calls, the two sizes of a record, and the terms at 2^128 calls with
T bytes and T' blocks of work. -/
def Sizes : Prop :=
  (let r := 138 * (3 * (2 ^ 20 - 1)) + 2
  r ^ 10 < 2 ^ 287 ∧ (r * 2154704256) ^ 10 < 2 ^ 597 ∧ 5123456 + 2050 * padLen = 2154704256 ∧
    270656 + 864 + 27 * padLength = 2040992) ∧
  let (T, T') := (2 ^ 128 * (2 ^ 24 * 32), 2 ^ 128 * (2 ^ 24 * 32 / 136))
  62 * T * 2 ^ 93 < 2 ^ 256 ∧ 62 * T' * 2 ^ 100 < 2 ^ 256 ∧ 2 ^ 20 * T * 2 ^ 79 = 2 ^ 256 ∧
    (2 ^ 256 < 2 ^ 20 * T' * 2 ^ 87 ∧ 2 ^ 20 * T' * 2 ^ 86 < 2 ^ 256) ∧ 48 * 2 ^ 14 < 2 ^ 20 ∧ 2 ^ 14 * T * 2 ^ 85 = 2 ^ 256 ∧
    (2 ^ 256 < 2 ^ 14 * T' * 2 ^ 93 ∧ 2 ^ 14 * T' * 2 ^ 92 < 2 ^ 256) ∧ 2 ^ 128 * 2 ^ 53 = 2 ^ 181 ∧
    2 ^ 181 < 3 * (64 * 2 ^ 20) * 2 ^ 128 * 2 ^ 26 ∧ 2 ^ 181 < 3 * (64 * 2 ^ 20) * T
theorem sizes : Sizes := by unfold Sizes; decide +kernel
/-- Under the parties of the forger against the MAC of signing, a first call of the weights is one draw of all weights. -/
theorem forger_draws (C : Whole.Outside) (c : Corruption) (h : Engine.Exchange.Coded) (K keys) (x : gfField.E) :
    ∃ k, Whole.alone ((call (R := Whole.Answering) (.inl (.inr (.weights x)))).serve
      (Whole.opened C c h Whole.oracle (fun y => call (Sum.inr y))
          (fun p s => call (R := Whole.WithR (Two Code.LinkAsk.Reply fun _ => Whole.Record)) (.inl (.inl (.inr (p, s))))) K keys)
      ((.init gfField etaMac, .init), False)) = .draw (unif (Weights gfField)) k := ⟨_, rfl⟩

def zeroShare : Nunatak.Engine.Keygen.Share := ⟨fun _ => 0, ((0, expandA 0), image (expandA 0) (keyOf fun _ => 0))⟩
theorem agree (c : Party) : Agree c expandA zeroShare zeroShare := by
  have p : Nunatak.Whole.piecesOf c zeroShare zeroShare = fun _ => 0 := by funext q; simp [Nunatak.Whole.piecesOf, zeroShare]
  have z : keyOf (fun _ => 0) = (0, 0) := by
    simp only [keyOf, Finset.sum_const_zero]; ext <;> simp [centred]
  unfold Agree
  rw [p]
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩ <;> rw [z] <;> simp [size]
variable (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
    (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party)
theorem reach (p : Second B Code.Output) (o) (n : ℕ) (ho : ∀ k i, o (.inr (.share k i)) = false)
    (hc : (forgedRun D F c e e' h g 0 (naming B p)).Calls o n) :
    ((@handed _ _ _ (Runs B) c e e' D.Fw EarlyRule.specified H expandA (crateCode h) _ 0 zeroShare zeroShare
      (closed 0 (second c D.O.mac p [] zeroShare.key true))).serve
      (Bytes.others c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) []).Calls o n := by
  letI := EarlyRule.specified
  have h1 := Prog.Calls.of_map hc
  have e1 : spotted (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) {0} (toJoined c D.O.mac (naming B p))
      (fun x key => second c D.O.mac ((naming B p).rest x.1 key true) x.2 key true) =
      spot (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) 0
        (fun pk => closed 0 (second c D.O.mac p [] pk true)) := if_pos ⟨rfl, List.not_mem_nil⟩
  rw [e1] at h1
  have h2 := (h1.2 (some zeroShare)).2 (some zeroShare)
  simp only [ho, Bool.toNat_false, Nat.sub_zero] at h2
  have h3 : ((if Agree c expandA zeroShare zeroShare then
      (fun r => r.1.1.2.2.notes.forged = true ∧ ¬ r.1.2.2 ∧ ¬ r.2) <$> handed (X := Runs B) c e e' D.Fw H expandA (crateCode h) 0 zeroShare zeroShare
        (closed 0 (second c D.O.mac p [] zeroShare.key true)) else pure False).serve
      (Bytes.others c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) []).Calls o n := h2
  rw [if_pos (agree c), serve_map] at h3
  exact h3.of_map
theorem two : (naming B (pure ⟨.new U8, .new U8⟩)).Makes 0 0 0 0 0 0 ∧
    ¬ (forgedRun D F c e e' h g 0 (naming B (pure ⟨.new U8, .new U8⟩))).Calls (· matches .inr (.batch ..)) 1 := by
  refine ⟨⟨trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩, fun hc => ?_⟩
  have := ((((reach h g B D F e e' c _ _ _ (fun _ _ => rfl) hc).2 none).2 none).2 none).1
  simp at this
theorem join_val : bytes joinBytes.val = Engine.planBytes Whole.once ++ Engine.b32Bytes 0 ∧ joinBytes.val.length < 2 ^ 30 :=
  Whole.slice_spec (by simp [Engine.planBytes, Whole.once, Engine.b32Bytes, Engine.bitBytes])
theorem relay_join (mac : Mac) : ∃ k, Whole.relay (corrupt 0) mac zeroShare.key (.join 2 Witness.plan₁.roles joinBytes) Whole.noBooks =
    .ask (.inr (.pass (.join Whole.once 0) rfl)) k := by
  have read := Whole.readBegin_eq Whole.once_plan Whole.once_ok join_val.1
  rw [Whole.relay, Whole.play, if_pos ⟨join_val.2, Witness.seed_zero, by simp [corrupt]⟩]
  unfold Batch.join
  simp only [read]
  rw [if_neg (by simp; rfl)]
  exact ⟨_, rfl⟩
theorem batches_join [EarlyRule] {O α : Type} {RO : O → Type} (Fw) (C : Nunatak.Engine.Wire.Code gfField etaMac padLen) (a s piece keys) (k) :
    ∃ k' : B32 → Sid → Seed gfField etaMac → Prog (O ⊕ Read) (Two RO (Read.Reply gfField etaMac padLen)) (α × List (Bytes × Option Sig) × Prop),
      batches 0 Fw H expandA C (O := O) (RO := RO) a s piece keys (.ask (.inr (.inr (.pass (.join Whole.once 0) rfl))) k) =
      .draw (unif B32) fun n => .draw (unif Sid) fun sd => .ask (.inr (.inl sd)) (k' n sd) := by
  have h1 : ¬ (corrupt 0).At Whole.once.roles 2 ∧ (RState.init gfField etaMac).takes (Whole.once.roles 2) Whole.once :=
    ⟨by simp [Corruption.At, Corruption.role, corrupt, Whole.once], Whole.once_ok, by simp [Whole.once]⟩
  have h2 : ¬ hiddenKey (corrupt 0) (Whole.once.roles (lacking 0)) := by simp [hiddenKey, corrupt, Whole.once]
  have h3 : ¬ hiddenKey (corrupt 0) (Whole.once.roles (lacking 1)) := fun x => absurd (x rfl) (by decide)
  have h4 : hiddenKey (corrupt 0) (Whole.once.roles (lacking 2)) := fun _ => rfl
  have h5 : Whole.once.old = [] := rfl
  unfold batches aside
  simp only [Prog.serve, Nunatak.Engine.Wire.host, engine, if_pos h1, Hook.seedsZ, Hook.seeds, Hook.fetch, Nunatak.Engine.Wire.hook,
    if_neg h2, if_neg h3, if_pos h4, h5, List.foldlM_nil]
  exact ⟨fun n sd v => _, rfl⟩
def isBatch {B : Keygen.Hashes} : Bytes.ByteCall field (kem B) padLen → Bool := (· matches .inr (.batch ..))
def noKeys : Party → PairKey := fun p => (if p = (0 : Party) + 1 then (Option.map Prod.snd (none : Option (Sid × PairKey))) else (Option.map Prod.snd (none : Option (Sid × PairKey)))).getD 0
theorem four : (naming B (joiner B)).Makes 0 0 0 1 1 0 ∧
    ¬ (forgedRun D F 0 e e' h g 0 (naming B (joiner B))).Calls (· matches .inr (.batch ..)) 3 := by
  letI := EarlyRule.specified
  refine ⟨⟨trivial, fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩,
    fun _ _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩⟩, fun hc => ?_⟩
  have r := reach h g B D F e e' 0 _ isBatch _ (fun _ _ => rfl) (hc.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g))
  obtain ⟨k, ek⟩ := relay_join D.O.mac
  obtain ⟨k₂, e₂⟩ : ∃ k₂, closed (X := Runs B) 0 (second 0 D.O.mac (joiner B) [] zeroShare.key true) =
      .ask (.inr (.inr (.pass (.join Whole.once 0) rfl))) k₂ := by
    unfold second joiner
    simp only [Prog.serve, if_true, ek]
    exact ⟨_, rfl⟩
  rw [e₂] at r
  have r2 := (((r.2 none).2 none).2 none).2 none
  obtain ⟨k₃, e₃⟩ := batches_join (O := (Runs B).O) (RO := (Runs B).RO) D.Fw (crateCode h) zeroShare.key.1
    (keyOf (Nunatak.Whole.piecesOf 0 zeroShare zeroShare)) (Nunatak.Whole.piecesOf 0 zeroShare zeroShare) noKeys k₂
  have r3 : (((batches 0 D.Fw H expandA (crateCode h) (O := (Runs B).O) (RO := (Runs B).RO) zeroShare.key.1
    (keyOf (Nunatak.Whole.piecesOf 0 zeroShare zeroShare)) (Nunatak.Whole.piecesOf 0 zeroShare zeroShare) noKeys
      (.ask (.inr (.inr (.pass (.join Whole.once 0) rfl))) k₂)).serve (pairRead (X := Runs B) 0 e e' 0) ((none : Option (Labels.Place → Fin 256)) ≠ none)).serve
      (Bytes.others 0 (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) []).Calls isBatch 1 := r2
  rw [e₃] at r3
  have := ((r3 0 0).2 none).1
  simp [isBatch] at this
theorem asked : Asked := fun h g B D F e e' => ⟨two h g B D F e e', four h g B D F e e'⟩

end Refine.Nunatak.Joined.Witness.Reads
