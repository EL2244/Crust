import MoulinMajority.Live.PackedSign.Statement
import MoulinMajority.Live.Proof.Link.Lifetime
import MoulinMajority.Live.Proof.NoFinding.CommitPacked
/-! # Records of packed batches -/
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {t : Task G} {h : RoundLog G} {κ : PrepResult G} {j : Party G}

theorem unpack_transcript (w : SessionRecord G) : (unpack w).batch.transcript = w.batch.transcript := by
  simp only [unpack, BatchRecord.transcript]
  congr 2
  refine List.ext_getElem? fun n => ?_
  simp only [List.getElem?_map, List.getElem?_modify]
  cases w.batch.rounds.rounds[n]? <;> simp only [Option.map_none, Option.map_some, Option.map_eq_map] <;> split_ifs <;> rfl
def Fine (key : KeyInfo) (msg : Bytes) (w : SessionRecord G) : Prop := w.msg = msg ∧ w.ready.key = key ∧ w.batch.task.slots ≠ 0 ∧
  (∃ K, w.batch.task = Packed.first key K) ∧ Disjoint w.batch.task.rounders G.corrupt ∧ ∃ τ ∈ w.attempts, w.batch.revealed τ ≠ none ∧ ∀ τ' < τ, w.batch.revealed τ' = none
def Done (ρ : ℕ) (m : Bytes) (n : ℕ) (o : Output G) : Prop := o.1.1.committee = ρ ∧ n ≤ #(o.2.1.map (·.batch.transcript.sid)).toFinset ∧ ∀ w ∈ o.2.1, Fine o.1.1 m w
theorem sids_unpack (ws : List (SessionRecord G)) : (ws.map unpack).map (·.batch.transcript.sid) = ws.map (·.batch.transcript.sid) := by
  simp only [List.map_map, Function.comp_def, unpack_transcript]

/-- The rounds in the order of the transcript after the commit point. -/
def aft (h : RoundLog G) : RoundLog G := { h with rounds := h.rounds.take 3 ++ h.rounds[6]?.getD (fun _ => {}, {}) :: h.rounds.drop 5 }
theorem aft_eq (hk : t.slots ≠ 0) : (dOn t h []).afterCommit = dOn t.afterCommit (aft h) [] := by
  simp only [Transcript.afterCommit, dOn, if_neg hk, List.nil_append, List.reverse_reverse, aft, List.map_append, List.map_cons, List.map_take, List.map_drop,
    Transcript.reply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h.rounds[6]? <;> rfl
theorem aft_length (e : h.rounds.length = 18) : (aft h).rounds.length = 17 := by simp [aft, e]
theorem aft_three (e : h.rounds.length = 18) : (aft h).rounds[3]? = h.rounds[6]? := by
  rw [aft, List.getElem?_append_right (by simp), List.getElem?_eq_getElem (show 6 < h.rounds.length by omega)]; simp [e]
def Thru (t : Task G) (h : RoundLog G) (κ : PrepResult G) (j : Party G) (w : World G) : Prop := ∃ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a ∧ a.party = j ∧
  a.transcript = dOn t h [] ∧ a.wait = none ∧ a.result = some κ ∧ a.log.reverse.map (·.2) = h.rounds.map (·.1 j) ∧
  a.own.1.received = h.rounds.dropLast.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0
theorem Thru.grows {w w' : World G} (h₀ : Thru t h κ j w) (e : w.Grows w') : Thru t h κ j w' := by
  obtain ⟨c, a, ha, h₁⟩ := h₀
  obtain ⟨b, hb, -, -, -, -, -, -, -, e'⟩ := e.runs c a ha
  cases e' h₁.2.2.1
  exact ⟨c, _, hb, h₁⟩
/-- What the commit point of a packed batch fixes. -/
theorem lock_facts (hG : G.Ok) (ok : t.Ok) (hk : t.slots ≠ 0) {c m} {w : World G} (sane : w.Sane Task.plan) (tied : Tied t h c m w) {i} (hi : i ∈ t.signers)
    (done : (t.plan.party t i).after h.gots = .done κ) : h.rounds.length = 18 ∧ Packed.Goes t (dOn t h []).reply 17 ∧ κ = Packed.ended t (dOn t h []).reply := by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨-, -, -, -, -, short, -⟩ := Packed.Name.waits_run ⟨hG, ok, hk⟩ sane e (tied.runs j₀ hj₀)
  obtain ⟨len, go, hκ, -⟩ := Packed.Name.lock_done ⟨hG, ok, hk⟩ e short hi done
  rw [show (⟨t, y.2.broadcast :: (h.digest t).past⟩ : Transcript G) = dOn t h [] by simp [dOn, RoundLog.digest, e]] at go hκ
  exact ⟨by simp [e, len], go, hκ⟩
end MoulinMajority.Live.PackedSign
