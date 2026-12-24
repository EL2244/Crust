import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.CallWireParts
import MoulinHelped.Witness.ResharingOnBytes.WalkHeard
import MoulinHelped.Witness.ResharingOnBytes.WalkLogic
noncomputable section
namespace MoulinHelped.ByteMove.Hand.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteBlame.Road (after' isList)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low σ o h}

structure Shape (t : Task Tri) : Prop where
  (first : First (at' t 0)) (plain : t.slots = 0) (tries : t.attempts = 0) (nosum : ∀ a f, Field.sum a f ∉ at' t 0)
  caps : ∀ f ∈ at' t 0, ∀ i j, j ∈ f.sources t i → j ∈ act t ∧ ∃ a a', f = .ciphertexts a a'
  late : ∀ n, ∀ f ∈ at' t (n + 1), f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a'
theorem shape {t : Task Tri} (u : Kind t) : Shape t := by
  refine ⟨?_, ?_, ?_, fun a f => ?_, ?_, fun n => ?_⟩
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> exact ⟨_, rfl, by simp [isList]⟩
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> rfl
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> rfl
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> simp [at', Task.rounds]
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> simp +contextual [at', Task.rounds, Field.sources, Field.targets, Field.senders, ← mem_act]
  · rw [show at' t (n + 1) = t.rounds.tail.getD n [] by simp [at']]
    refine Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, f ≠ Field.nonces ∧ ∀ a a', f ≠ .ciphertexts a a') ?_ (by simp)
    rcases u with rfl | ⟨key, -, rfl⟩ <;> simp [Task.rounds, checkRounds, tagTestRounds]
def plainAfter (t : Task Tri) (l : Link Tri) (r : Broadcast Tri) (before now : List Step) : Link Tri :=
  let at' := if before.length < now.length then .inr before.length else l.runBelow
  let live := match at'.getRight?.bind (now[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks : Bytes := match at'.getRight?.bind (now[·]?) with
    | some (.testValue y) => (List.range 32).flatMap (fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat)
    | _ => []
  let taken := (MoulinMajority.fit Tri.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  { l with runBelow := at', live := live, taken := taken, picks := picks }
theorem after'_plain {t : Task Tri} (hk : t.slots = 0) (l : Link Tri) (r : Broadcast Tri) (before now : List Step) :
    after' t l r before now = plainAfter t l r before now := by
  simp only [after', plainAfter, hk, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  rfl
theorem lookup_of {α : Type} {V : α → Prop} : ∀ {l : List Sit} {y : List (Sit × α)}, List.Forall₂ (fun j x => x.1 = j ∧ V x.2) l y →
    ∀ j ∈ l, ∀ d, V ((y.lookup j).getD d)
  | _, _, .nil, _, m, _ => by cases m
  | i :: l, (i', x) :: y, .cons ⟨a, b⟩ r, j, m, d => by
    obtain rfl : i' = i := a
    by_cases e : j = i'
    · subst e; simpa using b
    · have : (j == i') = false := by simpa using e
      simp only [List.lookup, this]; exact lookup_of r j ((List.mem_cons.1 m).resolve_left e) d
theorem calm_spoiled (l : Link Tri) {t F b ν ct i} : Calm L 0 (l.spoiled (cutOf t F b ν ct i)) fun y _ => y = ∅ := by
  unfold Link.spoiled
  refine calm_map ((calm_filterM _ fun ⟨⟨f, j⟩, y⟩ m => ?_).mono fun _ _ e _ _ => by rw [e]; rfl)
  have e := (mem_ps.1 m).2.2
  dsimp only at e ⊢
  split
  · exact calm_map ((calm_sec (.check ..) rfl).mono fun _ _ v _ _ => by rw [v e]; rfl)
  · exact calm_map ((calm_sec (.check ..) rfl).mono fun _ _ v _ _ => by rw [v (by rw [e]; simp [pieceAt, zeros])]; rfl)
  · exact calm_pure fun _ => rfl
end MoulinHelped.ByteMove.Hand.Walk
