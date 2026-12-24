import GyreHelped.Links.Witness.PlayTable
import GyreHelped.Links.Proof.Follow.FactsLocal
/-! # Relayed MACs pass, and false ones fail

On every table of the oracle, between linked parties whose keys agree: the MACs that helpers send at an echo pass the receiver's
test, so that its process goes on; with one MAC changed the process stays as it was; and the XOR of the senders' MACs on a label
passes the signer's test, while every other value fails. A false MAC stops a party at step 3 of the links. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} (C : Choice p L κ S) {B : Wires p L κ} {r : Run p}

/-- The MAC that `a` sends `b` on the text `t`. -/
def sentTag (B : Wires p L κ) (r : Run p) (a b : Role p) (t : Text p) : Key := (exec (op C) (tag r a b t) B).1
/-- The two parties hold one key for the text. -/
def Agree (B : Wires p L κ) (r : Run p) (a b : Role p) (t : Text p) : Prop :=
  B.1.key r (party a) (party b) (.inr t) = B.1.key r (party b) (party a) (.inr t)
theorem tag_eq (a b t) : exec (op C) (tag r a b t) B =
    ((B.1.key r (party a) (party b) (.inr t)).elim 0 fun k => C.raw (.tag k (party a) (party b) t), B) := by
  refine (op_links _ _).trans ?_
  simp only [Net.real, eval_map]
  cases B.1.key r (party a) (party b) (.inr t) <;> rfl
theorem test_eq {a} (h : Up B r a) (T t τ) : exec (op C) (links (.test r (party a) T t τ)) B =
    (τ = ∑ c ∈ T, (B.1.key r (party a) c (.inr (t c))).elim 0 fun k => C.raw (.tag k c (party a) (t c)), B) := by
  obtain ⟨l, k, e⟩ := h
  rw [op_links]
  simp only [Net.real, e, if_true, eval_bind, eval_pure, eval_eachOf]
  refine Prod.ext (congrArg (τ = ·) ?_) rfl
  refine Eq.trans (sum_congr rfl fun c _ => ?_) (sum_ite_mem_eq T _)
  split
  · cases B.1.key r (party a) c (.inr (t c)) <;> rfl
  · rfl
theorem tested_eq {j : Fin p.M} (h : Up B r (.inl j)) {t} (hk : ∀ b, Agree B r (.inl b) (.inl j) t) (τ) :
    exec (op C) (tested r (.inl j) (fun _ => t) τ) B = ((∀ b, b ≠ j → τ b = sentTag C B r (.inl b) (.inl j) t), B) := by
  rw [tested, exec_map, exec_each (v := fun b => b ≠ j → τ b = sentTag C B r (.inl b) (.inl j) t) fun b => ?_]
  split
  · next e => simp [Sum.inl.inj e]
  · next e =>
    erw [test_eq C h, sum_singleton, sentTag, tag_eq, hk b]
    simp [show b ≠ j from fun q => e (q ▸ rfl)]
variable {k : ℕ} {α : Type} {n : PId} {j : Fin p.M} {node : Digest → Input k → Node p} {t : Text p}
  {sent : Proc p L k → Deal.Count → List (List Fq)} {lst : List (List Fq)} {f : Plan k Fq α} {x : Proc p L k}
/-- At an echo, a helper sends each other helper its MAC on the text of the echo. -/
theorem echo_sends (hh : x.core.halted = false) {b : Fin p.M} (hb : b ≠ j) :
    (exec (op C) (stepProc (fun _ => True) n j node t sent lst (.echo f) .echo x) B).1.1.2 (.inl b) =
      sentTag C B x.core.run (.inl j) (.inl b) t := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  erw [exec_bind, exec_bind, exec_eachOf (v := fun b => if b.isLeft ∧ b ≠ .inl j then sentTag C B x.core.run (.inl j) b t else 0)
    fun b => by split; exacts [(tag_eq ..).trans (by rw [sentTag, tag_eq]; rfl), rfl]]
  exact if_pos ⟨rfl, fun e => hb (Sum.inl.inj e)⟩
/-- **Witness: relayed echoes pass.** A helper that has made its own echo goes on when it gets the MACs that the others sent. -/
theorem echo_passes (hh : x.core.halted = false) (hm : x.core.view.length ∈ x.made) (h : Up B x.core.run (.inl j))
    (hk : ∀ b, Agree B x.core.run (.inl b) (.inl j) t) :
    (exec (op C) (stepProc (fun _ => True) n j node t sent lst (.echo f) (.pass fun b => sentTag C B x.core.run (.inl b) (.inl j) t) x)
      B).1.2.core.view = x.core.view ++ [.echoed] := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh]), if_pos hm, exec_bind, tested_eq C h hk, if_pos fun _ _ => rfl]
  rfl
/-- **Control: a false MAC is refused.** With one MAC that its sender did not send, the helper's process stays as it was. -/
theorem echo_refused (h : Up B x.core.run (.inl j)) (hk : ∀ b, Agree B x.core.run (.inl b) (.inl j) t) {τ b} (hb : b ≠ j)
    (hτ : τ b ≠ sentTag C B x.core.run (.inl b) (.inl j) t) :
    (exec (op C) (stepProc (fun _ => True) n j node t sent lst (.echo f) (.pass τ) x) B).1.2 = x := by
  unfold stepProc; dsimp only
  split
  · rfl
  · split
    · rw [exec_bind, tested_eq C h hk, if_neg fun e => hτ (e b hb)]; rfl
    · rfl
/-- **Witness and control: the test of a label** passes on the XOR of the MACs that the senders sent, and on no other value. -/
theorem label_test {i : Fin p.N} (h : Up B r (.inr i)) {lab} (T : Finset (Fin p.M)) (hk : ∀ a ∈ T, Agree B r (.inl a) (.inr i) (.label lab))
    (τ) : (exec (op C) (links (.test r (party (.inr i)) (T.image fun a => party (.inl a)) (fun _ => .label lab) τ)) B).1 ↔
      τ = ∑ a ∈ T, sentTag C B r (.inl a) (.inr i) (.label lab) := by
  erw [test_eq C h, sum_image fun _ _ _ _ => party_inl_inj]
  exact Eq.to_iff (congrArg (τ = ·) (sum_congr rfl fun a ha => by rw [sentTag, tag_eq, hk a ha]))
/-- **Control: step 3 refuses a false MAC.** With one MAC that is not the value under the pair key, the party stops for good. -/
theorem third_refused {a b : (net p L).P} {l names fresh sent σ cts tags} (e : B.1 r a = .second l names fresh sent)
    (hσ : (net p L).slot S B.2 r = some σ) (hb : b ∈ (net p L).members.erase a)
    (hτ : tags b ≠ C.raw (.link (l b) r b a (fresh b) (C.pub (some σ, a)) (cts b))) :
    exec (op C) (links (.third r a cts tags)) B = (false, B.1.put r a .failed, B.2) := by
  obtain ⟨B₁, B₂⟩ := B
  rw [op_links]
  simp only [Net.real, show B₁ r a = _ from e, show (net p L).slot S B₂ r = _ from hσ, eval_bind, Net.peers, eval_eachOf]
  rw [if_neg fun k => hτ (k b _ (by rw [if_pos hb]; rfl))]
  rfl
end GyreHelped.Links.Witness
