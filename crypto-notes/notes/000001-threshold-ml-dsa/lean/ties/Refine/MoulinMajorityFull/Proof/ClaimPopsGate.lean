import Refine.MoulinMajorityFull.Proof.ClaimPopsBase
import Refine.MoulinMajorityFull.Proof.ClaimPopsDefs
import Refine.MoulinMajorityFull.Proof.ClaimSourcedGate
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem wspends_le {Q : Type} {R : Q → Type} {w : Q → ℕ} {p : Prog Q R α} {a b : ℕ}
    (h : WSpends w p a fun _ _ => True) (l : a ≤ b) : WSpends w p b fun _ _ => True := by
  have := WSpends.add h (b - a)
  rw [Nat.add_sub_cancel' l] at this
  exact WSpends.imp this fun _ _ _ => trivial

def DW (n : ℕ) (p : D G β) : Prop := ∀ s, WSpends realSrc (p s) n fun _ _ => True

section
variable {n m : ℕ}
theorem dw_mono {p : D G β} (h : DW n p) (l : n ≤ m) : DW m p := fun s => wspends_le (h s) l
theorem dw_pure {x : β} : DW 0 (pure x : D G β) := fun _ => trivial
theorem dw_fail : DW 0 (failure : D G β) := fun _ => trivial
theorem dw_then {p : D G α} {f : α → D G β} (h : DW n p) (u : ∀ x, DW m (f x)) : DW (n + m) (p >>= f) := by
  intro s
  show WSpends realSrc ((p s).bind _) _ _
  rw [wspends_bind]
  refine WSpends.imp (WSpends.add (h s) m) fun r k ⟨j, _, hk⟩ => ?_
  rcases r with ⟨_ | x, s'⟩
  · trivial
  · exact wspends_le (u x s') (by omega)
theorem dw_then0 {p : D G α} {f : α → D G β} (h : DW 0 p) (u : ∀ x, DW m (f x)) : DW m (p >>= f) := by
  simpa using dw_then h u
theorem dw_thenL {p : D G α} {f : α → D G β} (h : DW n p) (u : ∀ x, DW 0 (f x)) : DW n (p >>= f) := by
  simpa using dw_then h u
theorem dw_map {p : D G α} {f : α → β} (h : DW n p) : DW n (f <$> p) := by
  simpa using dw_then (f := fun x => pure (f x)) h fun _ => dw_pure
theorem dw_get {f : Hosts G → D G β} (h : ∀ s, DW n (f s)) : DW n (get >>= f) := fun s => h s s
theorem dw_set {s' : Hosts G} {f : Unit → D G β} (h : DW n (f ())) : DW n (set s' >>= f) := fun _ => h s'
theorem dw_modify' {u : Hosts G → Hosts G} : DW 0 (modify u : D G Unit) := fun _ => trivial
theorem dw_need {p : Prop} : DW 0 (Approvals.need p : D G Unit) := by
  unfold Approvals.need; split_ifs
  exacts [dw_pure, dw_fail]
theorem dw_pass (x : ByteMove G) (f : x.Reply → Option β) : DW (realSrc x) (Approvals.pass x f) := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem dw_ora (z : Moulin.Proof.Box.Ora) : DW 0 (Approvals.ora z : D G z.Ans) := dw_pass (.ora z) _
theorem dw_hashed (w : String) (parts : List Bytes) : DW 0 (hashed w parts : D G Bytes) := fun _ =>
  ⟨le_rfl, fun _ => trivial⟩
theorem dw_keyHash (r : Report) : DW 0 (r.keyHash : D G Bytes) :=
  dw_then0 (dw_ora _) fun _ => dw_then0 (dw_hashed _ _) fun _ => dw_hashed _ _
theorem dw_holding (r : Report) : DW 0 (holding r : D G Bytes) := dw_map (dw_hashed _ _)
theorem dw_verify (pk : PK) (msg : Bytes) (sg : Sig) :
    DW 0 (verify (fun y => Approvals.ora (.h y)) pk msg sg : D G Prop) := by
  unfold verify recompute digest
  exact dw_then0 (dw_then0 (dw_then0 (dw_ora _) fun _ => dw_then0 (dw_ora _) fun _ => dw_pure) fun _ =>
    dw_then0 (dw_ora _) fun _ => dw_pure) fun _ => dw_then0 (dw_ora _) fun _ => dw_pure
theorem dw_certified (f : File) : DW 0 (certified f : D G Bool) :=
  dw_then0 (dw_holding _) fun _ => dw_then0 (dw_ora _) fun _ => dw_then0 (dw_verify _ _ _) fun _ => dw_pure
theorem dw_ownKeyShare (k : Kit G) (h : Party G) (r : Report) : DW 0 (ownRecord k h r) := by
  unfold ownRecord
  refine dw_get fun s => ?_
  split
  · exact dw_then0 (dw_keyHash _) fun _ => dw_then0 (dw_keyHash _) fun _ => dw_then0 dw_need fun _ => dw_pure
  · exact dw_fail
theorem dw_word (k : Kit G) (w : OperatorCall G) : DW 0 (w.answer k) := by
  cases w with
  | key h roster => exact dw_then0 (dw_hashed _ _) fun _ => dw_get fun _ => dw_then0 dw_need fun _ => dw_modify'
  | approve h f m => exact dw_then0 (dw_certified _) fun _ => dw_then0 dw_need fun _ => dw_then0 (dw_ownKeyShare k _ _) fun _ => dw_modify'
  | vouch h r => exact dw_then0 (dw_ownKeyShare k _ _) fun _ => dw_then0 (dw_holding _) fun _ => dw_modify'
  | withdraw h m => exact dw_modify'
  | reshare h joins f old new runs =>
    refine dw_then0 (dw_hashed _ _) fun y => dw_then0 (dw_certified _) fun _ => dw_then0 (dw_hashed _ _) fun _ =>
      dw_then0 dw_need fun _ => ?_
    dsimp only
    split
    · refine dw_get fun s => dw_then0 dw_need fun _ => ?_
      split
      · exact dw_then0 (dw_keyHash _) fun _ => dw_then0 (dw_keyHash _) fun _ => dw_then0 dw_need fun _ => dw_then0 dw_pure fun _ => dw_modify'
      · exact dw_then0 dw_pure fun _ => dw_modify'
    · exact dw_then0 (dw_map (dw_ownKeyShare k _ _)) fun _ => dw_modify'
  | restart h => exact dw_modify'
theorem dw_starting (k : Kit G) (j : Party G) (data : Bytes) : DW 2 (starting k j data) := by
  unfold starting
  have ps : DW 2 (Approvals.pass (ByteMove.start j data) id) := dw_pass _ _
  refine dw_get fun s => ?_
  dsimp only
  split
  · refine dw_then0 dw_need fun _ => ?_
    split
    · try dsimp only
      split_ifs
      all_goals first
        | exact dw_then0 (dw_keyHash _) fun _ => dw_then0 dw_need fun _ => dw_then ps fun _ => dw_then0 dw_modify' fun _ => dw_pure
        | exact dw_then ps fun _ => dw_then0 dw_modify' fun _ => dw_pure
    · exact dw_mono dw_fail (Nat.zero_le _)
  · exact dw_mono dw_fail (Nat.zero_le _)
theorem dw_fail_bind {f : α → D G β} : DW 0 ((failure : D G α) >>= f) := fun _ => trivial
set_option maxHeartbeats 800000 in
theorem dw_respond (k : Kit G) (c : ℕ) (common private' : Bytes) : DW 1 (respond k c common private') := by
  unfold respond
  have ps : DW 1 (Approvals.pass (G := G) (ByteMove.reply c common private') id) := dw_pass _ _
  refine dw_get fun s => ?_
  split
  · refine dw_then0 dw_need fun _ => ?_
    dsimp only
    split_ifs
    all_goals first
      | exact dw_mono (dw_set dw_fail_bind) (Nat.zero_le _)
      | refine dw_then0 (dw_hashed _ _) fun d => ?_
      | refine dw_then0 dw_pure fun d => ?_
    all_goals refine dw_then0 (dw_hashed _ _) fun dg => dw_then0 dw_modify' fun _ => dw_thenL ps fun y => ?_
    all_goals split_ifs <;> [exact dw_then0 (dw_keyHash _) fun _ => dw_then0 dw_modify' fun _ => dw_pure; exact dw_pure]
  · exact dw_mono dw_fail (Nat.zero_le _)
theorem dw_act (k : Kit G) (x : ByteMove G) : DW (realSrc x) (Approvals.act k x) := by
  cases x with
  | committee ρ data =>
    exact dw_then0 (dw_pass (ByteMove.committee ρ data) _) fun _ => dw_then0 (dw_hashed _ _) fun _ => dw_then0 dw_modify' fun _ => dw_pure
  | start j data => exact dw_starting k j data
  | reply c common private' => exact dw_respond k c common private'
  | abort c => exact dw_get fun _ => dw_then0 dw_need fun _ => dw_pass (ByteMove.abort c) _
  | sign c data =>
    refine dw_get fun s => ?_
    split
    · exact dw_then0 dw_need fun _ => dw_set (dw_then0 (dw_pass (ByteMove.sign c data) _) fun _ => dw_then0 dw_modify' fun _ => dw_pure)
    · exact dw_fail
  | _ => exact dw_fail
theorem answer_w (k : Kit G) (y : Call G) (d : Hosts G) :
    WSpends realSrc (Approvals.answer k y d) (dutySrc y) fun _ _ => True := by
  rcases y with w | x
  · exact dw_word k w d
  · cases x with
    | committee ρ data => exact dw_act k (.committee ρ data) d
    | start j data => exact dw_act k (.start j data) d
    | reply c common private' => exact dw_act k (.reply c common private') d
    | abort c => exact dw_act k (.abort c) d
    | sign c data => exact dw_act k (.sign c data) d
    | _ => exact (wspends_map).2 ⟨le_rfl, fun _ => trivial⟩
end

theorem gate_src (k : Kit G) (out : β → D G (Bool × Win)) (y : Call G) (hy : DutyNoSrc y) (d : Hosts G) :
    AsksOnly (Sum.elim NoSrc fun _ => True) ((approvalLayer k out).host y d) ∧
      WSpends (Sum.elim realSrc fun _ => 0) ((approvalLayer k out).host y d) (dutySrc y) fun _ _ => True := by
  let H : List (Bytes × ℕ) := match y with | .inr (.hedge a b) => [(a, b)] | _ => []
  have hd : DutyOk H y := by
    rcases y with w | x
    · trivial
    · refine ⟨hy, fun a b e => ?_⟩
      subst e
      simp [H]
  refine ⟨asksOnly_mono (gate_ok k out y hd d) fun q hq => ?_, ?_⟩
  · rcases q with r | e
    · exact hq.1
    · trivial
  · exact wspends_via (fun r => (Sum.inl r : ByteMove G ⊕ Empty)) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) _ (answer_w k y d)
end Refine.MoulinMajorityFull
