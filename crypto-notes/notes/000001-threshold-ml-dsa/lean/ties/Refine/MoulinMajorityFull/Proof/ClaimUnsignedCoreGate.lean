import Refine.MoulinMajorityFull.Proof.ClaimSourcedAbove
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

def NoOnlineR (r : ByteMove G) : Prop := ∀ c d, r ≠ .sign c d
def DutyNW (y : Call G) : Prop := ∀ c d, y ≠ .inr (.sign c d)
def DN (p : D G β) : Prop := ∀ s, AsksOnly NoOnlineR (p s)

section
theorem dn_pure {x : β} : DN (pure x : D G β) := fun _ => trivial
theorem dn_fail : DN (failure : D G β) := fun _ => trivial
theorem dn_then {p : D G α} {f : α → D G β} (h : DN p) (u : ∀ x, DN (f x)) : DN (p >>= f) := by
  intro s
  refine asksOnly_bind (p s) _ (h s) fun r => ?_
  rcases r with ⟨_ | x, s'⟩
  exacts [trivial, u x s']
theorem dn_map {p : D G α} {f : α → β} (h : DN p) : DN (f <$> p) := dn_then (f := fun x => pure (f x)) h fun _ => dn_pure
theorem dn_get {f : Hosts G → D G β} (h : ∀ s, DN (f s)) : DN (get >>= f) := fun s => h s s
theorem dn_set {s' : Hosts G} {f : Unit → D G β} (h : DN (f ())) : DN (set s' >>= f) := fun _ => h s'
theorem dn_modify' {u : Hosts G → Hosts G} : DN (modify u : D G Unit) := fun _ => trivial
theorem dn_need {p : Prop} : DN (Approvals.need p : D G Unit) := by
  unfold Approvals.need; split_ifs
  exacts [dn_pure, dn_fail]
theorem dn_pass {x : ByteMove G} (hx : NoOnlineR x) (f : x.Reply → Option β) : DN (Approvals.pass x f) := fun _ => ⟨hx, fun _ => trivial⟩
theorem dn_ora (z : Moulin.Proof.Box.Ora) : DN (ora z : D G z.Ans) :=
  dn_pass (fun _ _ e => by cases e) _
theorem dn_hashed (w : String) (parts : List Bytes) : DN (hashed w parts : D G Bytes) := fun _ =>
  ⟨(fun _ _ e => by cases e), fun _ => trivial⟩
theorem dn_keyHash (r : Report) : DN (r.keyHash : D G Bytes) :=
  dn_then (dn_ora _) fun _ => dn_then (dn_hashed _ _) fun _ => dn_hashed _ _
theorem dn_holding (r : Report) : DN (holding r : D G Bytes) := dn_map (dn_hashed _ _)
theorem dn_verify (pk : PK) (msg : Bytes) (sg : Sig) :
    DN (verify (fun y => ora (.h y)) pk msg sg : D G Prop) := by
  unfold verify recompute digest
  exact dn_then (dn_then (dn_then (dn_ora _) fun _ => dn_then (dn_ora _) fun _ => dn_pure) fun _ =>
    dn_then (dn_ora _) fun _ => dn_pure) fun _ => dn_then (dn_ora _) fun _ => dn_pure
theorem dn_certified (f : File) : DN (certified f : D G Bool) :=
  dn_then (dn_holding _) fun _ => dn_then (dn_ora _) fun _ => dn_then (dn_verify _ _ _) fun _ => dn_pure
theorem dn_ownKeyShare (k : Kit G) (h : Party G) (r : Report) : DN (ownRecord k h r) := by
  unfold ownRecord
  refine dn_get fun s => ?_
  split
  · exact dn_then (dn_keyHash _) fun _ => dn_then (dn_keyHash _) fun _ => dn_then dn_need fun _ => dn_pure
  · exact dn_fail
theorem dn_word (k : Kit G) (w : OperatorCall G) : DN (w.answer k) := by
  cases w with
  | key h roster => exact dn_then (dn_hashed _ _) fun _ => dn_get fun _ => dn_then dn_need fun _ => dn_modify'
  | approve h f m => exact dn_then (dn_certified _) fun _ => dn_then dn_need fun _ => dn_then (dn_ownKeyShare k _ _) fun _ => dn_modify'
  | vouch h r => exact dn_then (dn_ownKeyShare k _ _) fun _ => dn_then (dn_holding _) fun _ => dn_modify'
  | withdraw h m => exact dn_modify'
  | reshare h joins f old new runs =>
    refine dn_then (dn_hashed _ _) fun y => dn_then (dn_certified _) fun _ => dn_then (dn_hashed _ _) fun _ =>
      dn_then dn_need fun _ => ?_
    dsimp only
    split
    · refine dn_get fun s => dn_then dn_need fun _ => ?_
      split
      · exact dn_then (dn_keyHash _) fun _ => dn_then (dn_keyHash _) fun _ => dn_then dn_need fun _ => dn_then dn_pure fun _ => dn_modify'
      · exact dn_then dn_pure fun _ => dn_modify'
    · exact dn_then (dn_map (dn_ownKeyShare k _ _)) fun _ => dn_modify'
  | restart h => exact dn_modify'
theorem dn_pass' {x : ByteMove G} (a : ∀ c d, x ≠ .sign c d) (f : x.Reply → Option β) :
    DN (Approvals.pass x f) := dn_pass a f
theorem dn_starting (k : Kit G) (j : Party G) (data : Bytes) : DN (starting k j data) := by
  unfold starting
  have ps : DN (Approvals.pass (ByteMove.start j data) id) := dn_pass' (fun _ _ e => by cases e) _
  refine dn_get fun s => ?_
  dsimp only
  split
  · refine dn_then dn_need fun _ => ?_
    split
    · try dsimp only
      split_ifs
      all_goals first
        | exact dn_then (dn_keyHash _) fun _ => dn_then dn_need fun _ => dn_then ps fun _ => dn_then dn_modify' fun _ => dn_pure
        | exact dn_then ps fun _ => dn_then dn_modify' fun _ => dn_pure
    · exact dn_fail
  · exact dn_fail
theorem dn_fail_bind {f : α → D G β} : DN ((failure : D G α) >>= f) := fun _ => trivial
theorem dn_respond (k : Kit G) (c : ℕ) (common private' : Bytes) : DN (respond k c common private') := by
  unfold respond
  have ps : DN (Approvals.pass (G := G) (ByteMove.reply c common private') id) :=
    dn_pass' (fun _ _ e => by cases e) _
  refine dn_get fun s => ?_
  split
  · refine dn_then dn_need fun _ => ?_
    dsimp only
    split_ifs
    all_goals first
      | exact dn_set dn_fail_bind
      | refine dn_then (dn_hashed _ _) fun d => ?_
      | refine dn_then dn_pure fun d => ?_
    all_goals refine dn_then (dn_hashed _ _) fun dg => dn_then dn_modify' fun _ => dn_then ps fun y => ?_
    all_goals split_ifs
    all_goals first | exact dn_pure | exact dn_then (dn_keyHash _) fun _ => dn_then dn_modify' fun _ => dn_pure
  · exact dn_fail
theorem dn_act (k : Kit G) (x : ByteMove G) (hx : ∀ c d, x ≠ .sign c d) : DN (Approvals.act k x) := by
  cases x with
  | sign c data => exact absurd rfl (hx c data)
  | committee ρ data =>
    refine dn_then (dn_pass' (x := ByteMove.committee ρ data) (fun _ _ e => by cases e) _) fun _ => ?_
    exact dn_then (dn_hashed _ _) fun _ => dn_then dn_modify' fun _ => dn_pure
  | start j data => exact dn_starting k j data
  | reply c common private' => exact dn_respond k c common private'
  | abort c =>
    exact dn_get fun _ => dn_then dn_need fun _ => dn_pass' (x := ByteMove.abort c) (fun _ _ e => by cases e) _
  | _ => exact dn_fail
theorem answer_nw (k : Kit G) (y : Call G) (hy : DutyNW y) (d : Hosts G) :
    AsksOnly NoOnlineR (Approvals.answer k y d) := by
  rcases y with w | x
  · exact dn_word k w d
  · cases x with
    | committee ρ data => exact dn_act k (.committee ρ data) nofun d
    | start j data => exact dn_act k (.start j data) nofun d
    | reply c common private' => exact dn_act k (.reply c common private') nofun d
    | abort c => exact dn_act k (.abort c) nofun d
    | sign c data => exact absurd rfl (hy c data)
    | _ => exact asksOnly_map _ ⟨fun c d e => hy c d (congrArg Sum.inr e), fun _ => trivial⟩
end
end Refine.MoulinMajorityFull
