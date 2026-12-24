import Refine.MoulinMajorityFull.Proof.ClaimSourcedAbove
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

def DutyOk (H : List (Bytes × ℕ)) : Call G → Prop | .inl _ => True | .inr r => RealOk H r
def DO (H : List (Bytes × ℕ)) (p : D G β) : Prop := ∀ s, AsksOnly (RealOk H) (p s)

section
variable {H : List (Bytes × ℕ)}
theorem realOk_plain {r : ByteMove G} (a : ∀ f, r ≠ .fn f) (b : ∀ y n, r ≠ .hedge y n) : RealOk H r :=
  ⟨fun f e => (a f e).elim, fun y n e => (b y n e).elim⟩
theorem do_pure {x : β} : DO H (pure x : D G β) := fun _ => trivial
theorem do_fail : DO H (failure : D G β) := fun _ => trivial
theorem do_then {p : D G α} {f : α → D G β} (h : DO H p) (u : ∀ x, DO H (f x)) : DO H (p >>= f) := by
  intro s
  refine asksOnly_bind (p s) _ (h s) fun r => ?_
  rcases r with ⟨_ | x, s'⟩
  exacts [trivial, u x s']
theorem do_map {p : D G α} {f : α → β} (h : DO H p) : DO H (f <$> p) := do_then (f := fun x => pure (f x)) h fun _ => do_pure
theorem do_get {f : Hosts G → D G β} (h : ∀ s, DO H (f s)) : DO H (get >>= f) := fun s => h s s
theorem do_set {s' : Hosts G} {f : Unit → D G β} (h : DO H (f ())) : DO H (set s' >>= f) := fun _ => h s'
theorem do_modify' {u : Hosts G → Hosts G} : DO H (modify u : D G Unit) := fun _ => trivial
theorem do_need {p : Prop} : DO H (Approvals.need p : D G Unit) := by
  unfold Approvals.need; split_ifs
  exacts [do_pure, do_fail]
theorem do_pass {x : ByteMove G} (hx : RealOk H x) (f : x.Reply → Option β) : DO H (Approvals.pass x f) := fun _ => ⟨hx, fun _ => trivial⟩
theorem do_ora (z : Moulin.Proof.Box.Ora) : DO H (ora z : D G z.Ans) :=
  do_pass (realOk_plain (fun _ e => by cases e) fun _ _ e => by cases e) _
theorem do_hashed (w : String) (parts : List Bytes) : DO H (hashed w parts : D G Bytes) := fun _ =>
  ⟨⟨fun f e => by cases e; rfl, fun _ _ e => by cases e⟩, fun _ => trivial⟩
theorem do_keyHash (r : Report) : DO H (r.keyHash : D G Bytes) :=
  do_then (do_ora _) fun _ => do_then (do_hashed _ _) fun _ => do_hashed _ _
theorem do_holding (r : Report) : DO H (holding r : D G Bytes) := do_map (do_hashed _ _)
theorem do_verify (pk : PK) (msg : Bytes) (sg : Sig) :
    DO H (verify (fun y => ora (.h y)) pk msg sg : D G Prop) := by
  unfold verify recompute digest
  exact do_then (do_then (do_then (do_ora _) fun _ => do_then (do_ora _) fun _ => do_pure) fun _ =>
    do_then (do_ora _) fun _ => do_pure) fun _ => do_then (do_ora _) fun _ => do_pure
theorem do_certified (f : File) : DO H (certified f : D G Bool) :=
  do_then (do_holding _) fun _ => do_then (do_ora _) fun _ => do_then (do_verify _ _ _) fun _ => do_pure
theorem do_ownKeyShare (k : Kit G) (h : Party G) (r : Report) : DO H (ownRecord k h r) := by
  unfold ownRecord
  refine do_get fun s => ?_
  split
  · exact do_then (do_keyHash _) fun _ => do_then (do_keyHash _) fun _ => do_then do_need fun _ => do_pure
  · exact do_fail
theorem do_word (k : Kit G) (w : OperatorCall G) : DO H (w.answer k) := by
  cases w with
  | key h roster => exact do_then (do_hashed _ _) fun _ => do_get fun _ => do_then do_need fun _ => do_modify'
  | approve h f m => exact do_then (do_certified _) fun _ => do_then do_need fun _ => do_then (do_ownKeyShare k _ _) fun _ => do_modify'
  | vouch h r => exact do_then (do_ownKeyShare k _ _) fun _ => do_then (do_holding _) fun _ => do_modify'
  | withdraw h m => exact do_modify'
  | reshare h joins f old new runs =>
    refine do_then (do_hashed _ _) fun y => do_then (do_certified _) fun _ => do_then (do_hashed _ _) fun _ =>
      do_then do_need fun _ => ?_
    dsimp only
    split
    · refine do_get fun s => do_then do_need fun _ => ?_
      split
      · exact do_then (do_keyHash _) fun _ => do_then (do_keyHash _) fun _ => do_then do_need fun _ => do_then do_pure fun _ => do_modify'
      · exact do_then do_pure fun _ => do_modify'
    · exact do_then (do_map (do_ownKeyShare k _ _)) fun _ => do_modify'
  | restart h => exact do_modify'
theorem do_pass' {x : ByteMove G} (a : ∀ f, x ≠ .fn f) (b : ∀ y n, x ≠ .hedge y n) (f : x.Reply → Option β) :
    DO H (Approvals.pass x f) := do_pass (realOk_plain a b) f
theorem do_starting (k : Kit G) (j : Party G) (data : Bytes) : DO H (starting k j data) := by
  unfold starting
  have ps : DO H (Approvals.pass (ByteMove.start j data) id) := do_pass' (fun _ e => by cases e) (fun _ _ e => by cases e) _
  refine do_get fun s => ?_
  dsimp only
  split
  · refine do_then do_need fun _ => ?_
    split
    · try dsimp only
      split_ifs
      all_goals first
        | exact do_then (do_keyHash _) fun _ => do_then do_need fun _ => do_then ps fun _ => do_then do_modify' fun _ => do_pure
        | exact do_then ps fun _ => do_then do_modify' fun _ => do_pure
    · exact do_fail
  · exact do_fail
theorem do_fail_bind {f : α → D G β} : DO H ((failure : D G α) >>= f) := fun _ => trivial
theorem do_respond (k : Kit G) (c : ℕ) (common private' : Bytes) : DO H (respond k c common private') := by
  unfold respond
  have ps : DO H (Approvals.pass (G := G) (ByteMove.reply c common private') id) :=
    do_pass' (fun _ e => by cases e) (fun _ _ e => by cases e) _
  refine do_get fun s => ?_
  split
  · refine do_then do_need fun _ => ?_
    dsimp only
    split_ifs
    all_goals first
      | exact do_set do_fail_bind
      | refine do_then (do_hashed _ _) fun d => ?_
      | refine do_then do_pure fun d => ?_
    all_goals refine do_then (do_hashed _ _) fun dg => do_then do_modify' fun _ => do_then ps fun y => ?_
    all_goals split_ifs
    all_goals first | exact do_pure | exact do_then (do_keyHash _) fun _ => do_then do_modify' fun _ => do_pure
  · exact do_fail
theorem do_act (k : Kit G) (x : ByteMove G) : DO H (Approvals.act k x) := by
  cases x with
  | committee ρ data =>
    refine do_then (do_pass' (x := ByteMove.committee ρ data) (fun _ e => by cases e) (fun _ _ e => by cases e) _) fun _ => ?_
    exact do_then (do_hashed _ _) fun _ => do_then do_modify' fun _ => do_pure
  | start j data => exact do_starting k j data
  | reply c common private' => exact do_respond k c common private'
  | abort c =>
    exact do_get fun _ => do_then do_need fun _ => do_pass' (x := ByteMove.abort c) (fun _ e => by cases e) (fun _ _ e => by cases e) _
  | sign c data =>
    refine do_get fun s => ?_
    split
    · exact do_then do_need fun _ => do_set (do_then (do_pass' (x := ByteMove.sign c data) (fun _ e => by cases e)
        (fun _ _ e => by cases e) _) fun _ => do_then do_modify' fun _ => do_pure)
    · exact do_fail
  | _ => exact do_fail
theorem answer_ok (k : Kit G) (y : Call G) (hy : DutyOk H y) (d : Hosts G) :
    AsksOnly (RealOk H) (Approvals.answer k y d) := by
  rcases y with w | x
  · exact do_word k w d
  · cases x with
    | committee ρ data => exact do_act (H := H) k (.committee ρ data) d
    | start j data => exact do_act (H := H) k (.start j data) d
    | reply c common private' => exact do_act (H := H) k (.reply c common private') d
    | abort c => exact do_act (H := H) k (.abort c) d
    | sign c data => exact do_act (H := H) k (.sign c data) d
    | _ => exact asksOnly_map _ ⟨hy, fun _ => trivial⟩
theorem gate_ok (k : Kit G) (out : β → D G (Bool × Win)) (y : Call G) (hy : DutyOk H y) (d : Hosts G) :
    AsksOnly (Sum.elim (RealOk H) fun _ => True) ((approvalLayer k out).host y d) :=
  asksOnly_via _ _ (answer_ok k y hy d) fun _ h => ⟨h, fun _ => trivial⟩
end
end Refine.MoulinMajorityFull
