import GyreHelped.Links.Proof.Keeps
/-! # The decapsulations that a distinguisher of the KEM asks for -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels
variable {N : Net} {κ : Capsule Key} {S : ℕ}

/-- The calls that decapsulate. -/
def isOpen {K X : Type} : Kem.Ask κ K X → Bool | .open .. => true | _ => false
theorem calls_peers {Q β : Type} {R : Q → Type} {o : Q → Bool} {m : ℕ} (a : N.P) {f : N.P → Prog Q R β} (h : ∀ b, (f b).Calls o m) :
    (Net.peers a f).Calls o (Fintype.card N.P * m) := .map (.each fun _ => .ite (h _).map (.pure _ _))
theorem real_opens (pub : N.Pair S → κ.EK) (own) (x : N.Ask κ) (b) :
    (Net.real pub own x b).Calls (Sum.elim isOpen fun _ => false) (Fintype.card N.P * x.opens.toNat) := by
  have o (y : N.Raw κ) : (Net.oracle (S := S) y).Calls (Sum.elim isOpen fun _ => false) 0 := .call_zero rfl 0
  have e (y) (k : κ.EK) : (Net.encapsulate (N := N) (S := S) y k).Calls (Sum.elim isOpen fun _ => false) 0 := by
    cases y; exacts [.sample _ _, .call_zero rfl 0]
  obtain ⟨b, l⟩ := b
  cases x with
  | second r a fresh cts =>
    simp only [Net.real]; split
    · exact calls_after (calls_peers a fun _ => calls_after (.call_one _) fun _ => calls_before (o _) fun _ =>
        calls_before (e ..) fun _ => calls_before (o _) fun _ => trivial) fun _ => trivial
    · trivial
  | third r a cts tags =>
    simp only [Net.real]; split
    · refine calls_before (by simpa using calls_peers (m := 0) a fun _ => (o _).map) fun _ => .ite ?_ trivial
      exact calls_after (calls_peers a fun _ => calls_after (.call_one _) fun _ => o _) fun _ => trivial
    · trivial
  | first r a keys =>
    simp only [Net.real]; split
    · exact .ite (.mono (calls_before (by simpa using calls_peers (m := 0) a fun _ => e ..) fun _ => .pure _ 0) (Nat.zero_le _)) trivial
    · trivial
  | _ =>
    refine .mono ?_ (Nat.zero_le _)
    simp only [Net.real]
    repeat' first
      | exact trivial | exact o _ | refine calls_eachOf fun _ => ?_ | refine .map ?_ | refine .sample_bind fun _ => ?_
      | refine calls_before ?_ fun _ => ?_ | split | (unfold Option.elim; split)
theorem decaps : Decaps := fun N κ B S a hB m w => by
  refine .sample_bind fun keys => .sample_bind fun links => .sample_bind fun u => ?_
  have := Prog.Calls.via (o := isOpen) (o' := Sum.isRight) (k := 1) (g := Kem.spared N.host (update (fun x => (links x).1) m w.2.1)
    (fun x => if Fintype.equivFin (N.Link S) x < Fintype.equivFin (N.Link S) m then u x else if x = m then w.2.2 else (links x).2)
    fun k c => if k = N.host m then (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (.inr c)
      else pure (κ.decaps (keys k).2 c)) (fun x => ?_) (p := Net.onKem S B (update (fun k => (keys k).1) (N.host m) w.1))
    (.sample_bind fun own => calls_aside _ (Prog.Calls.serve (real_opens _ own) (hB _) _).map)
  · rw [one_mul] at this; convert this
  · cases x with
    | link => trivial
    | «open» k c =>
      simp only [Kem.spared]
      cases Kem.owner N.host _ k c with
      | none => exact .ite (Prog.Calls.call_one _).map trivial
      | some => trivial
end GyreHelped.Links
