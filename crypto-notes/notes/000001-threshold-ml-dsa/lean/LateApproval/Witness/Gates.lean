import LateApproval.Proof.Gate

/-! # Changed gates, and applications that approve something else -/
noncomputable section
namespace LateApproval
open Common Finset Function Classical
open MoulinTables (Profile Listing Name)
variable {p : Profile} {Q α : Type} {R : Q → Type}

namespace Gate
variable (G : Gate p)
/-- No request waits. -/
def Never (_ : Gate p) (_ : p.Party) (_ : Name) : Prop := False
/-- An approval for the list counts, whatever message it names. -/
def AnyMessage (j : p.Party) (n : Name) : Prop := ∃ l ∈ G.joined j n, ∀ m, ⟨j, l, m⟩ ∉ G.given
/-- An approval of the message counts, whatever list it names. -/
def AnyList (j : p.Party) (n : Name) : Prop := ∃ l ∈ G.joined j n, ∀ l' : Listing p, ⟨j, l', l.msg⟩ ∉ G.given
/-- An approval of the message for the list counts, whatever party gives it. -/
def AnyParty (j : p.Party) (n : Name) : Prop := ∃ l ∈ G.joined j n, ∀ j', ⟨j', l, l.msg⟩ ∉ G.given
end Gate

namespace Door
variable (d : Door p R) (W : Gate p → p.Party → Name → Prop) (f : p.Party → Listing p → Approval p)
/-- One call at a gate where `W` says which requests wait. -/
def stepBy : (x : Bytes ⊕ Q ⊕ Approval p) → Gate p → Mover R (Two (fun _ => Out) (Two R fun _ => Unit) x × Gate p)
  | .inr (.inl x), G => ((d.opens x).filter fun y => W G y.1 y.2.1).elim
      ((fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) R) (.inr x)) fun y => pure (y.2.2, G)
  | x, G => d.step x G
def gatedBy (A : Announcer p R α) : Mover R (α × Gate p) := A.serve (d.stepBy W) {}
/-- With the true rule this is the gate. -/
theorem gatedBy_waits (A : Announcer p R α) : d.gatedBy Gate.Waits A = d.gated A := by
  refine congrArg (A.serve · _) (funext fun x => funext fun G => ?_)
  rcases x with z | x | a <;> rfl
/-- The approval that is given before a move, for the list `l` that the party `j` has joined. -/
def needsBy (x : Q) (G : Gate p) : Option (Approval p) := (d.opens x).bind fun y => (G.joined y.1 y.2.1).map (f y.1)
def prompterBy : (x : Bytes ⊕ Q) → Gate p → Announcer p R (Two (fun _ => Out) R x × Gate p)
  | .inl z, G => (·, G) <$> call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inl z)
  | .inr x, G => do
    (d.needsBy f x G).elim (pure ()) fun a => call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inr (.inr a))
    (fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inr (.inl x))
/-- The applications that give the approval `f j l` just before a request that opens. -/
def promptBy (A : Mover R α) : Announcer p R α := Prod.fst <$> A.serve (d.prompterBy f) {}
/-- With the true approvals these are the applications that approve at the last moment. -/
theorem promptBy_true (A : Mover R α) : d.promptBy (fun j l => ⟨j, l, l.msg⟩) A = d.prompt A := by
  rw [prompt_eq]
  refine congrArg (fun h => Prod.fst <$> A.serve h _) (funext fun x => funext fun G => ?_)
  rcases x with z | x <;> rfl

variable {W f}
theorem stepBy_open {x : Q} {G : Gate p} (h : ∀ y ∈ d.opens x, ¬ W G y.1 y.2.1) :
    d.stepBy W (.inr (.inl x)) G = (fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) R) (.inr x) := by
  simp only [stepBy]
  cases e : d.opens x with
  | none => rfl
  | some y => rw [Option.filter_some, if_neg (by simpa using h y e)]; rfl
theorem stepBy_given (x : Q) (G : Gate p) : Leaves (·.2.given = G.given) (d.stepBy W (.inr (.inl x)) G) := by
  simp only [stepBy]
  cases (d.opens x).filter fun y => W G y.1 y.2.1 with
  | none => exact fun _ => G.join_given _
  | some y => rfl
/-- The gate after the approval. -/
def primedBy (x : Q) (G G' : Gate p) : Gate p := (d.needsBy f x G').elim G fun a => { G with given := insert a G.given }
theorem prompterBy_serve (x : Q) (G G' : Gate p) : (d.prompterBy f (.inr x) G').serve (d.stepBy W) G =
    (fun r => ((r.1, G'.join (d.joins x r.1)), r.2)) <$> d.stepBy W (.inr (.inl x)) (d.primedBy (f := f) x G G') := by
  simp only [prompterBy, serve_seq, serve_map, serve_call, primedBy]
  cases d.needsBy f x G' <;> simp only [Option.elim, serve_pure, serve_call, pure_bind]
  rw [show d.stepBy W (.inr (.inr _)) G = pure ((), _) from rfl, pure_bind]
/-- If these approvals open the changed gate, it changes no run. -/
theorem promptBy_passes (none : ∀ G j n, G.joined j n = none → ¬ W G j n) (some : ∀ G j n l, G.joined j n = some l → f j l ∈ G.given → ¬ W G j n)
    (A : Mover R α) : Prod.fst <$> d.gatedBy W (d.promptBy f A) = A := by
  suffices ∀ G G' : Gate p, G.joined = G'.joined → Prod.fst <$> (Prod.fst <$> A.serve (d.prompterBy f) G').serve (d.stepBy W) G = A from this _ _ rfl
  induction A using Prog.induction_do with
  | hp a => exact fun _ _ _ => rfl
  | hs β l k ih => exact fun G G' e => congrArg (Prog.draw l) (funext fun b => ih b G G' e)
  | hc x k ih =>
    intro G G' e
    rw [serve_seq, serve_call, map_bind, serve_seq, map_bind]
    rcases x with z | x
    · simp only [prompterBy, stepBy, step, serve_map, serve_call, bind_map_left, Functor.map_map]
      exact congrArg _ (funext fun r => by simpa only [serve_map, Functor.map_map] using ih r G G' e)
    · have same : (d.primedBy (f := f) x G G').joined = G'.joined := by unfold primedBy; cases d.needsBy f x G' <;> exact e
      rw [prompterBy_serve, d.stepBy_open fun y hy => ?_, Functor.map_map, bind_map_left]
      · exact congrArg _ (funext fun r => ih r _ _ (Gate.join_joined same _))
      · cases u : G'.joined y.1 y.2.1 with
        | none => exact none _ _ _ (same ▸ u)
        | some l => exact some _ _ _ l (same ▸ u) (by simp [primedBy, needsBy, show d.opens x = .some y from hy, u])
/-- The gate holds these approvals alone. -/
theorem promptBy_given {P : Approval p → Prop} (h : ∀ j l, P (f j l)) (A : Mover R α) :
    Leaves (fun r => ∀ a ∈ r.2.given, P a) (d.gatedBy W (d.promptBy f A)) := by
  rw [gatedBy, promptBy, serve_map, Ends.map]
  suffices ∀ G G' : Gate p, (∀ a ∈ G.given, P a) → Leaves (fun r => ∀ a ∈ r.2.given, P a) ((A.serve (d.prompterBy f) G').serve (d.stepBy W) G) from
    this _ _ nofun
  induction A using Prog.induction_do with
  | hp a => exact fun _ _ h => h
  | hs β l k ih => exact fun G G' e b => ih b G G' e
  | hc x k ih =>
    intro G G' e
    rw [serve_seq, serve_call, serve_seq]
    rcases x with z | x
    · exact fun r => ih r G G' e
    · rw [prompterBy_serve, bind_map_left]
      refine Ends.after (d.stepBy_given x _) fun r u => ih _ _ _ fun a ha => ?_
      rw [u, primedBy] at ha
      cases n : d.needsBy f x G' with
      | none => rw [n] at ha; exact e a ha
      | some b =>
        rw [n] at ha
        rcases ha with rfl | ha
        · obtain ⟨y, -, n⟩ := Option.bind_eq_some_iff.1 n
          obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 n
          exact h ..
        · exact e a ha
/-- A gate at which nothing waits changes no run. -/
theorem silent_passes (A : Mover R α) : Prod.fst <$> d.gatedBy Gate.Never (silent A) = A := by
  suffices ∀ G : Gate p, Prod.fst <$> (silent A).serve (d.stepBy Gate.Never) G = A from this _
  induction A using Prog.induction_do with
  | hp a => exact fun _ => rfl
  | hs β l k ih => exact fun G => congrArg (Prog.draw l) (funext fun b => ih b G)
  | hc x k ih =>
    intro G
    rw [silent, via_bind, via_call, serve_seq, map_bind]
    rcases x with z | x
    · exact congrArg (Prog.ask _) (funext fun r => ih r G)
    · rw [serve_call, d.stepBy_open fun _ _ => id, bind_map_left]
      exact congrArg _ (funext fun r => ih r _)
theorem silent_given (A : Mover R α) : Leaves (·.2.given = ∅) (d.gatedBy W (silent A)) := by
  suffices ∀ G : Gate p, G.given = ∅ → Leaves (·.2.given = ∅) ((silent A).serve (d.stepBy W) G) from this _ rfl
  induction A using Prog.induction_do with
  | hp a => exact fun _ h => h
  | hs β l k ih => exact fun G h b => ih b G h
  | hc x k ih =>
    intro G h
    rw [silent, via_bind, via_call, serve_seq]
    rcases x with z | x
    · exact fun r => ih r G h
    · rw [serve_call]
      exact Ends.after (d.stepBy_given x G) fun r e => ih _ _ (e.trans h)
end Door

end LateApproval
