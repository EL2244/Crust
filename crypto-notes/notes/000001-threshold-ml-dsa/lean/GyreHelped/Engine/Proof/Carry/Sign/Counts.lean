import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Statement.Hides
/-! # The counts that a helper's process of a signing batch keeps

A helper keeps the counts of each dealing that it makes, and reads its covers by them. In every reached state these are the
counts of the nodes at which it dealt (`Reached.dealt`), and so the entries of `Hide.dealings` of any plan that stands at the same
kind of node along its view (`dealings_at`). Each input of its view is of the kind that its node read (`Reached.fits`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {S α : Type}

theorem dealings_cons (c : Plan κ S α) (i : Input κ) (V : List (Input κ)) :
    Hide.dealings c (i :: V) = Hide.dealAt c ++ Hide.dealings (c.after i) V := rfl

/-- The dealing that a plan makes after the inputs `W` is the entry of `Hide.dealings` at the number of dealings in `W`. -/
theorem dealings_at (c : Plan κ S α) {W V : List (Input κ)} (hW : W <+: V) {r k : ℕ} {c' : Plan κ S α}
    (h : c.run W = .deal r k c') : (Hide.dealings c V)[dealsIn W]? = some ⟨r, k⟩ := by
  induction W generalizing c V with
  | nil =>
    obtain rfl : c = .deal r k c' := h
    cases V with
    | nil => rfl
    | cons i V => rw [dealings_cons]; rfl
  | cons i W ih =>
    obtain ⟨U, rfl⟩ := hW
    have h' : (c.after i).run W = .deal r k c' := h
    have key := ih (c.after i) (List.prefix_append W U) h'
    have stop : c.after i ≠ .stop := fun e => by rw [e, run_stop] at h'; cases h'
    rw [List.cons_append, dealings_cons]
    cases c <;> cases i <;> first
      | exact absurd rfl stop
      | simpa [dealsIn, Hide.dealAt] using key

/-- A view with more than `k` dealings has a prefix with `k` dealings that a dealing follows. -/
theorem exists_dealt {V : List (Input κ)} {k : ℕ} (hk : k < dealsIn V) : ∃ W, W ++ [.dealt] <+: V ∧ dealsIn W = k := by
  induction V using List.reverseRecOn with
  | nil => simp [dealsIn] at hk
  | append_singleton V i ih =>
    by_cases h : k < dealsIn V
    · obtain ⟨W, hW, e⟩ := ih h
      exact ⟨W, hW.trans (List.prefix_append _ _), e⟩
    · rw [dealsIn_snoc] at hk
      cases i <;> simp at hk <;> first | omega | exact ⟨V, List.prefix_rfl, by omega⟩

section Moves
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- How a move changes the processes of signing batches: each is as it was, or has an empty view, or made one step. -/
def BatchMoved (s s' : State p L) : Prop := ∀ (n : ℕ) x', s'.batches[n]? = some x' → s.batches[n]? = some x' ∨
  (x'.view = [] ∨ ∃ x, s.batches[n]? = some x ∧ x.nonces = none ∧ x'.view = x.view) ∨
  ∃ x j mk said said', s.batches[n]? = some x ∧ Stepped mk j (x.signAt E ω x.view) x said x' said'

theorem moved_same {s s' : State p L} (h : s'.batches = s.batches) : BatchMoved E ω s s' := fun _ _ hx => .inl (h ▸ hx)

theorem procStep_moved {Q : Type} {R : Q → Type} (plant : Plant p L) (mv : Move p L) (n : PId) (s : State p L) :
    Leaves (fun y => BatchMoved E ω s y.2) (procStep (Q := Q) (R := R) E sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · rename_i n _ x hx
      split
      · refine leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y hy m x' hx' => ?_)
        by_cases e : n = m
        · subst e
          dsimp only at hx'
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hx'
          obtain rfl := Option.some.inj hx'
          exact .inr (.inr ⟨x, _, _, _, _, hx, hy⟩)
        · dsimp only at hx'
          rw [List.getElem?_set_ne e] at hx'
          exact .inl hx'
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl
  · split
    · split
      · refine leaves_map _ (leaves_all _ fun y => moved_same E ω ?_)
        dsimp only
        split
        · split_ifs <;> rfl
        · split_ifs <;> rfl
        · rfl
      · split
        · split_ifs <;> exact moved_same E ω rfl
        · exact moved_same E ω rfl
    · exact moved_same E ω rfl

theorem answer_moved {Q : Type} {R : Q → Type} (plant : Plant p L) (mv : Move p L) (s : State p L) :
    Leaves (fun y => BatchMoved E ω s y.2) (answerWith (Q := Q) (R := R) H E sl plant ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => moved_same E ω rfl)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => moved_same E ω rfl)
  | start j r t =>
    simp only [answerWith]; split
    · split_ifs
      · intro m x' hx'
        rcases getElem?_snoc hx' with h | ⟨-, rfl⟩
        · exact .inl h
        · exact .inr (.inl (.inl rfl))
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl
  | keygen x r => simp only [answerWith]; split_ifs <;> exact moved_same E ω rfl
  | join n ns =>
    simp only [answerWith]; split
    · rename_i x hx
      split_ifs with h
      · intro m x' hx'
        by_cases e : n = m
        · subst e
          dsimp only at hx'
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hx'
          obtain rfl := Option.some.inj hx'
          exact .inr (.inl (.inr ⟨x, hx, h.1, rfl⟩))
        · dsimp only at hx'
          rw [List.getElem?_set_ne e] at hx'
          exact .inl hx'
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl
  | deal n nm => exact procStep_moved E sl ω plant _ _ _
  | take n nm got => exact procStep_moved E sl ω plant _ _ _
  | send n => exact procStep_moved E sl ω plant _ _ _
  | shown n o => exact procStep_moved E sl ω plant _ _ _
  | echo n => exact procStep_moved E sl ω plant _ _ _
  | pass n => exact procStep_moved E sl ω plant _ _ _
  | lists n Ls => exact procStep_moved E sl ω plant _ _ _
  | sealed n Ls => exact procStep_moved E sl ω plant _ _ _
  | toss n => exact procStep_moved E sl ω plant _ _ _
  | handoff n rq named =>
    simp only [answerWith]
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => moved_same E ω rfl
          · exact moved_same E ω rfl
        · exact moved_same E ω rfl
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl
  | nonce i => simp only [answerWith]; split_ifs <;> exact moved_same E ω rfl
  | accept i lab named =>
    simp only [answerWith]
    split
    · split_ifs <;> exact moved_same E ω rfl
    · exact moved_same E ω rfl
  | receive i r rc => simp only [answerWith]; split_ifs <;> exact moved_same E ω rfl
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => moved_same E ω rfl
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => moved_same E ω rfl
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => moved_same E ω rfl
        · exact moved_same E ω rfl
      · exact moved_same E ω rfl
    · exact moved_same E ω rfl

/-- The counts of a process are those of the nodes at which it dealt. -/
def Dealt (x : Proc p p.κ) : Prop := ∀ W, W ++ [.dealt] <+: x.view →
  ∃ r k c', x.signAt E ω W = .deal r k c' ∧ x.counts[dealsIn W]? = some ⟨r, k⟩

variable {H E sl ω}
/-- **The counts of each process of a signing batch** are those of the nodes at which it dealt, in every reached state. -/
theorem Reached.dealt {s : State p L} (h : Reached H E sl ω s) : ∀ (n : ℕ) x, s.batches[n]? = some x → Dealt E ω x := by
  induction h with
  | refl => intro n x hx; simp [State.empty] at hx
  | @tail s s' hs hn ih =>
    obtain ⟨mv, rp, hn⟩ := hn
    have hm := Leaves.of_possible (P := fun y : mv.Reply × State p L => BatchMoved E ω s y.2)
      (answer_moved (Q := Empty) (R := fun _ => Unit) H E sl ω (fun _ _ _ _ v => v) mv s) hn
    have core := GyreHelped.Engine.Reached.core hs
    intro n x' hx'
    rcases hm n x' hx' with h | (h | ⟨x, hx, hno, hv⟩) | ⟨x, j, mk, said, said', hx, hst⟩
    · exact ih n x' h
    · intro W hW; rw [h] at hW; simp at hW
    · obtain ⟨j, -, -, -, -, h0, -⟩ := (core.batch n x hx).own
      intro W hW; rw [hv, (h0 hno).1] at hW; simp at hW
    · have hc := (core.batch n x hx).counted
      obtain ⟨j', hj', -⟩ := (core.batch n x hx).own
      have hd := (hc.deals (by rw [hj']; rfl)).2
      obtain ⟨g, hn'⟩ := hst.grows
      have old : ∀ W, W ++ [.dealt] <+: x.view → ∃ r k c', x'.signAt E ω W = .deal r k c' ∧ x'.counts[dealsIn W]? = some ⟨r, k⟩ := by
        intro W hW
        obtain ⟨r, k, c', h1, h2⟩ := ih n x hx W hW
        obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn'
        refine ⟨r, k, c', (signAt_stable E ω g hc (takesIn_mono ((List.prefix_append _ _).trans hW))).trans h1, ?_⟩
        obtain ⟨u, hu⟩ := g.counts
        have hlt := (List.getElem?_eq_some_iff.1 h2).1
        rw [← hu, List.getElem?_append_left hlt, h2]
      intro W hW
      cases hst with
      | deal r k c' nm hc' hh =>
        rcases prefix_snoc hW with h | ⟨rfl, -⟩
        · exact old W h
        · refine ⟨r, k, c', (signAt_stable E ω g hc le_rfl).trans hc', ?_⟩
          dsimp only
          rw [← hd]; simp
      | same => exact old W hW
      | halt => exact old W hW
      | say => exact old W hW
      | «seal» => exact old W hW
      | _ =>
        rcases prefix_snoc hW with h | ⟨-, h⟩
        · exact old W h
        · cases h

/-- The input is of the kind that the node reads. -/
def Fit {S α : Type} : Plan κ S α → Input κ → Prop
  | .deal .., .dealt => True
  | .show .., .shown _ => True
  | .echo _, .echoed => True
  | .take _, .taken => True
  | .list .., .listed _ => True
  | .coin .., .coin _ => True
  | .sealed .., .sealed _ => True
  | _, _ => False
/-- **Each input of a signing process's view is of the kind that its node read**, in every reached state. -/
theorem Reached.fits {s : State p L} (h : Reached H E sl ω s) :
    ∀ (n : ℕ) x, s.batches[n]? = some x → ∀ W i, W ++ [i] <+: x.view → Fit (x.signAt E ω W) i := by
  induction h with
  | refl => intro n x hx; simp [State.empty] at hx
  | @tail s s' hs hn ih =>
    obtain ⟨mv, rp, hn⟩ := hn
    have hm := Leaves.of_possible (P := fun y : mv.Reply × State p L => BatchMoved E ω s y.2)
      (answer_moved (Q := Empty) (R := fun _ => Unit) H E sl ω (fun _ _ _ _ v => v) mv s) hn
    have core := GyreHelped.Engine.Reached.core hs
    intro n x' hx'
    rcases hm n x' hx' with h | (h | ⟨x, hx, hno, hv⟩) | ⟨x, j, mk, said, said', hx, hst⟩
    · exact ih n x' h
    · intro W i hW; rw [h] at hW; simp at hW
    · obtain ⟨j, -, -, -, -, h0, -⟩ := (core.batch n x hx).own
      intro W i hW; rw [hv, (h0 hno).1] at hW; simp at hW
    · have hc := (core.batch n x hx).counted
      obtain ⟨g, hn'⟩ := hst.grows
      have st : ∀ W i, W <+: x.view → Fit (x.signAt E ω W) i → Fit (x'.signAt E ω W) i := by
        intro W i hW hf
        obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn'
        rwa [signAt_stable E ω g hc (takesIn_mono hW)]
      have old : ∀ W i, W ++ [i] <+: x.view → Fit (x'.signAt E ω W) i := fun W i hW =>
        st W i ((List.prefix_append _ _).trans hW) (ih n x hx W i hW)
      intro W i hW
      cases hst with
      | same => exact old W i hW
      | halt => exact old W i hW
      | say => exact old W i hW
      | «seal» => exact old W i hW
      | _ =>
        rcases prefix_snoc hW with h | ⟨rfl, rfl⟩
        · exact old W i h
        · refine st _ _ List.prefix_rfl ?_
          simp only [*]
          trivial
end Moves
end GyreHelped.Engine.SignLift
