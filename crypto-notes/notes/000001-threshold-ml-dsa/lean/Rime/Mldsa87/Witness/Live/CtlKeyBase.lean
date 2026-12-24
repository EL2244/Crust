import Rime.Mldsa87.Witness.Live.CtlKeySpec
import Rime.Mldsa87.Witness.Live.KeyRun
noncomputable section
namespace Rime.Mldsa87.Live.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live
variable {G : Setting} {T : Signer G}
theorem loadOff_none : @loadOff G T none = load := by funext P i x; simp only [loadOff, load, reduceCtorEq, false_or]
theorem checkOff_none : @checkOff G T none = check := by funext p r; simp only [checkOff, check, reduceCtorEq, false_or]
theorem unboxOff_none : @unboxOff G T none = unbox := by funext s g i b; simp only [unboxOff, unbox, reduceCtorEq, false_or]
theorem stepOff_none (p : Description G) (seed i a r) : stepOff (T := T) none p seed i a r = Run.step p seed i a r := by
  cases a <;> cases r <;> simp only [stepOff, Run.step, reduceCtorEq, false_or, loadOff_none, unboxOff_none]
  rfl
theorem equal : Equal := by
  intro G T; funext x s
  cases x with
  | name p => simp only [answerOff, answer, reduceCtorEq, false_or]
  | step m r => simp only [answerOff, answer, stepOff_none]; rfl
  | recover i r => simp only [answerOff, answer, recoverOff, recover, checkOff_none, loadOff_none, unboxOff_none]; rfl
  | _ => rfl
theorem table_eq (g : Table T) : (fun | .inl _ => () | .inr z => g z : (z : Empty ⊕ Ora T) → Two Nothing Ora.Ans z) = onGame g := by
  funext z; cases z <;> rfl
theorem Reach.goes {g : Table T} {l s l' s'} (h : Reach g l s) (h' : Goes g answer s l' s') : Reach g (l ++ l') s' := by
  induction h' generalizing l with
  | nil s => rwa [List.append_nil]
  | cons e _ ih => simpa using ih (h.next e)

attribute [local irreducible] Sure
theorem sure_tries (key sid) (C : PieceSet G) (l) : Sure (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact .failure
  | cons r l ih => rw [pieceTries]; exact (Sure.H _).bind fun _ => (Sure.need _).bind fun _ => .ite (.pure _) ih
theorem sure_piece (s sid) (C : PieceSet G) : Sure (piece (T := T) s sid C) := (Sure.H _).bind fun _ => sure_tries ..
theorem sure_keyId (K sid) (i j : Party G) : Sure (keyId (T := T) K sid i j) := (Sure.H _).bind fun _ => .pure _
theorem sure_payload (rs) (i j : Party G) : Sure (dealSeeds (T := T) rs i j) := .mapM _ fun _ => .H _
theorem sure_view (V k) (e : Party G → Entry G) : Sure (view (T := T) V k e) :=
  (Sure.mapM _ fun j => .H (.entry (e j))).bind fun l => .H (.view V k l [])
theorem sure_hostSign (s c m r) : Sure (identitySign (T := T) s c m r) :=
  (Sure.H _).bind fun _ => (Sure.need _).bind fun _ => (Sure.test _).bind fun _ => .pure _
theorem sure_unbox (s gid i b) : Sure (unbox (T := T) s gid i b) :=
  (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.test _).bind fun _ => .pure _
theorem sure_load (P : Public G) (i x) : Sure (load (T := T) P i x) := by
  unfold load
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact sure_keyId .. | exact sure_piece ..
    | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | intro _
theorem sure_check (p : Description G) (r) : Sure (check (T := T) p r) := by
  unfold check
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | apply Sure.bind | apply Sure.all | intro _
theorem sure_recover (p : Description G) (s i r) : Sure (recover (T := T) p s i r) :=
  (sure_check ..).bind fun _ => (sure_unbox ..).bind fun _ => (sure_load ..).bind fun _ => .pure _
theorem sure_step (p : Description G) (s i a r) : Sure (Run.step (T := T) p s i a r) := by
  cases a <;> cases r <;> unfold Run.step <;>
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_keyId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view .. | exact sure_hostSign .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | apply Sure.map | intro _ | split
theorem sure_spill (i : Party G) (a r) : Sure (Run.spill (T := T) i a r) := by
  cases a <;> cases r <;> unfold Run.spill <;>
  repeat' first
    | exact Sure.H _ | exact Sure.pure _ | exact sure_view .. | apply Sure.bind | apply Sure.mapM | intro _
theorem sure_unboxed (p : Description G) (s i r) : Sure (unboxed (T := T) p s i r) := (sure_check ..).bind fun _ => sure_unbox ..
theorem val_spill (g : Table T) (i : Party G) (a r) : ∃ k x p, Live.val g (Run.spill (T := T) i a r) = some (.failed k x p) := by
  have v : ∀ V k (e : Party G → Entry G), ∃ x, Live.val g (view (T := T) V k e) = some x := fun V k e =>
    ⟨_, by rw [view, val_bind, val_mapM _ _ _ (fun j => g (.h (.entry (e j)))) fun _ _ => rfl]; rfl⟩
  cases a <;> cases r <;> unfold Run.spill <;> try exact ⟨_, _, _, rfl⟩
  · rename_i V _ _ e; obtain ⟨x, h⟩ := v V 2 fun j => .two (e j).1
    simp only [val_bind, h, Option.bind_some, val_mapM', val_H, mapM_some, val_pure]; exact ⟨_, _, _, rfl⟩
  · simp only [val_bind, Option.bind_some, val_mapM', val_H, mapM_some, val_pure]; exact ⟨_, _, _, rfl⟩
theorem noDraw_elim {α β : Type} {p : X T β} (h : NoDraw p) (f : α → β) (o : Option α) : NoDraw (o.elim p fun x => pure (f x)) := by
  cases o; exacts [h, trivial]

variable {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem reach_start : Reach (toyTable T sess fips) [] (st0 T) := Reach.start (y := (vk0 y, st0 T)) (table_eq _ ▸ first_mem .weak)
theorem reach_of {l s} (h : Goes (toyTable T sess fips) answer (st0 T) l s) : Reach (toyTable T sess fips) l s :=
  reach_start.goes h
theorem goes_step {l b k i a r m a'} (h : l[k]? = some (i, some a))
    (e : val (toyTable T sess fips) (a.step (p0 y) (toySeed y.n i) i r) = some (m, a')) :
    Goes (toyTable T sess fips) answer (st T l b) [⟨.step k r, some m⟩] (st T (l.set k (i, a')) b) :=
  goes_one (ev_step h e) (.nil _)
theorem holds_step (hs : ∀ x, sess x ∈ (T.law x).support) (rule : Rule) {l a k i x r m x'}
    (h : Goes (toyTable T sess fips) answer (st0 T) l (st T a [])) (hk : a[k]? = some (i, some x))
    (no : val (toyTable T sess fips) (x.step (p0 y) (toySeed y.n i) i r) = none)
    (yes : val (toyTable T sess fips) (stepOff (some rule) (p0 y) (toySeed y.n i) i x r) = some (m, x'))
    (b : Break (toyTable T sess fips) l (st T a []) (st T (a.set k (i, x')) []) rule (.step k r) (some m)) : Holds T rule := by
  refine ⟨_, toyTable_support T sess fips hs, l, _, .step k r, some m, _, reach_of h, fun o ho => ?_, ?_, b⟩
  · have : NoDraw (answer (.step k r) (st T a [])) := by
      simp only [answer, st, hk];
      exact noDraw_bind (by have := sure_step (T := T) (p0 y) (toySeed y.n i) i x r; rwa [Sure] at this) fun o =>
        noDraw_map _ (noDraw_elim (by have := sure_spill (T := T) i x r; rwa [Sure] at this) _ o)
    rw [fixed_of_noDraw _ this, ev_step hk no] at ho
    rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact val_spill ..
  · refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _)
    simp only [answerOff, st, hk, ev_map, ev_bind]; rw [Live.val] at yes; rw [yes]; rfl
theorem holds_recover (hs : ∀ x, sess x ∈ (T.law x).support) (rule : Rule) {l a i d x} (hi : Honest i)
    (h : Goes (toyTable T sess fips) answer (st0 T) l (st T a []))
    (no : val (toyTable T sess fips) (recover (p0 y) (toySeed y.n i) i d) = none)
    (yes : val (toyTable T sess fips) (recoverOff (some rule) (p0 y) (toySeed y.n i) i d) = some x)
    (b : Break (toyTable T sess fips) l (st T a []) (st T a [x]) rule (.recover i d) (true, [])) : Holds T rule := by
  refine ⟨_, toyTable_support T sess fips hs, l, _, .recover i d, (true, []), _, reach_of h, fun o ho => ?_, ?_, b⟩
  · have : NoDraw (answer (.recover i d) (st T a [])) := by
      simp only [answer, st, hi, if_true]
      exact noDraw_bind (by have := sure_recover (T := T) (p0 y) (toySeed y.n i) i d; rwa [Sure] at this) fun o =>
        noDraw_map _ (noDraw_elim (by have := sure_unboxed (T := T) (p0 y) (toySeed y.n i) i d; rwa [Sure] at this) _ o)
    rw [fixed_of_noDraw _ this] at ho
    rw [(PMF.mem_support_pure_iff _ _).1 ho]; rw [Live.val] at no
    simp only [Refused, answer, st, hi, if_true, ev_map, ev_bind, no]; rfl
  · refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _)
    simp only [answerOff, st, hi, if_true, ev_map, ev_bind]; rw [Live.val] at yes; rw [yes]; rfl
end Rime.Mldsa87.Live.Control
