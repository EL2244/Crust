import Rime.Estimates.Repair.Witness.Controls.CoinBase
import Rime.Estimates.Repair.Witness.Live.KeyRun
open Rime.Estimates.Repair.Live
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Live (Goes onGame Toy ev ev_bind ev_map ev_mem fixed_of_noDraw noDraw_bind noDraw_map mapM_some)
open Rime.Estimates.Live (honest vk0 mem_honest)
variable {G : Setting} {T : Signer G}
attribute [local irreducible] Sure
theorem sure_tries (key sid) (C : PieceSet G) (l) : Sure (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact .failure
  | cons r l ih => rw [pieceTries]; exact (Sure.H _).bind fun _ => (Sure.need _).bind fun _ => .ite (.pure _) ih
theorem sure_piece (s sid) (C : PieceSet G) : Sure (piece (T := T) s sid C) := (Sure.H _).bind fun _ => sure_tries ..
theorem sure_seedId (s sid) (C : PieceSet G) : Sure (seedId (T := T) s sid C) := (Sure.H _).map _
theorem sure_payload (rs) (i j : Party G) : Sure (dealSeeds (T := T) rs i j) := .mapM _ fun _ => .H _
theorem sure_view (V k) (e : Party G → Entry G) : Sure (view (T := T) V k e) :=
  (Sure.mapM _ fun j => .H (.entry (e j))).bind fun l => .H (.view V k l [])
theorem sure_hostSign (s c m r) : Sure (identitySign (T := T) s c m r) :=
  (Sure.H _).bind fun _ => (Sure.need _).bind fun _ => (Sure.test _).bind fun _ => .pure _
theorem sure_unbox (s gid i b) : Sure (unbox (T := T) s gid i b) :=
  (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.test _).bind fun _ => .pure _
theorem sure_noise (a : Held G) (x : T.P) (label : T.A x → Dig) (i : Party G) :
    Sure (OptionT.lift ((noise x label i).via (a.answer (T := T))) : Y T _) :=
  Sure.lift (noDraw_via _ (noDraw_answer a) (noDraw_noise x label i))
theorem sure_load (P : Public G) (i x) : Sure (load (T := T) P i x) := by
  unfold load
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact sure_seedId .. | exact sure_piece ..
    | exact sure_noise ..
    | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | intro _
theorem sure_check (p : Description G) (r) : Sure (check (T := T) p r) := by
  unfold check
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | apply Sure.bind | apply Sure.all | intro _
theorem sure_step (p : Description G) (s i a r) : Sure (Run.step (T := T) p s i a r) := by
  cases a <;> cases r <;> unfold Run.step <;>
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_seedId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view .. | exact sure_hostSign .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | apply Sure.map | intro _ | split
theorem sure_spill (i : Party G) (a r) : Sure (Run.spill (T := T) i a r) := by
  cases a <;> cases r <;> unfold Run.spill <;>
  repeat' first
    | exact Sure.H _ | exact Sure.pure _ | exact sure_view .. | apply Sure.bind | apply Sure.mapM | intro _
theorem val_spill (g : Table T) (i : Party G) (a r) : ∃ k x p, Live.val g (Run.spill (T := T) i a r) = some (.failed k x p) := by
  have v : ∀ V k (e : Party G → Entry G), ∃ x, Live.val g (view (T := T) V k e) = some x := fun V k e =>
    ⟨_, by rw [view, val_bind, val_mapM _ _ _ (fun j => g (.h (.entry (e j)))) fun _ _ => rfl]; rfl⟩
  cases a <;> cases r <;> unfold Run.spill <;> try exact ⟨_, _, _, rfl⟩
  · rename_i V _ _ e; obtain ⟨x, h⟩ := v V 2 fun j => .two (e j).1
    simp only [val_bind, h, Option.bind_some, val_mapM', val_H, mapM_some, val_pure]; exact ⟨_, _, _, rfl⟩
  · simp only [val_bind, Option.bind_some, val_mapM', val_H, mapM_some, val_pure]; exact ⟨_, _, _, rfl⟩
theorem noDraw_elim {α β : Type} {p : X T β} (h : NoDraw p) (f : α → β) (o : Option α) : NoDraw (o.elim p fun x => pure (f x)) := by
  cases o; exacts [h, trivial]
variable [M : Caps]
theorem answer_step {s : State T} {p m i a} (r) (hp : s.description = some p) (hm : s.runs[m]? = some (i, some a)) :
    answer (.step m r) s = (a.step p (s.seed i) i r).run >>= fun o =>
      (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$> o.elim (a.spill i r).run fun x => pure (some x.1) := by
  rw [answer.eq_def]; simp only [hp, hm]
theorem only_of {g : Table T} {s : State T} {x : Call T} {bad : x.Reply → Prop} (h : NoDraw (answer x s))
    (e : bad (ev g (answer x s)).1) : Only g s x bad := fun o ho => by
  rw [fixed_of_noDraw _ h] at ho
  rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact e
theorem refused_step (g : Table T) {s : State T} {p m i a r} (hp : s.description = some p) (hm : s.runs[m]? = some (i, some a))
    (no : Live.val g (a.step p (s.seed i) i r) = none) : ∀ o ∈ (fixed g (answer (.step m r) s)).support, Refused (.step m r) o.1 := by
  refine only_of (bad := Refused (.step m r)) ?_ ?_
  · rw [answer_step r hp hm]
    exact noDraw_bind (by have := sure_step (T := T) p (s.seed i) i a r; rwa [Sure] at this) fun o =>
      noDraw_map _ (noDraw_elim (by have := sure_spill (T := T) i a r; rwa [Sure] at this) _ o)
  · rw [Live.val] at no
    rw [answer_step r hp hm, ev_bind, no, ev_map]
    exact val_spill g i a r
theorem passes_step (g : Table T) {s : State T} {p m i a r x a'} (hp : s.description = some p) (hm : s.runs[m]? = some (i, some a))
    (yes : Live.val g (a.step p (s.seed i) i r) = some (x, a')) : ∃ s', (some x, s') ∈ (fixed g (answer (.step m r) s)).support := by
  refine ⟨{ s with runs := s.runs.set m (i, a') }, Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem g _)⟩
  rw [Live.val] at yes
  rw [answer_step r hp hm, ev_bind, yes, ev_map]; rfl
variable {y : Toy} {T : Signer y.G} {cd : Dig → Party y.G → Key → Coin} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem reach_of {l s} (h : Goes (coinTable T cd sess fips) answer (st0 T) l s) : Reach (coinTable T cd sess fips) l s :=
  (Reach.start (y := (vk0 y, st0 T)) (table_eq _ ▸ first_mem .weak)).goes h
omit M in
theorem stage_get (a : Party y.G → Option (Run y.G)) {i} (h : Honest i) : (stage a)[(honest y).idxOf i]? = some (i, a i) := by
  rw [stage, List.getElem?_map, List.getElem?_idxOf (mem_honest.2 h)]; rfl
end Rime.Estimates.Repair.Control
