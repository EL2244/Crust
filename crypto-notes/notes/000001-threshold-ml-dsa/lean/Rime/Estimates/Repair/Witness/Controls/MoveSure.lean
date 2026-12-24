import Rime.Estimates.Repair.Witness.Controls.Spec
import Rime.Estimates.Repair.Witness.Live.KeyRun
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (Goes onGame ev ev_bind ev_map ev_mem fixed_of_noDraw noDraw_bind noDraw_map Toy)
open Rime.Estimates.Repair.Live (val Sure noDraw_answer)
open Rime.Estimates.Live (noDraw_noise noDraw_via)
variable {G : Setting} {T : Signer G}
theorem noDraw_run {α : Type} {p : Y T α} (h : Sure p) : NoDraw p.run := h
attribute [local irreducible] Sure
theorem sure_tries' (key sid) (C : PieceSet G) (l) : Sure (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact .failure
  | cons r l ih => rw [pieceTries]; exact (Live.Sure.H _).bind fun _ => (Live.Sure.need _).bind fun _ => .ite (.pure _) ih
theorem sure_piece' (s sid) (C : PieceSet G) : Sure (piece (T := T) s sid C) := (Live.Sure.H _).bind fun _ => sure_tries' ..
theorem sure_seedId' (s sid) (C : PieceSet G) : Sure (seedId (T := T) s sid C) := (Live.Sure.H _).map _
theorem sure_noise' (a : Held G) (x : T.P) (label : T.A x → Dig) (i : Party G) :
    Sure (OptionT.lift ((noise x label i).via (a.answer (T := T))) : Y T _) :=
  Live.Sure.lift (noDraw_via _ (noDraw_answer a) (noDraw_noise x label i))
theorem sure_load' (P : Public G) (i x) : Sure (load (T := T) P i x) := by
  unfold load
  apply Live.Sure.bind
  · exact Live.Sure.all _ fun C => (sure_seedId' ..).bind fun _ => Live.Sure.test _
  intro _
  apply Live.Sure.bind
  · exact Live.Sure.mapM _ fun j => Live.Sure.H _
  intro k
  apply Live.Sure.bind (Live.Sure.expand _)
  intro A
  apply Live.Sure.bind
  · exact Live.Sure.mapM _ fun C => sure_piece' ..
  intro E
  dsimp only
  apply Live.Sure.bind (Live.Sure.test _)
  intro _
  apply Live.Sure.bind (Live.Sure.test _)
  intro _
  apply Live.Sure.bind (sure_noise' ..)
  intro _
  exact (Live.Sure.test _).bind fun _ => Live.Sure.pure _
theorem sure_check' (p : Description G) (r : RecoveryData G) : Sure (check (T := T) p r) := by
  unfold check
  exact (Live.Sure.test _).bind fun _ => (Live.Sure.H _).bind fun _ => (Live.Sure.H _).bind fun _ => (Live.Sure.H _).bind fun _ =>
    (Live.Sure.all _ fun _ => (Live.Sure.H _).bind fun _ => Live.Sure.test _).bind fun _ => (Live.Sure.expand _).bind fun _ => Live.Sure.pure _
theorem sure_unbox' (s gid i b) : Sure (unbox (T := T) s gid i b) :=
  (Live.Sure.H _).bind fun _ => (Live.Sure.H _).bind fun _ => (Live.Sure.test _).bind fun _ => .pure _
theorem sure_seatKem' (s gid q) : Sure (repairKem (T := T) s gid q) := (Live.Sure.H _).map _
theorem sure_rebox' (s gid q P x) : Sure (rebox (T := T) s gid q P x) := by
  unfold rebox
  apply Live.Sure.bind (Live.Sure.H _); intro _
  apply Live.Sure.bind (Live.Sure.H _); intro _
  dsimp only
  apply Live.Sure.bind (sure_unbox' ..); intro _
  apply Live.Sure.bind (Live.Sure.discard (sure_load' ..)); intro _
  exact (Live.Sure.test _).bind fun _ => Live.Sure.pure _
theorem sure_offered' (gid q dk) (l : List (Party G × Parcel G)) : Sure (offered (T := T) gid q dk l) := by
  unfold offered stream
  apply Live.Sure.map; apply Live.Sure.mapM; intro b
  apply Live.Sure.bind
  · apply Live.Sure.bind (Live.Sure.H _); intro _; exact Live.Sure.H _
  intro _; exact Live.Sure.pure _
theorem sure_tested' (P : Public G) (l : List (PieceSet G × Key)) : Sure (tested (T := T) P l) := by
  unfold tested
  exact Live.Sure.mapM _ fun x => (sure_seedId' ..).bind fun _ => Live.Sure.pure _
variable [M : Caps]
theorem noDraw_publish (k r q) (s : State T) : NoDraw (answer (.publish k r q) s) := by
  rw [answer.eq_def]; dsimp only
  apply noDraw_map; apply noDraw_run
  apply Live.Sure.bind (Live.Sure.need _); intro _
  apply Live.Sure.bind (Live.Sure.test _); intro _
  apply Live.Sure.bind (sure_check' ..); intro _
  apply Live.Sure.bind (Live.Sure.need _); intro _
  exact (sure_seatKem' ..).bind fun _ => Live.Sure.pure _
theorem noDraw_give (n q ek) (s : State T) : NoDraw (answer (.give n q ek) s) := by
  rw [answer.eq_def]; dsimp only
  split
  · split
    · apply noDraw_map; apply noDraw_run
      unfold give stream
      apply Live.Sure.bind (Live.Sure.test _); intro _
      apply Live.Sure.bind (Live.Sure.H _); intro _
      dsimp only
      apply Live.Sure.bind
      · apply Live.Sure.bind (Live.Sure.H _); intro _; exact Live.Sure.H _
      intro _
      exact (Live.Sure.test _).bind fun _ => Live.Sure.pure _
    · trivial
  · trivial
theorem noDraw_take (k r q l) (s : State T) : NoDraw (answer (.take k r q l) s) := by
  rw [answer.eq_def]; dsimp only
  apply noDraw_map; apply noDraw_run
  apply Live.Sure.bind (Live.Sure.need _); intro _
  apply Live.Sure.bind (Live.Sure.test _); intro _
  apply Live.Sure.bind (sure_check' ..); intro _
  apply Live.Sure.bind (Live.Sure.test _); intro _
  apply Live.Sure.bind (Live.Sure.need _); intro _
  apply Live.Sure.bind (sure_seatKem' ..); intro _
  apply Live.Sure.bind (sure_offered' ..); intro _
  apply Live.Sure.bind (sure_tested' ..); intro _
  split
  · exact Live.Sure.lift (noDraw_map _ (noDraw_run (sure_rebox' ..)))
  · exact Live.Sure.pure _
theorem noDraw_reload (k r q b) (s : State T) : NoDraw (answer (.reload k r q b) s) := by
  rw [answer.eq_def]; dsimp only
  apply noDraw_map; apply noDraw_run
  apply Live.Sure.bind (Live.Sure.need _); intro _
  apply Live.Sure.bind (Live.Sure.test _); intro _
  apply Live.Sure.bind
  · unfold reopen
    exact (sure_check' ..).bind fun _ => (Live.Sure.test _).bind fun _ => (sure_unbox' ..).bind fun _ => Live.Sure.pure _
  intro _
  exact Live.Sure.lift (noDraw_map _ (noDraw_run (sure_load' ..)))
theorem onlyOf' (g : Table T) (s : State T) (x : Call T) (hx : NoDraw (answer x s)) (bad : x.Reply → Prop)
    (h : bad (ev g (answer x s)).1) : Only g s x bad := by
  intro o ho; rw [fixed_of_noDraw g hx] at ho; rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact h
theorem getsOf' (g : Table T) (s : State T) (x : Call T) (ok : x.Reply → Prop) (h : ok (ev g (answer x s)).1) : Gets g s x ok :=
  ⟨_, ev_mem g _, h⟩
theorem reach_goes' {g : Table T} {l s l' s'} (h : Reach g l s) (h' : Goes g answer s l' s') : Reach g (l ++ l') s' := by
  induction h' generalizing l with
  | nil s => rwa [List.append_nil]
  | cons e _ ih => simpa using ih (h.next e)
omit M in
theorem table_eq' (g : Table T) : (fun | .inl _ => () | .inr z => g z : (z : Empty ⊕ Ora T) → Two Nothing Ora.Ans z) = onGame g := by
  funext z; cases z <;> rfl
theorem reach_key {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out} (hy : y.Fit)
    (hr : ∀ i, Honest i → Live.Ready T sess i) :
    Reach (Live.toyTable T sess fips) (Live.keyPlay T) (Live.keyState T) := by
  have := (Reach.start (g := Live.toyTable T sess fips) (y := (Live.vk0 y, Live.st0 T))
    (table_eq' _ ▸ Live.first_mem .weak))
  simpa using reach_goes' this (Live.goes_key hy hr)
end Rime.Estimates.Repair.Control
