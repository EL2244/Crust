import Rime.Estimates.Proof.KeyGeneration.NameTool
import Rime.Estimates.Repair.Proof.MoveSeedParMove
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β γ δ ι : Type} {k : Key}

def ParF (k : Key) (F : α → β) (p : Y T α) (q : Y T β) : Prop := q.run = Option.map F <$> p.run.via (put k)
theorem parF_pure (F : α → β) (a : α) : ParF (T := T) k F (pure a) (pure (F a)) := rfl
theorem parF_failure (F : α → β) : ParF (T := T) k F (failure : Y T α) failure := rfl
theorem parF_bind {p q : Y T α} {F : β → γ} {f : α → Y T β} {g : α → Y T γ} (h : Par k p q)
    (h' : ∀ a, ParF k F (f a) (g a)) : ParF k F (p >>= f) (q >>= g) := by
  show q.run >>= _ = Option.map F <$> (p.run >>= _).via (put k)
  rw [Hop.via_bind, _root_.map_bind, ← h]
  exact congrArg _ (funext fun | some a => h' a | none => rfl)
theorem parF_lift {p q : Y T α} {F : β → γ} {f : Option α → β} {f' : Option α → γ} (h : Par k p q) (e : ∀ o, f' o = F (f o)) :
    ParF k F (OptionT.lift (f <$> p.run)) (OptionT.lift (f' <$> q.run)) := by
  show (f' <$> q.run >>= fun a => pure (some a)) = Option.map F <$> ((f <$> p.run >>= fun a => pure (some a)).via (put k))
  rw [Hop.via_bind, Hop.via_map, h]
  simp only [bind_map_left, _root_.map_bind, Hop.via_pure, map_pure, Option.map_some, e]
theorem parF_ite {p p' : Y T α} {q q' : Y T β} {F : α → β} {b : Prop} {d : Decidable b} (h : ParF k F p q) (h' : ParF k F p' q') :
    ParF k F (@ite _ b d p p') (@ite _ b d q q') := by split_ifs <;> assumption
theorem parF_run {p : Y T α} {q : Y T β} {F : α → β} (h : ParF k F p q) {f : Option α → γ} {f' : Option β → δ} {F' : γ → δ}
    (e : ∀ o, f' (o.map F) = F' (f o)) : f' <$> q.run = F' <$> (f <$> p.run).via (put k) := by
  rw [h, Hop.via_map, Functor.map_map, Functor.map_map]; exact congrArg (· <$> _) (funext e)
theorem put_held (a : Held G) (x : Ask G T.P) : (a.answer x).via (put k) = a.answer x := by cases x <;> rfl
theorem put_ite {c : Prop} {d : Decidable c} {p p' : X T α} {q q' : X T γ} {F : α → γ}
    (h : q = F <$> p.via (put k)) (h' : q' = F <$> p'.via (put k)) : @ite _ c d q q' = F <$> (@ite _ c d p p').via (put k) := by
  split_ifs <;> assumption
theorem put_map' {p q : X T α} (h : p.via (put k) = q) {f : α → γ} {f' : α → δ} {F : δ → γ}
    (e : ∀ a, f a = F (f' a)) : f <$> q = F <$> (f' <$> p).via (put k) := by
  rw [Hop.via_map, Functor.map_map, h]; exact congrArg (· <$> q) (funext e)
theorem put_map {p q : Y T α} (h : Par k p q) {f : Option α → γ} {f' : Option α → δ} {F : δ → γ}
    (e : ∀ a, f a = F (f' a)) : f <$> q.run = F <$> (f' <$> p.run).via (put k) := put_map' h e

variable [M : Caps]
def homeOf (s : State T) : Call T → Home G
  | .start i | .recover i _ | .away i _ => .inl i | .step m _ => .inl ((s.runs[m]?.map (·.1)).getD G.W.h)
  | .publish k .. | .take k .. | .reload k .. | .bare k _ => .inr k
  | .give n .. => (s.homes[n]?).getD (.inl G.W.h) | .other h .. => h
  | _ => .inl G.W.h
def seat (g : Home G → Key) (s : State T) : State T := { s with seed := fun i => g (.inl i), more := fun k => g (.inr k) }
abbrev zero : Home G → Key := fun _ => 0
theorem answer_put (g : Home G → Key) (x : Call T) (s : State T) (o : ¬ x.isOra) :
    answer x (seat g s) =
      (fun r => (r.1, seat g r.2)) <$> (answer x (seat zero s)).via (put (g (homeOf s x))) := by
  cases x with
  | ora => exact (o rfl).elim
  | name p =>
    refine congrArg (fun s => (pure ((), s) : X T (Unit × State T))) ?_
    show _ = seat g (ite _ _ _)
    rw [apply_ite (seat g)]; rfl
  | start i =>
    rcases hp : s.description with _ | p
    all_goals dsimp only [answer, seat, homeOf]; rw [hp]; dsimp only
    · rfl
    · exact put_ite (put_map (par_start ..) fun _ => rfl) rfl
  | step m r =>
    rcases hp : s.description with _ | p
    · dsimp only [answer, seat]; rw [hp]; rfl
    rcases e : s.runs[m]? with _ | ⟨i, _ | a⟩
    all_goals dsimp only [answer, seat, homeOf]; rw [hp, e]; dsimp only
    exacts [rfl, rfl, put_then (par_inst ..) (fun | none => par_spill .. | some _ => rfl) fun _ _ => rfl]
  | recover i r =>
    rcases hp : s.description with _ | p
    all_goals dsimp only [answer, seat, homeOf]; rw [hp]; dsimp only
    · rfl
    · exact put_ite (put_then (par_recover ..) (fun | none => par_opened .. | some _ => rfl) fun _ _ => rfl) rfl
  | request n l x =>
    rcases e : s.signers[n]? with _ | ⟨g', a⟩
    all_goals dsimp only [answer, seat]; rw [e]; dsimp only
    · rfl
    · exact put_map' (by rw [Keygen.via_via]; simp only [put_held]) fun _ => rfl
  | away i x => exact put_ite (put_map (par_away ..) fun _ => rfl) rfl
  | publish k r q =>
    refine parF_run (F := fun r : G.W.kem.EK × State T => (r.1, seat g r.2)) ?_ fun o => by cases o <;> rfl
    repeat' first
      | with_reducible first
        | exact par_check .. | exact par_seatKem .. | exact par_offered .. | exact par_tested .. | exact par_reopen ..
        | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _
        | apply parF_bind | apply parF_ite
      | exact parF_failure _
      | exact parF_pure _ _
      | (apply parF_lift; first | exact par_rebox .. | exact par_load ..; intro _; rfl)
      | intro _ | dsimp only [seat, zero, homeOf] | split
  | give n q ek =>
    rcases e : s.signers[n]? with _ | ⟨g', a⟩ <;> rcases e' : s.homes[n]? with _ | h
    all_goals dsimp only [answer, seat, homeOf]; rw [e, e']; dsimp only
    · rfl
    · rfl
    · rfl
    rcases e'' : (if Honest q then (addGift s.gifts (h, g'.gid, a.i, q, ek)).filter (fun _ => decide ((g'.gid, q, ek) ∈ s.shown))
      else s.gifts) with _ | l
    · rfl
    · cases h <;> exact put_map (par_give ..) fun _ => rfl
  | take k r q l =>
    refine parF_run (F := fun r : _ × State T => (r.1, seat g r.2)) ?_ fun o => by cases o <;> rfl
    repeat' first
      | with_reducible first
        | exact par_check .. | exact par_seatKem .. | exact par_offered .. | exact par_tested .. | exact par_reopen ..
        | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _
        | apply parF_bind | apply parF_ite
      | exact parF_failure _
      | exact parF_pure _ _
      | (apply parF_lift; first | exact par_rebox .. | exact par_load ..; intro _; rfl)
      | intro _ | dsimp only [seat, zero, homeOf] | split
  | reload k r q b =>
    refine parF_run (F := fun r : _ × State T => (r.1, seat g r.2)) ?_ fun o => by cases o <;> rfl
    repeat' first
      | with_reducible first
        | exact par_check .. | exact par_seatKem .. | exact par_offered .. | exact par_tested .. | exact par_reopen ..
        | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _
        | apply parF_bind | apply parF_ite
      | exact parF_failure _
      | exact parF_pure _ _
      | (apply parF_lift; first | exact par_rebox .. | exact par_load ..; intro _; rfl)
      | intro _ | dsimp only [seat, zero, homeOf] | split
  | other h w x =>
    cases h
    all_goals exact put_ite (put_map (par_bind (par_abroad w) fun gid => par_work gid x) fun _ => rfl) rfl
  | bare k x =>
    dsimp only [answer, seat, homeOf]
    split_ifs
    · exact put_map (par_bare x) fun _ => rfl
    · rfl
end Rime.Estimates.Repair.Moves.Seed
