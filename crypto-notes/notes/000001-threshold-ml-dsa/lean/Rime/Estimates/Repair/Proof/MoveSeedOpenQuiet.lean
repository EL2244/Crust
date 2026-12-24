import Rime.Estimates.Repair.Proof.MoveSeedOpenCalm
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Low priv answer₁ base)
variable {G : Setting} {T : Signer G} {α β ι : Type}
abbrev Any {Z : Type} : Z → Prop := fun _ => True
theorem anyF : ∀ z : Ora T, Free z → Any z := fun _ _ => trivial
theorem anyN : ∀ z : Ora T, NoMend z → Any z := fun _ _ => trivial

theorem y_seatKem (k : Key) (gid : Dig) (q : Party G) : CalmY False Any (repairKem (T := T) k gid q) := y_map _ (y_H _ trivial)
theorem y_give (k : Key) (gid : Dig) (q : Party G) (a : Held G) (ek : G.W.kem.EK) :
    CalmY False Any (Repair.give (T := T) k gid q a ek) := by
  unfold Repair.give
  repeat' first
    | with_reducible first
      | exact y_stream anyF ..
      | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
      | exact y_H _ trivial | apply y_lift | apply calm_map
    | intro _ | dsimp only | split
theorem y_rebox (k : Key) (gid : Dig) (q : Party G) (P : Public G) (x : List Key) : CalmY False Any (rebox (T := T) k gid q P x) := by
  unfold rebox
  repeat' first
    | with_reducible first
      | exact y_unbox anyN .. | exact y_load anyF ..
      | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
      | exact y_H _ trivial | apply y_lift | apply calm_map
    | intro _ | dsimp only | split
theorem y_reopen (p : Description G) (k : Key) (q : Party G) (r : RecoveryData G) (b : Box) : CalmY False Any (reopen (T := T) p k q r b) :=
  y_bind (y_check anyF ..) fun _ => y_bind (y_test _) fun _ => y_bind (y_unbox anyN ..) fun _ => y_pure _
theorem y_work (k : Key) (gid : Dig) (x : Work G) : CalmY False Any (x.answer (T := T) k gid) := by
  cases x
  exacts [y_H _ trivial, y_bind (y_H _ trivial) fun _ => y_bind (y_H _ trivial) fun _ => y_pure _,
    y_bind (y_H _ trivial) fun _ => y_bind (y_H _ trivial) fun _ => y_bind (y_test _) fun _ => y_pure _]
theorem y_bare (k : Key) (x : Bare) : CalmY False Any (x.answer (T := T) k) := by cases x <;> exact y_H _ trivial
def Mute : Call T → Prop | .start _ | .request .. => False | _ => True
theorem calm_answer [Caps] (x : Call T) (s : State T) (h : Mute x) : Calm False Any (answer x s) := by
  cases x with
  | start | request => exact h.elim
  | ora z => exact calm_map _ (calm_call trivial)
  | name p => trivial
  | step m r =>
    dsimp only [answer]; split
    exacts [calm_bind (y_step anyN ..) fun _ => calm_map _ (calm_elim (y_spill anyF ..) fun _ => trivial), trivial]
  | recover i r =>
    dsimp only [answer]; split
    exacts [calm_ite (calm_bind (y_recover anyN ..) fun _ => calm_map _ (calm_elim (y_unboxed anyN ..) fun _ => trivial)) trivial, trivial]
  | away i x => exact calm_ite (calm_map _ (y_away anyN ..)) trivial
  | give n q ek =>
    dsimp only [answer]; split
    · split
      exacts [calm_map _ (y_give ..), trivial]
    · trivial
  | other h w x => exact calm_ite (calm_map _ (y_bind (y_gid anyF w) fun _ => y_work ..)) trivial
  | bare k x => exact calm_map _ (calm_ite (y_bare ..) trivial)
  | publish | take | reload =>
    refine calm_map _ (?_ : CalmY False Any _)
    repeat' first
      | with_reducible first
        | exact y_check anyF .. | exact y_seatKem .. | exact y_offered anyF .. | exact y_tested anyF .. | exact y_reopen ..
        | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
        | exact y_H _ trivial | apply y_lift | apply calm_map
      | ((with_reducible change Calm _ _ (OptionT.run _)); first | exact y_rebox .. | exact y_load anyF ..)
      | intro _ | dsimp only | split

def Quiet : Still.Call T ⊕ Spot G → Prop | .inl (.start _) | .inl (.request ..) => False | _ => True
theorem calm_still (x : Still.Call T) (u : Still.State T) (h : Quiet (.inl x)) : Calm False Any (Still.answer x u) := by
  cases x with
  | start | request => exact h.elim
  | ora z => exact calm_map _ (calm_call trivial)
  | name | spare => trivial
  | step m r =>
    dsimp only [Still.answer]; split
    exacts [calm_bind (y_step anyN ..) fun _ => calm_map _ (calm_elim (y_spill anyF ..) fun _ => trivial), trivial]
  | recover i r =>
    dsimp only [Still.answer]; split
    exacts [calm_ite (calm_bind (y_recover anyN ..) fun _ => calm_map _ (calm_elim (y_unboxed anyN ..) fun _ => trivial)) trivial, trivial]
  | away i x => exact calm_ite (calm_map _ (y_away anyN ..)) trivial
  | adopt r q l =>
    dsimp only [Still.answer]; split
    · refine calm_ite (calm_bind (y_check anyF ..) fun o => ?_) trivial
      split
      exacts [calm_map _ (calm_install anyF ..), trivial]
    · trivial
theorem calm_priv (i : Party G) (z : Ora T) : Calm False Any (priv i z) := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> exact calm_call trivial
theorem calm_open (x : Still.Call T) (u : Still.State T) (h : Quiet (.inl x)) : Calm False Any (openHost x u) := by
  by_cases e : ∃ n o q, x = .spare n o q
  · obtain ⟨n, o, q, rfl⟩ := e; trivial
  rw [openHost_other fun n o q e' => e ⟨n, o, q, e'⟩]
  refine calm_via (calm_still x u h) fun z _ => ?_
  split_ifs
  exacts [calm_call trivial, calm_priv ..]
theorem calm_down (y : Still.Call T ⊕ Spot G) (u : Still.State T) (h : Quiet y) : Calm False Any (down y u) := by
  cases y with
  | inl x => exact calm_via (calm_open x u h) fun _ _ => calm_call trivial
  | inr z => exact ⟨trivial, fun _ => trivial⟩

theorem calm_below {x : Still.Call T} (h : Quiet (.inl x)) : Calm False Quiet (below x : Mid T _) := calm_call h
theorem calm_side (z : Spot G) : Calm False Quiet (side z : Mid T _) := calm_call trivial
theorem calm_hash (x : Point G) : Calm False Quiet (hash x : Mid T _) := calm_call trivial
theorem calm_text (h : Home G) {p : Y T α} (c : CalmY False Any p) : Calm False Quiet (text h p) :=
  calm_via c fun z _ => by rcases z with x | _ | _ | _ <;> (try cases x) <;> exact calm_call trivial
variable (lv : ℕ) (s : Over G)
theorem calm_checked (r : RecoveryData G) (no : β) {f : Dig → Over G → Mid T (β × Over G)} (h : ∀ gid s, Calm False Quiet (f gid s)) :
    Calm False Quiet (checked lv s r no f) := by
  unfold checked
  repeat' first
    | with_reducible first
      | exact h .. | exact calm_text _ (y_check anyF ..)
      | exact calm_pure _ | exact calm_side _ | apply calm_bind | apply calm_map | apply calm_ite | apply calm_elim | apply calm_mapM
    | ((with_reducible refine calm_below ?_); exact trivial)
    | intro _ | dsimp only | split
theorem calm_shut (k : ℕ) (gid : Dig) (j : ℕ) (x : Bytes) : Calm False Quiet (shut (T := T) lv s k gid j x) :=
  calm_bind (calm_side _) fun _ => calm_bind (calm_side _) fun _ => trivial
theorem calm_unshut (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (x : Bytes) : Calm False Quiet (unshut (T := T) lv s k gid j b x) :=
  calm_ite trivial (calm_bind (calm_side _) fun _ => calm_ite trivial (calm_map _ (calm_side _)))
theorem calm_cover (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : Calm False Quiet (cover' (T := T) lv s k gid q n) := by
  unfold cover'
  repeat' first
    | with_reducible first
      | exact calm_shut ..
      | exact calm_pure _ | exact calm_side _ | apply calm_bind | apply calm_map | apply calm_ite | apply calm_elim | apply calm_mapM
    | ((with_reducible refine calm_below ?_); exact trivial)
    | intro _ | dsimp only | split
theorem calm_labour (h : Home G) (gid : Dig) (x : Work G) : Calm False Quiet (labour (T := T) lv s h gid x) := by
  cases x
  exacts [calm_map _ (calm_side _), calm_map _ (calm_shut ..), calm_map _ (calm_unshut ..)]
theorem calm_streamOf (o : Sent G) (j : Party G) : Calm False Quiet (streamOf (T := T) lv o j) := by
  unfold streamOf
  repeat' first
    | with_reducible first
      | exact calm_hash _
      | exact calm_pure _ | exact calm_side _ | apply calm_bind | apply calm_map | apply calm_ite | apply calm_elim | apply calm_mapM
    | ((with_reducible refine calm_below ?_); exact trivial)
    | intro _ | dsimp only | split
theorem calm_plain (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Calm False Quiet (plain (T := T) key gid j q ct) :=
  calm_map _ (calm_text _ (y_stream anyF ..))
theorem calm_give (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    Calm False Quiet (Moves.give (T := T) lv s n h gid i q ek m k) := by
  unfold Moves.give
  repeat' first
    | with_reducible first
      | exact calm_streamOf .. | exact calm_plain ..
      | exact calm_pure _ | exact calm_side _ | apply calm_bind | apply calm_map | apply calm_ite | apply calm_elim | apply calm_mapM
    | ((with_reducible refine calm_below ?_); exact trivial)
    | intro _ | dsimp only | split
theorem calm_offers (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    Calm False Quiet (offers (T := T) lv s k gid q dk b) := by
  unfold offers
  repeat' first
    | with_reducible first
      | exact calm_streamOf .. | exact calm_plain ..
      | exact calm_pure _ | exact calm_side _ | apply calm_bind | apply calm_map | apply calm_ite | apply calm_elim | apply calm_mapM
    | ((with_reducible refine calm_below ?_); exact trivial)
    | intro _ | dsimp only | split
theorem calm_act [Caps] (x : Call T) (h : Mute x) : Calm False Quiet (act lv x s) := by
  cases x with
  | start | request => exact h.elim
  | _ =>
    dsimp only [act, pairOf]
    repeat' first
      | with_reducible first
        | exact calm_give .. | exact calm_offers .. | exact calm_cover .. | exact calm_unshut .. | exact calm_labour .. | exact calm_text _ (y_gid anyF _) | exact calm_text _ (y_bare ..)
        | exact calm_pure _ | exact calm_side _ | apply calm_bind | apply calm_map | apply calm_ite | apply calm_elim | apply calm_mapM | apply calm_checked
      | ((with_reducible refine calm_below ?_); exact trivial)
      | intro _ | dsimp only | split
end Rime.Estimates.Repair.Moves.Seed.Open
