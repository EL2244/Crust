import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.KeyGeneration.NameTool
import Rime.Estimates.Repair.Proof.KeyGeneration.Up
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type}
abbrev NoStar (x : Op T) : Prop := ∀ ms, x ≠ .star ms
def Calm (p : W T α) : Prop := Asks NoStar p.run
theorem calm_pure (a : α) : Calm (pure a : W T α) := trivial
theorem calm_bind {p : W T α} {f : α → W T β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  asks_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem calm_map {p : W T α} (f : α → β) (h : Calm p) : Calm (f <$> p) := calm_bind h fun _ => trivial
theorem calm_ite {p p' : W T α} {b : Prop} {d : Decidable b} (h : Calm p) (h' : Calm p') : Calm (@ite _ b d p p') := by
  split_ifs <;> assumption
theorem calm_mapM {l : List ι} {f : ι → W T α} (h : ∀ i, Calm (f i)) : Calm (l.mapM f) := by
  induction l with
  | nil => exact calm_pure _
  | cons i l ih => rw [List.mapM_cons]; exact calm_bind (h i) fun _ => calm_bind ih fun _ => calm_pure _
theorem asks_map {p : Mid T α} (f : α → β) (h : Asks NoStar p) : Asks NoStar (f <$> p) := asks_bind h fun _ => trivial
theorem calm_call {x : Op T} (h : NoStar x) : Asks NoStar (call x : Mid T _) := ⟨h, fun _ => trivial⟩
theorem calm_pub (z : Ora T) : Asks NoStar (pub z) := calm_call nofun
theorem calm_text (i : Party G) (m : ℕ) (p : Y T α) : Calm (text i m p) := asks_via (fun z => by
  unfold route; split <;> first | exact calm_pub _ | (refine asks_map _ (calm_call ?_); nofun)) _
theorem calm_quit : Calm (quit : W T α) := asks_map _ (calm_call nofun)
theorem calm_keep (p : Prop) : Calm (keep (T := T) p) := calm_ite (calm_pure _) calm_quit
variable {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
def Idle (s : Up T) : Prop := s.mine = none ∧ s.run = none
theorem calm_start (b : Bool) : Calm (start (T := T) C' p i m b) := by
  unfold start restOf
  repeat' first
    | with_reducible first
      | exact calm_text .. | exact calm_pure _ | apply calm_bind | apply calm_ite | apply calm_mapM
    | intro _ | exact calm_call nofun
def Gives (P : α → Prop) (p : W T α) : Prop := Leaves (fun o => ∀ a ∈ o, P a) p.run
theorem gives_bind {P : β → Prop} (p : W T α) {f : α → W T β} (h : ∀ a, Gives P (f a)) : Gives P (p >>= f) :=
  leaves_bind (p := p.run) (leaves_true _) fun | some a, _ => h a | none, _ => nofun
theorem gives_pure {P : α → Prop} {a : α} (h : P a) : Gives (T := T) P (pure a) := fun _ e => by cases e; exact h
theorem gives_map {P : β → Prop} (p : W T α) {f : α → β} (h : ∀ a, P (f a)) : Gives P (f <$> p) := gives_bind p fun a => gives_pure (h a)
theorem gives_use {P : α → Prop} {P' : β → Prop} {p : W T α} {f : α → W T β} (hp : Gives P p) (h : ∀ a, P a → Gives P' (f a)) :
    Gives P' (p >>= f) := leaves_bind (p := p.run) hp fun | some a, c => h a (c a rfl) | none, _ => nofun
theorem idle_one {s : Up T} (h : Idle s) (x : FirstEntry) (e : Party G → FirstEntry) :
    Calm (replyOne p i m s x e) ∧ Gives (·.2.2.2 = none) (replyOne p i m s x e) := by
  unfold replyOne
  simp only [h.1, h.2, reduceCtorEq, if_false]
  refine ⟨calm_bind (calm_text ..) fun _ => calm_bind (calm_call nofun) fun _ => calm_bind (calm_map _ (calm_text ..)) fun _ =>
    calm_bind (calm_text ..) fun _ => calm_pure _, gives_bind _ fun _ => gives_bind _ fun _ =>
    gives_use (gives_map (P := fun x : Key × Option (Run G) => x.2 = none) _ fun _ => rfl) fun a c => gives_bind _ fun _ => gives_pure ?_⟩
  show Option.map _ a.2 = none
  rw [c]; rfl
theorem idle_step {s : Up T} (h : Idle s) (a : Repair.Run G) (r : Reply G) :
    Calm (step C' ld p i m s a r) ∧ Gives (·.2.2 = none) (step C' ld p i m s a r) := by
  unfold step
  simp only [h.1, h.2, Option.filter_none, Option.isSome_none, Bool.false_eq_true, reduceCtorEq, or_self, if_false]
  split
  · exact ⟨calm_bind (calm_keep _) fun _ => calm_bind (idle_one h ..).1 fun _ => calm_pure _,
      gives_bind _ fun _ => gives_use (idle_one h ..).2 fun _ c => gives_pure c⟩
  · rename_i e; cases e
  · refine ⟨calm_map _ ?_, gives_map _ fun _ => rfl⟩
    unfold replyThree
    repeat' first
      | with_reducible first
        | exact calm_text .. | exact calm_pure _ | apply calm_bind | apply calm_ite | apply calm_mapM
      | intro _ | exact calm_call nofun
  · exact ⟨calm_map _ (calm_text ..), gives_map _ fun _ => rfl⟩
theorem calm_spill (a : Repair.Run G) (r : Reply G) : Calm (spill (T := T) i m a r) := by
  unfold spill; split
  exacts [calm_map _ (calm_mapM fun _ => calm_call nofun), calm_text ..]
theorem idle_claim {s : Up T} (h : Idle s) (r : RecoveryData G) (g : Group G) : claim s r g = pure none := by
  unfold claim; simp only [h.2, Option.filter_none]
theorem idle_recover {s : Up T} (h : Idle s) (r : RecoveryData G) : Calm (recover p i s r) ∧ Gives Idle (recover p i s r) := by
  unfold recover; simp only [idle_claim h, pure_bind]
  exact ⟨calm_bind (calm_text ..) fun _ => calm_bind (calm_keep _) fun _ => calm_map _ (calm_text ..),
    gives_bind _ fun _ => gives_bind _ fun _ => gives_map _ fun _ => h⟩
theorem idle_adopt {s : Up T} (h : Idle s) (r : RecoveryData G) (l : List (Offer G)) :
    Calm (adopt p i s r l) ∧ Gives (fun x => Idle x.2) (adopt p i s r l) := by
  unfold adopt; simp only [idle_claim h, pure_bind]
  refine ⟨calm_bind (calm_text ..) fun _ => calm_bind (calm_keep _) fun _ => calm_map _ (asks_map _ (asks_via (fun z => ?_) _)),
    gives_bind _ fun _ => gives_bind _ fun _ => gives_map _ fun _ => h⟩
  unfold route; split <;> first | exact calm_pub _ | (refine asks_map _ (calm_call ?_); nofun)
theorem idle_serve (x : Call T) {s : Up T} (h : Idle s) :
    Asks NoStar (serve C' ld G.W.qG x s) ∧ Leaves (fun r => Idle r.2) (serve C' ld G.W.qG x s) := by
  cases x with
  | ora z => exact ⟨asks_map _ (calm_call nofun), leaves_map _ fun _ => h⟩
  | name p => exact ⟨trivial, by show Idle (ite _ _ _); split_ifs <;> exact h⟩
  | start i =>
    rw [serve]; split
    · split_ifs with c
      · refine ⟨asks_map _ (calm_start _), leaves_map _ fun _ => ⟨?_, h.2⟩⟩
        exact (if_neg fun d => (c.2.2 d.1).ne d.2).trans h.1
      · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
  | step m r =>
    rw [serve]; split
    · refine ⟨asks_bind (idle_step h ..).1 fun | none => asks_map _ (calm_spill ..) | some _ => trivial,
        leaves_bind (idle_step h ..).2 fun o c => leaves_map _ fun _ => ⟨h.1, ?_⟩⟩
      cases o with
      | none => exact h.2
      | some a => exact c a rfl
    · exact ⟨trivial, h⟩
  | recover i r =>
    rw [serve]; split
    · split_ifs
      · refine ⟨asks_bind (idle_recover h _).1 fun | none => asks_map _ (calm_text ..) | some _ => trivial,
          leaves_bind (idle_recover h _).2 fun o c => leaves_map _ fun _ => ?_⟩
        cases o with
        | none => exact h
        | some a => exact c a rfl
      · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
  | request n l x =>
    rw [serve]; split
    · exact ⟨asks_map _ (asks_via calm_pub _), leaves_map _ fun _ => h⟩
    · exact ⟨asks_map _ (calm_call nofun), leaves_map _ fun _ => h⟩
    · exact ⟨trivial, h⟩
  | away i x =>
    rw [serve]; split_ifs
    · exact ⟨asks_map _ (calm_text ..), leaves_map _ fun _ => h⟩
    · exact ⟨trivial, h⟩
  | spare n o q => exact ⟨trivial, h⟩
  | adopt r q l =>
    rw [serve]; split
    · split_ifs
      · refine ⟨asks_map _ (idle_adopt h ..).1, leaves_bind (idle_adopt h ..).2 fun o c => ?_⟩
        cases o with
        | none => exact h
        | some a => exact c a rfl
      · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
theorem alone_calls {Q : Type} {R : Q → Type} {c : Q → Prop} {b : Q → Bool} (e : ∀ x, c x → b x = false) {p : Prog Q R α} (h : Asks c p) :
    Law.Calls (onBelow b) (alone p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun x _ => ih x (h x)
  | ask x k ih => exact ⟨by simp [e x h.1], fun r => Law.calls_mono (ih r (h.2 r)) (Nat.zero_le _)⟩
theorem idle_steps (b : Op T → Bool) (e : ∀ x, NoStar x → b x = false) :
    (upper C' ld T G.W.qG).Steps Call.isOra (onBelow b) Idle 0 := by
  refine ⟨fun _ => spends_of (alone_calls e ?_) (leaves_via _ (leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩)),
    fun x s _ h => spends_of (alone_calls e (idle_serve x h).1) (leaves_via _ (idle_serve x h).2), fun a (s : Up T) h => alone_calls e ?_⟩
  · refine asks_bind (asks_each fun _ => ?_) fun _ => trivial
    split_ifs
    exacts [calm_text .., trivial]
  · refine calm_bind (p := OptionT.mk (pure _)) trivial fun _ => calm_bind (calm_text ..) fun _ => ?_
    rw [idle_claim h]; trivial
end Rime.Estimates.Repair.Still.Keygen.Join
