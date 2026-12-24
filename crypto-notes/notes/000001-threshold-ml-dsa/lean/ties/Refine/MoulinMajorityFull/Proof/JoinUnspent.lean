import Refine.MoulinMajorityFull.Proof.JoinChain
import Refine.MoulinMajorityFull.Proof.JoinPointsLocalPieces
import Refine.MoulinMajorityFull.Proof.StartOpen
import Refine.MoulinMajorityFull.Proof.StartSeamK
open Common MoulinMajority
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ D : Type} {X : Tables}

def NoSpent (q : Prog Query Query.Ans α) : Prop := AllQ (· ≠ .spent) q
theorem NoSpent.next_ne {q : Prog Query Query.Ans α} (h : NoSpent q) (l : Line) : MoulinMajorityFull.next X q l ≠ .spent := by
  induction h generalizing l with
  | ret a => exact nofun
  | draw p k _ ih => exact ih _ l
  | ask q k hq _ ih =>
    cases q with
    | spent => exact absurd rfl hq
    | trade m => exact nofun
    | fn _ | ora _ | leave _ => exact ih _ _
    | _ => simp only [MoulinMajorityFull.next]; split; exacts [ih _ _, nofun]
theorem NoSpent.next {q : Prog Query Query.Ans α} (h : NoSpent q) (l : Line) : ¬ (MoulinMajorityFull.next X q l matches .spent) := by
  have := h.next_ne (X := X) l
  split
  exacts [absurd ‹_› this, nofun]
theorem NoSpent.waits {q : Prog Query Query.Ans α} (h : NoSpent q) {l l' m k} (e : upto X q l = (.waits m k, l')) (r : Got) :
    NoSpent (k r) := by
  induction h generalizing l with
  | ret a => cases e
  | draw p k _ ih => exact ih _ e
  | ask q k hq hk ih =>
    cases q with
    | spent => exact absurd rfl hq
    | trade m =>
      simp only [upto] at e
      split at e
      · exact ih _ e
      · split at e
        · cases e
        · split at e <;> cases e
          exact hk r
    | fn _ | ora _ | leave _ => exact ih _ e
    | _ => simp only [upto] at e; split at e; exacts [ih _ e, by cases e]
theorem NoSpent.chain {P : Prg (β × Here G)} (h : NoSpent P.run) {c : Chain D} {p : Paused G β} (hc : ChainAt X P c p) (r : Got) :
    NoSpent (p.prog r) := hc.elim fun _ e => e.elim fun _ e => h.waits e r

namespace Unspent
structure UP (p : Prg α) : Prop where out : NoSpent p.run
structure UR (x : Run G α) : Prop where out : ∀ H, NoSpent (Run.prog x H)
theorem UP.pure (a : α) : UP (Pure.pure a : Prg α) := ⟨allQ_prg_pure a⟩
theorem UP.halt (h : Halt) : UP (MoulinMajorityFull.halt h : Prg α) := ⟨allQ_halt h⟩
theorem UP.need (p : Prop) [Decidable p] (h : Halt) : UP (MoulinMajorityFull.need p h) := ⟨allQ_need p h⟩
theorem UP.query (q : Query) (h : q ≠ .spent) : UP (MoulinMajorityFull.query q) := ⟨allQ_query q h⟩
theorem UP.bind {p : Prg α} {f : α → Prg β} (hp : UP p) (hf : ∀ a, UP (f a)) : UP (p >>= f) := ⟨allQ_prg_bind hp.1 fun a => (hf a).1⟩
theorem UP.map {p : Prg α} {f : α → β} (hp : UP p) : UP (f <$> p) := ⟨allQ_prg_map f hp.1⟩
theorem UP.seq {p : Prg (α → β)} {q : Prg α} (hp : UP p) (hq : UP q) : UP (p <*> q) := ⟨allQ_prg_seq hp.1 hq.1⟩
theorem UP.mapM {f : α → Prg β} {l : List α} (h : ∀ a, UP (f a)) : UP (l.mapM f) := ⟨allQ_prg_mapM f l fun a _ => (h a).1⟩
theorem UP.filterM {f : α → Prg Bool} {l : List α} (h : ∀ a, UP (f a)) : UP (l.filterM f) := ⟨allQ_prg_filterM f l fun a _ => (h a).1⟩
theorem UP.each {n : ℕ} {f : Fin n → Prg β} (h : ∀ i, UP (f i)) : UP (Common.each n f) := ⟨allQ_each n f fun i => (h i).1⟩
theorem UP.foldlM {f : γ → β → Prg γ} {l : List β} {c : γ} (h : ∀ c x, UP (f c x)) : UP (l.foldlM f c) := by
  induction l generalizing c with
  | nil => exact .pure c
  | cons x l ih => exact (h c x).bind fun _ => ih
theorem UR.pure (a : α) : UR (Pure.pure a : Run G α) := ⟨allR_pure a⟩
theorem UR.get : UR (MonadState.get : Run G (Here G)) := ⟨fun _ => .ret _⟩
theorem UR.set (H : Here G) : UR (MonadStateOf.set H : Run G PUnit) := ⟨fun _ => .ret _⟩
theorem UR.lift {p : Prg α} (h : UP p) : UR (MoulinMajorityFull.lift p : Run G α) := ⟨fun H => allR_lift p H h.1⟩
theorem UR.bind {x : Run G α} {f : α → Run G β} (hx : UR x) (hf : ∀ a, UR (f a)) : UR (x >>= f) :=
  ⟨fun H => allR_bind x f H (hx.1 H) fun a => (hf a).1⟩
theorem UR.map {x : Run G α} {f : α → β} (hx : UR x) : UR (f <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun _ => .pure _

theorem hashAt (w p) : UP (MoulinMajorityFull.hashAt w p) := .map (.query _ nofun)
theorem gAt (w p) : UP (MoulinMajorityFull.gAt w p) := .query _ nofun
theorem prfAt (k w p) : UP (MoulinMajorityFull.prfAt k w p) := .query _ nofun
variable (K : Kem) (H : Here G)
theorem tag (o w i j x) : UP (H.tag o w i j x) := .map (prfAt ..)
theorem arc (o i j) : UP (H.arc o i j) := by
  unfold Here.arc
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact gAt .. | exact prfAt ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem entry (b f) : UP (H.entry b f) := by
  unfold Here.entry
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact gAt ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem message (b) : UP (H.message b) := by
  unfold Here.message
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact entry .. | exact tag ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem spoiled (x) : UP (H.spoiled x) := by
  unfold Here.spoiled
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact tag ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem keyed (x) : UP (H.keyed K x) := by
  unfold Here.keyed
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact hashAt .. | exact prfAt ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem takeHead (c p) : UR (Here.takeHead c p : Run G _) := by
  unfold Here.takeHead
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact hashAt .. | exact gAt .. | exact entry .. | exact spoiled ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem takeTail (y : Landing G) : UR (Here.takeTail K y) := by
  unfold Here.takeTail
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact gAt .. | exact arc .. | exact keyed ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem ended (lock) : UR (Here.ended lock : Run G β) := by
  unfold Here.ended
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem sendHead (b : Message G) (e l s t) : UR (Here.sendHead b e l s t) := by
  unfold Here.sendHead
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact message .. | exact ended .. | exact takeHead ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem send (b : Message G) (e l s t) : UR ((partyRole K).oneRound b e l s t) := by
  refine (sendHead b e l s t).bind fun y => ?_
  cases y
  exacts [.map (takeTail K _), .pure _]
theorem early (f : PreCommit G β) : UR (MoulinMajorityFull.early K f) := by
  induction f with
  | done b => exact .pure _
  | fail => exact .lift (.halt _)
  | ask x => exact x.elim
  | send s k ih =>
    unfold MoulinMajorityFull.early earlyP
    refine UR.get.bind fun _ => (send ..).bind fun y => ?_
    rcases y with ⟨r, l⟩ | m
    exacts [(UR.pure ()).bind fun _ => ih r l, .pure _]
theorem late (keep) {serve : (x : Ask) → Run G x.Ans} (hs : ∀ x, UR (serve x)) (f : PostCommit G β) : UR (MoulinMajorityFull.late K keep serve f) := by
  induction f with
  | done b => exact .pure _
  | fail => exact .lift (.halt _)
  | ask x k ih => exact (hs x).bind ih
  | send s k ih =>
    unfold MoulinMajorityFull.late lateP
    refine (send ..).bind fun y => ?_
    rcases y with ⟨r, l⟩ | m
    exacts [(UR.pure ()).bind fun _ => ih r l, .pure _]
variable (d : Duty G)
theorem setup : UR (MoulinMajorityFull.setup K d) := by
  unfold MoulinMajorityFull.setup
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem pass (κ : PrepResult G) (share) : UR (MoulinMajorityFull.pass κ share) := UR.get.bind fun _ => (UR.set _).bind fun _ => .pure _
theorem store (key share) : UR (MoulinMajorityFull.store d key share) := by
  unfold MoulinMajorityFull.store
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact hashAt ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem serve (keep x) : UR (MoulinMajorityFull.serve d keep x) := by
  cases x with
  | matrix | weights => exact .lift (.query _ nofun)
  | spend => exact .lift (.bind (.query _ nofun) fun _ => .bind (.query _ nofun) fun _ => .pure _)
  | offsets r A mu wt =>
    refine .lift (.map (.each fun τ => ?_))
    cases wt τ
    exacts [.pure _, .bind (.each fun _ => .map (.query _ nofun)) fun _ => .bind (.each fun _ => .map (.query _ nofun)) fun _ => .pure _]
  | store => exact store ..
  | report => exact .pure _
theorem startRun {rest : Last (PrepResult G) → Run G β} (h : ∀ e, UR (rest e)) : UR (MoulinMajorityFull.startRun K d rest) := by
  unfold MoulinMajorityFull.startRun
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact setup .. | exact early .. | exact h _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem keyRest (e) : UR (MoulinMajorityFull.keyRest K d e) := by
  unfold MoulinMajorityFull.keyRest
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact pass .. | exact late K _ (serve d _) _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem batchRestK (key e) : UR (MoulinMajorityFull.batchRestK K d key e) := by
  unfold MoulinMajorityFull.batchRestK
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact pass .. | exact late K _ (serve d _) _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
theorem reshareRest (key ρ e) : UR (MoulinMajorityFull.reshareRest K d key ρ e) := by
  unfold MoulinMajorityFull.reshareRest
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact pass .. | exact late K _ (serve d _) _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
end Unspent

open Refine.MoulinMajorityFull.Unspent
variable (K : Kem) (d : Duty G) (H : Here G)
theorem noSpent_start {rest : Last (PrepResult G) → Run G β} (h : ∀ e H, NoSpent (Run.prog (rest e) H)) :
    NoSpent (Run.prog (startRun K d rest) H) := (Unspent.startRun K d fun e => ⟨h e⟩).1 H
theorem noSpent_keyRest (e) : NoSpent (Run.prog (keyRest K d e) H) := (Unspent.keyRest ..).1 H
theorem noSpent_batchRestK (key e) : NoSpent (Run.prog (batchRestK K d key e) H) := (Unspent.batchRestK ..).1 H
theorem noSpent_reshareRest (key ρ e) : NoSpent (Run.prog (reshareRest K d key ρ e) H) := (Unspent.reshareRest ..).1 H
theorem noSpent_onlineRun (keep p opening) : NoSpent (Run.prog (onlineRun K d keep p opening) H) := by
  refine UR.out ?_ H
  unfold onlineRun
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact Unspent.hashAt .. | exact Unspent.late K _ (Unspent.serve d _) _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show _ ≠ Query.spent from nofun) | intro _ | split | dsimp only
end Refine.MoulinMajorityFull
