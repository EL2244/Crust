import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
open Common MoulinMajority
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.MoulinMajorityFull.Filing
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} {X : Tables}

def NoCreate (q : Prog Query Query.Ans α) : Prop := AllQ (fun q => ∀ a x, q ≠ .create a x) q
def On (h : Host) (L : Line) : Prop := L.past = [] ∧ ∃ h' ∈ L.host, h'.files = h.files
theorem On.host {h L} (o : On h L) {is make} (hm : ∀ h', (make h').2.files = h'.files) : On h (L.onHost is make).2 := by
  obtain ⟨hp, h', e, hf⟩ := o
  unfold Line.onHost
  split
  · exact ⟨hp, h', e, hf⟩
  · rw [hp, Option.mem_def.1 e]; exact ⟨rfl, _, rfl, (hm h').trans hf⟩
theorem NoCreate.on {q : Prog Query Query.Ans α} (hq : NoCreate q) {h : Host} : ∀ L, On h L → ∀ L' ∈ (next X q L).line, On h L' := by
  induction hq with
  | ret a => exact fun L o L' e => Option.some.inj e ▸ o
  | draw p k _ ih => exact fun L => ih _ L
  | ask q k hq _ ih =>
    intro L o
    have host {a L₁ is make} (hm : ∀ h', (make h').2.files = h'.files) (e : L.onHost is make = (a, L₁)) : On h L₁ := by
      have := o.host (is := is) hm; rwa [e] at this
    cases q with
    | spent => exact nofun
    | trade m => exact fun L' e => Option.some.inj e ▸ o
    | fn _ | ora _ => exact ih _ L o
    | leave m => exact ih _ _ (by unfold Line.leave; split <;> exact o)
    | create a x => exact absurd rfl (hq a x)
    | _ =>
      simp only [next]
      split <;> rename_i e <;> first
        | exact ih _ _ (host (fun h' => by first | rfl | (unfold Host.fresh; split <;> rfl) | (dsimp only; split <;> rfl)) e)
        | exact fun L' u => Option.some.inj u ▸
            host (fun h' => by first | rfl | (unfold Host.fresh; split <;> rfl) | (dsimp only; split <;> rfl)) e

structure UP (p : Prg α) : Prop where out : NoCreate p.run
structure UR (x : Run G α) : Prop where out : ∀ H, NoCreate (Run.prog x H)
theorem UP.pure (a : α) : UP (Pure.pure a : Prg α) := ⟨allQ_prg_pure a⟩
theorem UP.halt (h : Halt) : UP (MoulinMajorityFull.halt h : Prg α) := ⟨allQ_halt h⟩
theorem UP.need (p : Prop) [Decidable p] (h : Halt) : UP (MoulinMajorityFull.need p h) := ⟨allQ_need p h⟩
theorem UP.query (q : Query) (h : ∀ a x, q ≠ .create a x) : UP (MoulinMajorityFull.query q) := ⟨allQ_query q h⟩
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
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem entry (b f) : UP (H.entry b f) := by
  unfold Here.entry
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact gAt ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem message (b) : UP (H.message b) := by
  unfold Here.message
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact entry .. | exact tag ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem spoiled (x) : UP (H.spoiled x) := by
  unfold Here.spoiled
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact tag ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem keyed (x) : UP (H.keyed K x) := by
  unfold Here.keyed
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact hashAt .. | exact prfAt ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem takeHead (c p) : UR (Here.takeHead c p : Run G _) := by
  unfold Here.takeHead
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact hashAt .. | exact gAt .. | exact entry .. | exact spoiled ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem takeTail (y : Landing G) : UR (Here.takeTail K y) := by
  unfold Here.takeTail
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact gAt .. | exact arc .. | exact keyed ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem ended (lock) : UR (Here.ended lock : Run G β) := by
  unfold Here.ended
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
theorem sendHead (b : Message G) (e l s t) : UR (Here.sendHead b e l s t) := by
  unfold Here.sendHead
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UR.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact UR.get | exact UR.set _ | exact message .. | exact ended .. | exact takeHead ..
      | apply UR.lift | apply UR.bind | apply UR.map | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each
      | apply UP.filterM | apply UP.foldlM
    | exact (show ∀ a x, _ ≠ Query.create a x from nofun) | intro _ | split | dsimp only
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
theorem take (c p) : UR (Here.take K c p : Run G _) := (takeHead c p).bind (takeTail K)
omit K H in
theorem UR.then {x : Run G α} (hx : UR x) {f : α → Run G β} {h H L} (o : On h L)
    (hf : ∀ a H' L', On h L' → ∀ L'' ∈ (next X (Run.prog (f a) H') L').line, On h L'') :
    ∀ L'' ∈ (next X (Run.prog (x >>= f) H) L).line, On h L'' := by
  have := (hx.1 H).on (X := X) L o
  rw [next_run_bind]
  rcases e : next X (Run.prog x H) L with ⟨_ | ⟨a, H'⟩, L'⟩ | _ | _ | _ <;> rw [e] at this
  · exact this
  · exact hf a H' L' (this _ rfl)
  all_goals exact this
end Refine.MoulinMajorityFull.Filing
