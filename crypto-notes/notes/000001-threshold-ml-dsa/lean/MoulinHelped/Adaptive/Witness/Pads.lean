import MoulinHelped.Adaptive.Static.Proof.AlgZero
import MoulinHelped.Adaptive.Witness.PadsBase
import MoulinHelped.Adaptive.Witness.Rounds
/-! # What a fall shows of four-round sessions -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {F : Finset (Party G)}
namespace Pads

/-- The rounds of the game. -/
abbrev rounds [Bad] : Rounds G X := ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩
/-- What a move of run c, with the named pad x, says and adds to the padded messages m, where H holds the fallen parties. -/
def Spoke (Q : OnlineRun G → Prop) (H : Finset (Party G)) (c : ℕ) (x : Vals) (m : List ((Party G × Transcript G) × Vals)) (r : Response G) (s : State G)
    (l : List (Transcript G × Table G)) : Prop :=
  (s.fast.marks = m ∧ (r = .quiet ∨ r = .sent { sum := 0 })) ∨ ∃ a ∈ s.runs[c]?, ∃ f π v, Q a ∧ r = .sent { sum := f.shown v } ∧
    a.log.head? = some (f, { sum := f.shown v }) ∧ s.fast.marks = ((a.party, a.transcript), v) :: m ∧ l.lookup a.transcript = some π ∧
    v = term a.transcript.task a.party f a.own.2 + padAmong π (a.transcript.task.signers \ H) a.party + x
theorem lookup_last {κ V : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × V)} {d v} (h : l.lookup d = none) : (l ++ [(d, v)]).lookup d = some v := by
  simp [List.lookup_append, h]
theorem lookup_mem {V : Type} {l : List (ℕ × V)} {c v} (h : l.lookup c = some v) : (c, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp
theorem at_end {V : Type} {l : List V} {n a} (h : l.length = n) : (l ++ [a])[n]? = some a := by subst h; simp
theorem round_settle [Bad] (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) (l) (a) (ha : s.runs[c]? = some a) (h : a.party ∉ F) :
    Leaves (fun r => Keeps F s.runs r.1.2.runs ∧ (∀ y ∈ r.1.2.fast.waits, y ∈ s.fast.waits ∨ y.1 = c) ∧ l <+: r.2 ∧
      Spoke (fun b => a.party = b.party ∧ a.own = b.own ∧ b.transcript = a.transcript) G.corrupt c x s.fast.marks r.1.1 r.1.2 r.2) (State.fastSettle (rounds.hooks realHooks) c x p s l) := by
  induction p generalizing s with
  | done b => exact ⟨.refl _, fun _ => .inl, List.prefix_rfl, .inl ⟨rfl, .inl rfl⟩⟩
  | fail => exact ⟨.refl _, fun _ => .inl, List.prefix_rfl, .inl ⟨rfl, .inl rfl⟩⟩
  | ask z k ih =>
    simp only [State.fastSettle, ha, Option.elim]
    refine leaves_bind (P := fun r : (_ × State G) × _ => (r.1.2.runs = s.runs ∧ r.1.2.fast = s.fast) ∧ r.2 = l) ?_
      (leaves_map (fun _ u => ⟨u, rfl⟩) (serve_same s a z))
    rintro ⟨⟨y, s'⟩, _⟩ ⟨⟨u, v⟩, rfl⟩
    have := ih y s' (u ▸ ha)
    rwa [u, v] at this
  | send f k ih =>
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    simp only [State.fastSettle, ha, Option.elim]
    refine leaves_bind (P := fun r : (Vals × State G) × _ => l <+: r.2 ∧ (r.1 = (0, s) ∨ ∃ π, r.2.lookup a.transcript = some π ∧ r.1 = s.roundOn π a f x)) ?_ ?_
    · rintro ⟨_, l'⟩ ⟨pre, rfl | ⟨π, hπ, rfl⟩⟩
      · exact ⟨.set ha rfl h, fun y m => (List.mem_cons.1 m).symm.imp_right (congrArg Prod.fst), pre, .inl ⟨rfl, .inr rfl⟩⟩
      · exact ⟨.set ha rfl h, fun y m => (List.mem_cons.1 m).symm.imp_right (congrArg Prod.fst), pre,
          .inr ⟨_, List.getElem?_set_self lt, f, π, _, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, hπ, rfl⟩⟩
    · refine leaves_bind (P := fun r : Table G × _ => l <+: r.2 ∧ r.2.lookup a.transcript = some r.1) (fun r u => ?_) ?_
      · dsimp only
        split
        · exact ⟨u.1, .inr ⟨_, u.2, rfl⟩⟩
        · exact ⟨u.1, .inl rfl⟩
      · cases e : l.lookup a.transcript with
        | none => exact leaves_map (fun _ _ => ⟨List.prefix_append _ _, lookup_last e⟩) (leaves_any _)
        | some π => exact ⟨List.prefix_rfl, e⟩
/-- Runs of fallen parties have ended, and each four-round session that waits is that of a signer that stands. -/
structure Tidy (z : Stand G) : Prop where
  prep : Mute z.fallen z.w
  online : Ended z.fallen z.s
  waits : ∀ y ∈ z.s.fast.waits, ∃ a ∈ z.s.runs[y.1]?, (a.party ∈ a.transcript.task.signers ∧ a.party ∉ z.fallen) ∧ a.wait = none
/-- What stays from z to z'. -/
structure Later (z z' : Stand G) : Prop where
  idle : Idle z.s.runs z'.s.runs
  links : z.links <+: z'.links
  marks : z.s.fast.marks <:+ z'.s.fast.marks
theorem Later.trans {z z' z'' : Stand G} (h : Later z z') (h' : Later z' z'') : Later z z'' :=
  ⟨h.idle.trans h'.idle, h.links.trans h'.links, h.marks.trans h'.marks⟩
theorem signer_at {l l' : List (OnlineRun G)} (h : Keeps F l l') {c : ℕ} (u : ∃ a ∈ l[c]?, (a.party ∈ a.transcript.task.signers ∧ a.party ∉ F) ∧ a.wait = none) :
    ∃ a ∈ l'[c]?, (a.party ∈ a.transcript.task.signers ∧ a.party ∉ F) ∧ a.wait = none := by
  obtain ⟨a, ha, u, v⟩ := u
  obtain ⟨b, hb, e⟩ := top_at h.tops ha
  obtain ⟨b', hb', -, -, w⟩ := h.idle c a ha v
  simp only [top, Prod.mk.injEq] at e
  exact ⟨b, hb, by rw [e.1, e.2]; exact u, Option.some.inj (hb'.symm.trans hb) ▸ w⟩
theorem Tidy.next {z : Stand G} (h : Tidy z) {w s o l} (hw : Mute z.fallen w) (k : Keeps z.fallen z.s.runs s.runs)
    (hs : ∀ y ∈ s.fast.waits, y ∈ z.s.fast.waits ∨ ∃ a ∈ s.runs[y.1]?, (a.party ∈ a.transcript.task.signers ∧ a.party ∉ z.fallen) ∧ a.wait = none) :
    Tidy ⟨z.falls, w, s, o, l⟩ :=
  ⟨hw, fun a m u => h.online a (k.old a m u) u, fun y m => (hs y m).elim (fun u => signer_at k (h.waits y u)) id⟩
theorem Tidy.step {z : Stand G} (h : Tidy z) {w s o} (hw : Mute z.fallen w) (k : Step z.fallen z.s s) :
    Tidy ⟨z.falls, w, s, o, z.links⟩ ∧ Later z ⟨z.falls, w, s, o, z.links⟩ :=
  ⟨h.next hw k.1 fun _ m => .inl (k.2 ▸ m), k.1.idle, List.prefix_rfl, by rw [k.2]⟩
/-- The facts on a move of a four-round session. -/
def After (Q : OnlineRun G → Prop) (z : Stand G) (x : Vals) (r : Response G) (z' : Stand G) : Prop := (Tidy z' ∧ Later z z') ∧
  ∃ c, Spoke Q z.fallen c x z.s.fast.marks r z'.s z'.links ∧ (z'.s.fast.marks = z.s.fast.marks ∨ ∃ a ∈ z'.s.runs[c]?, a.party ∈ a.transcript.task.signers ∧ a.wait = none)
theorem Spoke.marks {Q H c x m r} {s : State G} {l} (h : Spoke Q H c x m r s l) : m <:+ s.fast.marks := by
  obtain ⟨e, -⟩ | ⟨_, -, _, _, _, -, -, -, e, -⟩ := h <;> rw [e]
  exact List.suffix_cons _ _
theorem Tidy.quiet {z : Stand G} (h : Tidy z) {o Q} (x) : After Q z x .quiet ⟨z.falls, z.w, z.s, o, z.links⟩ :=
  ⟨h.step h.prep (.refl _), 0, .inl ⟨rfl, .inl rfl⟩, .inl rfl⟩
theorem Tidy.round {z : Stand G} (h : Tidy z) {s : State G} {c a} (k : Keeps z.fallen z.s.runs s.runs) (ha : s.runs[c]? = some a)
    (u : (a.party ∈ a.transcript.task.signers ∧ a.party ∉ z.fallen) ∧ a.wait = none) (hw : s.fast.waits ⊆ z.s.fast.waits) (hm : s.fast.marks = z.s.fast.marks) (x p)
    {Q : OnlineRun G → Prop} (hQ : ∀ b, a.party = b.party ∧ a.own = b.own ∧ b.transcript = a.transcript → Q b) :
    letI := Bad.of z.fallen
    Leaves (fun r => ∀ o, After Q z x r.1.1 ⟨z.falls, z.w, r.1.2, o, r.2⟩) (State.fastSettle (rounds.hooks realHooks) c x p s z.links) := by
  let _ := Bad.of z.fallen
  refine leaves_mono (fun r v o => ?_) (round_settle c x p s z.links a ha u.1.2)
  obtain ⟨k', w', pre, spoke⟩ := v
  rw [corrupt_eq, hm] at spoke
  have at' := signer_at k' ⟨a, ha, u⟩
  exact ⟨⟨h.next h.prep (k.trans k') fun y m => (w' y m).imp (hw ·) fun e : y.1 = c => e ▸ at', (k.trans k').idle, pre, spoke.marks⟩, c,
    spoke.imp_right fun ⟨b, hb, f, π, v, q, e⟩ => ⟨b, hb, f, π, v, hQ b q, e⟩,
    .inr (at'.imp fun _ q => ⟨q.1, q.2.1.1, q.2.2⟩)⟩
/-- Run b follows run c of z on the move y. -/
def Follows (z : Stand G) (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (b : OnlineRun G) : Prop := ∃ a₀ ∈ z.s.runs[c]?, a₀.party = b.party ∧ a₀.own = b.own ∧
  b.transcript = ⟨a₀.transcript.task, y.elim (fun o => { request := o, fast := true }) id :: a₀.transcript.past⟩
theorem after_round {z : Stand G} (h : Tidy z) (c y x) : Leaves (fun r => After (Follows z c y) z x (roundSaid y r.1) r.2) (z.answer (roundMove c y x)) := by
  let _ := Bad.of z.fallen
  rcases y with ⟨ts, msg⟩ | r
  · refine leaves_map (P := fun r : ((Response G × _) × State G) × _ => After (Follows z c (.inl (ts, msg))) z x r.1.1.1 ⟨z.falls, z.w, r.1.2, z.opened ++ r.1.1.2, r.2⟩) (fun _ u => u) ?_
    simp only [State.openFour]
    rcases ha : z.s.runs[c]? with _ | a
    · exact h.quiet x
    dsimp only
    rcases hp : a.result with _ | _ | pool
    · exact h.quiet x
    · exact h.quiet x
    have n : a.party ∉ z.fallen := fun u => by rw [(h.online a (List.mem_of_getElem? ha) u).2] at hp; cases hp
    dsimp only
    split_ifs with u
    · refine leaves_bind (P := fun r : (Response G × State G) × _ => ∀ o, After (Follows z c (.inl (ts, msg))) z x r.1.1 ⟨z.falls, z.w, r.1.2, o, r.2⟩) (fun _ v => by exact v _) ?_
      refine h.round ?_ (at_end (List.length_set ..)) (by exact ⟨⟨u.2.2.2, n⟩, rfl⟩) (by exact List.Subset.refl _) (by rfl) x _ fun b q => ⟨a, ha, q⟩
      refine Keeps.trans ?_ (.add _ n)
      exact .set ha rfl n
    · exact h.quiet x
  · refine leaves_map (P := fun u : (Response G × State G) × _ => After (Follows z c (.inr r)) z x u.1.1 ⟨z.falls, z.w, u.1.2, z.opened, u.2⟩) (fun _ u => u) ?_
    simp only [State.answer]
    rcases ha : z.s.runs[c]? with _ | a
    · exact h.quiet x
    rcases hk : z.s.fast.waits.lookup c with _ | k
    · exact h.quiet x
    obtain ⟨b, hb, u⟩ := h.waits _ (lookup_mem hk)
    obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
    refine leaves_mono (P := fun u : (Response G × State G) × _ => ∀ o, After (Follows z c (.inr r)) z x u.1.1 ⟨z.falls, z.w, u.1.2, o, u.2⟩) (fun _ v => v _) ?_
    dsimp only
    refine h.round ?_ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (by exact u) (by exact List.filter_subset_self _) (by rfl) x _
      fun b q => ⟨a, ha, q⟩
    exact .set ha rfl u.1.2
theorem tidy_move {z : Stand G} (h : Tidy z) (x : Move G) : Leaves (fun r => Tidy r.2 ∧ Later z r.2) (z.answer (.move x)) := by
  let _ := Bad.of z.fallen
  have run {β} {p : State G → X ((β × World G) × State G)} (hp : Leaves (fun y => Mute z.fallen y.1.2 ∧ Step z.fallen z.s y.2) (p z.s)) :
      Leaves (fun r : β × Stand G => Tidy r.2 ∧ Later z r.2) ((fun r : β × GameState G => (r.1, { z with w := r.2.1, s := r.2.2 })) <$>
        ((fun r => (r.1.1, r.1.2, r.2)) <$> p z.s)) := by
    rw [Functor.map_map]
    exact leaves_map (fun r u => by exact h.step u.1 u.2) hp
  have via (x : OnlineMove G) (hp : Leaves (fun y => Step z.fallen z.s y.2) (State.answer realHooks x z.s)) :
      Leaves (fun y => Mute z.fallen y.1.2 ∧ Step z.fallen z.s y.2) (answer Task.plan real (.online x) z.w z.s) :=
    leaves_bind (P := fun y : _ × State G => Step z.fallen z.s y.2) (fun _ u => by exact And.intro h.prep u) hp
  cases x with
  | look => exact h.step h.prep (.refl _)
  | abort c =>
    refine run (p := answer Task.plan real (.abort c) z.w) ?_
    simp only [answer]
    cases z.w.runs[c]?
    · exact ⟨h.prep, .refl _⟩
    · exact ⟨h.prep.set fun _ => rfl, .refl _⟩
  | reply c r p => exact run (p := answer Task.plan real (.reply c r (z.names c p)) z.w) (goes_reply _ h.prep _ _ _ _)
  | start j t =>
    have := goes_begin z.w (by rw [corrupt_eq]; exact h.prep) j t z.s
    rw [corrupt_eq] at this
    exact leaves_map (fun r u => by exact h.step u.1 u.2) this
  | online x =>
    cases x with
    | ora o => exact fun _ => h.step h.prep (.refl _)
    | look => exact h.step h.prep (.refl _)
    | next c r p => exact run (p := answer Task.plan real (.online (.next c r p)) z.w) (via _ (step_next _ _ _ _ h.online))
    | peek c r => exact run (p := answer Task.plan real (.online (.peek c r)) z.w) (via _ (leaves_mono (fun _ e => e ▸ .refl _) (peek_same _ _ _)))
    | sign c ts msg => exact leaves_map (fun r u => by exact h.step h.prep u) (step_open c ts msg _ h.online)
    | fastSign c ts msg x => exact leaves_mono (fun _ u => u.1) (after_round h c (.inl (ts, msg)) x)
    | fastNext c r x => exact leaves_mono (fun _ u => u.1) (after_round h c (.inr r) x)
theorem tidy_without {z : Stand G} (h : Tidy z) (j) : Tidy (z.without j) ∧ Later z (z.without j) := by
  refine ⟨⟨fun a m u => ?_, fun a m u => ?_, fun y m => ?_⟩, ?_, List.prefix_rfl, List.suffix_rfl⟩
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rw [without_fallen, mem_insert] at u
    exact ite_eq_left_iff.2 fun e => h.prep b mb (u.resolve_left e)
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    split_ifs at u ⊢ with e
    · exact ⟨rfl, rfl⟩
    · rw [without_fallen, mem_insert] at u
      exact h.online b mb (u.resolve_left e)
  · obtain ⟨m, e⟩ := List.mem_filter.1 m
    obtain ⟨a, ha, u⟩ := h.waits y m
    have ne : a.party ≠ j := of_decide_eq_true e a ha
    refine ⟨a, ?_, ⟨u.1.1, by rw [without_fallen, mem_insert]; exact fun v => v.elim ne u.1.2⟩, u.2⟩
    simp only [Stand.without, Option.mem_def, List.getElem?_map, Option.mem_def.1 ha, Option.map_some, if_neg ne]
  · intro c a e u
    refine ⟨_, by simp only [Stand.without, List.getElem?_map, e, Option.map_some]; rfl, ?_⟩
    split_ifs <;> exact ⟨rfl, rfl, by first | exact u | rfl⟩
theorem tidy_path {g : Tables} {z z' : Stand G} {xs} (p : Path g z xs z') (h : Tidy z) : Tidy z' ∧ Later z z' := by
  induction p with
  | nil z => exact ⟨h, .refl _, List.prefix_rfl, List.suffix_rfl⟩
  | cons x z r y xs _ hx _ ih =>
    have : Tidy y ∧ Later z y := by
      cases x with
      | move x => exact leaves_fixed g (tidy_move h x) _ hx
      | fall j =>
        have e := (PMF.mem_support_pure_iff _ _).1 hx
        split_ifs at e <;> rw [(Prod.mk.inj e).2]
        · exact tidy_without h j
        · exact ⟨h, .refl _, List.prefix_rfl, List.suffix_rfl⟩
    exact ⟨(ih this.1).1, this.2.trans (ih this.1).2⟩
theorem tidy_init : Tidy (.init : Stand G) := ⟨nofun, nofun, nofun⟩
theorem lookup_kept {α β γ : Type} [BEq α] [LawfulBEq α] (p : α → Prop) [DecidablePred p] (f : β → γ) {a : α} (h : p a) : ∀ l : List (α × β),
    ((l.filter fun y => p y.1).map fun y => (y.1, f y.2)).lookup a = (l.lookup a).map f
  | [] => rfl
  | (b, v) :: l => by
    by_cases e : a = b
    · subst e; simp [h]
    · by_cases u : p b <;> simp [u, List.lookup_cons, beq_false_of_ne e, lookup_kept p f h l]
/-- A fall of a signer shows its streams for each transcript that has streams. -/
theorem shown_row (z : Stand G) {j} {d : Transcript G} (h : j ∈ d.task.signers) :
    (z.history j).pads.lookup d = (z.links.lookup d).map fun π i => (π j i, π i j) :=
  lookup_kept (fun d : Transcript G => j ∈ d.task.signers) (fun (π : Table G) i => (π j i, π i j)) h _
/-- A fall shows the points of a run that waits for nothing. -/
theorem shown_own {l : List (OnlineRun G)} {z : Stand G} (h : Idle l z.s.runs) {c : ℕ} {a} (ha : l[c]? = some a) (u : a.wait = none) : a.own ∈ (z.history a.party).online :=
  let ⟨b, hb, e, o, _⟩ := h c a ha u
  List.mem_map.2 ⟨b, List.mem_filter.2 ⟨List.mem_of_getElem? hb, by simp [e]⟩, o⟩
/-- The share of the deposit does not read the place that keeps it. -/
theorem deposit_update (t : Task G) (j p) (o : OutputShares) (v) : depositShare t j p (update o .part v) = depositShare t j p o := by
  have e (x) (h : x ≠ .part) : update o .part v x = o x := update_of_ne h _ _
  simp only [depositShare, depositProducts, attemptProducts, authenticated, imaged, macTimes, macOf, e .macKeys nofun, e .key nofun, e .pad nofun,
    fun n => e (.cross n) nofun, fun n => e (.nonce n) nofun, fun n => e (.noise n) nofun]
/-- What holds of run c and the reply y once its batch is ready. -/
def Deposited (c : ℕ) (y : Response G) (s : State G) : Prop := ∀ a ∈ s.runs[c]?, ∀ pool, a.result = some (some pool) →
  a.own.2 .part = depositShare a.transcript.task a.party pool a.own.2 ∧
  (y = if a.party ∈ a.transcript.task.signers then .quiet else .sent { sum := a.own.2 .part }) ∧ a.wait = none
theorem Deposited.not {c y} {s : State G} (h : ∀ a ∈ s.runs[c]?, a.result = none) : Deposited c y s := fun a ha _ e => by rw [h a ha] at e; cases e
theorem ready_settle [Bad] (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) (h : ∀ a ∈ s.runs[c]?, a.result = none ∧ a.wait = none) :
    Leaves (fun r => Deposited c r.1 r.2) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done b =>
    intro a' ha' pool e
    cases ha : s.runs[c]? with
    | none => simp [ha] at ha'
    | some a =>
      obtain rfl : a.ready b = a' := by simpa [ha] using ha'
      obtain rfl : b = some pool := by cases b <;> cases e; rfl
      refine ⟨by simp only [OnlineRun.ready, Option.elim_some, update_self, deposit_update], ?_, (h a ha).2⟩
      show a.deposit _ = if a.party ∈ a.transcript.task.signers then _ else _
      by_cases u : a.party ∈ a.transcript.task.signers <;> simp [OnlineRun.deposit, u]
  | fail => exact .not fun a ha => (h a ha).1
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact .not fun a e => (h a e).1
    | some a =>
      refine .not fun b hb => ?_
      rw [Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
      rw [← Option.some.inj hb]
      simp only [ha, Option.getD_some]
      exact (h a ha).1
  | ask x k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact .not fun a e => (h a e).1
    | some a => exact leaves_bind (fun r u => ih _ _ (by rw [u.1]; exact h)) (serve_same s a x)
theorem ready_next (z : Stand G) (c r p) (h : ∀ a ∈ z.s.runs[c]?, a.result = none) :
    Leaves (fun y => Deposited c y.1 y.2.s) (z.answer (.move (.online (.next c r p)))) := by
  let _ := Bad.of z.fallen
  have : Leaves (fun y => Deposited c y.1 y.2) (State.answer realHooks (.next c r p) z.s) := by
    simp only [State.answer]
    split
    · rename_i a ha
      have put (b) (hb : b ∈ (z.s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })[c]?) : b.result = none ∧ b.wait = none := by
        rw [Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
        exact Option.some.inj hb ▸ ⟨h a ha, rfl⟩
      split
      · rename_i y hy
        cases y with
        | inl y => exact .not fun b hb => (put b hb).1
        | inr y => exact ready_settle _ _ _ put
      · exact .not h
    · exact .not h
  show Leaves _ (_ <$> (_ <$> ((fun r : _ × State G => ((r.1, z.w), r.2)) <$> State.answer realHooks (.next c r p) z.s)))
  refine leaves_map (P := fun y : Response G × GameState G => Deposited c y.1 y.2.2) (fun _ u => u) ?_
  refine leaves_map (P := fun y : (Response G × World G) × State G => Deposited c y.1.1 y.2) (fun _ u => u) ?_
  exact leaves_map (P := fun y : Response G × State G => Deposited c y.1 y.2) (f := fun r => ((r.1, z.w), r.2)) (fun _ u => u) this
end Pads
open Pads

theorem shows_pads : ShowsPads := by
  refine ⟨fun G z j d π hj e => by rw [shown_row z hj, e]; rfl, fun G g xs ys z z' z'' c y x r p hx p' => ?_⟩
  obtain ⟨⟨t, -⟩, n, spoke, signer⟩ := leaves_fixed g (after_round (tidy_path p tidy_init).1 c y x) _ hx
  obtain ⟨-, tops, ⟨l, links⟩, marks⟩ := tidy_path p' t
  refine spoke.imp id fun ⟨a, ha, f, π, v, e₀, e₁, e₂, e₃, e₄, e₅⟩ => ?_
  obtain e | ⟨b, hb, u⟩ := signer
  · exact absurd (e₃.symm.trans e) (List.cons_ne_self _ _)
  obtain rfl : a = b := Option.some.inj ((Option.mem_def.1 ha).symm.trans hb)
  refine ⟨a, List.mem_of_getElem? ha, f, π, v, e₀, e₁, e₂, e₃, e₄, by rw [← links, List.lookup_append, e₄]; rfl, ?_, ?_, shown_own tops ha u.2, e₅⟩
  · rw [shown_row _ u.1, ← links, List.lookup_append, e₄]; rfl
  · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨marks.subset (e₃ ▸ List.mem_cons_self), by simp⟩, rfl⟩
theorem shows_deposit : ShowsDeposit := by
  intro G g xs ys z z' z'' c r p y h₀ hx h' hn a ha pool hp
  have t := (tidy_path h₀ tidy_init).1
  obtain ⟨u, v, w⟩ := leaves_fixed g (ready_next z c r p hn) _ hx a ha pool hp
  exact ⟨u, v, shown_own (tidy_path h' (leaves_fixed g (tidy_move t _) _ hx).1).2.idle ha w⟩
theorem fall_ends_rounds : FallEndsRounds := by
  intro G g xs z p
  have h := (tidy_path p tidy_init).1
  let _ := Bad.of z.fallen
  have via {x : OnlineMove G} {r} (e : State.answer realHooks x z.s = pure (r, z.s)) : host real (.online x) (z.w, z.s) = pure (r, z.w, z.s) := by
    show _ <$> ((fun r : _ × State G => ((r.1, z.w), r.2)) <$> State.answer realHooks x z.s) = _
    rw [e]; rfl
  refine ⟨fun j hj t => ?_, fun c hc => ⟨fun r q => ?_, ?_⟩, fun c hc => ⟨fun r q => ?_, fun ts m => ?_, fun y x => ?_, fun r => ?_⟩⟩
  · exact congrArg (_ <$> StateT.run · _) (if_neg fun u => (mem_sdiff.1 u.2.1).2 (by rw [corrupt_eq]; exact hj))
  · simp only [Stand.answer, Stand.move, host, answer]
    rcases ha : z.w.runs[c]? with _ | a
    · rfl
    · simp only [Run.take, h.prep a (List.mem_of_getElem? ha) (hc a ha)]; rfl
  · simp only [Stand.answer, Stand.move, host, answer]
    rcases ha : z.w.runs[c]? with _ | a
    · rfl
    · have e := h.prep a (List.mem_of_getElem? ha) (hc a ha)
      obtain ⟨lt, q⟩ := List.getElem?_eq_some_iff.1 ha
      have same : z.w.runs.set c { a with wait := none } = z.w.runs := by rw [← e, ← q]; exact List.set_getElem_self _
      simp only [e, same, Option.isSome_none, Bool.false_eq_true, false_and, if_false]; rfl
  · have e : State.answer realHooks (.next c r q) z.s = pure (.quiet, z.s) := by
      simp only [State.answer]
      rcases ha : z.s.runs[c]? with _ | a
      · rfl
      · simp only [Run.take, (h.online a (List.mem_of_getElem? ha) (hc a ha)).1]; rfl
    simp only [Stand.answer, Stand.move]
    rw [via e]; rfl
  · have e : State.open realHooks c ts m z.s = pure ((.quiet, []), z.s) := by
      simp only [State.open]
      split
      · rename_i a ha
        rw [(h.online a (List.mem_of_getElem? ha) (hc a ha)).2]
      · rfl
    simp only [Stand.answer, Stand.move]
    rw [e]
    exact congrArg (fun o => (pure (Response.quiet, { z with opened := o }) : X (Response G × Stand G))) (List.append_nil _)
  swap
  · have e : State.answer realHooks (.peek c r) z.s = pure (.other, z.s) := by
      simp only [State.answer]
      split
      · rename_i a k e
        obtain ⟨b, hb, u⟩ := h.waits _ (lookup_mem (Prod.mk.inj e).2)
        exact absurd (hc b hb) u.1.2
      · rfl
    simp only [Stand.answer, Stand.move]
    rw [via e]; rfl
  refine ⟨by cases y <;> exact Response.quiet, ?_, by cases y <;> rfl⟩
  rcases y with ⟨ts, msg⟩ | r
  · have e : State.openFour ((@rounds G (Bad.of z.fallen)).hooks (@realHooks (Bad.of z.fallen) G)) c ts msg x z.s = pure ((.quiet, []), z.s) := by
      simp only [State.openFour]
      split
      · rename_i a ha
        rw [(h.online a (List.mem_of_getElem? ha) (hc a ha)).2]
      · rfl
    simp only [roundMove, Sum.elim_inl, Stand.answer, Stand.move]
    rw [e]
    exact congrArg (fun o => (pure (Response.quiet, { z with opened := o }) : X (Response G × Stand G))) (List.append_nil _)
  · have e : @State.answer (Bad.of z.fallen) G _ _ ((@rounds G (Bad.of z.fallen)).hooks (@realHooks (Bad.of z.fallen) G)) (.fastNext c r x) z.s = pure (.quiet, z.s) := by
      simp only [State.answer]
      split
      · rename_i a k e
        obtain ⟨b, hb, u⟩ := h.waits _ (lookup_mem (Prod.mk.inj e).2)
        exact absurd (hc b hb) u.1.2
      · rfl
    simp only [roundMove, Sum.elim_inr, Stand.answer, Stand.move]
    rw [e]; rfl
theorem shows_all : ShowsAll := by
  intro G z a ha hp
  refine ⟨List.mem_map_of_mem (List.mem_filter.2 ⟨ha, by simp⟩), ?_⟩
  simp only [World.own, heldFrom, corrupt_at, Stand.history, Transcript.sid]
  cases a.transcript.past.getLast? with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some]
    rw [lookup_kept (fun I : SessionId G => a.party ∈ I.1.parties ∪ I.1.receivers) (fun (T : Table G) i => (T a.party i, T i a.party)) (by exact hp)]
    cases z.w.tables.lookup _ <;> rfl
theorem few_points_fit_all : FewPointsFitAll := by
  intro G F ρ c v fit hb
  let _ := Bad.of F
  have ok : G.Ok := ⟨fit.1, fun r => ⟨(fit.2 r).1, by rw [corrupt_at]; exact hb r, (fit.2 r).2.2⟩⟩
  obtain ⟨z, hz⟩ := zAt_deg ok ρ
  have z0 : z 0 = 1 := by rw [← zAt_zero (G := G) ρ, hz]; simp [curve, sum_range_succ']
  refine ⟨fun k => c k + z k • (v - c 0), by simp [z0], fun j hj => ?_⟩
  have : curve (G.f ρ) z (G.point j) = 0 := (hz _).symm.trans (Z_corrupt ok (by rwa [corrupt_at]))
  simp only [curve, smul_add, sum_add_distrib, smul_smul, ← sum_smul] at this ⊢
  simp only [smul_eq_mul] at this
  rw [this, zero_smul, add_zero]
end MoulinHelped.Adaptive.Witness
