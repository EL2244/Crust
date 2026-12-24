import MoulinHelped.Counted.Proof.Programs.LawMaskBase
import MoulinHelped.Proof.Approvals.CoreEarly
open MoulinMajority
noncomputable section
namespace MoulinHelped.Counted.Cheaters.Home
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Counted.Programs.Mask
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Approvals.Core (take_some hears_some)
variable {G : Setup} {β γ Q : Type} {R : Q → Type} {j : Party G}

def Homes (j : Party G) : PostCommit G β → Prop
  | .done _ | .fail => True
  | .send _ k => ∀ r l, Homes j (k r l)
  | .ask x k => (∀ key share, x = .store key share → j ∈ G.members key.committee) ∧ ∀ y, Homes j (k y)
theorem Homes.bind {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Homes j p) (u : ∀ a, Homes j (f a)) : Homes j (p >>= f) := by
  induction p with
  | done a => exact u a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem homes_then {p : Prop} {f : Unit → PostCommit G β} (h : p → Homes j (f ())) : Homes j (require p >>= f) := by
  unfold require; split_ifs with c
  exacts [h c, trivial]
theorem homes_require {p : Prop} : Homes j (require p : PostCommit G Unit) := by unfold require; split_ifs <;> trivial
theorem homes_fitted {s f l} : Homes j (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem homes_flight {m} : Homes j (exchange m : PostCommit G _) := fun _ _ => trivial
theorem homes_listing {i s e x step} : Homes j (listing i s e x step : PostCommit G _) := fun _ _ => trivial
theorem homes_opened {t i x step} : Homes j (openChecked t i x step) := homes_listing.bind fun _ => homes_fitted.bind fun _ => trivial
theorem homes_spread {t i n x more step} : Homes j (openBatched t i n x more step) :=
  homes_flight.bind fun _ => homes_fitted.bind fun _ => homes_listing.bind fun _ => homes_fitted.bind fun _ => trivial
theorem homes_ask {x : Ask} (h : ∀ key share, x ≠ .store key share) : Homes j (ask x : PostCommit G _) :=
  ⟨fun _ _ e => (h _ _ e).elim, fun _ => trivial⟩
theorem homes_storing {s key share} (h : j ∈ G.members key.committee) : Homes j (storing s key share) :=
  ⟨fun _ _ e => by cases e; exact h, fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
theorem homes_tagTest {t i of n x s more} : Homes j (tagTest t i of n x s more) :=
  have l {k y} : Homes j (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    homes_listing.bind fun _ => homes_fitted.bind fun _ => trivial
  l.bind fun _ => l.bind fun _ => l.bind fun _ => l.bind fun _ => homes_require
theorem homes_summed {l n x step own holds} : Homes j (summed l n x step own holds : PostCommit G _) := fun _ _ => trivial
theorem homes_short {t i pool ts m} : Homes j (fastSigning t i pool ts m) :=
  (homes_ask fun _ _ e => by cases e).bind fun _ => homes_summed.bind fun _ => (homes_ask fun _ _ e => by cases e).bind fun _ => homes_require.bind fun _ =>
    homes_summed.bind fun _ => homes_summed.bind fun _ => homes_summed.bind fun _ => trivial
theorem homes_keying {t : Task G} {rid no of} (h : j ∈ G.members t.committee) : Homes j (keygenFinish t j rid no of) :=
  homes_flight.bind fun _ => homes_opened.bind fun _ => (homes_ask fun _ _ e => by cases e).bind fun _ => (homes_ask fun _ _ e => by cases e).bind fun _ => homes_spread.bind fun _ =>
    homes_require.bind fun _ => homes_require.bind fun _ => homes_tagTest.bind fun _ => homes_storing h
theorem homes_handing {S key ρ no} : Homes j (resharing (.reshare S key ρ) j key ρ no) :=
  homes_flight.bind fun _ => homes_then fun u => homes_tagTest.bind fun _ => homes_storing u
theorem homes_loading {t key word told} : Homes j (openMaskedKey t j key word told) := homes_spread.bind fun _ => (homes_ask fun _ _ e => by cases e).bind fun _ => trivial
theorem homes_signing {t pool ts m} : Homes j (signing t j pool ts m) :=
  (homes_ask fun _ _ e => by cases e).bind fun _ => homes_flight.bind fun _ => homes_spread.bind fun _ => (homes_ask fun _ _ e => by cases e).bind fun _ => homes_require.bind fun _ =>
    homes_opened.bind fun _ => homes_opened.bind fun _ => homes_require.bind fun _ _ _ => trivial

def Waits (a : OnlineRun G) : Prop := ∀ k ∈ a.wait, ∀ r l, Homes a.party (k r l)
def Filed (s : State G) : Prop := (∀ y ∈ s.stored, y.1 ∈ G.members y.2.1.committee) ∧ ∀ y ∈ s.fast.waits, ∀ r l j, Homes j (y.2 r l)
def Late' (s : State G) : Prop := Filed s ∧ ∀ a ∈ s.runs, Waits a
theorem all_set {A : Type} {P : A → Prop} {l : List A} {c a} (h : ∀ b ∈ l, P b) (e : P a) : ∀ b ∈ l.set c a, P b :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (h b) fun u => u ▸ e
theorem all_add {A : Type} {P : A → Prop} {l : List A} {a} (h : ∀ b ∈ l, P b) (e : P a) : ∀ b ∈ l ++ [a], P b :=
  fun b m => (List.mem_append.1 m).elim (h b) fun u => List.mem_singleton.1 u ▸ e
theorem leaves_all {P : β → Prop} (h : ∀ a, P a) (p : Prog Q R β) : Leaves P p :=
  Cost.Sim.bind_ret p ▸ leaves_bind (leaves_any p) fun a _ => h a
theorem leaves_map {P : γ → Prop} {f : β → γ} {p : Prog Q R β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind h fun _ => id
theorem leaves_mono {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p :=
  Cost.Sim.bind_ret p ▸ leaves_bind h u
variable (w : Bool → X Vals)
abbrev hooks : Hooks G X := { realHooks with wideMask := w }
theorem settle_late {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G} (h : s.runs[c]? = some a) (i : Late' s)
    (g : Homes a.party p) : Leaves (fun r => Late' r.2) (State.settle (hooks w) c p s) := by
  induction p generalizing s with
  | done x =>
    refine ⟨i.1, ?_⟩
    change ∀ b ∈ s.runs.modify c _, _
    rw [List.modify_eq_set_getElem?, h]
    exact all_set i.2 (i.2 a (List.mem_of_getElem? h))
  | fail => exact i
  | send m k ih =>
    simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD]
    exact ⟨i.1, all_set i.2 fun k' u => by cases u; exact g⟩
  | ask x k ih =>
    simp only [State.settle, h, Option.elim, realHooks, id]
    refine leaves_bind (P := fun r => r.2.runs = s.runs ∧ Late' r.2) ?_ fun r e => ih r.1 (e.1 ▸ h) e.2 (g.2 r.1)
    cases x with
    | store key share => exact ⟨rfl, ⟨List.forall_mem_cons.2 ⟨g.1 _ _ rfl, i.1.1⟩, i.1.2⟩, i.2⟩
    | report key => exact ⟨rfl, i⟩
    | _ => exact leaves_map (leaves_all (fun _ => ⟨rfl, i⟩) _)
theorem settle_new {p : PostCommit G (Option ReadyBatch)} {s : State G} {l : List (OnlineRun G)} {d own n} (e : s.runs = l ++ [⟨j, d, own, [], none, none⟩])
    (e' : n = l.length) (i : Filed s) (i' : ∀ a ∈ l, Waits a) (g : Homes j p) :
    Leaves (fun r => Late' r.2) (State.settle (hooks w) n p s) :=
  settle_late w (a := ⟨j, d, own, [], none, none⟩) (by simp [e, e']) ⟨i, e ▸ all_add i' nofun⟩ g
theorem enter_late (e : Entry G) {s : State G} (i : Late' s) (m : ∀ ρ, e.transcript.task = .keygen ρ → e.party ∈ G.members ρ) :
    Leaves (fun r => Late' r.2) (State.enter (hooks w) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold State.enter
  cases t with
  | keygen ρ =>
    exact leaves_bind (leaves_map (P := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Homes j r.2) (leaves_all (fun _ =>
      by exact (homes_keying (t := .keygen ρ) (m ρ rfl)).bind fun _ => trivial) _)) fun r u => settle_new w rfl rfl i.1 i.2 u
  | batch S key K => exact settle_new w rfl rfl i.1 i.2 (homes_loading.bind fun _ => trivial)
  | reshare S key ρ => exact settle_new w rfl rfl i.1 i.2 (homes_handing.bind fun _ => trivial)
theorem next_late {s : State G} (i : Late' s) {c : ℕ} {a : OnlineRun G} {r} (h : s.runs[c]? = some a) {y tags apart p}
    (e : a.take tags apart r p = some y) :
    Leaves (fun r : Response G × State G => Late' r.2) (Sum.elim (fun x => pure (x, { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }))
      (State.settle (hooks w) c · { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }) y) := by
  have i' : Late' { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } := ⟨i.1, all_set i.2 nofun⟩
  obtain ⟨k, m, b, hk, -, ⟨x, rfl, -⟩ | ⟨rfl, -⟩⟩ := take_some e
  · exact i'
  · exact settle_late w (a := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
      (by simp [(List.getElem?_eq_some_iff.1 h).1]) i' (i.2 a (List.mem_of_getElem? h) k hk _ _)
def Plain (η : Hooks G X) : Prop := (∀ α (p : X α), η.lift p = p) ∧
  ∀ a f x s, Leaves (fun r : Vals × State G => r.2.stored = s.stored ∧ r.2.runs = s.runs ∧ r.2.fast.waits = s.fast.waits) (η.pad a f x s)
theorem plain_hooks : Plain (hooks (G := G) w) := ⟨fun _ _ => rfl, fun a f x s => by
  change Leaves _ (State.padded a f x s)
  unfold State.padded; dsimp only; split_ifs
  exacts [leaves_bind (leaves_any _) fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]⟩
theorem plain_bared : Plain (bared (G := G)) := ⟨fun _ _ => rfl, fun a f x s => by
  change Leaves _ (State.bare a f x s)
  unfold State.bare; split_ifs <;> exact ⟨rfl, rfl, rfl⟩⟩
theorem brief_late {η : Hooks G X} (u : Plain η) {c x} {p : PostCommit G Unit} {s : State G} (i : Late' s) (g : ∀ j, Homes j p) :
    Leaves (fun r => Late' r.2) (State.fastSettle η c x p s) := by
  induction p generalizing s with
  | done _ => exact i
  | fail => exact i
  | send f k _ =>
    rcases h : s.runs[c]? with _ | a <;> simp only [State.fastSettle, h, Option.elim]
    · exact i
    · exact leaves_map (leaves_mono (u.2 a f x s) fun r e => ⟨⟨e.1 ▸ i.1.1, List.forall_mem_cons.2 ⟨fun r l j => g j r l, e.2.2 ▸ i.1.2⟩⟩,
        all_set (e.2.1 ▸ i.2) (i.2 a (List.mem_of_getElem? h))⟩)
  | ask z k ih =>
    rcases h : s.runs[c]? with _ | a <;> simp only [State.fastSettle, h, Option.elim, u.1]
    · exact i
    refine leaves_bind (P := fun r => Late' r.2) ?_ fun r e => ih r.1 e fun j => (g j).2 r.1
    cases z with
    | store key share => exact ⟨⟨List.forall_mem_cons.2 ⟨(g a.party).1 _ _ rfl, i.1.1⟩, i.1.2⟩, i.2⟩
    | report key => exact i
    | _ => exact leaves_map (leaves_all (fun _ => i) _)
theorem opens_late {η : Hooks G X} (u : Plain η) {c ts m x} {s : State G} (i : Late' s) :
    Leaves (fun r => Late' r.2) (State.answer η (.fastSign c ts m x) s) := by
  simp only [State.answer]
  split
  · rename_i a h
    split
    · split_ifs
      any_goals exact i
      all_goals exact brief_late u ⟨i.1, all_add (all_set i.2 (by exact i.2 a (List.mem_of_getElem? h))) nofun⟩ fun _ => homes_short
    · exact i
  · exact i
theorem onward_late {η : Hooks G X} (u : Plain η) {c r x} {s : State G} (i : Late' s) :
    Leaves (fun r => Late' r.2) (State.answer η (.fastNext c r x) s) := by
  simp only [State.answer]
  split
  · rename_i a k h
    have e := Prod.mk.inj h
    obtain ⟨l, l', e', -⟩ := List.lookup_eq_some_iff.1 e.2
    exact brief_late u ⟨⟨i.1.1, fun y v => i.1.2 y (List.mem_of_mem_filter v)⟩, all_set i.2 (by exact i.2 a (List.mem_of_getElem? e.1))⟩
      (i.1.2 (c, k) (by simp [e']) r 0)
  · exact i
theorem after_late (x : OnlineMove G) {s : State G} (i : Late' s) : Leaves (fun r => Late' r.2) (State.answer (hooks w) x s) := by
  cases x with
  | ora z => exact fun _ => i
  | look => exact i
  | fastSign => exact opens_late (plain_hooks w) i
  | fastNext => exact onward_late (plain_hooks w) i
  | peek c r =>
    simp only [State.answer]
    split
    exacts [leaves_map (leaves_all (fun _ => i) _), i]
  | next c r p =>
    simp only [State.answer]
    split
    · split
      · exact next_late w i ‹_› ‹_›
      · exact i
    · exact i
  | sign c ts m =>
    simp only [State.answer]
    split
    · rename_i a h
      split
      · have u := i.2 a (List.mem_of_getElem? h)
        split_ifs
        any_goals exact i
        all_goals
          refine settle_new w rfl List.length_set.symm (by exact i.1) (all_set i.2 (by exact u)) (homes_signing.bind fun _ => trivial)
      · exact i
    · exact i

def Early' (z : World G) : Prop := ∀ a ∈ z.runs, a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers
abbrev modes : Mode G (StateT (State G) X) := mode (hooks w) fun _ _ _ => pure 0
theorem leaves_then {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {s} {P : β × State G → Prop} {U : γ × State G → Prop}
    (h : Leaves P (p s)) (h' : ∀ a s', P (a, s') → Leaves U (f a s')) : Leaves U ((p >>= f) s) := leaves_bind h fun r u => h' r.1 r.2 u
theorem after_make {d : Transcript G} {ρ} (e : d.afterCommit.task = .keygen ρ) : d.task = .keygen ρ := by
  obtain ⟨_ | ⟨S, key, K, _ | _, w, T⟩ | _, past⟩ := d
  exacts [e, e, by simp [Transcript.afterCommit, Task.slots, Task.afterCommit] at e, e]
theorem settle_early {z : World G} {s : State G} {c} {a : PrepRun G} (q) (i : Early' z) (i' : Late' s) (m : a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers) :
    Leaves (fun y => Early' y.1.2 ∧ Late' y.2) (z.settle (modes w) c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact ⟨all_set i m, i'⟩
  | send => exact ⟨all_set i m, i'⟩
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact ⟨all_set i m, i'⟩
    rw [pass_eq (h := hI)]
    refine leaves_then (P := fun y => Early' y.1 ∧ y.2 = s) ?_ fun z' s' u => ?_
    · unfold World.firstAt; split_ifs <;> exact ⟨all_set i m, rfl⟩
    · obtain ⟨e, rfl⟩ := u
      exact leaves_map (leaves_mono (enter_late w _ i' fun ρ e => by
        rw [show a.transcript.task = .keygen ρ from after_make e] at m; exact (mem_union.1 m).resolve_right (notMem_empty _)) fun _ u => ⟨e, u⟩)
theorem move_keeps (x : Move G) {z : World G} {s : State G} (i : Early' z) (i' : Late' s) :
    Leaves (fun y => Early' y.1.2 ∧ Late' y.2) (answer Task.plan (modes w) x z s) := by
  cases x with
  | online x => exact leaves_bind (after_late w x i') fun _ u => ⟨i, u⟩
  | look => exact ⟨i, i'⟩
  | start j t =>
    rw [answer_start]
    refine leaves_then (P := fun y => y.2 = s) rfl fun b s' u => ?_
    cases u
    split_ifs with c
    · exact ⟨all_add i (mem_sdiff.1 c.2.1).1, i'⟩
    · exact ⟨i, i'⟩
  | abort e =>
    rw [answer_stop]
    rcases ha : z.runs[e]? with _ | a
    exacts [⟨i, i'⟩, ⟨all_set i (i a (List.mem_of_getElem? ha)), i'⟩]
  | reply e r p =>
    rcases hh : z.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact ⟨i, i'⟩
    obtain ⟨a, ha, ⟨x, rfl, n⟩ | ⟨k, m, b, l, hk, hm, rfl, -⟩⟩ := hears_some hh
    · rw [answer_reply_word _ _ _ ha hh]; exact ⟨all_set i (i a (List.mem_of_getElem? ha)), i'⟩
    rw [answer_reply _ _ _ ha hh]
    refine leaves_then (P := fun y => Early' y.1 ∧ y.2 = s) ?_ fun z₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact ⟨i, rfl⟩
      · dsimp only; split_ifs
        exacts [⟨i, rfl⟩, fun _ => ⟨i, rfl⟩]
    obtain ⟨e₁, rfl⟩ := u
    refine leaves_then (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
    · split_ifs
      exacts [fun _ => rfl, rfl]
    cases u
    exact settle_early w _ e₁ i' (i a (List.mem_of_getElem? ha))
def Housed (z : GameState G) : Prop := Early' z.1 ∧ Late' z.2
theorem housed_init : Housed (GameState.init : GameState G) := ⟨nofun, ⟨nofun, nofun⟩, nofun⟩
theorem bare_keeps (x : StepCall G) (z : GameState G) (i : Housed z) : Leaves (fun y => Housed y.2) (x.answer z) := by
  obtain ⟨z, s⟩ := z
  cases x with
  | move x => exact leaves_map (move_keeps (fun _ => drawWideMask) x i.1 i.2)
  | fastSign => exact leaves_map (leaves_mono (opens_late plain_bared i.2) fun _ u => ⟨i.1, u⟩)
  | fastNext => exact leaves_map (leaves_mono (onward_late plain_bared i.2) fun _ u => ⟨i.1, u⟩)
  | reply c r p d v =>
    simp only [StepCall.answer]
    split
    · rename_i a h
      have u := i.1 a (List.mem_of_getElem? h)
      split
      · exact leaves_map (settle_early _ _ i.1 i.2 u)
      · exact ⟨all_set i.1 u, i.2⟩
    · exact i
  | next c r p =>
    simp only [StepCall.answer]
    split
    · split
      · exact leaves_map (leaves_mono (next_late (fun _ => drawWideMask) i.2 ‹_› ‹_›) fun _ u => ⟨i.1, u⟩)
      · exact i
    · exact i
end MoulinHelped.Counted.Cheaters.Home
