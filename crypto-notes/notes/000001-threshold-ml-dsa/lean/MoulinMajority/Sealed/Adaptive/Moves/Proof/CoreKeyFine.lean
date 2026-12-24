import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMoves
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyRun
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Lens G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (sendP eval_send eval_hear)
variable {or : Oracles} {σ : Streams G} {τ : Party G → Vals → Mac} {ok : Party G → Vals → Mac → Bool} {t : Task G} {m : Memory G}

/-! ## The steps of a key run, evaluated -/
theorem onward_at (a : Phase G) (p) : Hop.eval (answers or σ τ ok) (onward t m a p) = let y := Hop.eval or (asking a.own p)
    ((sendP τ a y.1).1, { m with phases := update m.phases 0 (some (sendP τ a y.1).2) }, y.2) := by
  rw [onward, eval_bind, eval_bind, OnBytes.Core.eval_send]
  have : Hop.eval (answers or σ τ ok) ((asking a.own p).via fun z => call (Need.ora (G := G) z)) = Hop.eval or (asking a.own p) := by
    generalize asking a.own p = q
    induction q with
    | ret => rfl
    | draw q k ih => exact ih _
    | ask x k ih => exact ih _
  rw [this]; rfl
/-- The run before the commit point after it has taken a reply. -/
def tookKey (t : Task G) (a : Batch G) (r : Broadcast G) (h : Bool → Party G → Vals) : Batch G :=
  { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none, own := ⟨a.own.streams, t.receives a.transcript.past.length a.own.received h, a.own.dither⟩ }
theorem eval_replied_late {share rid w r h tags a} (e : m.phases 0 = some a) : Hop.eval (answers or σ τ ok) (replied i t m share rid w r h tags) =
    match Sessions.took a r h fun j e => ok j e (tags j) with
    | some (.inr p) => Hop.eval (answers or σ τ ok) (onward t m { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none } p)
    | _ => ((.quiet, 0), m, none) := by
  rw [replied]; simp only [e]; rw [eval_bind, eval_hear]
  rcases Sessions.took a r h fun j e => ok j e (tags j) with _ | _ | _ <;> rfl
theorem eval_replied_early {share rid w r h tags a} (e : m.phases 0 = none) (e' : m.batch = some a) :
    Hop.eval (answers or σ τ ok) (replied i t m share rid w r h tags) = match Sessions.took a r h fun j e => ok j e (tags j) with
    | some (.inr (.done κ)) => Hop.eval (answers or σ τ ok) (entered i t m share rid w (tookKey t a r h) κ)
    | some (.inr p) => ((sendP τ (tookKey t a r h) p).1, { m with batch := some (sendP τ (tookKey t a r h) p).2 }, none)
    | _ => ((.quiet, 0), m, none) := by
  rw [replied]; simp only [e, e']; rw [eval_bind, eval_hear]
  rcases Sessions.took a r h fun j e => ok j e (tags j) with _ | _ | p
  · rfl
  · rfl
  cases p
  · rfl
  all_goals (dsimp only; rw [eval_map, OnBytes.Core.eval_send]; rfl)
theorem eval_dealt : Hop.eval (answers or σ τ ok) (dealt i t) = let a : Batch G := ⟨i, ⟨t, [{}]⟩, ⟨σ, 0, 0⟩, [], none, none⟩
    ((sendP τ a (OnBytes.Core.second t i)).1, { batch := some (sendP τ a (OnBytes.Core.second t i)).2 }) := by
  rw [dealt, eval_bind, eval_each, eval_bind, OnBytes.Core.eval_send]; rfl
/-- The run and the steps after the commit point of a key run. -/
def enteredAt (i : Party G) (t : Task G) (share : Vals) (rid : Dig) (w : Vals) (a : Batch G) (κ : PrepResult G) : Phase G × PostCommit G (Option ReadyBatch) :=
  let out := κ.out i a.own + Pi.single .pad (padOver i t.parties a.own.streams .online)
  match t with
  | .reshare S key ρ => (⟨i, a.transcript, fun x => if i ∉ S then (if x = .keyMask then out x else 0) else match x with
      | .key => share | .pad => out .pad - out .part | .checkCoin | .blind => out x | _ => 0, [], none, none⟩, (fun _ => none) <$> resharing t i key ρ (code rid))
  | _ => (⟨i, a.transcript, out + Pi.single .wideMask w, [], none, none⟩, (fun _ => none) <$> keygenFinish t i rid (code rid) (code rid))
theorem entered_eq (b : ¬ isBatch t) {share rid w a κ} : entered i t m share rid w a κ =
    onward t { m with batch := some a } (enteredAt i t share rid w a κ).1 (enteredAt i t share rid w a κ).2 := by
  cases t <;> first | rfl | exact (b rfl).elim

/-! ## The memory of a key run that has sent -/
/-- Before the commit point, after n replies. -/
def Before (t : Task G) (i : Party G) (σ : Streams G) (n : ℕ) (m : Memory G) : Prop := m.phases 0 = none ∧ ∃ a s k, m.batch = some a ∧ a.party = i ∧
  a.transcript.task = t ∧ Sessions.Rooted a.transcript.past ∧ a.transcript.past.length = n ∧ a.own.streams = σ ∧ a.own.dither = 0 ∧ a.wait = some k ∧
  a.log.head? = some (s, s.body a.own) ∧ Along (KeyEarly t) (fun n _ => n = lockK t + 1) n (.send s k) ∧ (n = 1 → a.own.received = 0 ∧ .send s k = OnBytes.Core.second t i)
/-- After it. -/
def After (t : Task G) (i : Party G) (m : Memory G) : Prop := ∃ b s k, m.phases 0 = some b ∧ b.party = i ∧ b.transcript.task = t ∧
  Sessions.Rooted b.transcript.past ∧ b.wait = some k ∧ b.log.head? = some (s, s.body b.own) ∧ b.result = none
theorem took_all {O Q β : Type} {R : Q → Type} {a : Run G O O Q R β} {k s b r h p} (w : a.wait = some k) (hd : a.log.head? = some (s, b))
    (e : Sessions.took a r h (fun _ _ => true) = some (.inr p)) : p = k r (OnBytes.Core.entries s r h) ∧ (s.lists → OnBytes.Core.entries s r h a.party = b.entry a.party) := by
  by_cases own : s.lists → OnBytes.Core.entries s r h a.party = b.entry a.party
  · rw [OnBytes.Core.took_pass w hd own] at e; cases e; exact ⟨rfl, own⟩
  · rw [OnBytes.Core.took_fail w hd own] at e; cases e
theorem sent_send {O Q β : Type} {R : Q → Type} {a : Run G O O Q R β} {p b} (e : (sendP τ a p).1.1 = .sent b) : ∃ s k, p = .send s k := by
  cases p <;> first | exact ⟨_, _, rfl⟩ | cases e
theorem along_second (b : ¬ isBatch t) (ok : t.Ok) : Along (KeyEarly t) (fun n _ => n = lockK t + 1) 1 (OnBytes.Core.second t i) := by
  have := along_keyRun (i := i) b ok
  cases t with
  | batch => exact (b rfl).elim
  | _ => exact this.2 {} 0
theorem after_onward {a : Phase G} {p b} (seat : a.party = i) (task : a.transcript.task = t) (rt : Sessions.Rooted a.transcript.past) (res : a.result = none)
    (e : (Hop.eval (answers or σ τ ok) (onward t m a p)).1.1 = .sent b) : After t i (Hop.eval (answers or σ τ ok) (onward t m a p)).2.1 := by
  rw [onward_at] at e ⊢
  obtain ⟨s, k, v⟩ := sent_send e
  dsimp only; rw [v]
  exact ⟨Sessions.next a a.own (.send s k), s, k, by dsimp only; rw [update_self]; rfl, seat, task, rt, rfl, rfl, res⟩
theorem key_fine (b : ¬ isBatch o.t) (ok : o.t.Ok) (s : Goes g o σ H) :
    Before o.t o.x.i σ (H.length + 1) (keyRun g o σ H).2.1 ∨ After o.t o.x.i (keyRun g o σ H).2.1 := by
  induction H with
  | nil =>
    obtain ⟨bd, s⟩ := s
    simp only [keyRun, eval_dealt] at s ⊢
    obtain ⟨m, k, v⟩ := sent_send s
    rw [v]
    exact .inl ⟨rfl, _, m, k, rfl, rfl, rfl, ⟨[], rfl⟩, rfl, rfl, rfl, rfl, rfl, v ▸ along_second b ok, fun _ => ⟨rfl, v.symm⟩⟩
  | cons e H ih =>
    have ih := ih s.tail
    obtain ⟨bd, s'⟩ := id s
    rw [key_cons s.tail] at s' ⊢
    generalize (keyRun g o σ H).2.1 = m at *
    rcases ih with ⟨h0, a, s₀, k, hb, seat, task, rt, len, st, di, w, hd, al, -⟩ | ⟨a, s₀, k, h0, seat, task, rt, w, hd, res⟩
    · rw [eval_replied_early h0 hb] at s' ⊢
      rcases v : Sessions.took a e.1 e.2.1 (fun _ _ => true) with _ | _ | p <;> rw [v] at s' <;> try cases s'
      obtain ⟨rfl, -⟩ := took_all w hd v
      have al' := al.2 e.1 (OnBytes.Core.entries s₀ e.1 e.2.1)
      generalize k e.1 (OnBytes.Core.entries s₀ e.1 e.2.1) = p at *
      rcases p with κ | _ | ⟨s₁, k₁⟩ | ⟨y, _⟩
      · dsimp only at s' ⊢
        rw [entered_eq b] at s' ⊢
        refine .inr (after_onward ?_ ?_ ?_ ?_ s') <;> unfold enteredAt <;> split <;> first | rfl | exact rt.cons
      · cases s'
      · exact .inl ⟨h0, _, s₁, k₁, rfl, seat, rfl, rt.cons, by simp [sendP, Sessions.next, tookKey, len], st, di, rfl, rfl, al', fun c => by simp at c⟩
      · exact y.elim
    · rw [eval_replied_late h0] at s' ⊢
      rcases v : Sessions.took a e.1 e.2.1 (fun _ _ => true) with _ | _ | p <;> rw [v] at s' <;> try cases s'
      exact .inr (after_onward seat rfl rt.cons res s')
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
