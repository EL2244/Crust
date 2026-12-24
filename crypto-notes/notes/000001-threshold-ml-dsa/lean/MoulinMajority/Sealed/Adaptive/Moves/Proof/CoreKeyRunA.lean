import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreBase
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Rounds
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Still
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Passes' echoIn madeBy scriptOf lockAt sendP eval_send eval_hear took_clear took_stop clears_late clears_early sent_tags next_party)
abbrev Owned (i : Party G) (m : Memory G) : Prop := OnBytes.Core.Owned i m
abbrev Kin (y y' : Response G) : Prop := OnBytes.Core.Kin y y'

/-! ## One inner step of a key run -/
variable {ω : Oracles} {σ σ' : Streams G} {τ τ' : Party G → Vals → Mac} {ok ok' : Party G → Vals → Mac → Bool} {i : Party G} {t : Task G} {m m' : Memory G}
  {share share' wd wd' : Vals} {rid : Dig} {r : Broadcast G} {h : Bool → Party G → Vals} {tags : Party G → Mac}
/-- The steps up to the next message, and the share that they store. -/
def stow (ω : Oracles) (own : OutputShares) (p : PostCommit G α) : PostCommit G α × Option (KeyInfo × Vals) := Hop.eval ω (asking own p)
theorem stow_store (own key share) (k : Unit → PostCommit G α) :
    stow ω own (.ask (.store key share) k) = ((stow ω own (k ())).1, some (key, share own)) := eval_map ..
theorem stow_ask (own) {x : Ask} (n : ∀ key share, x ≠ .store key share) (k : x.Ans → PostCommit G α) :
    stow ω own (.ask x k) = stow ω own (k (Hop.eval ω (answered x))) := by
  cases x <;> first | exact (n _ _ rfl).elim | exact eval_bind ..
theorem stow_send (own s) (k) : stow ω own (.send s k : PostCommit G α) = (.send s k, none) := rfl
theorem stow_fail (own) : stow ω own (.fail : PostCommit G α) = (.fail, none) := rfl
theorem stow_done (own) (b : α) : stow ω own (.done b : PostCommit G α) = (.done b, none) := rfl
theorem stow_own (own own') (p : PostCommit G α) : (stow ω own' p).1 = (stow ω own p).1 ∧ (stow ω own' p).2.map (·.1) = (stow ω own p).2.map (·.1) := by
  induction p with
  | ask x k ih =>
    by_cases c : ∃ key share, x = .store key share
    · obtain ⟨key, share, rfl⟩ := c
      rw [stow_store, stow_store]; exact ⟨(ih ()).1, rfl⟩
    · rw [stow_ask _ fun a b e => c ⟨a, b, e⟩, stow_ask _ fun a b e => c ⟨a, b, e⟩]; exact ih _
  | _ => exact ⟨rfl, rfl⟩
def onwardP (ω : Oracles) (τ : Party G → Vals → Mac) (m : Memory G) (a : Phase G) (p : PostCommit G (Option ReadyBatch)) : Moved G :=
  let y := stow ω a.own p; let z := sendP τ a y.1; (z.1, { m with phases := update m.phases 0 (some z.2) }, y.2)
theorem eval_onwardP (a p) : Hop.eval (answers ω σ τ ok) (onward t m a p) = onwardP ω τ m a p := by
  rw [onward, eval_bind, eval_via, eval_bind, OnBytes.Core.eval_send]; rfl
/-- The runs after they have taken the reply r. -/
def lateBy (t : Task G) (a : Phase G) (r : Broadcast G) : Phase G := { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none }
def earlyBy (t : Task G) (a : Batch G) (r : Broadcast G) (h : Bool → Party G → Vals) : Batch G := { a with
  transcript := ⟨t, r :: a.transcript.past⟩, wait := none, own := ⟨a.own.streams, t.receives a.transcript.past.length a.own.received h, a.own.dither⟩ }
/-- The steps after the commit point. -/
def finish (i : Party G) (t : Task G) (rid : Dig) : PostCommit G (Option ReadyBatch) := match t with
  | .keygen _ => (fun _ => none) <$> keygenFinish t i rid (code rid) (code rid)
  | .reshare _ key ρ => (fun _ => none) <$> resharing t i key ρ (code rid)
  | _ => .fail
theorem entered_batch (b : isBatch t) (a κ) : Hop.eval (answers ω σ τ ok) (entered i t m share rid wd a κ) = ((.quiet, 0), { m with batch := some a }, none) := by
  cases t <;> first | rfl | cases b
theorem entered_key (b : ¬ isBatch t) (κ) : ∃ own : Vals → Vals → Batch G → OutputShares, ∀ σ τ ok m share wd a, Hop.eval (answers ω σ τ ok) (entered i t m share rid wd a κ) =
      onwardP ω τ { m with batch := some a } ⟨i, a.transcript, own share wd a, [], none, none⟩ (finish i t rid) := by
  cases t with
  | batch => exact (b rfl).elim
  | keygen => exact ⟨_, fun _ _ _ _ _ _ _ => eval_onwardP ..⟩
  | reshare => exact ⟨_, fun _ _ _ _ _ _ _ => eval_onwardP ..⟩
theorem replied_late {a} (e : m.phases 0 = some a) : Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags) =
    match Sessions.took a r h fun j e => ok j e (tags j) with
    | some (.inr p) => onwardP ω τ m (lateBy t a r) p
    | _ => ((.quiet, 0), m, none) := by
  simp only [replied, e, eval_bind, eval_hear]
  rcases Sessions.took _ _ _ _ with _ | y | p
  exacts [rfl, rfl, eval_onwardP ..]
theorem replied_early {a} (e' : m.phases 0 = none) (e : m.batch = some a) : Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags) =
    match Sessions.took a r h fun j e => ok j e (tags j) with
    | some (.inr (.done κ)) => Hop.eval (answers ω σ τ ok) (entered i t m share rid wd (earlyBy t a r h) κ)
    | some (.inr p) => ((sendP τ (earlyBy t a r h) p).1, { m with batch := some (sendP τ (earlyBy t a r h) p).2 }, none)
    | _ => ((.quiet, 0), m, none) := by
  simp only [replied, e, e', eval_bind, eval_hear]
  rcases Sessions.took _ _ _ _ with _ | y | p
  · rfl
  · rfl
  cases p with
  | done κ => rfl
  | ask x => exact x.elim
  | fail => rfl
  | send s k => exact (eval_map ..).trans (by rw [OnBytes.Core.eval_send]; rfl)
theorem replied_none (e' : m.phases 0 = none) (e : m.batch = none) : Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags) = ((.quiet, 0), m, none) := by
  simp only [replied, e, e']; rfl
theorem onward_tags {a : Phase G} (e : a.party = i) (p) (b) (v : (onwardP ω τ m a p).1.1 = .sent b) :
    (onwardP ω τ m a p).1.2 = if i ∈ echoIn (onwardP ω τ m a p).2.1 0 then fun j => τ j (b.entry j) else 0 :=
  sent_tags a e _ (fun s k v => by simp [onwardP, echoIn, lastOf, sendP, v, Sessions.next]) b v
/-- A reply that passes acts as under tests that all pass, but for the tags. -/
theorem replied_pass (own : Owned i m) (p : Passes' m 0 i r h tags ok) :
    let y := Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags)
    let y' := Hop.eval (answers ω σ' (fun _ _ => 0) fun _ _ _ => true) (replied i t m share rid wd r h 0)
    y.1.1 = y'.1.1 ∧ y.2 = y'.2 ∧ ∀ b, y.1.1 = .sent b → y.1.2 = if i ∈ echoIn y.2.1 0 then fun j => τ j (b.entry j) else 0 := by
  intro y y'
  rcases e' : m.phases 0 with _ | b
  swap
  · have u := (clears_late own e').1 p
    simp only [y, y', replied_late e', took_clear u, took_clear (f := fun _ _ => true) fun y v => ⟨(u y v).1, fun _ _ => rfl⟩]
    rcases b.wait with _ | κ'
    · exact ⟨rfl, rfl, nofun⟩
    rcases b.log.head? with _ | y
    · exact ⟨rfl, rfl, nofun⟩
    exact ⟨rfl, rfl, onward_tags (a := lateBy t b r) (own.2.1 0 b e') _⟩
  rcases e : m.batch with _ | a
  · simp only [y, y', replied_none e' e]; exact ⟨trivial, trivial, nofun⟩
  have u := (clears_early own e' e).1 p
  simp only [y, y', replied_early e' e, took_clear u, took_clear (f := fun _ _ => true) fun y v => ⟨(u y v).1, fun _ _ => rfl⟩]
  rcases a.wait with _ | κ'
  · exact ⟨rfl, rfl, nofun⟩
  rcases a.log.head? with _ | y
  · exact ⟨rfl, rfl, nofun⟩
  simp only [Option.bind_some, Option.map_some]
  generalize κ' r _ = q
  cases q with
  | done z =>
    dsimp only
    cases t with
    | batch => exact ⟨rfl, rfl, nofun⟩
    | _ => simp only [entered, eval_onwardP]; exact ⟨rfl, rfl, onward_tags rfl _⟩
  | send s k => exact ⟨rfl, rfl, sent_tags (earlyBy t a r h) (own.1 a e) _ fun s k v => by cases v; simp [echoIn, lastOf, sendP, e', Sessions.next]⟩
  | fail => exact ⟨rfl, rfl, nofun⟩
  | ask x => exact x.elim
theorem replied_fail (own : Owned i m) (p : ¬ Passes' m 0 i r h tags ok) :
    Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags) = ((.quiet, 0), m, none) := by
  rcases e' : m.phases 0 with _ | b
  · rcases e : m.batch with _ | a
    · exact replied_none e' e
    rw [replied_early e' e]
    rcases took_stop (mt (clears_early own e' e).2 p) with ⟨u, -⟩ | ⟨y, u⟩ <;> rw [u]
  · rw [replied_late e']
    rcases took_stop (mt (clears_late own e').2 p) with ⟨u, -⟩ | ⟨y, u⟩ <;> rw [u]
theorem owned_replied (own : Owned i m) : Owned i (Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags)).2.1 := by
  rcases e : m.batch with _ | a
  · rw [replied_none (own.2.2 e 0) e]; exact own
  rcases e' : m.phases 0 with _ | b
  · rw [replied_early e' e]
    rcases Sessions.took _ _ _ _ with _ | y | p
    · exact own
    · exact own
    have ea : Owned i { m with batch := some (earlyBy t a r h) } := own.early (own.1 a e)
    cases p with
    | done z =>
      dsimp only
      cases t with
      | batch => exact ea
      | _ => simp only [entered, eval_onwardP]; exact ea.late rfl (next_party ..)
    | ask x => exact x.elim
    | send s k => exact own.early (own.1 a e)
    | fail => exact ea
  · rw [replied_late e']
    rcases Sessions.took _ _ _ _ with _ | y | p
    · exact own
    · exact own
    · exact own.late (by rw [e]; rfl) ((next_party ..).trans (own.2.1 0 b e'))
theorem shade_onward (sh : Shade m m') {a a' : Phase G} (l : Like a a') (p) : Kin (onwardP ω τ m a p).1.1 (onwardP ω τ' m' a' p).1.1 ∧
    Shade (onwardP ω τ m a p).2.1 (onwardP ω τ' m' a' p).2.1 ∧ (onwardP ω τ' m' a' p).2.2.map (·.1) = (onwardP ω τ m a p).2.2.map (·.1) := by
  obtain ⟨e₁, e₂⟩ := stow_own (ω := ω) a.own a'.own p
  obtain ⟨u₁, u₂, -⟩ := l.send τ τ' (stow ω a.own p).1
  simp only [onwardP, e₁]
  exact ⟨u₁, sh.late u₂, e₂⟩
/-- Steps read replies alone, and keep the streams of the run. -/
theorem shade_replied (sh : Shade m m') (own : Owned i m) (last : lastOf m' 0 = lastOf m 0)
    (alike : ∀ j ∈ (echoIn m 0).erase i, ∀ e, ok' j e (tags j) = ok j e (tags j)) :
    let y := Hop.eval (answers ω σ τ ok) (replied i t m share rid wd r h tags)
    let y' := Hop.eval (answers ω σ' τ' ok') (replied i t m' share' rid wd' r h tags)
    Kin y.1.1 y'.1.1 ∧ Shade y.2.1 y'.2.1 ∧ y'.2.2.map (·.1) = y.2.2.map (·.1) ∧
      ∀ b ∈ y'.2.1.batch, ∃ b₀ ∈ m'.batch, b.own.streams = b₀.own.streams := by
  intro z z'
  have idle' : Kin (.quiet : Response G) .quiet ∧ Shade m m' ∧ (none : Option KeyInfo) = none ∧ ∀ b ∈ m'.batch, ∃ b₀ ∈ m'.batch, b.own.streams = b₀.own.streams :=
    ⟨.quiet, sh, rfl, fun b u => ⟨b, u, rfl⟩⟩
  obtain ⟨v, v'⟩ | ⟨b, b', v, v', lb⟩ := sh.2 0
  · obtain ⟨e, e'⟩ | ⟨a, a', e, e', lk, rc⟩ := sh.1
    · simp only [z, z']; rw [replied_none v e, replied_none v' e']; exact idle'
    simp only [z, z', replied_early v e, replied_early v' e']
    simp only [lastOf, echoIn, v, v', e, e', if_true] at last alike
    rw [lk.took (by simpa [Option.map_map, comp_def] using congrArg (Option.map (·.2.2.2)) last) fun y w j u x => alike j (by rw [w, ← own.1 a e]; exact u) x]
    rcases Sessions.took _ _ _ _ with _ | y | p
    · exact idle'
    · exact idle'
    have lt : Like (earlyBy t a r h) (earlyBy t a' r h) := ⟨lk.1, by simp only [earlyBy, lk.2], rfl, lk.4, lk.5⟩
    have rt : (earlyBy t a' r h).own.received = (earlyBy t a r h).own.received := by simp only [earlyBy, lk.2, rc]
    have s₁ : Shade { m with batch := some (earlyBy t a r h) } { m' with batch := some (earlyBy t a' r h) } := ⟨.inr ⟨_, _, rfl, rfl, lt, rt⟩, sh.2⟩
    cases p with
    | done y =>
      dsimp only
      by_cases kb : isBatch t
      · rw [entered_batch kb, entered_batch kb]; exact ⟨.quiet, s₁, rfl, fun b u => by cases u; exact ⟨a', e', rfl⟩⟩
      obtain ⟨f, hf⟩ := entered_key (ω := ω) (i := i) (rid := rid) kb y
      rw [hf, hf]
      obtain ⟨u₁, u₂, u₃⟩ := shade_onward (ω := ω) (τ := τ) (τ' := τ') s₁ (a := ⟨i, (earlyBy t a r h).transcript, f share wd (earlyBy t a r h), [], none, none⟩)
        (a' := ⟨i, (earlyBy t a' r h).transcript, f share' wd' (earlyBy t a' r h), [], none, none⟩) ⟨rfl, lt.2, rfl, rfl, rfl⟩ (finish i t rid)
      exact ⟨u₁, u₂, u₃, fun b u => by cases u; exact ⟨a', e', rfl⟩⟩
    | ask x => exact x.elim
    | send s k =>
      obtain ⟨u₁, u₂, -⟩ := lt.send τ τ' (.send s k)
      exact ⟨u₁, ⟨.inr ⟨_, _, rfl, rfl, u₂, rt⟩, sh.2⟩, rfl, fun b u => by cases u; exact ⟨a', e', rfl⟩⟩
    | fail => exact ⟨.quiet, s₁, rfl, fun b u => by cases u; exact ⟨a', e', rfl⟩⟩
  · simp only [z, z', replied_late v, replied_late v']
    simp only [lastOf, echoIn, v, v'] at last alike
    rw [lb.took (by simpa [Option.map_map, comp_def] using congrArg (Option.map (·.2.2.2)) last) fun y w j u x => alike j (by rw [w, ← own.2.1 0 b v]; exact u) x]
    rcases Sessions.took _ _ _ _ with _ | y | p
    · exact idle'
    · exact idle'
    · obtain ⟨u₁, u₂, u₃⟩ := shade_onward (ω := ω) (τ := τ) (τ' := τ') sh (a := lateBy t b r) (a' := lateBy t b' r) ⟨lb.1, by simp only [lateBy, lb.2], rfl, lb.4, lb.5⟩ p
      exact ⟨u₁, u₂, u₃, idle'.2.2.2⟩
theorem dealt_form : Hop.eval (answers ω σ τ ok) (dealt i t) =
    let z := sendP τ (OnBytes.Core.begun σ t i) (OnBytes.Core.second t i); (z.1, { batch := some z.2 }) := by
  simp only [dealt, eval_bind, eval_each, eval_call, eval_pure, OnBytes.Core.eval_send]; rfl
/-- The deal of round 2 carries no tag, and is the plan's entry on the streams alone. -/
theorem dealt_eval (kb : ¬ isBatch t) : let y := Hop.eval (answers ω σ τ ok) (dealt i t)
    y = Hop.eval (answers ω σ (fun _ _ => 0) fun _ _ _ => true) (dealt i t) ∧
    y.1 = (.sent { deal := fun b => t.plan.entry t i ⟨σ, 0, 0⟩ b }, 0) ∧ Owned i y.2 ∧ echoIn y.2 0 = ∅ ∧ ∀ b ∈ y.2.batch, b.own = ⟨σ, 0, 0⟩ := by
  obtain ⟨k, e⟩ := party_deal (i := i) kb
  have e : OnBytes.Core.second t i = _ := e
  simp only [dealt_form, e]
  exact ⟨by simp [sendP, OnBytes.Core.tagsOf], by simp [sendP, OnBytes.Core.tagsOf, Sessions.word, OnBytes.Core.begun],
    ⟨fun _ v => by cases v; rfl, nofun, nofun⟩, rfl, fun _ v => by cases v; rfl⟩
theorem shade_dealt (_ : ¬ isBatch t) : Shade (Hop.eval (answers ω σ τ ok) (dealt i t)).2 (Hop.eval (answers ω σ' τ' ok') (dealt i t)).2 := by
  obtain ⟨-, u₂, u₃, u₄⟩ := OnBytes.Core.Like.send (a := OnBytes.Core.begun σ t i) (a' := OnBytes.Core.begun σ' t i) ⟨rfl, rfl, rfl, rfl, rfl⟩ τ τ' (OnBytes.Core.second t i)
  simp only [dealt_form]
  exact ⟨.inr ⟨_, _, rfl, rfl, u₂, by rw [u₃, u₄]; rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
