import Graupel.Turns.Crew.Statement.OnRequest
import Graupel.Turns.Crew.Proof.Hosting
import Graupel.Turns.Request.Proof.Filed
import Graupel.Turns.Request.Proof.Transfer
/-! # Graupel by turns on request: where kept shares are filed, and when they are dropped -/
noncomputable section
namespace Graupel.Turns.Crew.Held
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.OnRequest (Store Tracks Signing Effect Last step_effect step_last leaves_and serve serve_session serve_response)
open Graupel.Proof.Text (leaves_then leaves_via)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes}

/-- The command or message that gives one of Graupel's inputs. -/
def source : Graupel.Input → Command Graupel.types ⊕ Graupel.Input | .start t => .inl (.other (.inl t)) | x => .inr x
theorem input_source {x} (h : NoSign x) (p) : Graupel.input p (source x) = some x := by cases x <;> first | rfl | exact h.elim
theorem keep_source (run x x' y) (k : Store) : keep run x (.other y) k = OnRequest.keep run (source x') y k := by
  cases x <;> cases x' <;> cases y <;> rfl
theorem asked_input {p x S rid I msg} (h : input Z p x = some (.opening S rid I msg)) :
    ∃ c, x = .inl c ∧ asked c = some (S, msg, rid, I) := by
  unfold input at h
  split at h <;> first | (split_ifs at h; cases h; exact ⟨_, rfl, rfl⟩) | (split_ifs at h; cases h) | cases h
/-- What a step does to the runs. -/
def Does (s : State E) (run : ℕ) (x : Command types ⊕ Graupel.Input) (y : Output × State E) : Prop :=
  (y.2 = s ∧ (y.1 = .other .refused ∨ ∃ v, y.1 = .approvals v)) ∨
  (∃ c S msg rid I view masked gates t μ b kept, x = .inl c ∧ asked c = some (S, msg, rid, I) ∧ s.run run = .idle ∧
    y.1 = .openers view t.signers masked gates ∧ y.2.run = update s.run run (.opened t rid view μ b kept)) ∨
  ∃ x' o, NoSign x' ∧ y.1 = .other o ∧ Effect s run x' (o, y.2) ∧ Last s run x' (o, y.2)
theorem whole_step (i run x) (s : State E) : Leaves (fun y => Does s run x (y.1.1, y.2)) ((scheme F Z).step i run x () s) := by
  refine leaves_via ?_ _
  cases e : input Z s.secrets x with
  | none => exact .inl ⟨rfl, .inl rfl⟩
  | some x' =>
    refine leaves_then (P := Does s run x) (leaves_via ?_ _) fun _ u => u
    rcases x' with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x'
    · obtain ⟨c, rfl, a⟩ := asked_input e
      unfold step
      dsimp only
      split
      swap; · exact .inl ⟨rfl, .inl rfl⟩
      split_ifs
      swap; · exact .inl ⟨rfl, .inl rfl⟩
      iterate 5 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, a, ‹_›, rfl, rfl⟩)
    · unfold step
      dsimp only
      split_ifs
      exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => .inl ⟨rfl, .inr ⟨_, rfl⟩⟩, .inl ⟨rfl, .inl rfl⟩]
    · exact leaves_then (leaves_via (leaves_and (step_effect s run x') (step_last s run x')) _)
        fun _ u => .inr (.inr ⟨x', _, input_noSign Z e, rfl, u⟩)
theorem keep_last (run x z) (k : Store) : keep run x (.other (.responseShares z)) k = k.filed run z := by cases x <;> rfl
theorem keep_first {c S msg rid I} (a : asked c = some (S, msg, rid, I)) (run view crew m g) (k : Store) :
    keep run (.inl c) (.openers view crew m g) k = k.opened run rid view := by simp only [keep, a]; rfl
theorem no_begin {s : State E} {r x y} (e : Effect s r x y) (no : NoSign x) (r') (h : Signing (y.2.run r')) : Signing (s.run r') := by
  obtain rfl | ⟨X, u, e⟩ := e
  · exact h
  rw [u] at h
  by_cases ne : r' = r
  swap; · rwa [update_of_ne ne] at h
  subst ne
  rw [update_self] at h
  obtain e | ⟨_, _, _, _, _, _, _, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, a, -⟩ := e
  exacts [(e.1 h).elim, no.elim, a ▸ trivial]
theorem new_share (run x o) (k : Store) (rid a v) (e : (keep run x (.other o) k).held rid a = some v) :
    k.held rid a = some v ∨ ∃ L, sent (.other o) = .inr (.locks L) ∧ (L a).isSome ∧ rid = (k.session run).1 := by
  cases o
  case responseShares z =>
    rw [keep_last] at e
    by_cases c : rid = (k.session run).1
    · cases u : z a
      · exact .inl (by simpa [OnRequest.Store.filed, ← c, u] using e)
      · exact .inr ⟨_, rfl, by simp [u], c⟩
    · exact .inl (by simpa [OnRequest.Store.filed, update_of_ne c] using e)
  all_goals cases x <;> exact .inl e
theorem serve_held {x} {k : Store} {rid a v} (e : (serve x k).2.held rid a = some v) : k.held rid a = some v := by
  rcases x with ⟨rid', a'⟩ | view
  · simp only [serve] at e
    cases u : k.held rid' a' <;> rw [u] at e
    · exact e
    · by_cases c : rid = rid'
      · subst c
        by_cases d : a = a' <;> simp_all
      · simpa [update_of_ne c] using e
  · exact (Option.filter_eq_some_iff.1 e).1
theorem filed_holds : Filed := fun E F Z => by
  refine ⟨leaves_then (P := fun d => ∀ i r, (d.2.1 i).run r = .idle) (leaves_then (P := fun d => ∀ i r, (d.2 i).run r = .idle)
    (leaves_via ?_ _) fun _ u => u) fun _ u i => ⟨fun r => ?_, fun r => ?_, fun _ _ => rfl⟩, fun i run x s h => ?_⟩
  · unfold deal
    iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact fun _ _ => rfl
  · rw [u]; trivial
  · rw [u]; exact id
  have old (x) (y : (Output × List (Note types)) × State E) (d : Does s.1 run x (y.1.1, y.2)) : let k := keep run x y.1.1 s.2
      Tracks (y.2, k) ∧ (∀ r, Signing (y.2.run r) → Signing (s.1.run r) ∨ r = run ∧ ∃ c S msg rid I view crew m g,
        x.map id (Sum.inl (β := OnRequest.Ask)) = .inl c ∧ asked c = some (S, msg, rid, I) ∧ sent y.1.1 = .inl (.openers view crew m g) ∧
        k.session r = (rid, view) ∧ ∀ a, k.held rid a = none) ∧ (∀ r, Signing (s.1.run r) → k.session r = s.2.session r) ∧
      (∀ L, sent y.1.1 = .inr (.locks L) → Signing (s.1.run run) ∧ ∀ a, (L a).isSome →
        ∃ z, k.held (s.2.session run).1 a = some ((s.2.session run).2, z)) ∧ ∀ rid a v, k.held rid a = some v →
        s.2.held rid a = some v ∨ ∃ L, sent y.1.1 = .inr (.locks L) ∧ (L a).isSome ∧ rid = (s.2.session run).1 := by
    revert y
    rintro ⟨⟨y, n⟩, s'⟩ (⟨rfl, rfl | ⟨v, rfl⟩⟩ | ⟨c, S, msg, rid, I, view, masked, gates, t, μ, b, kept, rfl, a, idle, rfl, u⟩ |
      ⟨x', o, no, rfl, u, l⟩)
    iterate 2 cases x <;> exact ⟨h, fun _ => .inl, fun _ _ => rfl, nofun, fun _ _ _ => .inl⟩
    · dsimp only at u ⊢
      rw [keep_first a]
      refine ⟨fun r => ?_, fun r z => ?_, fun r z => update_of_ne (fun e => by rw [e, idle] at z; exact z) .., nofun,
        fun rid' _ _ e => .inl (by by_cases c : rid' = rid <;> simp_all [OnRequest.Store.opened])⟩
      · have := h r
        dsimp only [OnRequest.Store.opened] at this ⊢
        rw [u]
        by_cases e : r = run
        · rw [e, update_self, update_self]
        · rwa [update_of_ne e, update_of_ne e]
      · by_cases e : r = run
        · exact .inr ⟨e, c, S, msg, rid, I, view, _, _, _, rfl, a, rfl, e ▸ update_self .., congrFun (update_self ..)⟩
        · exact .inl (by rwa [u, update_of_ne e] at z)
    · dsimp only
      refine ⟨keep_source run x x' o s.2 ▸ u.tracks (input_source no _) h, fun r z => .inl (no_begin u no r z),
        keep_source run x x' o s.2 ▸ u.stays _, fun L e => ?_, new_share run x o s.2⟩
      cases o <;> cases e
      obtain ⟨_, _, _, _, _, a, -⟩ := l _ rfl
      refine ⟨a ▸ trivial, fun a v => ?_⟩
      obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ v :)
      exact ⟨p.2, by simp [keep_last, OnRequest.Store.filed, e]⟩
  rcases x with c | m | a
  · exact leaves_then (whole_step i run _ s.1) (old (.inl c))
  · exact leaves_then (whole_step i run _ s.1) (old (.inr m))
  refine ⟨fun r => ?_, fun _ => .inl, fun r _ => congrFun (serve_session a s.2) r, fun L e => ?_, fun _ _ _ e => .inl (serve_held e)⟩
  · have := h r
    rwa [← serve_session a s.2] at this
  · cases a
    · simp only [serve] at e
      generalize s.2.held _ _ = o at e
      cases o <;> cases e
    · cases e
theorem keeps_hold : Keeps := by
  refine ⟨fun run x y a u z s e => ⟨⟨_, rfl, by simp [e]⟩, by simp [keep_last, OnRequest.Store.filed, e]⟩, fun rid a view z s held =>
    ⟨by simp [serve, held], by simp [serve, held], fun view' => ?_, fun run c S msg rid' I view' crew m g ask => ?_,
      fun rid' a' ne => ?_, fun run x y e => ?_⟩, fun run x o s m n => ?_, fun rid a s e => by simp [serve, e]⟩
  · by_cases c : view' = view
    · simp [serve, held, c, Option.filter]
    · simp [serve, held, c, Ne.symm c, Option.filter]
  · rw [keep_first ask]
    by_cases c : rid' = rid
    · simp [OnRequest.Store.opened, c]
    · simp [OnRequest.Store.opened, c, update_of_ne (Ne.symm c), held]
  · by_cases c : rid' = rid
    · subst c
      rw [(serve_response rid' a' s).2 a fun c => ne (by rw [c]), held]
    · simp only [serve]
      cases s.held rid' a' <;> simp [update_of_ne (Ne.symm c), held]
  · rw [keep_last]
    by_cases c : rid = (s.session run).1
    · simp [OnRequest.Store.filed, ← c, e.resolve_right (not_not.2 c.symm), held]
    · simp [OnRequest.Store.filed, update_of_ne c, held]
  · rcases o with _ | _ | o
    · exact (m _ _ _ _ rfl).elim
    · cases x <;> rfl
    · cases o <;> first | exact (n _ rfl).elim | cases x <;> rfl
end Graupel.Turns.Crew.Held
