import Graupel.Proof.Release.Plan
import Graupel.Proof.Strong.Box
open Common Common.Hop Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Up
/-! # Graupel: the layer guard at a fixed table, and how its state follows the sums -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Two.Whole.Wide.Ground (does_any)
open Graupel.LastMessage (Does)
open scoped ENNReal
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (g : (z : Sign.Top) → z.Ans E) (R : Rosters S) (κ : Proof.Up.Keys E)
  {Q Y σ : Type} {V : Q → Type}

/-- The state of guard after the call x with its reply. -/
def Seen.next (s : Seen S) : (x : Held.Ask S) → x.Reply → Seen S
  | .add e, b => if b then { s with e := e } else s
  | .sum (.more x) .., some u =>
    { s with blocks := s.blocks ++ List.ofFn (streamsOf g (tauOf g (x.pre ++ List.ofFn u ++ x.post)) x.nb) }
  | .sum (.moment x) r _, some w => (s.blocks[x.no]?).elim s fun α => x.m.elim s fun _ =>
    { s with live := update s.live x.τ ((x.pick g κ.table w).map fun o => (r, ⟨x, α, o.1, o.2, ()⟩)) }
  | .sum (.close τ l') .., some _ => (s.live τ).elim s fun h => { s with
      live := update s.live τ none
      freed := if s.Frees R κ h l' then muOf (hashOf g) κ.table.pk (h.2.x.m.getD []) :: s.freed else s.freed }
  | _, _ => s
/-- The answer of the host K to the call that guard makes for x. -/
def Seen.send (s : Seen S) (K : (x : Held.Ask S) → σ → PMF (x.Reply × σ)) : (x : Held.Ask S) → σ → PMF (x.Reply × σ)
  | .sum (.close τ l') r n => K (.sum (.close τ (s.reported R κ τ l')) r n)
  | x => K x
theorem val_guarding (K : (x : Held.Ask S) → σ → PMF (x.Reply × σ))
    (reads : ∀ z u F, avg (K (.sum (.ora z) 0 0) u) F = F (g z, u)) (x s u F) :
    val (Up.beside (fun e : Empty => e.elim) K) F (guarding R κ x s) u =
      avg (s.send R κ K x u) fun r => F (r.1, s.next g R κ x r.1) r.2 := by
  have one {δ : Type} (x) (F : δ → σ → ℝ≥0∞) (k u) : val (Up.beside (V := Nothing) (fun e : Empty => e.elim) K) F (ask x >>= k) u =
      avg (K x u) fun r => val (Up.beside (fun e : Empty => e.elim) K) F (k r.1) r.2 :=
    (val_bind ..).trans (val_call _ (Sum.inl x) ..)
  have y {δ : Type} (F : δ → σ → ℝ≥0∞) (u z) :
      Yields (val (Up.beside (V := Nothing) (fun e : Empty => e.elim) K) F · u) (top z) (g z) := fun k => (one ..).trans (reads ..)
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩, r, n⟩ | q | ⟨p, ρ⟩
  case sum.more =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    cases b
    exacts [val_pure .., val_yields ((y _ _ _).bind ((yields_streams (y _ _) _ _).map _))]
  case sum.moment =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    rcases b with _ | w
    · exact val_pure ..
    simp only [Seen.next, Up.Moment.pick]
    cases s.blocks[x.no]? <;> cases x.m <;> try exact val_pure ..
    exact val_yields ((yields_digest (yields_hash (y _ _)) _ _).bind ((yields_steer (y _ _) _ _ _).map _))
  case sum.close =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    rcases b with _ | w
    · exact val_pure ..
    simp only [Seen.next]
    cases s.live τ
    exacts [val_pure .., val_yields ((yields_digest (yields_hash (y _ _)) _ _).map _)]
  case sum.tell => exact (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => by cases b <;> exact val_pure ..))
  all_goals exact (one ..).trans (congrArg _ (funext fun _ => val_pure ..))

/-- What the call x with its reply does to the state of the sums. -/
def Moved (T : Up.Table E) (s s' : Held.State S Y) : (x : Held.Ask S) → x.Reply → Prop
  | .add e, b => (b, s') = s.add R e
  | .sum (.more x) .., some u => s'.e = s.e ∧ s'.t = s.t.grown g x u
  | .sum (.moment x) r _, some w => s'.e = s.e ∧ s.t.stage x.τ = .new ∧
    ∃ α v f, s.t.blocks[x.no]? = some α ∧ s'.t = s.t.after g T x α (w, v, r, f)
  | .sum (.tell τ) .., some _ => s'.e = s.e ∧ ∃ h, s.t.stage τ = .picked h ∧ s'.t = s.t.set τ (.told h)
  | .sum (.close τ _) .., some _ => s'.e = s.e ∧ ∃ h, (s.t.stage τ).live = some h ∧ s'.t = s.t.set τ .over
  | _, _ => s'.e = s.e ∧ s'.t = s.t
variable {g R κ}
/-- A step on the sums meets Moved under any code whose oracle calls get the answers of g. -/
theorem sum_moves {ok : (x : Q) → V x → Prop} {c : ℕ → (Party → S.Share) → Up.Code V E Y} (C : Caps) (T : Up.Table E) (e)
    (up : ∀ r f (δ : Type) (P : δ → Prop) z, Yields (Does ok (fun _ => True) P) ((c r f).up z) (g z)) (s : Held.State S Y) (x r f n) :
    Does ok (fun _ => True) (fun y => Moved g R T s y.2 (.sum x r n) y.1) (s.sum R C (added T e) c x r f) := by
  refine .map (P := fun y => Moved g R T s { s with t := y.2 } (.sum x r n) y.1) ?_ (by
    rintro ⟨y, t⟩ u
    rcases x with z | x | x | τ | ⟨τ, l'⟩ <;> first | exact u | (cases y <;> exact u))
  rcases x with z | x | x | τ | ⟨τ, l'⟩
  · exact .over (does_any _) fun _ => ⟨rfl, rfl⟩
  · simp only [Up.Code.serve]; split_ifs
    · refine (does_any _).then fun u => (up r f _ _ _ _).mpr ((yields_streams (up r f _ _) _ _ _).mpr ?_)
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · simp only [Up.Code.serve]; split
    swap; · exact ⟨rfl, rfl⟩
    next α found new =>
    split_ifs with ok
    swap; · exact ⟨rfl, rfl⟩
    refine Does.bind (P := fun y => y.2.2 = (r, f)) (.over (does_any _) fun _ => rfl) fun ⟨w, v, _⟩ y => ?_
    cases y
    cases m : x.m with
    | none => exact ⟨rfl, new, α, v, f, found, by simp only [Up.Tries.after, Up.Moment.pick, m, Option.elim, Option.bind_none]⟩
    | some m' =>
      refine (yields_digest (yields_hash (up r f _ _)) _ _ _).mpr ((yields_steer (up r f _ _) _ _ _ _).mpr ?_)
      exact ⟨rfl, new, α, v, f, found, by simp only [Up.Tries.after, Up.Moment.pick, m, Option.elim, Option.bind_some]; rfl⟩
  · simp only [Up.Code.serve]; split
    exacts [.over (does_any _) fun _ => ⟨rfl, _, ‹_›, rfl⟩, ⟨rfl, rfl⟩]
  · simp only [Up.Code.serve]; split
    exacts [.over (does_any _) fun _ => ⟨rfl, _, ‹_›, rfl⟩, ⟨rfl, rfl⟩]
/-- What guard keeps of an attempt. -/
def bare (h : Proof.Up.Kept (Held.With S Y)) : ℕ × Proof.Up.Kept Unit := (h.y.2.1, ⟨h.x, h.α, h.name, h.c, ()⟩)
/-- The state of guard follows the state of the sums. -/
structure Mirror (γ : Seen S) (s : Held.State S Y) : Prop where
  (e : γ.e = s.e) (blocks : γ.blocks = s.t.blocks) (live : ∀ τ, γ.live τ = (s.t.stage τ).live.map bare)
theorem Mirror.start : Mirror (⟨0, [], fun _ => none, []⟩ : Seen S) (Held.State.start : Held.State S Y) := ⟨rfl, rfl, fun _ => rfl⟩
theorem Mirror.next {γ : Seen S} {s s' : Held.State S Y} (m : Mirror γ s) {x y} (h : Moved g R κ.table s s' x y) :
    Mirror (γ.next g R κ x y) s' := by
  have calm (h : s'.e = s.e ∧ s'.t = s.t) : Mirror γ s' := ⟨h.1 ▸ m.e, h.2 ▸ m.blocks, h.2 ▸ m.live⟩
  have put {τ τ'} {a} {b : Up.Stage _} (e : a = b.live.map bare) :
      update γ.live τ a τ' = (update s.t.stage τ b τ').live.map bare := by
    by_cases u : τ' = τ
    · rw [u, update_self, update_self, e]
    · rw [update_of_ne u, update_of_ne u, m.live]
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩, r, n⟩ | q | ⟨p, ρ⟩
  case add =>
    simp only [Moved, Held.State.add] at h
    split_ifs at h <;> cases h
    exacts [⟨rfl, m.blocks, m.live⟩, m]
  case sum.ora | hand | list => exact calm h
  all_goals rcases y with _ | y; · exact calm h
  · exact ⟨h.1 ▸ m.e, by rw [h.2]; exact congrArg (· ++ _) m.blocks, h.2 ▸ m.live⟩
  · obtain ⟨e, new, α, v, f, found, t⟩ := h
    simp only [Seen.next, m.blocks, found, Option.elim]
    cases u : x.m with
    | none =>
      refine ⟨e ▸ m.e, t ▸ m.blocks, fun τ => ?_⟩
      rw [t, ← update_eq_self x.τ γ.live]
      exact put (by rw [m.live, new, Up.Moment.pick, u]; rfl)
    | some _ => exact ⟨e ▸ m.e, t ▸ rfl, fun τ => t ▸ put (by cases x.pick g κ.table y <;> rfl)⟩
  · obtain ⟨e, h, was, t⟩ := h
    refine ⟨e ▸ m.e, t ▸ m.blocks, fun τ' => ?_⟩
    show γ.live τ' = _
    rw [t, ← update_eq_self τ γ.live]
    exact put (by rw [m.live, was]; rfl)
  · obtain ⟨e, h, was, t⟩ := h
    simp only [Seen.next, m.live, was, Option.map, Option.elim]
    exact ⟨e ▸ m.e, t ▸ m.blocks, fun τ' => t ▸ put rfl⟩
end Graupel.Release
