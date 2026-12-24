import Graupel.Proof.Strong.Box
import Graupel.Turns.Whole.Proof.Pass.Plan
import Graupel.Turns.Whole.Proof.SumBase
open Common Common.Hop Graupel.Proof Graupel.Proof.Sign
/-! # Graupel with tokens: the layer guard at a fixed table, and how its state follows the sums -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Up (hashOf streamsOf tauOf val_call val_yields yields_streams yields_hash yields_steer)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask With)
open Graupel.Proof.Two.Whole.Wide.Ground (does_any)
open Graupel.LastMessage (Does)
open scoped ENNReal
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (g : (z : Sign.Top) → z.Ans E) (R : Rosters S) (κ : Proof.Up.Keys E)
  {Q Y σ : Type} {V : Q → Type}

/-- The state of guard after the call x with its reply. -/
def Seen.next (s : Seen S) : (x : Ask S) → x.Reply → Seen S
  | .add e, b => if b then { s with e := e } else s
  | .sum (.more x) .., some u =>
    { s with blocks := s.blocks ++ List.ofFn (streamsOf g (tauOf g (x.pre ++ List.ofFn u ++ x.post)) x.nb) }
  | .sum (.moment x) r _, some w => (s.blocks[x.no]?).elim s fun α => x.m.elim s fun m => { s with
      live := update s.live x.τ ((x.pick g κ.table w).map fun o => ⟨r, x, α, o.2, muOf (hashOf g) κ.table.pk m⟩) }
  | .sum (.close τ l') .., some _ => (s.live τ).elim s fun h =>
    if s.Frees R κ h l' then { s with freed := h.mu :: s.freed } else s
  | _, _ => s
theorem val_guarding (K : (x : Ask S) → σ → PMF (x.Reply × σ))
    (reads : ∀ z u F, avg (K (.sum (.ora z) 0 0) u) F = F (g z, u)) (x s u F) :
    val (Up.beside (fun e : Empty => e.elim) K) F (guarding R κ x s) u =
      avg (K x u) fun r => F (r.1, s.next g R κ x r.1) r.2 := by
  have one {δ : Type} (x) (F : δ → σ → ℝ≥0∞) (k u) : val (Up.beside (V := Nothing) (fun e : Empty => e.elim) K) F (ask x >>= k) u =
      avg (K x u) fun r => val (Up.beside (fun e : Empty => e.elim) K) F (k r.1) r.2 :=
    (val_bind ..).trans (val_call _ (Sum.inl x) ..)
  have y {δ : Type} (F : δ → σ → ℝ≥0∞) (u z) :
      Yields (val (Up.beside (V := Nothing) (fun e : Empty => e.elim) K) F · u) (top z) (g z) := fun k => (one ..).trans (reads ..)
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩
  case sum.more =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    cases b
    exacts [val_pure .., val_yields ((y _ _ _).bind ((yields_streams (y _ _) _ _).map _))]
  case sum.moment =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    rcases b with _ | w
    · exact val_pure ..
    simp only [Seen.next, Up.Tokens.Moment.pick]
    cases s.blocks[x.no]? <;> cases x.m <;> try exact val_pure ..
    exact val_yields ((yields_digest (yields_hash (y _ _)) _ _).bind ((yields_steer (y _ _) _ _ _).map _))
  case sum.close =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => (val_pure ..).trans ?_))
    rcases b with _ | w
    · rfl
    simp only [Seen.next]
    cases s.live τ <;> rfl
  case add | sum.ora | token => exact (one ..).trans (congrArg _ (funext fun _ => val_pure ..))
  all_goals exact (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => by cases b <;> exact val_pure ..))

/-- What the call x with its reply does to the state of the sums. -/
def Moved (T : Up.Table E) (s s' : Two.Up.Tokens.Held.State S Y) : (x : Ask S) → x.Reply → Prop
  | .add e, b => (b, s') = s.add R e
  | .sum (.more x) .., some u => s'.e = s.e ∧ s'.t = s.t.grown g x u
  | .sum (.moment x) r _, some w => s'.e = s.e ∧ s.t.stage x.τ = .new ∧
    ∃ α v f tk, s.t.blocks[x.no]? = some α ∧ s'.t = s.t.after g (R.at r) T x α (w, v, r, f) tk
  | .sum (.tell τ) .., some _ => s'.e = s.e ∧ ∃ h, s.t.stage τ = .picked h ∧ s'.t = s.t.set τ (.told h)
  | .sum (.close τ _) .., some _ => s'.e = s.e ∧ ∃ h, s.t.stage τ = .told h ∧ s'.t = s.t.set τ (.locked h)
  | .sum (.respond τ) .., some _ => s'.e = s.e ∧ s'.t = s.t.set τ .over
  | _, _ => s'.e = s.e ∧ s'.t.blocks = s.t.blocks ∧ s'.t.stage = s.t.stage
variable {g R κ}
/-- A step on the sums meets Moved under any code whose oracle calls get the answers of g. -/
theorem sum_moves {ok : (x : Q) → V x → Prop} {c : ℕ → (Party → S.Share) → Up.Tokens.Code V E Y} (C : Caps) (T : Up.Table E) (e)
    (up : ∀ r f (δ : Type) (P : δ → Prop) z, Yields (Does ok (fun _ => True) P) ((c r f).up z) (g z))
    (s : Two.Up.Tokens.Held.State S Y) (x r f n) :
    Does ok (fun _ => True) (fun y => Moved g R T s y.2 (.sum x r n) y.1) (s.sum R C (added T e) c x r f) := by
  refine .map (P := fun y => Moved g R T s { s with t := y.2 } (.sum x r n) y.1) ?_ (by
    rintro ⟨y, t⟩ u
    rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ <;> first | exact u | (cases y <;> exact u))
  rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ
  · exact .over (does_any _) fun _ => ⟨rfl, rfl, rfl⟩
  · simp only [Up.Tokens.Code.serve]; split_ifs
    · refine (does_any _).then fun u => (up r f _ _ _ _).mpr ((yields_streams (up r f _ _) _ _ _).mpr ?_)
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · simp only [Up.Tokens.Code.serve]; split
    swap; · exact ⟨rfl, rfl, rfl⟩
    next α found new =>
    split_ifs with ok
    swap; · exact ⟨rfl, rfl, rfl⟩
    refine Does.bind (P := fun y => y.2.2 = (r, f)) (.over (does_any _) fun _ => rfl) fun ⟨w, v, _⟩ y => ?_
    cases y
    refine (does_any _).then fun tk => ?_
    cases m : x.m with
    | none => exact ⟨rfl, new, α, v, f, tk, found, by
        simp only [Up.Tokens.Tries.after, Up.Tokens.Moment.pick, m, Option.elim, Option.bind_none]⟩
    | some m' =>
      refine (yields_digest (yields_hash (up r f _ _)) _ _ _).mpr ((yields_steer (up r f _ _) _ _ _ _).mpr ?_)
      exact ⟨rfl, new, α, v, f, tk, found, by
        simp only [Up.Tokens.Tries.after, Up.Tokens.Moment.pick, m, Option.elim, Option.bind_some]; rfl⟩
  · simp only [Up.Tokens.Code.serve]; split
    exacts [.over (does_any _) fun _ => ⟨rfl, _, ‹_›, rfl⟩, ⟨rfl, rfl, rfl⟩]
  · simp only [Up.Tokens.Code.serve]; split
    exacts [.over (does_any _) fun _ => ⟨rfl, _, ‹_›, rfl⟩, ⟨rfl, rfl, rfl⟩]
  · simp only [Up.Tokens.Code.serve]; split
    · split_ifs
      exacts [.over (does_any _) fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]
    · exact ⟨rfl, rfl, rfl⟩
  · simp only [Up.Tokens.Code.serve]; split
    exacts [.over (does_any _) fun _ => ⟨rfl, rfl⟩, .over (does_any _) fun _ => ⟨rfl, rfl⟩,
      .over (does_any _) fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]
variable (g κ) in
/-- What guard keeps of an attempt. -/
def bare (h : Up.Tokens.Kept (With S Y)) : Live := ⟨h.y.2.1, h.x, h.α, h.c, muOf (hashOf g) κ.table.pk (h.x.m.getD [])⟩
variable (g κ) in
/-- The state of guard follows the state of the sums. -/
structure Mirror (γ : Seen S) (s : Two.Up.Tokens.Held.State S Y) : Prop where
  (e : γ.e = s.e) (blocks : γ.blocks = s.t.blocks)
  live : ∀ τ h, s.t.stage τ = .picked h ∨ s.t.stage τ = .told h → γ.live τ = some (bare g κ h)
theorem Mirror.start : Mirror g κ (⟨0, [], fun _ => none, []⟩ : Seen S) (.start : Two.Up.Tokens.Held.State S Y) :=
  ⟨rfl, rfl, fun _ _ e => by rcases e with e | e <;> cases e⟩
theorem Mirror.next {γ : Seen S} {s s' : Two.Up.Tokens.Held.State S Y} (m : Mirror g κ γ s) {x y}
    (h : Moved g R κ.table s s' x y) : Mirror g κ (γ.next g R κ x y) s' := by
  have calm (h : s'.e = s.e ∧ s'.t.blocks = s.t.blocks ∧ s'.t.stage = s.t.stage) : Mirror g κ γ s' :=
    ⟨h.1 ▸ m.e, h.2.1 ▸ m.blocks, h.2.2 ▸ m.live⟩
  have set {τ v} (e : s'.e = s.e) (t : s'.t = s.t.set τ v) (old : ∀ k, v = .picked k ∨ v = .told k →
      s.t.stage τ = .picked k ∨ s.t.stage τ = .told k) : Mirror g κ γ s' := ⟨e ▸ m.e, t ▸ m.blocks, fun τ' k u => by
    rw [t] at u
    by_cases c : τ' = τ
    · subst c; exact m.live _ k (old k (by simpa only [Up.Tokens.Tries.set, update_self] using u))
    · exact m.live _ k (by simpa only [Up.Tokens.Tries.set, update_of_ne c] using u)⟩
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩
  case add =>
    simp only [Moved, Two.Up.Tokens.Held.State.add] at h
    split_ifs at h <;> cases h
    exacts [⟨rfl, m.blocks, m.live⟩, m]
  case sum.ora | hand | list | token => exact calm h
  all_goals rcases y with _ | y; · exact calm h
  · exact ⟨h.1 ▸ m.e, by rw [h.2]; exact congrArg (· ++ _) m.blocks, h.2 ▸ m.live⟩
  · obtain ⟨e, new, α, v, f, tk, found, t⟩ := h
    simp only [Seen.next, m.blocks, found, Option.elim]
    have off {τ k} (c : τ ≠ x.τ) (u : s'.t.stage τ = .picked k ∨ s'.t.stage τ = .told k) : γ.live τ = some (bare g κ k) :=
      m.live τ k (by simpa only [t, Up.Tokens.Tries.after, update_of_ne c] using u)
    cases u : x.m with
    | none =>
      refine ⟨e ▸ m.e, t ▸ m.blocks, fun τ k a => off (fun c => ?_) a⟩
      simp [c, t, Up.Tokens.Tries.after, Up.Tokens.Moment.pick, u] at a
    | some msg =>
      refine ⟨e ▸ m.e, t ▸ rfl, fun τ k a => ?_⟩
      by_cases c : τ = x.τ
      swap; · exact (update_of_ne c ..).trans (off c a)
      subst c
      simp only [t, Up.Tokens.Tries.after, update_self] at a ⊢
      generalize x.pick g κ.table y = p at a ⊢
      rcases p with _ | p
      · simp at a
      obtain rfl : _ = k := by simpa using a
      simp only [bare, u, Option.map_some, Option.getD_some]
  · obtain ⟨e, k, was, t⟩ := h
    exact set e t fun k' u => by obtain rfl : k = k' := by simpa using u
                                 exact .inl was
  · obtain ⟨e, k, was, t⟩ := h
    have a := set e t nofun
    simp only [Seen.next]
    cases γ.live τ
    · exact a
    · simp only [Option.elim]; split_ifs; exacts [⟨a.e, a.blocks, a.live⟩, a]
  · exact calm h
  · exact set h.1 h.2 nofun
theorem next_freed (γ : Seen S) (x y) : γ.freed ⊆ (γ.next g R κ x y).freed := by
  have same := List.Subset.refl γ.freed
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;> try exact same
  all_goals cases y <;> try exact same
  · simp only [Seen.next]; cases γ.blocks[x.no]? <;> cases x.m <;> exact same
  · simp only [Seen.next]; cases γ.live τ
    · exact same
    · simp only [Option.elim]; split_ifs; exacts [List.subset_cons_self .., same]
end Graupel.Turns.Whole.Pass
