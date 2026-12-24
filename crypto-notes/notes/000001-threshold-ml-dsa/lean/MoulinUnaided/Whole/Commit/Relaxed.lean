import MoulinUnaided.Whole.Commit.CheckKeys
/-! # The engine with toss 4 named by the coordinator: the statement

This module states the premise that the engine's claim puts on games after the final check. In these games the call of toss 4 may have
any distribution that does not read the named points. The distribution is taken up to a cleaning of the state, and it
must also ignore what the cleaning forgets. The final check asks nothing of the toss. The ideal preprocessing F_prep
lets the adversary name toss 4. `coordinated` gives a game such a call. The adversary names a toss by a call of its
own, and the call of toss 4 returns the toss that was named last. -/
open Common Common.Coin MoulinUnaided.Layout MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
open _root_.Common (Two)
open _root_.Common (Layer Nothing onBelow)
variable {G : Setup} {F : Face G} {α β : Type}

def cleaned (H : Bytes → Common.Out) {σ : Type} (clean : σ → σ) (p : M (β × σ)) : PMF (β × σ) := (distM H p).map fun r => (r.1, clean r.2)
structure Unfair (H : Bytes → Common.Out) (U : Upper F) (clean : U.σ → U.σ) (takes : Task G → U.σ → Prop) (lay : Task G → Layout G) : Prop where
  same : ∀ w, clean (clean w) = clean w ∧ ∀ t, takes t (clean w) ↔ takes t w
  outer : ∀ x w, F.outer x → cleaned H clean (U.answer x w) = cleaned H clean (U.answer x (clean w))
  enter : ∀ v e w, cleaned H clean (U.enter v e w) = cleaned H clean (U.enter v e (clean w))
  fits : ∀ v e w, (¬ takes e.t w → distM H (U.enter v e w) = .pure (none, w)) ∧
    (takes e.t w → ∀ r ∈ (distM H (U.enter v e w)).support, r.1.isSome)
  gate : ∀ v (a : Account G) u out w, a.L = lay a.t → a.Ok out → (honest a.t.old).head? = some a.h → a.lo none = 0 → a.Agrees u u →
    cleaned H clean ((F.box (some v) (.final a u out)).serve U.answer w) =
      (Common.given prior (a.Agrees u)).bind fun u' => cleaned H clean (U.enter v (a.entry u' out) w)
  refuse : ∀ v (a : Account G) u out w, ¬ takes a.t w →
    cleaned H clean ((F.box (some v) (.final a u out)).serve U.answer w) = .pure (none, clean w)
  honest : ∀ v w (e e' : Outputs G), e.t = e'.t → e.told = e'.told → (∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j ∧
    e.wide j = e'.wide j) → (e.t.to.isSome → e.given = e'.given) → U.enter v e w = U.enter v e' w
variable (K : After F α) (lay : Task G → Layout G)
def Relaxed (coin : Prop) : Prop := ∃ (clean : K.σ → K.σ) (takes : Task G → K.σ → Prop),
  let clean' (w : K.upper.σ) : K.upper.σ := (clean w.1, w.2)
  Unfair 0 K.upper clean' (takes · ·.1) lay ∧ (∀ a w, K.last a (clean w) = K.last a w) ∧
  (coin → ∀ ρ v v' w, cleaned 0 clean' ((F.box none (.toss ρ v)).serve K.upper.answer w) =
    cleaned 0 clean' ((F.box none (.toss ρ v')).serve K.upper.answer (clean' w)))

/-- The interface `F` with two extra calls: a call with `some g` names the toss `g`, and a call with `none` reads the toss
named last. The call that names a toss counts as outer. The request for toss 4 reads the named toss, and the final
check runs as in `F` with its calls relabelled. -/
abbrev _root_.MoulinUnaided.Whole.Relaxed.coordinator (F : Face G) : Face G := ⟨F.Q ⊕ Option Coin, F.W, F.I, F.T, Two F.R fun _ => Option Coin,
  Sum.elim F.outer (·.isSome), fun v x => match x with
    | .toss .. => Coin.call (Sum.inr none)
    | .final a u out => relabel (fun y => Coin.call (Sum.inl y)) (F.box v (.final a u out))⟩
/-- The game `K` with a stored toss added to its state, which starts empty. A call with `some g` stores `g`, and a call
with `none` returns the stored toss. Every other call, every entry and the last step go to `K` and leave the stored
toss unchanged. -/
def _root_.MoulinUnaided.Whole.Relaxed.coordinated : After (MoulinUnaided.Whole.Relaxed.coordinator F) α :=
  ⟨K.σ × Option Coin, K.Z, K.V, K.ν, (fun y => (y.1, y.2, none)) <$> K.init,
    fun | .inl x, z => (fun r => (r.1, r.2, z.2)) <$> K.answer x z.1
        | .inr (some g), z => pure (none, z.1, some g) | .inr none, z => pure (z.2, z),
    fun v e z => (fun r => (r.1, r.2, z.2)) <$> K.enter v e z.1, fun a z => K.last a z.1⟩
/-- The layer that turns an adversary on the extended interface into an adversary of `K` on `F`. It forwards each call of
`F` to `K`, and it keeps the named toss in its own state. A call with `none` returns the toss named last, or `none` if
no toss was named. -/
def _root_.MoulinUnaided.Whole.Relaxed.keeping (F : Face G) (α : Type) : Layer F.I (MoulinUnaided.Whole.Relaxed.coordinator F).R α F.I F.R α where
  σ := Option Coin
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := pure (i, none)
  host | .inl x, c => (·, c) <$> Common.call (Sum.inl x) | .inr (some g), _ => pure (none, some g) | .inr none, c => pure (c, c)
  last a _ := pure a
def Hubs : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (K : After F α) (o : F.Q → Bool),
  (∀ lay, Relaxed K lay False → Relaxed (MoulinUnaided.Whole.Relaxed.coordinated K) lay True) ∧ (Unread K → Unread (MoulinUnaided.Whole.Relaxed.coordinated K)) ∧
  (∀ B, (MoulinUnaided.Whole.Relaxed.coordinated K).ideal.chance B = K.ideal.chance ((MoulinUnaided.Whole.Relaxed.keeping F α).run B)) ∧
  let o' : (MoulinUnaided.Whole.Relaxed.coordinator F).Q → Bool := Sum.elim o fun _ => false
  (∃ ans, (MoulinUnaided.Whole.Relaxed.keeping F α).Reads o' o (fun _ => ()) ans id) ∧ (MoulinUnaided.Whole.Relaxed.keeping F α).Steps o' (Sum.elim o fun _ => true) (fun _ => True) 0 ∧
  (MoulinUnaided.Whole.Relaxed.keeping F α).Steps o' (onBelow (!o ·)) (fun _ => True) 1
end Moulin.Engine.Maj

namespace MoulinUnaided.Whole.CheckKeys
open MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X)
def Unmarked {G : Setup} {α : Type} (last : α → State G → X Bool) : Prop :=
  ∀ b s c l, last b { s with tosses := c, fair := l } = last b s
def Relaxes : Prop := (∀ (G : Setup) (α ι Y : Type) (last : α → State G → X Bool) (ring : Y → ι → _) k, G.Ok → Unmarked last →
    (∀ t, t.Ok → (placing (kindOf (G := eng G) t)).Ok (kindOf t)) →
    Moulin.Engine.Maj.Relaxed (pulled (bound false last) ring k)
      (layoutOf placing G.cls) False) ∧
  ∀ G : Setup, Unmarked (verdict (G := G) Unmet) ∧ Unmarked (verdict (G := G) Unsigned) ∧ Unmarked (leaked (G := G))
end MoulinUnaided.Whole.CheckKeys
