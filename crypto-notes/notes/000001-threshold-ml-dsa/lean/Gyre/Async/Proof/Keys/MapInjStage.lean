import Gyre.Async.Proof.Keys.MapInjBoth
import Gyre.Async.Proof.Keys.MapStep
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}
variable {s : Sd L} {D : Stmts ℕ (V L)} {pub : Pub ℕ (V L)} {k j : ℕ}

attribute [local irreducible] Setup.game Game.origin attemptNo
def Read (E : Env L) (s : Sd L) (η : Shape) (w : Wire) : Prop :=
  (∃ u < E.p.counts.own s (E.p.counts.tau s η), w = ownWire η u) ∨ ∃ k, w = .key k
theorem onAttempts {η} {x y : Wire → V L} (h : ∀ w, Read E s η w → x w = y w) : OnAttempts E s η x y :=
  ⟨fun u hu => h _ (.inl ⟨u, hu, rfl⟩), fun k => h _ (.inr ⟨k, rfl⟩)⟩
theorem pub_held (hE : E.Fit) (hF : Fine E ω a n) (h : pubOf (realAt E ω a n).st s k = some pub) :
    heldOf (realAt E ω a n).st s = some pub.deal ∧ pub.deals = [pub.deal] :=
  have e := held_of_used hE hF (pubOf_had h)
  ⟨heldOf_eq hE (inside hE n) e.1, e.2⟩
theorem val_real (η : Shape) (hη : η = (E.c ω).shape .none s 1 D) (u : ℕ) :
    E.p.sc (E.real ω s D 0 (ownWire η u) 0) = E.val ω s D u := by
  subst hη
  simp only [Env.real, Env.val, Env.now, ownWire, Plan.wireAt, Plan.placeIn, onFirst, if_true, pub0]
theorem own_sign (hk : s.hd.kind = .sign) (τ : ℕ) : E.p.counts.own s τ = τ * 137077 := if_pos hk

variable (h : Twins E a n ω ω₂)
include h
variable (hD : heldOf (realAt E ω a n).st s = some D)
include hD
theorem Twins.held₂ : heldOf (realAt E ω₂ a n).st s = some D := h.alike.held ▸ hD
theorem Twins.sum (j : ℕ) : E.real ω s D j + (E.p.lag s j : Fq) • E.eff ω s D (E.chg a n ω) =
    E.real ω₂ s D j + (E.p.lag s j : Fq) • E.eff ω₂ s D (E.chg a n ω₂) := by
  rw [← wires_moved h.fit h.plain h.enough h.fine (held_of_heldOf hD),
    ← wires_moved h.fit h.plain h.enough h.fine₂ (held_of_heldOf (h.held₂ hD)), h.wires (pub := pub0 D) (held_one (held_of_heldOf hD))]
theorem Twins.eff_first {w : Wire} (hw : Read E s ((E.c ω).shape .none s 1 D) w) :
    E.eff ω s D (E.chg a n ω) w = E.first ω (E.oneAt a n ω) s D w := by
  have hh := heldAt h.fit (inside h.fit n) (held_of_heldOf hD)
  rcases hw with ⟨u, hu, rfl⟩ | ⟨k, rfl⟩
  exacts [(eff_attempts hh).1 u hu, (eff_attempts hh).2 k]
theorem Twins.ownSum {u : ℕ} (hu : u < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D))) :
    E.val ω s D u + (E.oneAt a n ω).own s D u = E.val ω₂ s D u + (E.oneAt a n ω₂).own s D u := by
  have hh := heldAt h.fit (inside h.fit n) (held_of_heldOf hD)
  have e := congrFun (h.sum hD 0) (ownWire ((E.c ω).shape .none s 1 D) u)
  have hu₂ : u < E.p.counts.own s (E.p.counts.tau s ((E.c ω₂).shape .none s 1 D)) := h.shape ▸ hu
  have e1 := h.eff_first hD (.inl ⟨u, hu, rfl⟩)
  have e2 := h.symm.eff_first (h.held₂ hD) (.inl ⟨u, hu₂, rfl⟩)
  rw [first_own hh.eta hu] at e1
  rw [first_own (h.shape ▸ hh.eta) hu₂, ← h.shape] at e2
  rw [lag_at_zero (c := E.c ω) (c_nodes ..) (c_cor ..) hh.committee, Pi.add_apply, Pi.add_apply, one_smul, one_smul, e1, e2] at e
  have e3 := congrArg (fun y : V L => E.p.sc (y 0)) e
  simp only [Pi.add_apply, map_add, Pi.algebraMap_apply, sc_alg] at e3
  rwa [val_real _ rfl, val_real _ (by rw [h.shape])] at e3
theorem Twins.valSign (hk : s.hd.kind = .sign) {r u : ℕ} (hr : r < E.p.counts.tau s ((E.c ω).shape .none s 1 D))
    (hu : u < 137077) : E.val ω s D (r * 137077 + u) = E.val ω₂ s D (r * 137077 + u) := by
  rw [tau_eq] at hr
  exact (linked_tape h.fit h.plain h.enough h.fine s D hk (held_of_heldOf hD) r hr u hu).symm.trans (h.image ▸
    linked_tape h.fit h.plain h.enough h.fine₂ s D hk (held_of_heldOf (h.held₂ hD)) r (h.shape ▸ hr) u hu)
theorem Twins.tape (hk : s.hd.kind = .sign) {r u : ℕ} (hr : r < E.p.counts.tau s ((E.c ω).shape .none s 1 D))
    (hu : u < 137077) : ω.t (Game.origin s) (attemptNo s r) u = ω₂.t (Game.origin s) (attemptNo s r) u := by
  have e := h.ownSum hD (u := r * 137077 + u) (by rw [own_sign hk]; omega)
  simp only [Env.one, if_pos hk, add_sub_cancel, show (r * 137077 + u) / 137077 = r by omega,
    show (r * 137077 + u) % 137077 = u by omega] at e
  exact e
theorem Twins.ownEq {u : ℕ} (hu : u < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D))) :
    (E.oneAt a n ω).own s D u = (E.oneAt a n ω₂).own s D u := by
  have sum {v} (hv : v < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D))) := h.ownSum hD hv
  rw [Env.oneAt, Env.oneAt, ← h.list] at sum ⊢
  refine ownChange_eq h.both (sum hu) (fun hk => ?_) fun h0 => ?_
  · rw [own_sign hk] at hu
    rw [← Nat.div_add_mod' u 137077]
    exact h.valSign hD hk (by omega) (by omega)
  have hk : s.hd.kind = .keygen := by
    by_contra hk
    simp [Plan.Sizes.h0, hk] at h0
  have hh : E.p.counts.h0 s = 11292 := if_pos hk
  have hs : s.hd.kind ≠ .sign := by simp [hk]
  cases hc : comsOf (realAt E ω a n).st s with
  | none => rw [Env.slot, Env.slot, ← h.alike.coms, hc, Option.elim_none, Option.elim_none]
  | some pub =>
    have u1 := had_of_comsOf hc
    obtain rfl : pub.deal = D := Option.some.inj ((heldOf_eq h.fit (inside h.fit n) (held_of_used h.fit h.fine u1).1).symm.trans hD)
    refine slot_eq h.fit h.both (inside h.fit n) h.fine.luck (inside h.fit n) h.fine₂.luck hk u1 (h.used u1)
      (fun v hv => ?_) u (hh ▸ h0)
    have e := sum (v := v) (by rw [Plan.Sizes.own, if_neg hs, hh]; omega)
    simpa only [Env.one, if_neg hs, hh, if_pos hv] using e
theorem Twins.first : E.first ω (E.oneAt a n ω) s D = E.first ω₂ (E.oneAt a n ω₂) s D := by
  funext w
  cases w with
  | a b r e =>
    simp only [Env.first, ← h.shape]
    split_ifs with h1
    · rw [h.ownEq hD h1.2.2]
    · rfl
  | key k => simp only [Env.first, h.out, h.same Ctx.I]
  | _ => simp only [Env.first]
theorem Twins.real (j : ℕ) {w : Wire} (hw : Read E s ((E.c ω).shape .none s 1 D) w) :
    E.real ω s D j w = E.real ω₂ s D j w := by
  have e := congrFun (h.sum hD j) w
  simp only [Pi.add_apply, Pi.smul_apply] at e
  rw [h.eff_first hD hw, h.symm.eff_first (h.held₂ hD) (h.shape ▸ hw), h.first hD] at e
  exact add_right_cancel e
theorem Twins.sim (j : ℕ) {w : Wire} (hw : Read E s ((E.c ω).shape .none s 1 D) w) :
    E.sim ω (E.oneAt a n ω) s D j w = E.sim ω₂ (E.oneAt a n ω₂) s D j w := by
  simp only [Env.sim, Pi.add_apply, h.real hD j hw, h.first hD]
omit hD
section Lists
variable (hd : heldOf (realAt E ω a n).st s = some pub.deal) (hη : (E.c ω).shapeOn .none s pub = (E.c ω).shape .none s 1 pub.deal)
include hd hη
theorem Twins.listOn : E.list ω s pub k = E.list ω₂ s pub k := by
  funext j
  rw [Env.list, Env.list, ← h.shapeOn, ← h.preVals]
  exact preVals_reads <| onAttempts fun w hw => h.real hd j (hη ▸ hw)
theorem Twins.ownOn (j : ℕ) : (E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.sim ω (E.oneAt a n ω) s pub.deal j) =
    (E.c ω₂).preVals s ((E.c ω₂).shapeOn .none s pub) pub.vals k (E.sim ω₂ (E.oneAt a n ω₂) s pub.deal j) := by
  rw [← h.shapeOn, ← h.preVals]
  exact preVals_reads <| onAttempts fun w hw => h.sim hd j (hη ▸ hw)
theorem Twins.listOn' : E.list' ω (E.oneAt a n ω) s pub k = E.list' ω₂ (E.oneAt a n ω₂) s pub k := by
  funext j
  simp only [Env.list', h.ownOn hd hη, h.listOn hd hη]
end Lists
variable (hl : ListAt E ω (realAt E ω a n).st s k pub)
include hl
theorem Twins.list₁ : E.list ω s pub k = E.list ω₂ s pub k := h.listOn hl.held.held hl.shape
theorem Twins.own (j : ℕ) : (E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.sim ω (E.oneAt a n ω) s pub.deal j) =
    (E.c ω₂).preVals s ((E.c ω₂).shapeOn .none s pub) pub.vals k (E.sim ω₂ (E.oneAt a n ω₂) s pub.deal j) := h.ownOn hl.held.held hl.shape j
theorem Twins.list' : E.list' ω (E.oneAt a n ω) s pub k = E.list' ω₂ (E.oneAt a n ω₂) s pub k := h.listOn' hl.held.held hl.shape
end Gyre.Async.Coupling
