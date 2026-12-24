import Gyre.Async.Proof.Keys.MapInjStage
import Gyre.Async.Proof.Keys.MapInjTab
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Classical Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}
variable {s : Sd L} {D : Stmts ℕ (V L)} {pub : Pub ℕ (V L)} {k j : ℕ}

attribute [local irreducible] Setup.game
theorem held_change {b i : ℕ} (x y : Plan L) (e : x.out = y.out) (k : ℕ) :
    x.val E s b i (.share k) = y.val E s b i (.share k) ∧ x.val E s b i (.opn k) = y.val E s b i (.opn k) := by
  simp only [Plan.val, e, and_self]
variable (h : Twins E a n ω ω₂) (hD : heldOf (realAt E ω a n).st s = some D)
include h
variable (hp : pubOf (realAt E ω a n).st s k = some pub)
include hp
omit h in
theorem shapeOn_deal (hE : E.Fit) (hF : Fine E ω a n) : (E.c ω).shapeOn .none s pub = (E.c ω).shape .none s 1 pub.deal := by
  rw [Ctx.shapeOn, (pub_held hE hF hp).2]
  rfl
theorem Twins.listK : E.list ω s pub k = E.list ω₂ s pub k :=
  h.listOn (pub_held h.fit h.fine hp).1 (shapeOn_deal hp h.fit h.fine)
theorem Twins.ownK (j : ℕ) : (E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.sim ω (E.oneAt a n ω) s pub.deal j) =
    (E.c ω₂).preVals s ((E.c ω₂).shapeOn .none s pub) pub.vals k (E.sim ω₂ (E.oneAt a n ω₂) s pub.deal j) :=
  h.ownOn (pub_held h.fit h.fine hp).1 (shapeOn_deal hp h.fit h.fine) j
theorem Twins.listK' : E.list' ω (E.oneAt a n ω) s pub k = E.list' ω₂ (E.oneAt a n ω₂) s pub k :=
  h.listOn' (pub_held h.fit h.fine hp).1 (shapeOn_deal hp h.fit h.fine)
theorem Twins.pads : E.pads ω (E.oneAt a n ω) s pub k = E.pads ω₂ (E.oneAt a n ω₂) s pub k := by
  have e : (fun p => (withPads (E.c ω) p).partVals .none s (.pre k)) = fun p => (withPads (E.c ω₂) p).partVals .none s (.pre k) :=
    h.same fun c p => (withPads c p).partVals .none s (.pre k)
  simp only [Env.pads, h.listK hp, h.listK' hp, fun p => congrFun e p]
theorem Twins.nus (dg : Digest ℕ (V L)) : E.nus ω (E.oneAt a n ω) s pub k dg = E.nus ω₂ (E.oneAt a n ω₂) s pub k dg := by
  simp only [Env.nus, h.listK hp, h.listK' hp, h.shapeOn, h.same Ctx.chkPoint, h.same Ctx.circ]
omit hp
include hD
theorem Twins.second : E.second ω (E.oneAt a n ω) (realAt E ω a n).st s D = E.second ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s D := by
  funext w
  simp only [Env.second, h.shape, h.same Ctx.circ, h.first hD, ← h.alike.pub, ← h.alike.dig]
  split_ifs with hw
  · generalize hw.choose_spec.choose = i
    generalize hw.choose = k
    rcases e1 : pubOf (realAt E ω a n).st s k with _ | pub <;> rcases digOf (realAt E ω a n).st s k with _ | dg <;>
      dsimp only
    exact congrFun (h.nus e1 dg) i
  · rfl
omit hD
include hp
theorem Twins.kmask {dg pf} (h2 : digOf (realAt E ω a n).st s k = some dg) (h3 : proofOf (realAt E ω a n).st s k j = some pf)
    {m : ℕ} (hl : let η := (E.c ω).shape .none s 1 pub.deal; E.p.counts.Live1 s (E.p.counts.tau s η) η.proved (.mask k j m)) :
    E.kmask ω (E.oneAt a n ω) (realAt E ω a n).st s pub k dg j pf = E.kmask ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s pub k dg j pf := by
  obtain ⟨hD, hd⟩ := pub_held h.fit h.fine hp
  have hη := shapeOn_deal hp h.fit h.fine
  have hl0 : E.p.counts.Live1 s (E.p.counts.tau s ((E.c ω).shape .none s 1 pub.deal)) ((E.c ω).shape .none s 1 pub.deal).proved
      (.mask k j 0) := ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, by have := hl.2.2.2.2; omega⟩
  have hB := h.box
  funext u
  rw [Env.kmask, Env.kmask]
  by_cases hj : (E.c ω).honest s j
  · have hj₂ : (E.c ω₂).honest s j := h.same Ctx.honest ▸ hj
    rw [if_pos hj, if_pos hj₂]
    have ends {e : ℕ} (he : e < 2) :
        ((E.c ω).chkForms s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).ev ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) =
        ((E.c ω₂).chkForms s ((E.c ω₂).shapeOn .none s pub) pub (.pre k) j pf e).ev
          ((E.c ω₂).wires .none s pub ((E.c ω₂).truePt s j)) := by
      rw [← honest_ends h.fit h.plain h.enough h.fine hp h2 h3 hD hl0 hj e he, ← honest_ends h.fit h.plain h.enough h.fine₂
        (h.alike.pub ▸ hp) (h.alike.dig ▸ h2) (h.alike.proof ▸ h3) (h.held₂ hD) (h.shape ▸ hl0) hj₂ e he, h.wires (held_one (held_of_heldOf hD) hd),
        h.shapeOn, h.same Ctx.chkForms]
    have r1 (w : Wire) (hw : Read E s ((E.c ω).shapeOn .none s pub) w) :
        (E.c ω).wires .none s pub ((E.c ω).truePt s j) w = (E.c ω₂).wires .none s pub ((E.c ω₂).truePt s j) w := by
      have := h.real hD j (hη ▸ hw)
      simp only [Env.real, pub0] at this
      simp only [Ctx.wires, hd] at this ⊢
      rcases hw with ⟨u, -, rfl⟩ | ⟨k, rfl⟩
      · simpa only [ownWire, Plan.wireAt, Plan.placeIn, onFirst, if_true] using this
      · exact this
    have r2 (w : Wire) (hw : Read E s ((E.c ω).shapeOn .none s pub) w) : E.sim ω (E.oneAt a n ω) s pub.deal j w = E.sim ω₂ (E.oneAt a n ω₂) s pub.deal j w :=
      h.sim hD j (hη ▸ hw)
    simp only [map_smul, ends (show 0 < 2 by omega), ends (show 1 < 2 by omega), fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) (onAttempts r1) t).1,
      fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) (onAttempts r1) t).2, fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) (onAttempts r2) t).1,
      fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) (onAttempts r2) t).2]
    simp only [hB, h.shapeOn, h.same listOf, h.same digestWeights]
  · have hj₂ : ¬ (E.c ω₂).honest s j := h.same Ctx.honest ▸ hj
    rw [if_neg hj, if_neg hj₂]
    simp only [h.ownK hp, h.listK hp, h.second hD]
    simp only [hB, h.shapeOn, h.same listOf, h.same digestWeights, h.same half, h.same chkSum, h.same Ctx.circ]
omit hp
include hD
theorem Twins.target : E.target ω (E.oneAt a n ω) (realAt E ω a n).st s D = E.target ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s D := by
  funext w
  simp only [Env.target, ← h.shape, h.second hD, ← h.alike.pub, ← h.alike.dig, ← h.alike.proof]
  split_ifs with hw
  · have hl := hw.choose_spec.choose_spec.choose_spec.1
    generalize hw.choose_spec.choose_spec.choose = m at hl ⊢
    generalize hw.choose_spec.choose = j at hl ⊢
    generalize hw.choose = k at hl ⊢
    rcases e1 : pubOf (realAt E ω a n).st s k with _ | pub <;> rcases e2 : digOf (realAt E ω a n).st s k with _ | dg <;>
      rcases e3 : proofOf (realAt E ω a n).st s k j with _ | pf <;> dsimp only
    obtain rfl : _ = D := Option.some.inj ((pub_held h.fit h.fine e1).1.symm.trans hD)
    exact congrFun (h.kmask e1 e2 e3 hl) m
  · rfl
theorem Twins.rows : E.rows ω (E.oneAt a n ω) (realAt E ω a n).st s D = E.rows ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s D := by
  have e : E.onRows ω (E.oneAt a n ω) (realAt E ω a n).st s D = E.onRows ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s D := by
    funext w
    cases w <;> simp only [Env.onRows, h.target hD]
  have hw := h.same Ctx.wire fun c S Q => by
    funext F s ys Ds pt w
    cases w <;> simp only [Ctx.wire, Ctx.rowVal]
  rw [Env.rows, Env.rows, e, hw, h.same Ctx.shapes]
omit hD
variable (hM : ∀ s Ds, dealsM (realAt E ω a n).st s = some Ds →
  E.rowsM ω (E.oneAt a n ω) (realAt E ω a n).st s Ds = E.rowsM ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s Ds)
include hM
theorem Twins.rowsAt : E.rowsAt ω (E.oneAt a n ω) (realAt E ω a n).st = E.rowsAt ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st := by
  funext s b i r
  simp only [Env.rowsAt, ← h.alike.held, ← h.alike.dealsM]
  split_ifs
  · split
    · rename_i e
      rw [h.rows e]
    · rfl
  · split
    · rename_i e
      rw [hM _ _ e]
    · rfl
theorem Twins.dealer {i ks H} (hd : DealtBy (realAt E ω a n).st s i ks H) {v : Val} (hv : v ∈ (E.c ω).layout s H.prev)
    (hm : ∀ m, v ≠ .mask m) : (E.c ω).truePt s 0 i H v = (E.c ω₂).truePt s 0 i H v := by
  have e := h.moved hd hv 0
  have d : (E.chg a n ω).val s H.b i v = (E.chg a n ω₂).val s H.b i v := by
    cases v with
    | a r => simp only [Env.shift, Plan.val, Env.plan, h.rowsAt hM]
    | mask m => exact absurd rfl (hm m)
    | share k => exact (held_change (b := H.b) _ _ h.out k).1
    | opn k => exact (held_change (b := H.b) _ _ h.out k).2
  rw [Env.moved, Env.moved, d] at e
  exact add_right_cancel e
theorem Twins.plan : E.plan ω (E.oneAt a n ω) (realAt E ω a n).st = E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st := by
  have hr : (E.plan ω (E.oneAt a n ω) (realAt E ω a n).st).rows = (E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st).rows := h.rowsAt hM
  have hm : (E.plan ω (E.oneAt a n ω) (realAt E ω a n).st).masks = (E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st).masks := by
    funext s b i m
    simp only [Env.plan]
    rw [← h.alike.dealt, h.rowsAt hM]
    split
    · rename_i ks H e
      have hd : DealtBy (realAt E ω a n).st s i ks H := (dealtOf_spec e).1
      have e1 (y : Val → V L) : (∀ v ∈ (E.c ω).layout s H.prev, (∀ m, v ≠ .mask m) → y v = (E.c ω).truePt s 0 i H v) =
          ∀ v ∈ (E.c ω₂).layout s H.prev, (∀ m, v ≠ .mask m) → y v = (E.c ω₂).truePt s 0 i H v := by
        rw [← h.layout]
        exact propext (forall₃_congr fun v hv hm => by rw [h.dealer hM hd hv hm])
      simp only [Env.dmasks, e1, h.same Ctx.masked, h.same Ctx.forms, h.same Ctx.score, h.same Ctx.total,
        h.same Ctx.weighs, h.out]
    · rfl
  have hq : (E.plan ω (E.oneAt a n ω) (realAt E ω a n).st).pads = (E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st).pads := by
    funext s st v i l
    simp only [Env.plan, ← h.alike.pub]
    split
    · rename_i e
      exact congrFun (congrFun (congrFun (h.pads e) v) i) l
    · rfl
  have ho : (E.plan ω (E.oneAt a n ω) (realAt E ω a n).st).out = (E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st).out := h.out
  generalize E.plan ω (E.oneAt a n ω) (realAt E ω a n).st = x at hr hm hq ho
  generalize E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st = y at hr hm hq ho
  cases x
  cases y
  simp_all
theorem Twins.eq : ω = ω₂ := h.eq_of_plan (h.plan hM) (fun _ _ _ _ hk hD hr hu => h.tape hD hk hr hu) h.both.raw
  fun _ _ _ _ hi hc => (h.opening hi (Option.get_mem hc)).1
end Gyre.Async.Coupling
