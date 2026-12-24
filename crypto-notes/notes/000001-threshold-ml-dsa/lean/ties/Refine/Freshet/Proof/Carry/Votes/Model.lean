import Refine.Freshet.Proof.Carry.Votes.Ballots
import Refine.Freshet.Proof.Carry.Rel
/-! # The model's two votes -/
noncomputable section
namespace Refine.Freshet.Whole.Votes
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {l : Party Y} {m : Dealing.State Y.G} {d : Dealing.Deal Y.G}
  {r : Fin Y.G.V → Fin 4 → Dealing.Row Y.G} {v : Fin Y.G.V} {M : Bytes} {tab : Dig} {entries : Entries Y}
omit [Lock] in
theorem each_some {α : Type} {n : ℕ} (f : Fin n → α) : (each n fun k => some (f k)) = some f := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih => rw [each_succ, ih]; exact congrArg some (Fin.cons_self_tail f)
theorem fixed_ownRow (rows : if l ∈ d.base then r = (coinsOf T κ l).rows else (m.proc κ l).rows = some r) (k : Fin 4) :
    Common.fixed T (Dealing.ownRow m κ l d v k) = PMF.pure (some (r v k)) := by
  rw [Dealing.ownRow]
  split_ifs at rows ⊢
  · subst rows; rfl
  · rw [rows]; rfl
theorem fixed_tags (dig : Dig) (b : Bool) (y : Party Y → F) : Common.fixed T (each Y.s.n fun j =>
    Dealing.read (G := Y.G) (.g (.tag dig b l j (y j)))) =
    PMF.pure fun j => T (.g (.tag dig b l j (y j))) := Fix.each_pure fun _ => rfl
theorem act_notarize (hold : m.HoldsDeal κ l d) (table : (m.proc κ l).table = some (tab, entries)) (entry : (entries v).isSome)
    (view : Y.view M = v.val) (free : (m.proc κ l).v1 v = none)
    (rows : if l ∈ d.base then r = (coinsOf T κ l).rows else (m.proc κ l).rows = some r) {dig : Dig} (hd : dig = T (.g (.digest (.ofFn tab ++ M)))) :
    let mix := Dealing.mix (G := Y.G) (T (.g (.mult dig))); let col := column d.base fun b => (m.proc κ l).pt b v
    let chk : Fin 32 → Fin 256 := T (.g (.check dig l (mix fun c => col c 0)))
    Common.fixed T (Dealing.act m κ l a (.notarize v M)) = PMF.pure
      (some ⟨fun y => mix fun c => Locks.evalRow (r v c) y, fun j => T (.g (.tag dig false l j (mix fun c => col c (Y.G.x j)))), chk⟩,
        m.put κ l { m.proc κ l with v1 := update (m.proc κ l).v1 v (some (M, dig, chk)) }) := by
  subst hd
  rw [Dealing.act]
  simp only [hold.1, table]
  rw [if_pos ⟨hold, entry, view.trans (by simp [Dealing.Setting.global]), free⟩, Fix.then (Fix.each_pure (fixed_ownRow rows)), each_some]
  dsimp only
  refine (Fix.then (Fix.call T _) _).trans ((Fix.then (Fix.call T _) _).trans
    ((Fix.then (fixed_tags _ _ _) _).trans ((Fix.then (Fix.call T _) _).trans ?_)))
  rw [← hold.1, ← table]
  rfl
theorem act_finalize {π : Dealing.Plan Y.G} {u n w1 φ} {listed : Finset (Party Y)} (hold : m.HoldsDeal κ l d)
    (table : (m.proc κ l).table = some (tab, entries)) (plan : (m.proc κ l).plan = some π) (key : (m.proc κ l).keys (Dealing.keyOf v) = some u)
    (entry : entries v = some (n, w1)) (view : Y.view M = v.val) (free : (m.proc κ l).v3 v = none)
    (rows : if l ∈ d.base then r = (coinsOf T κ l).rows else (m.proc κ l).rows = some r) {dig : Dig} (hd : dig = T (.g (.digest (.ofFn tab ++ M))))
    (card : listed.card = Y.s.t) {chk : Party Y → Fin 32 → Fin 256} (hchk : ∀ j, chk j = T (.g (.check dig j (Locks.evalRow φ (Y.G.x j)))))
    (voted : ∀ j ∈ listed, j ∉ Y.C → (m.proc κ j).v1 v = some (M, dig, chk j)) {c : Fin 256 → ℤ}
    (hc : c = sampleInBall (T (.h (take 48 (T (.h (take 64 (T (.h (take 64 (T (.h (PK.of a u).encode)) ++
      Core.formatted (T (.g (.salt dig φ))) M))) ++ w1Encode w1))))))) :
    let col := column d.base (fun b => (m.proc κ l).pt b v) 3; let p := m.proc κ l
    Common.fixed T (Dealing.act m κ l a (.finalize v M φ listed chk)) = PMF.pure
      (some ⟨fun y => Locks.evalRow (r v 3) y, fun j => T (.g (.tag dig true l j (col (Y.G.x j)))), T (.g (.key dig l (col 0))),
          noncePart p π n + scale c (keyPart p π (Dealing.keyOf v)) + (T (.g (.pad dig l (col 0))) : Dealing.Share Y.G)⟩,
        m.put κ l { m.proc κ l with v3 := update (m.proc κ l).v3 v (some M) }) := by
  subst hd hc
  simp only [Dealing.act, hold.1, table, plan, key, entry]
  rw [if_pos ⟨hold, view.trans (by simp [Dealing.Setting.global]), free⟩]
  refine (Fix.then (Fix.call T _) _).trans ((Fix.then (Fix.each_pure (v := fun _ => true) fun j => ?_) _).trans ?_)
  · exact congrArg PMF.pure (@decide_eq_true _ (_) (hchk j))
  rw [if_pos ⟨card, fun _ _ => rfl, voted⟩, Fix.then (fixed_ownRow rows 3)]
  refine (Fix.then (Fix.call T _) _).trans ((Fix.then (show Common.fixed T (Common.digest _ _ _) = PMF.pure _ from rfl) _).trans
    ((Fix.then (show Common.fixed T (Common.challengeOf _ _ _) = PMF.pure _ from rfl) _).trans
    ((Fix.then (fixed_tags _ _ _) _).trans ((Fix.then (Fix.call T _) _).trans ((Fix.then (Fix.call T _) _).trans ?_)))))
  rw [← hold.1, ← table, ← plan, Fix.pure]
  dsimp only
  rfl

end Refine.Freshet.Whole.Votes
