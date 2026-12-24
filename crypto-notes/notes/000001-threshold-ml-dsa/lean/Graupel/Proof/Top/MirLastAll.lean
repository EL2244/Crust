import Graupel.Proof.Top.MirLastTests
open Graupel.Proof
/-! # Graupel: the last step of the simulation -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {Q Z α β δ X : Type} {R : Q → Type} {V : Z → Type}

/-! ## Values at the tables -/
theorem yields_then {ev : Prog Q R δ → X} {p : Prog Q R α} {a} (h : Yields ev p a) (f : α → β) :
    Yields ev (p >>= fun x => pure (f x)) (f a) := h.bind (.pure _)
theorem yields_loop {ev : Prog Q R δ → X} {f : α → Prog Q R β} {v : α → β} (h : ∀ a, Yields ev (f a) (v a)) (l : List α) :
    ∀ acc, Yields ev (List.mapM.loop f l acc) (acc.reverse ++ l.map v) := by
  induction l with
  | nil => exact fun acc => (List.append_nil acc.reverse).symm ▸ .pure _
  | cons a l ih => exact fun acc => (h a).bind (by simpa using ih (v a :: acc))
theorem fixed_inl {Z' : Type} {V' : Z' → Type} (g : (z : Z ⊕ Z') → Two V V' z) (p : Prog Z V α) :
    fixed g (p.via fun z => call (R := Two V V') (Sum.inl z)) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
/-- The game below is won by a forgery on a message that was not signed, if its other tests hold. -/
theorem Low.fin_eq {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S) (w : Floor C S) (o)
    (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) :
    G.beneath.fin o (G.up w) =
      PMF.pure (Sign.forgesOf (hashOf G.top) G.keys.table.pk o (Wide.signedMus G.R w.mem.log)) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  have value (pk mus) : fixed G.top (Up.Held.forging o pk mus) = .pure (Sign.forgesOf (hashOf G.top) pk o mus) := by
    have hash (y) : Yields (fixed G.top : Prog _ _ Bool → _) (Up.hashing call y) (hashOf G.top y) := fun _ => rfl
    refine Yields.fixed ?_
    cases o
    exacts [.pure _, (Sign.yields_verify hash _ _ _).bind (yields_then (Sign.yields_digest hash _ _) _)]
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (Up.val_via reads ..) ?_)))))
  refine (congrArg (avg · _) (value ..)).trans ((avg_pure ..).trans ((Up.fin_on ..).trans ?_))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H : Holding F T N} {w : Under E T N C}
/-- What a win of the ideal game means. -/
def Wins (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E) (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf (hashOf G.low.top) c.log.pub.pk
  (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧ (model F T N).Protects c.log (strictAt 4) f.origin) ∧
    ∀ y, (model F T N).New c.log (c.log.Released y) true 4 f) ∧ Apart F l ∧ μ f.msg ∉ (others c f.msg).map μ
theorem left_fin (f : Forgery types) : G.leftGame.fin f (c, l) = PMF.pure (decide (G.Wins c l f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Oracle.H y)) (hashOf G.low.top y) := fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Oracle.H y))) (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells (((model F T N).unreleased 4 f c).via fun z => call (Sum.inl z)) = .pure
      (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
        (model F T N).Protects c.log (strictAt 4) f.origin) ∧ ∀ y, (model F T N).New c.log (c.log.Released y) true 4 f) :=
    (fixed_inl ..).trans (Yields.fixed (yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed (((Yields.of_fixed test).map _).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
/-- A forgery that wins the ideal game wins the game below. -/
theorem last_le (d : G.Dealt) (h : G.Rel c l H w) (f : Forgery types) :
    G.leftGame.fin f (c, l) ≤ G.rightGame.fin f (H, G.low.up w) := by
  rw [left_fin]
  by_cases win : G.Wins c l f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, apart, strict⟩ := win
  have origin := h.origin prot
  rw [h.pub] at strict
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.fin_eq w _
    (fun x a y b => no_clash apart (h.global.inputs x a) (h.global.inputs y b)) ⟨d.short, d.lists.le, h.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig))
      (Wide.signedMus G.low.R w.mem.log) = true := decide_eq_true ⟨valid, h.unsigned origin new strict⟩
  rw [yes]
  simp
end Ground
end Graupel.Mirror
