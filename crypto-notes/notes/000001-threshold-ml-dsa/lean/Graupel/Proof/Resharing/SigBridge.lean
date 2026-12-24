import Graupel.Proof.Resharing.SigTables
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the signing code of a machine, under the hosts of both games -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α : Type}
section
variable {Z β : Type} {V : Z → Type}
theorem hidden_coins {CT : Type} {read : (c : Spot L CT) → Prog Z V c.Ans} {n o a b c d} :
    hidden 3 read n o (.base (.coins a b c d)) = sample (PrfInput.dist (.coins a b c d)) := by
  unfold hidden; exact if_pos ⟨by decide, rfl⟩
theorem hidden_base {CT : Type} {read : (c : Spot L CT) → Prog Z V c.Ans} {n o x} (h : ∀ a b c d, x ≠ .coins a b c d) :
    hidden 3 read n o (.base x) = read (.inr o, .base x) := by
  unfold hidden
  cases x
  case coins => exact (h _ _ _ _ rfl).elim
  all_goals exact (if_neg fun u => nomatch u.2).trans (by rw [if_pos ⟨rfl, rfl⟩])
end
theorem toward_congr {F : Primitives E} {p q : Secrets} (id : q.id = p.id) (B k S) :
    toward F B { q with keys := k } S = toward F B { p with keys := k } S := by cases p; cases q; cases id; rfl
namespace Tables
variable (g : Tables F C) (κ κ' : Up.Keys engine)
abbrev rightHost := Up.beside g.side (g.bare κ).low.beneath.host
theorem below_ora (z) (Φ) (s : (g.bare κ).low.beneath.σ) : avg ((g.bare κ).low.beneath.host (.ora z) s) Φ = Φ (g.below z, s) := by
  obtain ⟨⟨T', mem⟩, ⟨⟨κ', st, inputs⟩, lots, drawn⟩, read⟩ := s
  refine (avg_under ..).trans ((val_map ..).trans ((val_map ..).trans ((val_call (g.bare κ).low.above (Sum.inl (.ora z)) ..).trans ?_)))
  refine (avg_under ..).trans ((val_map ..).trans ((Graupel.Mirror.val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
  exact (Graupel.Mirror.Low.val_seal (G := (g.bare κ).low) (.ora z) _).trans (avg_pure ..)
/-- The layer's oracles give the values of the ideal game's table. -/
theorem val_relay (z : Oracles) (Y) (s) : Hop.val (g.rightHost κ) Y (relay C z) s = Y (g.cells κ' (.inl z)) s := by
  rcases z with z | z
  swap; · exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
  cases z
  case gate => exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
  all_goals exact (val_ask ..).trans ((g.below_ora ..).trans (val_ret ..))
variable {κ κ'} {store : Wide.Store (setup E C)} {reads : List (Unit × Keyed' × Offsets.Cell 128)}
  {site : Digest → ℕ × Digest × ℕ} {name : Digest} {i : Seat L} {v : Vault L kem.CT} {p : Secrets}
/-- The public work of signing above the layer, under any host r that answers as the layer does. -/
theorem right_signing {q : Secrets} (id : q.id = p.id) (a : site name = (i.1.val, (v.ring i).rid, Whole.code (first F q.table) q.handle))
    {r : (y : Ask E L kem.CT ⊕ Below E C) → Vault L kem.CT → Lower E L kem C (Two Ask.Ans Wide.Call.Reply y × Vault L kem.CT)}
    (ora : ∀ z, r (.inl (.oracle z)) v = (·, v) <$> relay C z) (hash : ∀ x, r (.inl (.hash x)) v = pure (F.hash x, v))
    (key : ∀ j x, r (.inl (.key (.sign j x))) v = (·, v) <$> ((v.ring i).held j).elim (fun k => pure (F.prf k (.base x)))
      fun _ => call (R := Two Wide.Call.Reply Side.Ans)
        (Sum.inr (Sum.inr (Sum.inr (some (i.1, (v.ring i).rid, min i.2 j, max i.2 j)), PrfIn.base x))))
    (below : ∀ y, r (.inr y) v = (·, v) <$> call (Sum.inl y)) (c : Graupel.Mixed (E := E) (L.t 0) (L.n 0) (bad C 0) α) (Y) :
    ∀ s : (g.member κ store reads site name i (v.ring i)).low.beneath.σ, Hop.val (g.rightHost κ') Y ((c.via fun
        | .inl y => own (signing y)
        | .inr y => (placed F C i (v.ring i) q y).via fun z => call (Sum.inr z)).serve r v) s =
      Hop.val ((g.member κ store reads site name i (v.ring i)).mixed p) (fun y s' => Y (y, v) s') c s := by
  induction c with
  | ret x => intro s; rw [val_ret]; exact val_pure ..
  | draw q f ih => intro s; rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun y => ih y s))
  | ask x f ih =>
    intro s
    rw [val_ask]
    rcases x with (z | x | ⟨j, x⟩) | y
    · refine (val_bind ..).trans ((congrArg (Hop.val _ _ · s) (ora _)).trans ((val_map ..).trans ((g.val_relay κ' κ' ..).trans ?_)))
      rw [Ground.mixed, avg_pure, Ground.ans, ← g.cells_ora κ store reads site κ']
      exact ih _ s
    · rw [Ground.mixed, avg_pure]
      exact (val_bind ..).trans ((congrArg (Hop.val _ _ · s) (hash _)).trans ((val_pure ..).trans (ih _ s)))
    · rw [Ground.mixed, avg_pure]
      refine (val_bind ..).trans ((congrArg (Hop.val _ _ · s) (key j x)).trans ((val_map ..).trans ?_))
      simp only [Ground.ans]
      cases (v.ring i).held j with
      | inl y => exact (val_pure ..).trans (ih _ s)
      | inr n => exact (val_ask ..).trans ((avg_pure ..).trans ((val_ret ..).trans (ih _ s)))
    have pass (z : Below E C) (Y) : Hop.val (g.rightHost κ') Y (r (.inr z) v) s =
        avg ((g.bare κ').low.beneath.host z s) fun u => Y (u.1, v) u.2 :=
      (congrArg (Hop.val _ _ · s) (below z)).trans ((val_map ..).trans (val_call (g.rightHost κ') (Sum.inl z) ..))
    cases y
    case b1 j U u =>
      refine (val_bind ..).trans ((pass ..).trans ((congrArg _ (funext fun u => ih _ _)).trans ?_))
      rw [toward_congr id]
      simp only [Ground.mixed, Base.routed, Ground.towardOf, Ground.bad, Ground.target]
      rw [a]; rfl
    all_goals exact (val_bind ..).trans ((pass ..).trans (congrArg _ (funext fun u => ih _ _)))
end Tables
end Graupel.Reshare.Mirror
