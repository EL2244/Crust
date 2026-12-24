import MoulinMajority.Threshold.Claims
import MoulinMajority.Threshold.Proof.Top
import MoulinMajority.Proof.Forms
import Common.Hops.Proof.PassMeets
import Common.Hops.Proof.PassTop
import Common.Threshold.Main
/-! # The lower levels, and the bounds in the terms of `Common.Hardness` -/
namespace MoulinMajority.Threshold.Forms
open Common Common.Threshold Common.Hop
variable {G : Setup}
theorem levels (G : Setup) (level A) : forgery G level A ≤ forgery G 4 A :=
  (hierarchy _ _ _ _ (model G) _ G.corrupt A ⟨fun _ _ _ _ => pure (), Eq⟩ fun _ _ h => h.1).1 level 4 (Fin.le_last level)
theorem inOurGame : InOurGame := fun G level A ok => (levels G level A).trans (toGame_holds G A ok)
theorem unforgeable : Unforgeable := fun G M n level A ok s c a m => (levels G level A).trans
  ((againstClassical G M n A ok s c a m).trans_eq (by
    rw [MoulinMajority.Forms.bound_eq]; unfold fixedPoint collision; push_cast; rfl))
theorem quantum : UnforgeableQuantum := fun G M n d h level A ok s c a m => (levels G level _).trans
  ((againstQuantum G M n d h A ok s c a m).trans_eq (congrArg (· + _) (MoulinMajority.Forms.bound_eq ..)))
theorem above (G : Setup) : Hop.ShapedAbove (toGame G) Threshold.Move.isOracle Move.isOra (fun _ => ()) (fun _ => True) id 0 5 1 False := by
  refine ⟨fun _ x => match x with
      | .oracle z => .ask (Sum.inl (Move.online (.ora z))) .ret | x => Prod.fst <$> (toGame G).host x ((start G).log, fun _ => []),
    fun _ => True, ⟨fun s x u => ?_, fun t x k u => ?_⟩, ⟨fun _ => trivial, fun x s u _ => ?_, fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨fun _ => trivial, fun x s u _ => calls_down (few_front x s u).2, fun _ _ _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩,
    fun _ _ => trivial, False.elim⟩
  · cases x with
    | oracle z => rfl
    | _ => cases u
  · cases x with
    | oracle z => exact And.intro rfl ⟨le_rfl, fun _ => trivial⟩
    | _ => cases u
  · have e : (Sum.elim Move.isOra fun _ : (toGame G).Z => true) = onBelow (Move.isOra (G := G)) :=
      funext fun | .inl _ => rfl | .inr e => e.elim
    exact e ▸ calls_down (few_front x s u).1
theorem algorithm : ForgerIsAlgorithm := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨sm, f, -⟩ := KeyOnly.shapes G κ
  obtain ⟨run, shape, u, fw⟩ := (f false).1
  refine Hop.Shaped.reduction (Hop.Shaped.comp le_rfl (above G) shape) (fun A => (run _).trans (Hop.composes ..).symm) rfl
    (KeyOnly.kinds_comp KeyOnly.none_kind u) (Hop.small_of_kinds _ sm.1 fun x h => ?_) (Hop.small_const Common.Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (fun x s h => ?_) fw, le_rfl⟩))
  · cases x with
    | oracle z => exact sm.2 (.online (.ora z)) rfl
    | _ => cases h
  · cases x with
    | oracle z => exact .inr ⟨.inl (.online (.ora z)), rfl, rfl, rfl⟩
    | _ => cases h
theorem mine {p : Prog (Threshold.Move (scheme G)) Threshold.Move.Reply (Forgery (types G))} {s n} (h : Law.Calls Threshold.Move.isOracle p n) :
    (toGame G).Mine (fun _ => false) (onBelow (!!Move.isOra ·)) p s n := by
  induction p generalizing s n with
  | ret f => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    refine (if_neg Bool.false_ne_true).mpr ?_
    by_cases o : x.isOracle
    · cases x with
      | oracle z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | _ => cases o
    · refine Law.spends_of_calls (k := 0) ?_ (Nat.zero_le _) fun r m le => ih r.1 (Law.calls_mono (h.2 r.1) ((Nat.sub_le ..).trans le))
      simp only [Bool.not_not]
      exact Law.calls_iff.2 (calls_down (few_front x s o).1)
theorem counted : Counted := fun G M n A c m => by
  refine ⟨fun i => ?_, (passes (Hop.Pass.meets _ _ _ _ _ |>.1 A n c) m).2⟩
  have := (Hop.Pass.passes _ _ _ _ _ _ _ _ (toGame G) (fun _ => false) (!Move.isOra ·) id nofun).2.1 A n (fun _ => mine (c _)) i
  simpa only [Bool.not_not] using this
theorem standard : UnforgeableFromStandard := fun G M n level A ok s c a m =>
  have h : MoulinMajority.Classical G ((toGame G).run A) n (5 * (M + 2)) := ⟨ok, s, c, counted G M n A a m⟩
  ⟨fun L pre S l₁ l₂ => (inOurGame G level A ok).trans (MoulinMajority.Forms.fromStock G _ n _ h L pre S l₁ l₂),
    (inOurGame G level A ok).trans (MoulinMajority.Forms.fromLattices G _ n _ h)⟩
end MoulinMajority.Threshold.Forms
