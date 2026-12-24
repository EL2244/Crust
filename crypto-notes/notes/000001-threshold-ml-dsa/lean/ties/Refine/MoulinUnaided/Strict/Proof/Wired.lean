import Refine.MoulinUnaided.Strict.Proof.World
/-! # The step on real messages, under the store -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools closed)
open EngineWire (Limits)
open JoinedWhole (Want)
open IdealSigner (Oracle)
open Refine.Feed
open Refine.MoulinUnaided.Active (machines)

variable (S : Setup) {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {O : Type} {RO : O → Type}
def inner' (i : ℕ) : Rule Taken ((O ⊕ Want Q T.engine) ⊕ Act rounds Val F) (Two (Two RO (Want.Ans Q T.engine)) (Act.Ans rounds)) :=
  ⟨fun _ _ => True, fun U x r U' => match x, r with | .inl (.inr y), r => wanted i U y r U' | .inl (.inl _), _ | .inr _, _ => U' = U⟩
def outer (i : ℕ) : Rule Taken (O ⊕ Want Q T.engine ⊕ T.suite.Prim) (Two RO (Two (Want.Ans Q T.engine) (Suite.Prim.Ans T.suite))) :=
  ⟨fun _ _ => True, fun U x r U' => match x, r with | .inr (.inl y), r => wanted i U y r U' | .inl _, _ | .inr (.inr _), _ => U' = U⟩
theorem active_same (i k x) (m : State × Set ℕ) {U} (h : Sound i U m.1) (brief : Brief x) :
    Same (inner' (T := T) i) (fun y U => Sound i U y.2.1) (Active.step S Q T i k x m) (Active.step (mild S) Q T i k x m) U := by
  refine Same.via (S := inner' (T := T) (O := Oracle) (RO := Oracle.Answer) i) ?_ ?_
  · refine .ite (fun _ => .ret h) fun _ => Same.bind (P := fun _ U' => U' = U) ?_ ?_
    · cases asked x
      exacts [.ret rfl, .ask trivial fun _ _ e => .ret e]
    rintro b _ rfl
    refine .ite (fun _ => Same.map ((step_same S h x brief).via ?_) fun _ _ k => k) fun _ => .ret h
    rintro ((_ | _ | _) | _) _ -
    exacts [.ask trivial fun _ _ e => .ret e, .ret rfl, .ask trivial fun _ _ e => .ret e, .ask trivial fun _ _ e => .ret e]
  · rintro ((_ | _) | _) _ - <;> exact .ask trivial fun _ _ e => .ret e
theorem wired_same (i k x r) (s : (machines S Q T L n).State) {U} (h : Sound i U s.1.1) (brief : Brief (x.map id (·.1))) :
    Same (outer (T := T) i) (fun y U => Sound i U y.2.1.1) ((machines S Q T L n).step i k x r s) ((machines (mild S) Q T L n).step i k x r s) U := by
  have code {α : Type} {I : Taken → Prop} (p : T.suite.Code α) {U} (e : I U) : Sure (outer (Q := Q) (T := T) i) (fun _ => I)
      ((heard Q T L n).code T.suite (RO' := Two (Ora.Ans (Z.setup C R)) fun _ : T.suite.Handle × T.suite.Input => T.suite.Stream) p) U :=
    Same.keeps_via (fun _ _ e => .ask trivial fun _ _ k => .ret (k ▸ e)) p e
  refine Same.bind (code (I := (· = U)) _ rfl) ?_
  rintro ⟨ok, l⟩ _ rfl
  have same (su st e) : Protocol.inStep (RO' := Two (Ora.Ans (Z.setup C R)) fun _ : T.suite.Handle × T.suite.Input => T.suite.Stream)
      { heard Q T L n with State := State × Set ℕ, setup := su, step := st } T.suite (fun x => .ask (.inl x) .ret) ok e =
      (heard Q T L n).inStep T.suite (fun x => .ask (.inl x) .ret) ok e := by
    funext y t; rcases y with (y | y) | y <;> rfl
  dsimp only
  rw [same, same]
  refine Same.bind ((active_same S (Q := Q) (T := T) i k _ s.1 h brief).serve (L := fun U _ U' => U = U') ?_ rfl) ?_
  · rintro ((_ | _) | _) _ _ _ rfl -
    exacts [.ask trivial fun _ _ e => .ret ⟨_, e, rfl⟩, .ask trivial fun _ _ e => .ret ⟨_, e, rfl⟩, .ret ⟨_, rfl, rfl⟩]
  rintro ⟨⟨y, s'⟩, acts⟩ _ ⟨_, e, rfl⟩
  exact Same.bind (code (I := fun U => Sound i U s'.1) _ e) fun _ _ e => .ret e
theorem net_sure (bad c y) (z : (Unkeyed (heard Q T L n) T.suite).Shared) (h : Whole z.1) :
    Sure (.free (γ := Unit)) (fun r _ => Whole r.2.1 ∧ (outer (O := Unit) (RO := fun _ => Unit) (c.getD 0)).post (taken z.1) (.inr y) r.1 (taken r.2.1))
      ((Unkeyed (heard Q T L n) T.suite).ideal bad c y z) () := by
  cases y with
  | inl y => exact (free_via (ideal_sure bad c y z.1 h) _).map fun _ _ k => k
  | inr y => exact (Same.free _).map fun _ _ _ => ⟨h, rfl⟩
theorem outer_grows {i U U'} {y : Want Q T.engine ⊕ T.suite.Prim} {r} (h : (outer (O := O) (RO := RO) i).post U (.inr y) r U') : U ⊆ U' := by
  cases y
  exacts [wanted_grows h, h.ge]

theorem served_same (i k x) (brief : Brief (Sum.map id (·.1) x)) (bad r) (s : (machines S Q T L n).State) (z : (Unkeyed (heard Q T L n) T.suite).Shared)
    (w : Whole z.1) (h : Sound i (taken z.1) s.1.1) :
    Same .free (fun y _ => Whole y.2.1 ∧ Sound i (taken y.2.1) y.1.2.1.1 ∧ taken z.1 ⊆ taken y.2.1)
      (((machines S Q T L n).step i k x r s).serve ((Unkeyed (heard Q T L n) T.suite).link bad i) z)
      (((machines (mild S) Q T L n).step i k x r s).serve ((Unkeyed (heard Q T L n) T.suite).link bad i) z) () := by
  refine Same.mono ((wired_same S i k x r s h brief).serve (L := fun U (z' : (Unkeyed (heard Q T L n) T.suite).Shared) _ =>
    U = taken z'.1 ∧ Whole z'.1 ∧ taken z.1 ⊆ U) ?_ ⟨rfl, w, subset_rfl⟩) ?_
  · rintro (y | y) _ z ⟨⟩ ⟨rfl, w, sub⟩ -
    · exact .ask trivial fun _ _ _ => .ret ⟨_, rfl, rfl, w, sub⟩
    · refine (net_sure _ (some i) y z w).mono fun r _ k => ⟨taken r.2.1, ?_, rfl, k.1, sub.trans (outer_grows k.2)⟩
      cases y <;> exact k.2
  · rintro _ _ ⟨_, a, rfl, b, c⟩
    exact ⟨b, a, c⟩
end Refine.MoulinUnaided.Strict
