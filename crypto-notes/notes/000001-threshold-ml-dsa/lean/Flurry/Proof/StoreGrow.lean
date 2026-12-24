import Flurry.Proof.StoreDefs
import Flurry.Proof.BaseStep
import Common.MLDSA
import Common.Prog
import Common.Basic
import Common.Oracle
import Common.Laws
import Common.Dist
/-! # Stores: the log of the first game only grows -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} (A : Mat)
abbrev left : MidCode G := guard (gaussian A)
abbrev right : MidCode G := guard (ahead A false)

/-! ## Growth -/
/-- On each path the act keeps Grows. -/
structure Mono (p : MidAct G α) : Prop where out : ∀ K, ALeaves (Grows K) p fun _ => Grows K
namespace Mono
variable {p q : MidAct G α} {f : α → MidAct G β}
theorem bind (hp : Mono p) (hf : ∀ a, Mono (f a)) : Mono (p >>= f) :=
  ⟨fun K => (hp.out K).bind (fun a => (hf a).out K) fun _ h => h⟩
theorem pure (a : α) : Mono (G := G) (pure a) := ⟨fun _ => .pure a fun _ h => h⟩
theorem need (o : Option α) : Mono (G := G) (need o) := ⟨fun _ => .need o fun _ h => h⟩
theorem test (c : Prop) : Mono (G := G) (test c) := need _
theorem up (u : Prog _ (Plain G) α) : Mono (up u) := ⟨fun _ => .up u fun _ _ h => h⟩
theorem get : Mono (G := G) get := ⟨fun _ => .get fun _ h => h⟩
theorem modify (e : Mid G → Mid G) (h : ∀ K, Grows K (e K)) : Mono (modify e) :=
  ⟨fun _ => .modify e fun s hs => hs.trans (h s)⟩
theorem ite (c : Prop) [Decidable c] (hp : Mono p) (hq : Mono q) : Mono (if c then p else q) := by split_ifs <;> assumption
theorem each {n : ℕ} {f : Fin n → MidAct G α} (h : ∀ i, Mono (f i)) : Mono (each n f) := ⟨fun K =>
  (ALeaves.each (P := fun _ _ => True) fun i => ((h i).out K).conseq (fun _ h => h)
    fun _ _ h => ⟨h, fun _ _ => trivial⟩).conseq (fun _ h => h) fun _ _ h => h.1⟩
theorem map (e : α → β) (hp : Mono p) : Mono (e <$> p) := by rw [map_eq_pure_bind]; exact hp.bind fun _ => pure _
theorem byPair (m : Mem G) (i j x) : Mono (byPair m i j x) := up _
theorem baseOf (m : Mem G) (k r s) : Mono (baseOf m k r s) := by
  unfold Flurry.baseOf
  exact bind (each fun j => ite _ (byPair m _ j _) (pure 0)) fun _ => pure _
end Mono
theorem grows_note (K : Mid G) (l) : Grows K { K with log := l ++ K.log } :=
  ⟨fun _ h => List.mem_append_right _ h, List.suffix_rfl, id⟩
theorem grows_write (K : Mid G) (st sd v) : Grows K (K.write True st sd v) :=
  ⟨fun _ h => List.mem_cons_of_mem _ h, List.suffix_rfl, Or.inl⟩
theorem grows_fresh (K : Mid G) (d) : Grows K { K with fresh := d :: K.fresh } := ⟨fun _ h => h, List.suffix_cons .., id⟩
theorem mono_H (x : GIn G) : Mono ((left A).callG x) := ⟨fun K s hs => leaves_map' _ fun v => by
  cases mark x v; exacts [hs, hs.trans (grows_note s [_])]⟩
theorem mono_fips (y : Bytes) : Mono (liftM ((left (G := G) A).callH y) : MidAct G Out) := ⟨fun K s hs => by
  rw [lift_run]; exact leaves_bind' (leaves_map' (P := fun r => Grows K r.2) _ fun _ => hs.trans (grows_note s [_])) fun _ h => leaves_pure' h⟩
theorem lift_mu {σ Q : Type} {R : Q → Type} (h : Bytes → StateT σ (Prog Q R) Out) (pk msg : Bytes) :
    (liftM (muOf h pk msg) : Act σ R Bytes) =
      liftM (h pk) >>= fun a => liftM (h (take 64 a ++ msg)) >>= fun b => pure (take 64 b) := by
  simp only [muOf, liftM_bind, liftM_pure]
theorem mono_pads (S st sd d) : Mono ((left (G := G) A).pads S st sd d) :=
  .each fun _ => .ite _ ((mono_H A _).bind fun _ => (Mono.test _).bind fun _ => .pure _) (.pure _)
theorem mono_shut : Mono (G := G) shutBare :=
  (Mono.up _).bind fun o => (Mono.modify _ fun K => grows_fresh K o.1).bind fun _ => .pure _
theorem mono_settle (a b m k t ct c β) : Mono (G := G) (settle a b m k t ct c β) := by
  unfold settle masksBy turnsOf
  refine Mono.bind (.each fun j => .ite _ (.byPair m _ j _) (.pure 0)) fun _ => (Mono.map _ (.up _)).bind fun _ => ⟨fun K s hs => ?_⟩
  · rw [act_run_bind, get_run, pure_bind]
    refine ALeaves.ite (Pre := Grows K) (Post := fun _ => Grows K) _ (fun _ => .pure _ fun _ h => h) (fun _ => ?_) s hs
    exact (ALeaves.up (Post := fun _ => Grows K) _ fun _ _ h => h).bind
      (fun _ _ _ => by rw [act_run_bind, set_run, pure_bind]; exact hs) fun _ h => h
theorem mono_points (m : Mem G) (grp i d) : Mono (pointsOf m grp i d) := by
  unfold pointsOf
  refine Mono.bind (.each fun j => .ite _ (.byPair m _ j _) (.up _)) fun _ => .bind (.modify _ fun K => ?_) fun _ => .pure _
  exact .refl K
theorem mono_offer (m : Mem G) (grp i) : Mono ((left A).offer m grp i) := by
  dsimp only [left, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .get | exact .baseOf _ _ _ _
    | exact mono_shut | exact mono_points _ _ _ _ | refine .modify _ fun K => ?_ | refine .bind ?_ fun _ => ?_ | fail
theorem mono_open (m : Mem G) (o k) : Mono ((left A).open m o k) := by
  dsimp only [left, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .get | exact .baseOf _ _ _ _
    | exact mono_shut | exact mono_points _ _ _ _ | refine .modify _ fun K => ?_ | refine .bind ?_ fun _ => ?_ | fail
  exact grows_write K _ _ _
theorem mono_keep (m : Mem G) (κ k r w s) : Mono ((left A).keep m κ k r w s) := by
  dsimp only [left, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .get | exact .baseOf _ _ _ _
    | exact mono_shut | exact mono_points _ _ _ _ | refine .modify _ fun K => ?_ | refine .bind ?_ fun _ => ?_ | fail
  exact .refl K
theorem mono_enter (m : Mem G) (κ k r w s v) : Mono ((left A).enter m κ k r w s v) := by
  dsimp only [left, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .get | exact .baseOf _ _ _ _
    | exact mono_shut | exact mono_points _ _ _ _ | refine .modify _ fun K => ?_ | refine .bind ?_ fun _ => ?_ | fail
  exact .refl K
theorem mono_reveal (m : Mem G) (τ k a ct) : Mono ((left A).reveal m τ k a ct) := by
  dsimp only [left, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .get | exact .baseOf _ _ _ _
    | exact mono_shut | exact mono_points _ _ _ _ | refine .modify _ fun K => ?_ | refine .bind ?_ fun _ => ?_ | fail
  exact grows_write K _ _ _
theorem mono_take (m : Mem G) (k j x tag) : Mono ((left A).take m k j x tag) := by
  dsimp only [left, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .get | exact .baseOf _ _ _ _
    | exact mono_shut | exact mono_points _ _ _ _ | refine .modify _ fun K => ?_ | refine .bind ?_ fun _ => ?_ | fail
theorem mono_inner (rho : Rho) (m : Mem G) (x : Call G) : Mono (inner (left A) rho A m x) := by
  cases x with
  | g x => exact ⟨fun _ _ hs => leaves_map' _ fun _ => hs⟩
  | h y => exact ⟨fun _ _ hs => leaves_map' _ fun _ => hs⟩
  | name i p => exact .pure _
  | peek => exact .pure _
  | offer grp i => exact (Mono.test _).bind fun _ => (mono_offer A _ _ _).bind fun _ => .pure _
  | «open» o e sum =>
    exact (Mono.need _).bind fun _ => (Mono.test _).bind fun _ => (mono_H A _).bind fun _ =>
      (mono_open A _ _ _).bind fun _ => .pure _
  | finish κ sp sum =>
    refine (Mono.need _).bind fun k => ?_
    cases k.done with
    | some d => exact .pure _
    | none => exact (mono_pads A _ _ _ _).bind fun _ => ((mono_H A _).map _).bind fun _ =>
        (mono_keep A _ _ _ _ _ _).bind fun _ => .pure _
  | agree κ j => exact (Mono.need _).bind fun _ => (Mono.test _).bind fun _ => (Mono.byPair _ _ _ _).bind fun _ => .pure _
  | vouch κ => exact (Mono.need _).bind fun _ => (Mono.need _).bind fun _ => (Mono.test _).bind fun _ => .pure _
  | check κ tag =>
    exact (Mono.need _).bind fun _ => (Mono.need _).bind fun _ => (Mono.test _).bind fun _ =>
      (Mono.each fun _ => .ite _ (mono_take A _ _ _ _ _) (.pure _)).bind fun _ => (Mono.test _).bind fun _ => .pure _
  | commit κ => exact (Mono.need _).bind fun _ => mono_shut.bind fun _ => .pure _
  | reveal κ τ salt S L sum msg =>
    refine (Mono.need _).bind fun _ => (Mono.need _).bind fun _ => (Mono.need _).bind fun _ => (Mono.test _).bind fun _ =>
      Mono.bind ?_ fun _ => (mono_reveal A _ _ _ _ _).bind fun _ => .pure _
    rw [lift_mu]; exact (mono_fips A _).bind fun _ => (mono_fips A _).bind fun _ => .pure _
  | answer τ sd =>
    exact (Mono.need _).bind fun _ => (Mono.need _).bind fun _ => (Mono.need _).bind fun _ => (mono_pads A _ _ _ _).bind fun _ =>
      ((mono_H A _).map _).bind fun _ => (mono_fips A _).bind fun _ => (mono_fips A _).bind fun _ => (mono_H A _).bind fun _ =>
      (mono_settle _ _ _ _ _ _ _ _).bind fun _ => .pure _
  | enter grp i r ds sum v =>
    exact (Mono.test _).bind fun _ => ((mono_H A _).map _).bind fun _ => (mono_enter A _ _ _ _ _ _ _).bind fun _ => .pure _
  | give κ j nu γ => exact (Mono.need _).bind fun _ => (Mono.test _).bind fun _ => (Mono.byPair _ _ _ _).bind fun _ => .pure _
  | take κ J γ tag =>
    exact (Mono.need _).bind fun _ => (Mono.need _).bind fun _ =>
      (Mono.each fun _ => .ite _ (mono_take A _ _ _ _ _) (.pure _)).bind fun _ => .pure _
end Flurry.Store
