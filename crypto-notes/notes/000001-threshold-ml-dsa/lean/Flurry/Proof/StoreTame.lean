import Flurry.Proof.StoreGrow
import Common.MLDSA
import Common.Prog
import Common.Tools.Mean
import Common.Basic
import Common.Oracle
import Common.Dist
import Common.Laws
/-! # Stores: the parts that both games run alike -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {A : Mat} (g : Oracle G)
/-- The first state came calmly from K, and the second is the first with the private fields of P. -/
def Along (K P s t : Mid G) : Prop := Calm K s ∧ t = mix s P
structure Tame (p p' : MidAct G α) : Prop where out : ∀ K P, ALe g g (Along K P) p p' fun _ => Along K P
namespace Tame
variable {g} {p q p' q' : MidAct G α} {f f' : α → MidAct G β}
theorem bind (hp : Tame g p p') (hf : ∀ a, Tame g (f a) (f' a)) : Tame g (p >>= f) (p' >>= f') :=
  ⟨fun K P => (hp.out K P).bind (fun a => (hf a).out K P) fun _ _ h => h⟩
theorem pure (a : α) : Tame g (pure a) (pure a) := ⟨fun _ _ => .pure a fun _ _ h => h⟩
theorem need (o : Option α) : Tame g (need o) (need o) := ⟨fun _ _ => .need o fun _ _ h => h⟩
theorem test (c : Prop) : Tame g (test c) (test c) := need _
theorem up (u : Prog _ (Plain G) α) : Tame g (up u) (up u) := ⟨fun _ _ => .up rfl fun _ _ _ _ h => h⟩
theorem modify (e : Mid G → Mid G) (h : ∀ K, Calm K (e K)) (h' : ∀ K P, e (mix K P) = mix (e K) P) :
    Tame g (modify e) (modify e) := ⟨by
  rintro K P s _ ⟨hs, rfl⟩ F F' - hF
  simpa using hF (some ⟨⟩) _ _ ⟨hs.trans (h s), h' s P⟩⟩
theorem get_bind {f : Mid G → MidAct G β} (h : ∀ K, Tame g (f K) (f K)) (h' : ∀ K P, f (mix K P) = f K) :
    Tame g (get >>= f) (get >>= f) := ⟨fun K P => .get_bind fun s t ⟨hs, e⟩ => by
  rw [e, h']; exact ((h s).out K P).conseq (fun _ _ ⟨a, b⟩ => ⟨a ▸ hs, by rw [b, a]⟩) (fun _ _ _ h => .inl h) fun _ _ h => h⟩
theorem ite (c : Prop) [Decidable c] (hp : Tame g p p') (hq : Tame g q q') :
    Tame g (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
theorem each {n : ℕ} {f f' : Fin n → MidAct G α} (h : ∀ i, Tame g (f i) (f' i)) : Tame g (each n f) (each n f') :=
  ⟨fun K P => .each fun i => (h i).out K P⟩
theorem map (e : α → β) (hp : Tame g p p') : Tame g (e <$> p) (e <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact hp.bind fun _ => pure _
theorem byPair (m : Mem G) (i j x) : Tame g (byPair m i j x) (byPair m i j x) := up _
theorem baseOf (m : Mem G) (k r s) : Tame g (baseOf m k r s) (baseOf m k r s) := by
  unfold Flurry.baseOf
  exact bind (each fun j => ite _ (byPair m _ j _) (pure 0)) fun _ => pure _
end Tame
theorem calm_note (K : Mid G) (l) : Calm K { K with log := l ++ K.log } := ⟨grows_note K l, rfl, rfl, rfl, rfl⟩
theorem h_mix (x : GIn G) (K P : Mid G) : (right A).g x (mix K P) = (left A).g x K := by cases x <;> rfl
theorem tame_H (x : GIn G) : Tame g ((left A).callG x) ((right A).callG x) := ⟨by
  rintro K P s _ ⟨hs, rfl⟩ F F' - hF
  simp only [Code.callG, OptionT.run_mk, fx_map, mean_map, h_mix]
  refine mean_mono _ fun v _ => hF _ _ _ ?_
  cases mark x v; exacts [⟨hs, rfl⟩, ⟨hs.trans (calm_note s [_]), rfl⟩]⟩
theorem tame_fips (y : Bytes) :
    Tame g (liftM ((left (G := G) A).callH y) : MidAct G Out) (liftM ((right (G := G) A).callH y)) := ⟨by
  rintro K P s _ ⟨hs, rfl⟩ F F' - hF
  simp only [lift_run, Code.callH, fx_map, mean_map]
  exact mean_mono _ fun v _ => hF _ _ _ ⟨hs.trans (calm_note s [_]), rfl⟩⟩
theorem tame_mu (pk msg : Bytes) : Tame g (liftM (muOf (left (G := G) A).callH pk msg) : MidAct G Bytes)
    (liftM (muOf (right (G := G) A).callH pk msg)) := by
  rw [lift_mu, lift_mu]; exact (tame_fips g _).bind fun _ => (tame_fips g _).bind fun _ => .pure _
theorem tame_pads (S st sd d) : Tame g ((left A).pads S st sd d) ((right A).pads S st sd d) :=
  .each fun _ => .ite _ ((tame_H g _).bind fun _ => (Tame.test _).bind fun _ => .pure _) (.pure _)
theorem tame_turns (k) : Tame g ((left A).turns k) ((right A).turns k) := (tame_H g _).map _
theorem tame_shut : Tame g shutBare shutBare :=
  (Tame.up _).bind fun o => (Tame.modify _ (fun K => ⟨grows_fresh K o.1, rfl, rfl, rfl, rfl⟩) fun _ _ => rfl).bind
    fun _ => .pure _
theorem tame_points (m : Mem G) (grp i d) : Tame g (pointsOf m grp i d) (pointsOf m grp i d) := by
  unfold pointsOf
  refine Tame.bind (.each fun j => .ite _ (.byPair m _ j _) (.up _)) fun _ =>
    .bind (.modify _ (fun K => ?_) fun _ _ => rfl) fun _ => .pure _
  exact .refl K
theorem tame_offer (m : Mem G) (grp i) :
    Tame g ((left A).offer m grp i) ((right A).offer m grp i) := by
  dsimp only [left, right, ahead, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .baseOf _ _ _ _ | exact tame_shut g
    | exact tame_points g _ _ _ _ | refine .modify _ (fun K => ?_) fun _ _ => ?_ | refine .get_bind (fun _ => ?_) fun _ _ => ?_
    | refine .bind ?_ fun _ => ?_ | fail
theorem tame_keep (m : Mem G) (κ k r w s) :
    Tame g ((left A).keep m κ k r w s) ((right A).keep m κ k r w s) := by
  dsimp only [left, right, ahead, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .baseOf _ _ _ _ | exact tame_shut g
    | exact tame_points g _ _ _ _ | refine .modify _ (fun K => ?_) fun _ _ => ?_ | refine .get_bind (fun _ => ?_) fun _ _ => ?_
    | refine .bind ?_ fun _ => ?_ | fail
  exacts [.refl K, rfl]
theorem tame_enter (m : Mem G) (κ k r w s v) :
    Tame g ((left A).enter m κ k r w s v) ((right A).enter m κ k r w s v) := by
  dsimp only [left, right, ahead, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .baseOf _ _ _ _ | exact tame_shut g
    | exact tame_points g _ _ _ _ | refine .modify _ (fun K => ?_) fun _ _ => ?_ | refine .get_bind (fun _ => ?_) fun _ _ => ?_
    | refine .bind ?_ fun _ => ?_ | fail
  exacts [.refl K, rfl, rfl]
theorem tame_take (m : Mem G) (k j x tag) :
    Tame g ((left A).take m k j x tag) ((right A).take m k j x tag) := by
  dsimp only [left, right, ahead, guard, gaussian, redrawn, masked, dealing, based, hiddenKeys, logs]
  repeat' with_reducible first
    | exact .pure _ | exact .test _ | exact .up _ | exact .byPair _ _ _ _ | exact .baseOf _ _ _ _ | exact tame_shut g
    | exact tame_points g _ _ _ _ | refine .modify _ (fun K => ?_) fun _ _ => ?_ | refine .get_bind (fun _ => ?_) fun _ _ => ?_
    | refine .bind ?_ fun _ => ?_ | fail
end Flurry.Store
