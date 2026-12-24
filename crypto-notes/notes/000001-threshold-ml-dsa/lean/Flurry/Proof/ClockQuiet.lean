import Flurry.Proof.BaseFrame
import Flurry.Proof.ToPoolBridge
import Common.Basic
import Common.Prog
import Common.Oracle
import Common.OracleGames.Proof.Law
import Common.MLDSA
import Common.Laws
/-! # Acts of two simulators that call no game and agree but for one piece, which one of them keeps -/
noncomputable section
open Common
namespace Flurry.Clock
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q W α β : Type} {R : Q → Type}

/-- The state of a simulator whose piece with the number `τ₀` is held by the leak machine. -/
def wipe (τ₀ : ℕ) (K : Kept G) : Kept G := { K with secret := update K.secret τ₀ 0 }
/-- The fields that the tally reads are unchanged, and a dead run stays dead. -/
structure Fix (K K1 : Kept G) : Prop where
  (count : K1.count = K.count) (secret : K1.secret = K.secret) (plant : K1.plant = K.plant) (off : K1.off = K.off)
  (chal : K1.chal = K.chal) (dead : K.dead → K1.dead)
theorem Fix.refl (K : Kept G) : Fix K K := ⟨rfl, rfl, rfl, rfl, rfl, id⟩
theorem Fix.trans {K K1 K2 : Kept G} (a : Fix K K1) (b : Fix K1 K2) : Fix K K2 :=
  ⟨b.1.trans a.1, b.2.trans a.2, b.3.trans a.3, b.4.trans a.4, b.5.trans a.5, b.6 ∘ a.6⟩
variable (τ₀ : ℕ) (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Kernel R W)
/-- Two programs with one distribution, of which the second leaves the game alone. -/
def Same (u : Prog (Bytes ⊕ Own G) (Plain G) α) (u' : Prog ((Bytes ⊕ Q) ⊕ Own G) (Three G R) α) : Prop :=
  ∀ w, run (under g h) u' w = (Common.fixed g u).map (·, w)
/-- From `K` and from `wipe τ₀ K`, the acts have one distribution up to `wipe`. -/
structure At (K : Kept G) (p : Act (Kept G) (Plain G) α) (p' : Act (Kept G) (Three G R) α) : Prop where
  law : ∀ w, run (under g h) (p'.run (wipe τ₀ K)) w = (Common.fixed g (p.run K)).map fun r => ((r.1, wipe τ₀ r.2), w)
  fix : ∀ r ∈ (Common.fixed g (p.run K)).support, Fix K r.2
structure Quiet (p : Act (Kept G) (Plain G) α) (p' : Act (Kept G) (Three G R) α) : Prop where all : ∀ K, At τ₀ g h K p p'
variable {τ₀ g h} {K : Kept G}
theorem Same.pure (a : α) : Same g h (pure a) (pure a) := fun _ => by rw [run_pure, fx_pure, PMF.pure_map]
theorem Same.own (x : Own G) : Same g h (own x) (own x) := fun w => by
  rw [Flurry.own, Flurry.own, run_call, under_own, fx_call, PMF.pure_map]
theorem Same.sample (l : PMF α) : Same g h (sample l) (sample l) := fun w => by rw [run_sample, fx_sample]
theorem Same.hash (y : Bytes) : Same g h (call (Sum.inl y)) (call (Sum.inl (Sum.inl y))) := fun w => by
  rw [run_call, under_hash, fx_call, PMF.pure_map]
theorem Same.bind {u u'} {f : α → Prog (Bytes ⊕ Own G) (Plain G) β} {f'} (a : Same g h u u') (b : ∀ x, Same g h (f x) (f' x)) :
    Same g h (u >>= f) (u' >>= f') := fun w => by
  rw [run_bind, a w, PMF.bind_map, fx_bind, PMF.map_bind]; exact congrArg _ (funext fun x => b x w)
theorem Same.ite (c : Prop) [Decidable c] {u v : Prog (Bytes ⊕ Own G) (Plain G) α} {u' v'} (a : Same g h u u')
    (b : Same g h v v') : Same g h (if c then u else v) (if c then u' else v') := by split_ifs <;> assumption
theorem Same.rdG (τ₀) (x : GIn G) (K : Kept G) : Same g h (readG x K) (readG x (wipe τ₀ K)) := by
  cases x with
  | commit st sd =>
    show Same g h ((K.cells (st, sd)).elim _ _) ((K.cells (st, sd)).elim _ _)
    cases K.cells (st, sd) with
    | none => exact (Same.own _).bind fun _ => (Same.own _).bind fun _ => .pure _
    | some v => exact .pure v
  | _ => exact .own _
theorem Same.rdH (τ₀) {f f'} (e : ∀ y, Same g h (f y) (f' y)) (y : Bytes) (K : Kept G) :
    Same g h (readH f y K) (readH f' y (wipe τ₀ K)) := by
  show Same g h ((K.set y).elim _ _) ((K.set y).elim _ _)
  cases K.set y with
  | none => exact e y
  | some v => exact .pure v

theorem At.ret (o : Option α) (K1 : Kept G) {p p'} (e : p.run K = pure (o, K1)) (e' : p'.run (wipe τ₀ K) = pure (o, wipe τ₀ K1))
    (f : Fix K K1) : At τ₀ g h K p p' :=
  ⟨fun w => by rw [e, e', run_pure, fx_pure, PMF.pure_map], fun r hr => by
    rw [e, fx_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact f⟩
/-- A program in front, with a change of state that its value fixes. -/
theorem At.map {u : Prog (Bytes ⊕ Own G) (Plain G) β} {u'} (s : Same g h u u') (o : β → Option α) (e : β → Kept G) {p p'}
    (a : p.run K = (fun v => (o v, e v)) <$> u) (a' : p'.run (wipe τ₀ K) = (fun v => (o v, wipe τ₀ (e v))) <$> u')
    (f : ∀ v, Fix K (e v)) : At τ₀ g h K p p' :=
  ⟨fun w => by rw [a, a', run_map, s w, fx_map, PMF.map_comp, PMF.map_comp]; rfl, fun r hr => by
    rw [a, fx_map, PMF.mem_support_map_iff] at hr; obtain ⟨v, -, rfl⟩ := hr; exact f v⟩
theorem At.bind {p : Act (Kept G) (Plain G) α} {p'} {f : α → Act (Kept G) (Plain G) β} {f'} (a : At τ₀ g h K p p')
    (b : ∀ x K1, (some x, K1) ∈ (Common.fixed g (p.run K)).support → At τ₀ g h K1 (f x) (f' x)) :
    At τ₀ g h K (p >>= f) (p' >>= f') := by
  refine ⟨fun w => ?_, fun r hr => ?_⟩
  · rw [act_run_bind, act_run_bind, run_bind, a.law w, PMF.bind_map, fx_bind, PMF.map_bind]
    refine bind_congr_on ?_
    rintro ⟨_ | x, K1⟩ hr
    · exact (PMF.pure_map (fun r : Option β × Kept G => ((r.1, wipe τ₀ r.2), w)) (none, K1)).symm
    · exact (b x K1 hr).law w
  · rw [act_run_bind, fx_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨_ | x, K1⟩, h1, h2⟩ := hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h2; exact a.fix _ h1
    · exact (a.fix _ h1).trans ((b x K1 h1).fix r h2)
theorem Quiet.bind {p : Act (Kept G) (Plain G) α} {p'} {f : α → Act (Kept G) (Plain G) β} {f'} (a : Quiet τ₀ g h p p')
    (b : ∀ x, Quiet τ₀ g h (f x) (f' x)) : Quiet τ₀ g h (p >>= f) (p' >>= f') := ⟨fun K => (a.all K).bind fun x K1 _ => (b x).all K1⟩
theorem Quiet.need (o : Option α) : Quiet τ₀ g h (need o) (need o) := ⟨fun K => .ret o K rfl rfl (.refl K)⟩
theorem Quiet.pure (a : α) : Quiet τ₀ g h (pure a) (pure a) := .need (some a)
theorem Quiet.test (c : Prop) : Quiet τ₀ g h (test c) (test c) := .need _
theorem Quiet.up {u : Prog (Bytes ⊕ Own G) (Plain G) α} {u'} (s : Same g h u u') : Quiet τ₀ g h (up u) (up u') :=
  ⟨fun K => .map s some (fun _ => K) rfl rfl fun _ => .refl K⟩
theorem Quiet.sample (l : PMF α) : Quiet τ₀ g h (Flurry.up (sample l)) (Flurry.up (sample l)) := .up (.sample l)
theorem Quiet.modify (e : Kept G → Kept G) (a : ∀ K, e (wipe τ₀ K) = wipe τ₀ (e K)) (f : ∀ K, Fix K (e K)) :
    Quiet τ₀ g h (modify e : Act _ _ PUnit) (modify e) :=
  ⟨fun K => .ret (some ⟨⟩) (e K) rfl (by rw [modify_run, a]) (f K)⟩
theorem Quiet.get {f : Kept G → Act (Kept G) (Plain G) β} {f'} (a : ∀ K, At τ₀ g h K (f K) (f' (wipe τ₀ K))) :
    Quiet τ₀ g h (get >>= f) (get >>= f') := .mk fun K =>
  ⟨fun w => by rw [act_run_bind, act_run_bind, get_run, get_run, pure_bind, pure_bind]; exact (a K).law w,
    by rw [act_run_bind, get_run, pure_bind]; exact (a K).fix⟩
theorem Quiet.map {p : Act (Kept G) (Plain G) α} {p'} (a : Quiet τ₀ g h p p') (e : α → β) : Quiet τ₀ g h (e <$> p) (e <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact a.bind fun _ => .pure _
theorem Quiet.ite (c : Prop) [Decidable c] {p q : Act (Kept G) (Plain G) α} {p' q'} (a : Quiet τ₀ g h p p')
    (b : Quiet τ₀ g h q q') : Quiet τ₀ g h (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
theorem Quiet.each {n : ℕ} {f : Fin n → Act (Kept G) (Plain G) α} {f'} (a : ∀ i, Quiet τ₀ g h (f i) (f' i)) :
    Quiet τ₀ g h (each n f) (each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => .pure _
theorem Quiet.byPair (m : Mem G) (i j x) : Quiet τ₀ g h (byPair m i j x) (byPair m i j x) := .up (.ite _ (.own _) (.own _))
theorem Quiet.rowOf {n : ℕ} (c : Fin n → Prop) [DecidablePred c] {p q : Fin n → Act (Kept G) (Plain G) α}
    {p' q' : Fin n → Act (Kept G) (Three G R) α}
    (a : ∀ j, Quiet τ₀ g h (p j) (p' j)) (b : ∀ j, Quiet τ₀ g h (q j) (q' j)) :
    Quiet τ₀ g h (Common.each n fun j => if c j then p j else q j) (Common.each n fun j => if c j then p' j else q' j) :=
  .each fun j => .ite _ (a j) (b j)
theorem Quiet.baseOf (m : Mem G) (k r s) : Quiet τ₀ g h (baseOf m k r s) (baseOf m k r s) :=
  .bind (.rowOf _ (fun _ => .byPair ..) fun _ => .pure _) fun _ => .pure _
theorem Quiet.turnsOf (k : Key G) : Quiet τ₀ g h (turnsOf k) (turnsOf k) := (Quiet.up (.own _)).map _
theorem Quiet.spinsOf (ct : Request G) : Quiet τ₀ g h (spinsOf ct) (spinsOf ct) := (Quiet.up (.own _)).map _
theorem Quiet.padsOf (k : Key G) (ct) : Quiet τ₀ g h (padsOf k ct) (padsOf k ct) :=
  .each fun _ => .ite _ (.up (.own _)) (.get fun K => (Quiet.pure _).all K)

/-! ## The parts of the simulator that call no core -/
variable {A : Mat} {c : Core G fun _ : Bytes => Out} {c' : Core G (Two (fun _ : Bytes => Out) R)}
  (e : ∀ y, Same g h (c.h y) (c'.h y))
theorem quiet_H (x : GIn G) : Quiet τ₀ g h ((guard (sim A c)).callG x) ((guard (sim A c')).callG x) := .mk fun K =>
  .map (.rdG τ₀ x K) some (fun v => (mark x v).elim K fun d => { K with log := (.inl x, d) :: K.log }) rfl
    (congrArg (· <$> _) (funext fun v => by cases mark x v <;> rfl)) fun v => by cases mark x v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
include e in
theorem quiet_fips (y : Bytes) : Quiet τ₀ g h (liftM ((guard (sim A c)).callH y) : Act _ _ Out) (liftM ((guard (sim A c')).callH y)) :=
  .mk fun K => .map (.rdH τ₀ e y K) some (fun o => { K with log := (.inr y, head o) :: K.log })
    (by rw [lift_run, Code.callH, Functor.map_map]; rfl) (by rw [lift_run, Code.callH, Functor.map_map]; rfl)
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id⟩
include e in
theorem quiet_mu (pk msg : Bytes) : Quiet τ₀ g h (liftM (muOf (guard (sim A c)).callH pk msg) : Act _ _ Bytes)
    (liftM (muOf (guard (sim A c')).callH pk msg)) := by
  rw [lift_muOf, lift_muOf]; exact (quiet_fips e _).bind fun _ => (quiet_fips e _).bind fun _ => .pure _
theorem quiet_pads (S st sd d) : Quiet τ₀ g h ((guard (sim A c)).pads S st sd d) ((guard (sim A c')).pads S st sd d) :=
  .rowOf _ (fun _ => .bind (quiet_H (A := A) (c := c) (c' := c') _) fun _ => .bind (.test _) fun _ => .pure _) fun _ => .pure _
/-- Answer passes only at the challenge of the request, if one is fixed. -/
theorem answer_chal (m τ k a ct r b β) (K : Kept G) : ∀ x ∈ (Common.fixed g (((sim A c).answer m τ k a ct r b β).run K)).support,
    x.1 ≠ none → ∀ c' ∈ K.chal ct, c' = b := fun x hx n => by
  by_contra u
  dsimp only [sim] at hx
  simp only [act_run_bind, get_run, pure_bind, test_run, if_neg u, fx_pure, PMF.mem_support_pure_iff] at hx
  exact n (congrArg Prod.fst hx)
theorem quiet_answer (m τ k a ct r b β) :
    Quiet τ₀ g h ((sim A c).answer m τ k a ct r b β) ((sim A c').answer m τ k a ct r b β) := by
  dsimp only [sim]
  refine .get fun K => Quiet.all ?_ K
  refine .bind (.test _) fun _ => .bind (.rowOf _ (fun _ => .byPair ..) fun _ => .pure _) fun v => .bind (.turnsOf k) fun r =>
    .get fun K => ?_
  split_ifs
  · exact (Quiet.pure _).all K
  · refine ((Quiet.sample _).all K).bind fun z K1 h1 => ?_
    rw [up_run, fx_map, PMF.mem_support_map_iff] at h1
    obtain ⟨_, -, ⟨⟩⟩ := h1
    exact .ret (some z) _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, id⟩
theorem quiet_offer (m grp i) : Quiet τ₀ g h ((sim A c).offer m grp i) ((sim A c').offer m grp i) := by
  dsimp only [sim]
  exact .bind (.sample _) fun _ => .bind (.rowOf _ (fun _ => .byPair ..) fun _ => .sample _) fun _ =>
    .bind (.modify _ (fun _ => rfl) fun K => ⟨rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => .pure _
theorem quiet_keep (m κ k r w s) : Quiet τ₀ g h ((sim A c).keep m κ k r w s) ((sim A c').keep m κ k r w s) := by
  dsimp only [sim]
  exact .bind (.baseOf ..) fun _ => .bind (.modify _ (fun _ => rfl) fun K => ⟨rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => .byPair ..
theorem quiet_enter (m κ k r w s v) : Quiet τ₀ g h ((sim A c).enter m κ k r w s v) ((sim A c').enter m κ k r w s v) := by
  dsimp only [sim]
  refine .bind (.baseOf ..) fun _ => .get fun K => Quiet.all ?_ K
  exact .bind (.byPair ..) fun _ => .bind (.test _) fun _ => .bind (.modify _ (fun _ => rfl) fun K => ⟨rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => .sample _
theorem quiet_commit (m k) : Quiet τ₀ g h ((sim A c).commit m k) ((sim A c').commit m k) := by
  dsimp only [sim]
  exact .bind (.sample _) fun _ => .bind (.modify _ (fun _ => rfl) fun K => ⟨rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => .pure _
theorem quiet_take (m k j x tag) : Quiet τ₀ g h ((guard (sim A c)).take m k j x tag) ((guard (sim A c')).take m k j x tag) := by
  dsimp only [guard, sim]
  exact .bind (.bind (.byPair ..) fun _ => .pure _) fun _ => .pure _
include e in
/-- Each step but Open and Reveal calls no core. -/
theorem quiet_inner (rho m) (x : Call G) (hx : ¬ x matches .open .. | .reveal ..) :
    Quiet τ₀ g h (inner (guard (sim A c)) rho A m x) (inner (guard (sim A c')) rho A m x) := by
  have fx {K : Kept G} : Fix K K := .refl K
  cases x with
  | g x => exact .mk fun K => .map (.rdG τ₀ x K) (fun v => some (v, m)) (fun _ => K) rfl rfl fun _ => fx
  | h y => exact .mk fun K => .map (.rdH τ₀ e y K) (fun v => some (v, m)) (fun _ => K) rfl rfl fun _ => fx
  | name i p => exact .pure _
  | peek => exact .pure _
  | offer grp i => exact .bind (.test _) fun _ => .bind (quiet_offer (A := A) (c := c) (c' := c') ..) fun _ => .pure _
  | «open» o e sum => simp at hx
  | agree κ j => exact .bind (.need _) fun _ => .bind (.test _) fun _ => .bind (.byPair ..) fun _ => .pure _
  | finish κ sp sum =>
    refine .bind (.need _) fun k => ?_
    cases k.done with
    | none => exact .bind (quiet_pads (A := A) (c := c) (c' := c') ..) fun _ => .bind (.map (quiet_H (A := A) (c := c) (c' := c') _) _) fun _ => .bind (quiet_keep (A := A) (c := c) (c' := c') ..) fun _ => .pure _
    | some d => exact .pure _
  | vouch κ => exact .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.test _) fun _ => .pure _
  | check κ tag =>
    exact .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.test _) fun _ =>
      .bind (.rowOf _ (fun _ => quiet_take (A := A) (c := c) (c' := c') ..) fun _ => .pure _) fun _ =>
      .bind (.test _) fun _ => .pure _
  | commit κ => exact .bind (.need _) fun k => .bind (quiet_commit (A := A) (c := c) (c' := c') m k) fun _ => .pure _
  | reveal => simp at hx
  | answer τ sd =>
    exact .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (quiet_pads (A := A) (c := c) (c' := c') ..) fun _ =>
      .bind (.map (quiet_H (A := A) (c := c) (c' := c') _) _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_H (A := A) (c := c) (c' := c') _) fun _ => .bind (quiet_answer (A := A) (c := c) (c' := c') m τ _ _ _ 0 _ _) fun _ => .pure _
  | enter grp i r ds sum v =>
    exact .bind (.test _) fun _ => .bind (.map (quiet_H (A := A) (c := c) (c' := c') _) _) fun _ =>
      .bind (.bind (.test _) fun _ => .bind (quiet_enter (A := A) (c := c) (c' := c') ..) fun _ => .bind (.test _) fun _ => .pure _) fun _ => .pure _
  | give κ j nu γ => exact .bind (.need _) fun _ => .bind (.test _) fun _ => .bind (.byPair ..) fun _ => .pure _
  | take κ J γ tag =>
    exact .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.rowOf _ (fun _ => quiet_take (A := A) (c := c) (c' := c') ..) fun _ => .pure _)
      fun _ => .pure _
end Flurry.Clock
