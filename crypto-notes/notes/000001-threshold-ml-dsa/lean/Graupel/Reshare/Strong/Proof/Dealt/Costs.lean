import Graupel.Reshare.Strong.Proof.Counts
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing from a dealt key: the counts of the reductions for the strong form by points -/
noncomputable section
namespace Graupel.Reshare.Strong.Dealt
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Layer Sends onBelow)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_call costs_map costs_via costs_serve costs_ite costs_drawn)
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (Counted shaped_profile)
open Graupel.Tamper.Strong.Front (pays_raise)
open Graupel.Reshare.Keys Graupel.Reshare.Strong.Counts
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (n : ℕ)
attribute [local irreducible] rings

/-! ## The caller of the stores -/
section
variable {fin : Release.Final F} (B : Adversary F)
theorem noting_spends {c : StoreCall L kem.CT → Bool} (Φ : Players F → ℕ) {N : ℕ}
    (start : ∀ k d, Φ (Out.begun F C k d).2 ≤ N)
    (step : ∀ y g, requests g.log ≤ 2 ^ 32 → Law.Spends (onBelow c) ((players F C (Reshare.verdict F .opened (Apart F))).host y g) (Φ g)
      fun r m => requests r.2.log ≤ 2 ^ 32 ∧ Φ r.2 ≤ m) (x) : Law.Calls c ((Release.noting F C fin).run B x) N := by
  have side {β : Type} (p : Prog Oracles Oracles.Ans β) (n) :
      Law.Calls (onBelow c) (p.via fun z => (call (Sum.inr z) : Over L kem.CT _)) n :=
    Law.calls_mono (calls_via (k := 0) (Out.calls_none p) fun _ => calls_call _ le_rfl) (Nat.zero_le _)
  refine calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_map.2 (Graupel.Out.Mu.spends_more (k := 0) (P := fun _ => True)
    (Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun _ => calls_call _ le_rfl) (Nat.zero_le _)) (leaves_true _) (Nat.zero_le _)
    fun t m _ h => ?_))))
  refine Law.calls_bind.2 ((calls_budget (fun g : Players F × List (Release.Entry L) => Φ g.1) (fun g => requests g.1.log ≤ 2 ^ 32)
    (fun y g i => Law.spends_map.2 (step y g.1 i)) _ _ m ?_ ?_).imp fun _ _ _ => side ..)
  · exact (requests_start (F := F) ..).trans_le (Nat.zero_le _)
  · exact (start x t).trans ((Nat.sub_zero N).ge.trans h)
end
theorem calling : Calling Move.isOracle (Release.noting F C (verdict F (Apart F))) := by
  have pay {b e d} := pays_players F C (b := b) (e := e) (d := d) (fin := fun _ _ => pure false) fun _ _ => trivial
  refine ⟨?_, fun b e => ⟨fun i => costs_map (pay.first i), fun x s => costs_map ((pay.host x s.1).mono ?_),
    fun f s => costs_via (w := fun _ => 0) (fun _ => costs_call _ le_rfl) (costs_free _)⟩, fun M => ?_,
    fun B d w hw => noting_spends F C B (fun g => perRequest d * (2 ^ 32 - requests g.log)) (fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le ..))
      (host_spends F C .opened d w hw), fun B => noting_spends F C B (fun g => 2 ^ 32 - requests g.log + ∑ s, pending (g.core s))
      (fun k d => ?_) (host_keeps F C .opened)⟩
  · rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
  · simp [byMark]
  swap
  · exact (add_le_add (Nat.sub_le ..) (sum_eq_zero fun s _ => if_neg fun ⟨_, _, z⟩ => z rfl).le).trans_eq (add_zero _)
  have mark : ∀ y : StoreCall L kem.CT ⊕ Oracles, (oracles (fun _ => false) y).toNat ≤ sided (·.2.rate 0 0) 1 y := by
    rintro (_ | _); exacts [Nat.zero_le _, le_rfl]
  refine ⟨fun s m => 17920 * m + 8960 * Out.steps F s.1.log + 4, fun i => Law.spends_map.2 (Graupel.Out.Mu.spends_more
      ((pay.first i).calls mark) (P := fun y => Out.steps F y.2.log = 0) (leaves_map _ fun _ => by simp [Out.steps, List.countP_eq_zero])
      (by omega) fun y r h e => by dsimp only; omega),
    fun x s m hx => Law.spends_map.2 (Graupel.Out.Mu.spends_more (((pay.host x s.1).mono (if_neg hx).le).calls mark)
      (P := fun y => Out.steps F y.2.log ≤ Out.steps F s.1.log + 1) ?_ (by omega) fun y r h e => by dsimp only; omega),
    fun f s m => Law.calls_mono (calls_via (k := 1) (Law.calls_map.2 (calls_beyond s.2 s.1.log (c := fun _ => true) (j := 1)
      (fun _ _ _ _ => le_rfl) f)) fun _ => calls_one _) (by omega)⟩
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · dsimp only [players]
    split_ifs
    exacts [leaves_map _ fun _ => (List.countP_cons_of_pos rfl).le, Nat.le_succ _]
  · exact Nat.le_succ _
  · exact y.elim

/-! ## The other solvers -/
theorem costs_answer (e x s) : Whole.Costs (fun _ => 1) ((course F C e).answer x s) (byMark Move.isOracle 1 8960 x) := by
  refine costs_map ?_
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_serve (w := sided (fun _ => 1) 0) ?_
      (costs_via (w := fun _ => 1) (fun _ => costs_call _ le_rfl) (costs_map (costs_serve ?_ (rated_core (d := 1) (b := 0) (e := 0) ..) _))) _)
      fun ⟨⟨_, _⟩, _⟩ => trivial) trivial
    · rintro (z | z) u
      exacts [costs_map (costs_call _ le_rfl), z.elim]
    · rintro (z | _ | _) u
      exacts [costs_map (costs_call _ le_rfl), trivial, trivial]
  · trivial
  · exact x.elim
attribute [local irreducible] Law.Calls Layer.Own in
set_option exponentiation.threshold 600 in
theorem rest : Rest Move.isOracle n (solvers F C n) := by
  obtain ⟨core, mid, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have pForger := Graupel.Release.Marks.forger_shaped caps engine
  have pGen := Graupel.Release.Marks.blocks_shaped caps engine
  have pOpen := Graupel.Release.Marks.opening_shaped
  have pCirc := Graupel.Release.Marks.circular_shaped
  have pr₁ := Reshare.Release.Solver.profile_central F C
  have pr₂ := Pass.profile_comp pr₁ (shaped_profile core.1)
  have pr₃ := Pass.profile_comp pr₂ (shaped_profile mid.1)
  refine ⟨asks_msis _, fun A => ⟨?_, ?_, ?_, fun m => ?_⟩, profile_mono (Pass.profile_comp (Pass.profile_comp (Front.profile_front n) pr₃)
    (shaped_profile pForger)) fun k => by dsimp only [id]; omega, fun A M sends => ?_⟩
  · exact (congrFun (composes ..) ()).symm ▸ Graupel.Release.Marks.opening_asks _
  · exact (congrFun (composes ..) ()).symm ▸ Graupel.Release.Marks.circular_asks _
  · exact (congrFun (composes ..) ()).symm ▸ Graupel.Release.Marks.blocks_sends caps engine _ ()
  · exact (congrFun (composes ..) ()).symm ▸ lock_asks _ m _
  obtain ⟨a, b, e, -⟩ := Graupel.layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output fun a _ _ => a
  have f := Reshare.Release.Solver.tallied (E := E) C
  have h := Front.single_dealt F
  have st₁ := steps_messages (steps_messages (steps_messages (steps_messages (tallied_toWide (F := F) (C := C)).2.2.1 a.1 a.2.2.1)
    b.1 b.2.2.1) e.1 e.2.2.1) f.1 f.2.2.1
  have st₂ := steps_messages st₁ (shaped_profile core.1) core.2
  have st₃ := steps_messages st₂ (shaped_profile mid.1) mid.2
  have p₁ := Reshare.Release.Solver.pays_central F C
  have p₂ := p₁.comp (pays_silent (shaped_profile core.1) rfl core.1.2 core.2)
  have p₃ := p₂.comp (pays_silent (shaped_profile mid.1) rfl mid.1.2 mid.2)
  have mark {Z β : Type} (y : Sign.Call Z β) : (Sign.Call.isOra y).toNat ≤ byMark Sign.Call.isOra 1 1 y :=
    (Bool.toNat_le _).trans (ite_self 1).ge
  have one := counted_below (n := n) (d := 2) h sends pr₁ rfl p₁ mark
  have two := counted_below (n := n) (d := 2) h sends pr₂ rfl p₂ mark
  have three := counted_below (n := n) (d := 2) h sends pr₃ rfl p₃ mark
  have told := told_front (n := n) h sends
  have told₁ := own_messages pr₁ st₁ told
  have told₂ := own_messages pr₂ st₂ told
  have told₃ := own_messages pr₃ st₃ told
  have pLock := Graupel.Release.Marks.lock_shaped caps engine
  refine ⟨⟨_, by omega, counted_msis _ h sends ?_ (costs_answer F C _)⟩,
    ⟨_, by omega, counted_below (k := 8960) h sends (profile_players F C _) rfl
      (pays_raise (Reshare.Solver.pays_collision F C (d := 1)) fun x => by simp [byMark]) fun _ => le_rfl⟩,
    ⟨_, by omega, one.comp told₁ (shaped_profile pOpen) rfl pOpen.2⟩,
    ⟨_, by omega, one.comp told₁ (shaped_profile pCirc) rfl pCirc.2⟩,
    ⟨_, by omega, two.comp told₂ (shaped_profile pGen) rfl pGen.2⟩,
    fun m => ⟨_, by omega, (three.comp told₃ (shaped_profile pLock.1) rfl pLock.1.2).comp
      (own_messages (shaped_profile pLock.1) pLock.2 told₃) (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩)
      rfl ((lane _ m).2.1 16 arms)⟩,
    _, by omega, three.comp told₃ (shaped_profile pForger) rfl pForger.2⟩
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨z, id, rfl⟩

/-! ## The claims -/
theorem costs : Costs := fun _ _ _ F C n => Counts.costs (calling F C) C rfl (Front.single_dealt F) (rest F C n)
theorem lifted : Lifted := fun _ _ _ F C n => Counts.lifted (calling F C) C rfl (Front.single_dealt F) (rest F C n)
theorem fromCca : FromCca := fun _ _ _ F C _ => Counts.fromCca (calling F C) C rfl
end Graupel.Reshare.Strong.Dealt
