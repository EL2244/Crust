import Graupel.Adaptive.Quantum.Proof.After.CountAll
import Graupel.Adaptive.Quantum.Proof.Solvers
/-! # After influenced keys: the composed layers give the named advantages, and each lifts to a quantum program -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (Pays sided byMark costs_map costs_call costs_via costs_of_calls)
open Graupel.Solver (Counted)
open Graupel.Tamper (profile_late profile_passing pays_late)
set_option exponentiation.threshold 600
namespace Count
variable {S : Source} (D : Drift S) (rel : Bool)

/-! ## The layers below the ideal signer -/
section
variable {Q Z σ τ : Type} {R : Q → Type} {V : Z → Type}
  {host : (x : Signer.Call Top Batch) → σ → Prog (Q ⊕ Z) (Two R V) (Signer.Reply caps engine x × σ)}
theorem Keeps.oracles {o : Q → Bool} {c} (h : Keeps Signer.Call.isOra o c host) : Keeps Signer.Call.isOra o c (oracles (τ := τ) host) :=
  fun x s hx => let ⟨f, e, w⟩ := h x s.2 hx
    ⟨f, (if_pos hx).trans ((congrArg _ e).trans (Functor.map_map ..)), w⟩
theorem costs_oracles {w : Q ⊕ Z → ℕ} {u : Signer.Call Top Batch → ℕ} (h : ∀ x s, Whole.Costs w (host x s) (u x)) (x) (s : τ × σ) :
    Whole.Costs w (oracles host x s) (u x) := Whole.costs_ite (fun _ => costs_map (h x s.2)) trivial
theorem profile_later (rows move) : (later (Signer.tabled caps engine rel (R := R) rows) move).Profile (lowest dealer) (fun _ => false) fun _ => 1 :=
  profile_staged (Signer.tabled_profile caps engine rel rows) (Keeps.oracles (Signer.tabled_profile caps engine rel rows))
theorem pays_later (rows move) : Pays (later (Signer.tabled caps engine rel (R := R) rows) move) (fun _ => 0) 1
    (rate (Signer.Call.rate 1 0 133) 133) 0 35 :=
  have p := Signer.pays_tabled caps engine rel rows
  pays_staged (fun i => costs_map (p.first i)) p.host (costs_oracles p.host) (fun _ _ => trivial) (fun _ _ => trivial) p.last
theorem profile_tabled (start finish) : (tabled rel (R := R) (τ := τ) start finish).Profile (lowest ideal) (fun _ => false) fun _ => 1 :=
  profile_staged (Signer.tabled_profile caps engine rel _) (Keeps.oracles (Signer.tabled_profile caps engine rel _))
theorem pays_tabled (start finish) : Pays (tabled rel (R := R) (τ := τ) start finish) (fun _ => 0) 1
    (rate (Signer.Call.rate 1 0 133) 133) 0 35 := by
  have p := Signer.pays_tabled caps engine rel (R := R) fun _ => pure (0, 0, 0)
  refine pays_staged (fun _ => ?_) p.host (costs_oracles p.host) (fun _ _ => ?_) (fun _ _ => ?_) p.last
  · exact Signer.private_costs (Sign.drawn fun _ => Sign.drawn fun k => calls_le (n := 0) (m := 0) (Lock.calls_none
      (r := fun x => call (R := Two R (Sign.Top.Ans engine)) (Sum.inl x)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (start k))
      (fun _ => trivial) le_rfl) le_rfl
  · exact fun _ _ _ _ => trivial
  · trivial
end
theorem profile_toCore : (toCore D).Profile (lowest S) (onBelow Signer.Call.isOra) (max · 1) := by
  have h : Keeps Signer.Call.isOra (onBelow Signer.Call.isOra) (max · 1) (Tamper.wider (Signer.toCore caps engine) D.Δ).host :=
    fun x s hx => let ⟨f, e, w⟩ := Signer.profile_core caps engine x s hx
      ⟨f.via Tamper.widen, (congrArg (Prog.via Tamper.widen) e).trans (Common.via_map ..), fun k => Tamper.weigh_widen (w k)⟩
  exact profile_staged h h.oracles
theorem profile_toForger : (toForger rel D).Profile (onBelow Sign.Call.isOra) (fun _ => true) (max · 1) := by
  cases rel
  · rw [toForger, if_neg nofun]; exact profile_late (L := Graupel.toForger caps engine.toEngine) (Signer.profile_forger false)
  · rw [toForger, if_pos rfl]; exact profile_late (L := LastMessage.toForger caps engine.toEngine) (Signer.profile_forger true)
theorem profile_toBlocks : (toBlocks rel D).Profile (onBelow Signer.Call.isOra) (fun _ => false) fun _ => 1 :=
  profile_late (Signer.blocks_profile caps engine rel)
theorem profile_toLock : (toLock rel D).Profile (onBelow Signer.Call.isOra) Centre.Call.isOracle id :=
  profile_late (Signer.profile_lock caps engine rel)
theorem profile_toInner : (toInner D).Profile (onBelow Signer.Call.isOra) (onBelow Signer.Call.isOra) (max · 1) :=
  profile_passing (Signer.profile_inner caps)
theorem profile_toStatic : (toStatic D).Profile (onBelow Signer.Call.isOra) (onBelow Sign.Call.isOra) id :=
  profile_passing (Signer.profile_late caps engine)
theorem pays_toBlocks : Pays (toBlocks rel D) (fun _ => 0) 1 (Sum.elim (Signer.Call.rate 1 0 133) fun _ => 133) 0 35 := by
  refine pays_late (Signer.pays_blocks caps engine rel) fun _ _ => ?_
  exact fun _ _ => trivial
theorem pays_toLock : Pays (toLock rel D) (byMark Centre.Call.isOracle 1 16) 1 (Sum.elim (Signer.Call.rate 1 0 144) fun _ => 144) 0 6 := by
  refine pays_late (Signer.pays_lock caps engine rel) fun _ _ => ?_
  exact fun _ _ => trivial
theorem funded_toForger {e : ℕ} (l : e ≤ 1) (g : ℕ) : ∃ Inv ψ, Funded (toForger rel D) (Sum.elim (byMark Sign.Call.isOra 1 34) fun _ => g)
    (sided (byMark (fun _ => true) 1 0) e) Inv ψ 34 34 := by
  have more {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o c Inv} (h : L.Steps o c Inv 18) :
      L.Steps o c Inv 34 :=
    ⟨fun i => Signer.spends_fewer (fun _ => id) (h.first i) (by omega),
      fun x s hx v => Signer.spends_fewer (fun _ => id) (h.host x s hx v) (by omega), fun a s v => Law.calls_mono (h.last a s v) (by omega)⟩
  cases rel
  · rw [toForger, if_neg nofun]
    refine ⟨_, _, funded_late (L := Graupel.toForger caps engine.toEngine)
      (funded_steps (Signer.profile_forger false) le_rfl l (more forger_shaped.2)) fun _ _ _ v => ?_⟩
    exact ⟨v, le_rfl⟩
  · rw [toForger, if_pos rfl]
    refine ⟨_, _, funded_late (L := LastMessage.toForger caps engine.toEngine)
      (funded_steps (Signer.profile_forger true) le_rfl l (LastMessage.forger_shaped caps engine).2) fun _ _ _ v => ?_⟩
    exact ⟨v, le_rfl⟩

/-! ## The reduction to the hash -/
variable (S) {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem profile_toCollision : (toCollision S F T N).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := by
  refine profile_staged (Falls.profile_toCollision F T N) ?_
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem pays_toCollision : Pays (toCollision S F T N) (fun _ => 0) 1 (rate (fun _ => 2 ^ 14) 0) 3 0 := by
  have p := Falls.pays_toCollision F T N
  have low {α : Type} {p : Prog Query Query.Ans α} {n : ℕ} (h : Whole.Costs (fun _ => 1) p n) :
      Whole.Costs (sided (fun _ : Empty => 0) 1) (lower p) n := costs_via (fun z => costs_call (Sum.inr z) le_rfl) h
  unfold toCollision
  refine pays_staged (ν := Query.law) (fun _ => ?_) (fun x s => ?_) (fun x s => ?_) (fun _ _ => ?_) (fun _ _ => ?_) fun y s => ?_
  rotate_left; · exact p.host x s
  rotate_left 3; · exact p.last y s
  · refine low (costs_map (costs_via (w := fun _ => 1) (fun z => costs_call _ le_rfl) ?_))
    exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  rotate_left
  · exact fun _ _ => trivial
  · trivial
  refine low (costs_map ?_)
  rcases x with z | _ | i | ⟨_, x⟩
  · exact costs_map ⟨by norm_num, fun _ => trivial⟩
  · trivial
  · refine costs_map ?_
    simp only [Model.answer]
    split_ifs <;> trivial
  · exact x.elim
end Count
open Graupel.Adaptive.After.Steady.Count
namespace Solver
variable {S : Source} (D : Drift S) {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) (A : Adversary S F T N)
theorem run_central : (central S F T N).run A = Steady.central F T N A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless D F T N).run A = After.tableless D (Steady.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_fresh : (freshBlocks D F T N).run A = After.freshBlocks D (Steady.central F T N A) :=
  (composes ..).trans (congrArg _ (run_tableless D F T N A))
theorem run_generator : (generator D F T N rel).run A = (toBlocks rel D).run (After.tableless D (Steady.central F T N A)) :=
  (composes ..).trans (congrArg _ (run_tableless D F T N A))
theorem run_lock (m) : (lock D F T N rel m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    ((toLock rel D).run (After.freshBlocks D (Steady.central F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh D F T N A))))
theorem run_forger : (forger D F T N rel).run A = (toForger rel D).run ((toStatic D).run (After.freshBlocks D (Steady.central F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh D F T N A))))
theorem run_table {Q : Type} {R : Q → Type} (L : Common.Layer _ (Signing S) _ Unit R Bool) :
    ((central S F T N).comp L).run A = L.run (Steady.central F T N A) := (composes ..).trans (congrArg _ (run_central F T N A))
theorem names : Names := fun _ F T N rel => by
  refine ⟨fun S D A => ⟨?_, ?_, ?_⟩, fun A => ?_⟩
  · rw [run_generator]; rfl
  · exact sum_congr rfl fun m _ => by rw [run_lock]
  · rw [run_forger]; rfl
  · rw [run_table F T N A (Dealt.toOpening rel), run_table F T N A (Dealt.toCircular rel)]; rfl

/-! ## Profiles -/
variable (S) in
theorem profile_central : (central S F T N).Profile (isOracle F T N) (lowest S) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_front S F T N) (profile_imitate S F T N)) (profile_toSign S E T))
    fun k => by simp only [id]; omega
theorem profile_tableless : (tableless D F T N).Profile (isOracle F T N) (onBelow Signer.Call.isOra) (max · 2) :=
  profile_mono (Pass.profile_comp (profile_central S F T N) (profile_toCore D)) fun k => by omega
theorem profile_fresh : (freshBlocks D F T N).Profile (isOracle F T N) (onBelow Signer.Call.isOra) (max · 2) :=
  profile_mono (Pass.profile_comp (profile_tableless D F T N) (profile_toInner D)) fun k => by omega
theorem profile_forger : (forger D F T N rel).Profile (isOracle F T N) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_fresh D F T N) (profile_toStatic D))
    (profile_toForger D rel)) fun k => by simp only [id]; omega

/-! ## Own calls -/
open Graupel.Adaptive.Steady.Solver (above)
variable {A} {M : ℕ} (sends : Sends (isOracle F T N) A M) (g : ℕ) {e : ℕ} (l : e ≤ 1)
include sends l
theorem owns_central : ∃ n ≤ above g e M, Owns (central S F T N) (isOracle F T N) (sided (rate (Signer.Call.rate 1 0 g) g) e) A n :=
  let ⟨_, _, a⟩ := funded_imitate S F T N 1 e (35 * 1 + g + 128 * 0) e
  let ⟨_, _, b⟩ := funded_toSign S E T 1 0 g e
  ⟨_, by unfold above; omega, ((owns_front S F T N 2 (142 + 3 * g + 17665 * e) e
    (w := Wide.Steady.rate 1 e (35 * 1 + g + 128 * 0) e) (fun x => by unfold Wide.Steady.rate byMark; split_ifs <;> omega)
    (by omega) sends).comp a).comp b⟩
theorem owns_tableless : ∃ n ≤ above g e M,
    Owns (tableless D F T N) (isOracle F T N) (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) e) A n :=
  let ⟨_, a, b⟩ := owns_central F T N sends g l
  ⟨_, by omega, b.comp (pays_toCore D 1 0 g e l).funded⟩
theorem owns_fresh : ∃ n ≤ above g e M,
    Owns (freshBlocks D F T N) (isOracle F T N) (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) e) A n :=
  let ⟨_, a, b⟩ := owns_tableless D F T N sends g l
  ⟨_, by omega, b.comp (pays_toInner D 1 0 g e l).funded⟩
theorem owns_forger : ∃ n ≤ above 35 e M + 68, Owns (forger D F T N rel) (isOracle F T N) (sided (byMark (fun _ => true) 1 0) e) A n :=
  let ⟨_, a, b⟩ := owns_fresh D F T N sends (34 + 1) l
  let ⟨_, _, c⟩ := funded_toForger D rel l (34 + 1)
  ⟨_, by have : _ ≤ above 35 e M := a; omega, (b.comp (pays_toStatic D 1 0 34 e (34 + 1)).funded).comp c⟩
omit l
theorem counted_forger : Counted (forger D F T N rel) (isOracle F T N) (fun _ => true) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_forger D F T N rel sends le_rfl
  ⟨⟨_, profile_forger D F T N rel, rfl⟩, b.own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_generator : Counted (generator D F T N rel) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_tableless D F T N sends 133 le_rfl
  ⟨⟨_, Pass.profile_comp (profile_tableless D F T N) (profile_toBlocks D rel), rfl⟩,
    (b.comp (pays_toBlocks D rel).funded).own (by rintro (_ | _) <;> rfl)
      (by unfold above at a; omega)⟩
theorem counted_table {Q : Type} {R : Q → Type} {L : Common.Layer _ (Signing S) _ Unit R Bool}
    (p : L.Profile (lowest S) (fun _ => false) fun _ => 1) (u : Pays L (fun _ => 0) 1 (rate (Signer.Call.rate 1 0 133) 133) 0 35) :
    Counted ((central S F T N).comp L) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_central F T N sends 133 le_rfl
  ⟨⟨_, Pass.profile_comp (profile_central S F T N) p, rfl⟩, (b.comp u.funded).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
omit sends in
theorem profile_lock (m) : (lock D F T N rel m).Profile (isOracle F T N) (fun _ => false) fun _ => 2 :=
  Pass.profile_comp (Pass.profile_comp (profile_fresh D F T N) (profile_toLock D rel)) (Signer.profile_centre _ m)
theorem owns_locked : ∃ n ≤ above 144 1 M + 6, Owns ((freshBlocks D F T N).comp (toLock rel D)) (isOracle F T N)
    (sided (byMark Centre.Call.isOracle 1 16) 1) A n :=
  let ⟨_, a, b⟩ := owns_fresh D F T N sends 144 le_rfl
  ⟨_, by omega, b.comp (pays_toLock D rel).funded⟩
theorem counted_lock (m) : Counted (lock D F T N rel m) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1)) := by
  obtain ⟨_, a, b⟩ := owns_locked D F T N rel sends
  have c := Signer.funded_centre caps engine m
  have p := profile_lock D F T N rel m
  unfold lock at p ⊢
  generalize (freshBlocks D F T N).comp (toLock rel D) = L at b p ⊢
  generalize Centre.reduction (Sign.setup caps engine) m = L' at c p ⊢
  obtain ⟨_, c⟩ := c
  exact ⟨⟨_, p, rfl⟩, (b.comp c).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_collision : Counted (toCollision S F T N) (isOracle F T N) (fun _ => false) A 1 (3 + (2 ^ 14 * M + 0)) :=
  ⟨⟨_, Count.profile_toCollision S F T N, rfl⟩, ((Count.pays_toCollision S F T N).funded.owns sends (by
    rintro ((_ | _) | _) _; exacts [le_rfl, Nat.zero_le _, Nat.zero_le _])).own (by rintro (⟨⟨⟩⟩ | _); rfl) le_rfl⟩
theorem hashes_forger {n : ℕ} (le : 2 ^ 28 * (M + 1) ≤ n) : (forger D F T N rel).Own (isOracle F T N) (onBelow fun _ => true) A n :=
  let ⟨_, a, b⟩ := owns_forger D F T N rel sends (Nat.zero_le 1)
  b.own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)
omit sends
attribute [local irreducible] Law.Calls
theorem lifted : Lifted := fun E F T N rel q d h M => by
  have room : 2 ^ 35 * (M + 1) + 8 ≤ Adaptive.Steady.Solver.own M := by unfold Adaptive.Steady.Solver.own; omega
  have room' : 2 ^ 35 * (M + 1) ≤ Adaptive.Steady.Solver.own M := by omega
  refine ⟨fun S D B ⟨_, _, _, caps', sends⟩ => ?_, fun B ⟨_, _, _, caps', sends⟩ => ⟨
    (counted_table F T N sends (profile_later rel _ _) (pays_later rel _ _)).row caps' room' ?_,
    (counted_table F T N sends (profile_later rel _ _) (pays_later rel _ _)).row caps' room' ?_⟩⟩
  · have blocks : Asks ((generator D F T N rel).run B.shadow ()) (2 ^ 64) := by
      rw [run_generator D F T N rel B.shadow]; exact asks_blocks rel D _
    refine ⟨(counted_collision F T N sends).row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
      (counted_generator D F T N rel sends).row caps' room' fun _ => blocks, fun m => (counted_lock D F T N rel sends m).row caps' room' ?_,
      (counted_forger D F T N rel sends).row caps' room' fun _ => calls_none _, fun a n m => ?_,
      hashes_forger D F T N rel sends (by omega),
      Standard.solved caps' ⟨_, room, counted_forger D F T N rel sends⟩ (profile_forger D F T N rel)
        ⟨_, room', counted_generator D F T N rel sends⟩ blocks⟩
    · rw [run_lock D F T N rel B.shadow]; exact fun _ => asks_lock D rel _ m
    · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger D F T N rel) caps' (by decide)
  · exact (run_table F T N B.shadow (Dealt.toOpening rel)).symm ▸ fun _ => (asks_dealt rel _).1
  · exact (run_table F T N B.shadow (Dealt.toCircular rel)).symm ▸ fun _ => (asks_dealt rel _).2
end Solver

/-! ## Standard problems in the bounds -/
attribute [local irreducible] Law.Calls
variable {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} (u : x ∈ generatorTerms) (v : y ∈ keyTerms)
include u v
theorem boundsWith {S : Source} {D : Drift S} {table Correct} (h : Bounds D table Correct) : BoundsWith x y D table Correct :=
  fun E F T N B ε q d h' M e ok ⟨t, tn, n, caps', sends⟩ => by
  intro A limit
  have rises (rel : Bool) {ε : ℝ} (e : 0 ≤ ε) : Steady.limit F T N A D table rel ε q d h' M ≤ limit rel ε := by
    obtain ⟨m, -, k⟩ := (Solver.names E F T N rel).1 S D A
    have asks : Asks ((Solver.generator D F T N rel).run A ()) (2 ^ 64) := by
      rw [Solver.run_generator]; exact asks_blocks rel D _
    have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold Steady.limit
    dsimp only
    rw [m, k]
    exact Adaptive.Steady.bound_rises (by unfold calls; positivity) e (mul_nonneg c ENNReal.toReal_nonneg)
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (Top.key_term v _) c)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E F T N B ε q d h' M t tn n e ok caps' sends
  exact ⟨a1.trans (rises false e), a2.trans (rises true e), a3.trans (rises true e), a4.trans (rises true e),
    a5.trans (rises true (by positivity))⟩
theorem clearWith (h : QuantumInClear) : ClearWith x y := fun E F T N B ε q d h' M t tn n e ok caps' sends => by
  beta_reduce
  intro A
  refine (h E F T N B ε q d h' M t tn n e ok caps' sends).trans ?_
  obtain ⟨m, k⟩ := Adaptive.Steady.Solver.named E F T N true A
  have asks : Asks ((Adaptive.Steady.Solver.generator F T N true).run A ()) (2 ^ 64) := by
    rw [Adaptive.Steady.Solver.run_generator]; exact Signer.asks_blocks true _
  have c : (0 : ℝ) ≤ 2 ^ (1.21 : ℝ) := by positivity
  unfold Adaptive.Steady.limit
  rw [m, k, if_pos rfl]
  exact Adaptive.Steady.bound_rises (by unfold calls; positivity) (by positivity) (mul_nonneg c ENNReal.toReal_nonneg)
    (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (Top.key_term v _) c)
omit u v
attribute [local irreducible] Dealt.table in
theorem fromStandard_of (a : QuantumAltered) (c : QuantumInClear) : FromStandard := fun _ u _ v => by
  unfold QuantumAltered at a
  have a' := boundsWith u v a
  exact ⟨a', clearWith u v c⟩
end Graupel.Adaptive.After.Steady
