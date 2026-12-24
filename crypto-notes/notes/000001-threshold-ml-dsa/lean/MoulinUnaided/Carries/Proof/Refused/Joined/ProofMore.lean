import MoulinUnaided.Carries.Proof.Joined.ManyQuantum
import MoulinUnaided.Carries.Proof.Refused.Joined.Proof
import MoulinUnaided.Carries.Statement.RefusedJoined
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (s : Crs (Z.setup C R))
variable (B : Adversary (joined Q Z C R n).onBoard (Forgery τ))
omit s
theorem real_wholeBornC (A : Attacker Q Z C R) (p : Prog Oracle Oracle.Answer Prop)
    (h : Prog.Same (Q := Oracle) (R := Oracle.Answer) (((Refused.after Q Z C R).realC (rules n)).play A) ((decide ·) <$> p)) :
    Refused.forgeryC Q n A = (Env.random Oracle.law).Pr p := (chance_realC _ _ _ _ h).trans (pr_decide ..).symm
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem game_pointwiseBornC : Law.Pointwise (isOracle Q) (fun _ => true) 1 (Refused.gameC Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call z, ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [Refused.gameC]; erw [answer_oracleC]; rfl⟩
theorem game_runBornC (A) : Refused.forgeryC Q n A = (Env.random Oracle.law).Pr ((Refused.gameC Q Z C R n).run A ()) := by
  refine real_wholeBornC A _ ?_
  simp only [Game.play, Hop.play, Engine.After.realC, Engine.After.underC, (Hop.plays.1 _ _ _).1, Code.run, Refused.gameC]
  erw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun t : (Refused.gameC Q Z C R n).σ => t.1 = s) (φ := fun t => ((s, Engine.realC (rules n) s), t.2)) (h := (Refused.gameC Q Z C R n).host)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC (rules n) t.1.1 t.1.2 x t.2.1)).serve (Refused.after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ h => Leaves.map _ (Leaves.of_forall (fun _ => h) _)) (fun _ t _ h => by subst h; simp only [Refused.gameC, Functor.map_map])
    (A (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (s, (begin Q Z C R n).2) rfl).left fun r => (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> (model Q).bearing.unanswered 4 r.1 r.2.2.2.1.1
  refine .trans this (.of_eq ?_)
  simp only [bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  symm; erw [_root_.map_bind, pure_bind, _root_.map_bind]; rfl
theorem playedBornC : Refused.PlayedC := fun Q Z C R n => by
  refine ⟨game_runBornC, game_pointwiseBornC, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (Refused.gameC Q Z C R n)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served game_pointwiseBornC v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((Refused.gameC Q Z C R n).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (Refused.gameC Q Z C R n)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ game_pointwiseBornC u ()).lawWith_eq _ s))
  rw [game_runBornC, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
attribute [local irreducible] Joined.Quantum.Runs
theorem secureBornC (hS : Refused.ToSchemeC) (hQ : _root_.MoulinUnaided.Refused.QuantumSecure) : Refused.SecureC := fun Q Z C R n 𝒜 α q d h M ok h1 h2 u le => by
  have s := hQ Q C (liftedC n 𝒜 h) α q d h M ⟨h1, h2, lifted_countsC u, le⟩
  have e := forgery_alikeBorn (C := C) (lifted_alikeC (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_monoBornC (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_monoBornC (e.trans_le s.2))⟩
theorem figureBornC (hS : Refused.ToSchemeC) (hQ : MoulinUnaided.Quantum.Refused.Figure) : Refused.FigureC := fun Q Z C R n 𝒜 q d h M ok z u => by
  have s := hQ Q C (liftedC n 𝒜 h) q d h M z (lifted_countsC u)
  have e := forgery_alikeBorn (C := C) (lifted_alikeC (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_monoBornC (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_monoBornC (e.trans_le s.2))⟩
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Tossed distM)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout names handed redrawn Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem total_monoBornC {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : Refused.totalC G n A x ≤ Refused.totalC G n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toMany'BornC (hG : Gives) (hT : Refused.Translates) (ok : Z.Ok C) (A : Attacker Q Z C R) :
    Refused.forgeryC G n A ≤ Refused.totalC G n A (Refused.forgeryMany G Q C (reduceC G n A)) :=
  (Engine.realizesC _ _ _ (Refused.later G Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (ruledBorn hG ok)).trans (total_monoBornC (hT G Q Z C R _))
attribute [local irreducible] reduceC Law.Calls in
theorem secureBornC (hG : Gives) (hT : Refused.Translates) (hM : Refused.ManySecure) : Refused.SecureC := fun G Q Z C R n A α k M ok h1 h2 h3 h4 le => by
  have s := hM G Q C (reduceC G n A) α k M h1 h2 (reduce_callsC (c := Move.isOracle) (d := Sum.elim Move.isOracle fun _ => false)
    (fun x => by unfold Law.Calls; cases x <;> exact ⟨le_rfl, fun _ => by unfold Law.Calls; trivial⟩) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h3 n) (reduce_sendsC h4) le
  exact ⟨(toMany'BornC hG hT ok A).trans (total_monoBornC s.1), (toMany'BornC hG hT ok A).trans (total_monoBornC s.2)⟩
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
theorem runsBornC {ι β : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((Refused.later G Q Z C R).underC (rules n) pre post accept) q d h M := by
  let L := (Refused.later G Q Z C R).underC (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.underC]; erw [Joined.Quantum.answer_oracleC]; rfl⟩
  have own (i s) (hs : Lean s.1.2) : Law.Own (isOracle Q) (fun _ => true) L.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s => Lean s.1.2) (fun x t hx ht => by
      have := serve_aroundBorn (cnt_modeC (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
        (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
      simp only [L, Engine.After.underC, Hop.lower, via_map] at this ⊢
      exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)) (u.2 _) s hs
  have := served_plain 𝒜 ⟨L.σ, L.first, L.host, L.last⟩ (ok' := (Law.Plain (fun _ => true) · (1 * 1))) (n₁ := 0) (n₂ := 39 * M) (n₃ := 5) pw u.1
    (fun _ v => v) (fun _ s v => plain_served pw v s) (fun j => ?_) fun r s => ?_
  · rw [show 0 + 39 * M + 5 + 1 * h = h + 39 * M + 5 by omega] at this
    exact ⟨fun i σ g s => by
      have e := (show Prog.Same _ _ from this.2 i).serve (keeps L.ν) fun _ => none
      exact (e.map Prod.fst) σ g s, this.1⟩
  · simp only [L, Engine.After.underC, Hop.lower, via_bind]
    refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) ?_ le_rfl fun b m _ => ?_)
    · refine calls_lower (via_calls (c := fun _ => false) (fun
        | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law)
    · obtain ⟨f, e, hf⟩ := hp b
      show Law.Spends _ (Prog.bind (Hop.lower ((ofCoins (post b)).serve _ _)) _) m _
      rw [e]
      erw [ofCoins_bind', serve_seq]
      simp only [Hop.lower, via_bind]
      erw [Prog.bind_assoc]
      exact Law.spends_bind.2 (Law.spends_of_calls (serve_aroundBorn (cnt_trapdoor fun _ _ => rfl) _) (Nat.zero_le _) fun π _ _ => own _ _ (hf _))
  · refine calls_lower (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_)))
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
attribute [local irreducible] Joined.Quantum.Runs
theorem runs_solvingBornC {ι : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((Refused.later G Q Z C R).solvingC (rules n) i back pre) q d h M :=
  runsBornC u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybridC (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybridC _ π i y.2 back⟩
theorem runs_trapdoorBornC (u : Joined.Quantum.Counts 𝒜 q d h M) (r) : Runs 𝒜 ((Refused.later G Q Z C R).forTrapdoorC (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoorC
  refine runsBornC u _ _ fun y => ⟨_, rfl, fun π => lean_realC _⟩
theorem quantumSecureBornC (hG : Gives) (hT : Refused.Translates) (hQ : MoulinUnaided.Quantum.Refused.ManySecure) : Refused.QuantumSecureC :=
  fun G Q Z C R n 𝒜 f α q d h M ok h1 h2 u le => by
  have caps : (liftedC G n 𝒜 f h).Caps Move.isOracle 1 q d h := trimmed_caps (code_withinC u) f
  have sends : Sends Move.isOracle (liftedC G n 𝒜 f h).shadow M := fun i => ((lifted_alikeC u f i).calls_iff _).1 (reduce_sendsC u.2 i)
  have run (A) : Refused.forgeryMany G Q C A = (Env.random Oracle.law).Pr ((Refused.manyGame C G Q).run A ()) := by
    simp only [Code.run, Refused.manyGame, Refused.forgeryMany, Model.adv, Model.game, Model.play, bind_map_left]
    exact congrArg _ (Law.bind_assoc ..)
  have e : Refused.forgeryMany G Q C (reduceC G n 𝒜.shadow) = Refused.forgeryMany G Q C (liftedC G n 𝒜 f h).shadow := by
    rw [run, run]; exact (run_alike (Refused.manyGame C G Q) (lifted_alikeC u f) ()).pr _
  exact ⟨⟨caps, sends, fun i => same_of_alike (lifted_alikeC u f i)⟩, ⟨runs_trapdoorBornC u, fun i back => ⟨runs_solvingBornC u i back _,
    fun _ => runs_solvingBornC u i back _, runs_solvingBornC u i back _, runs_solvingBornC u i back _⟩⟩,
    (toMany'BornC hG hT ok _).trans (total_monoBornC (e.trans_le (hQ G Q C _ f α q d h M h1 h2 caps sends le)))⟩
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided
theorem joined_bornBornC : Joined.Quantum.Refused.PlayedC := Joined.Quantum.playedBornC
theorem joined_quantumBornC : Joined.Quantum.Refused.SecureC :=
  Joined.Quantum.secureBornC joined_to_schemeBornC (Quantum.Main.composesBorn Moulin.IdealSigner.secure_quantum).1
theorem joined_figureBornC : Joined.Quantum.Refused.FigureC := Joined.Quantum.figureBornC joined_to_schemeBornC
  ((Quantum.Main.composesBorn Moulin.IdealSigner.secure_quantum).2.2 Moulin.IdealSigner.in_numbers)
theorem many_secureBornC : Joined.Many.Refused.SecureC :=
  Joined.Many.secureBornC engine_gives many_translatesBorn (Many.Main.composesBorn Moulin.IdealSigner.secure_classical)
theorem many_quantumBornC : Joined.Many.Refused.QuantumSecureC :=
  Joined.Many.quantumSecureBornC engine_gives many_translatesBorn (Many.Main.quantum_composesBorn Moulin.IdealSigner.secure_quantum)
end MoulinUnaided
end
