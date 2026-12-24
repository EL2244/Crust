import MoulinUnaided.Carries.Proof.Joined.ManyEnd
import MoulinUnaided.Carries.Proof.Joined.Quantum
import MoulinUnaided.Proof.Joined.ManyQuantum
/-! # Many keys on the engine, around a quantum adversary -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}

theorem code_runC (A) : reduceC G n A = (codeC G Q Z C R n).run A := funext fun i => by
  have := run_plain (σ := Unit) ⟨_, fun i => calling Q Z C R do
      let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Engine.World _)),
    fun x t => calling Q Z C R ((fun r => (r.1, t.1, r.2)) <$> Engine.answerC (rules n) t.1.1 (Engine.hybridC (rules n) t.1.1 t.1.2 n) x t.2),
    fun a _ => pure a⟩ (fun _ => pure ()) A i
  simp only [← ideal_calling] at this
  rw [reduceC, translate]
  erw [this]
  simp only [Code.run, serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left]
  rw [via_bind]
  symm
  simp only [codeC]
  erw [via_map, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [via_bind, via_serve]; rfl
theorem code_pointwiseC : Law.Pointwise (isOracle Q) Move.isOracle 1 (codeC G Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [codeC]; erw [Joined.Quantum.answer_oracleC]; rfl⟩
theorem code_withinC (u : Joined.Quantum.Counts 𝒜 q d h M) :
    (𝒜.inside (codeC G Q Z C R n)).Within Move.isOracle (Law.Plain Move.isOracle · 1) q d h := by
  have own (i s) : Law.Own (isOracle Q) Move.isOracle (codeC G Q Z C R n).host (𝒜.shadow i) s (0 * M) :=
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_of_calls (many_calls (Law.calls_map.2 (quiet' (.map _ (cnt_answerC (e := asks)
      (fun _ _ => rfl) asks_box (fun _ _ => rfl) _ _ _ _ _ _ x (asks_base hx) _)) _))) le_rfl fun _ _ _ => trivial) (u.2 _) _ trivial
  have := (served_plain 𝒜 (codeC G Q Z C R n) (ok' := (Law.Plain Move.isOracle · (1 * 1))) (n₁ := 0) (n₂ := 0 * M) (n₃ := 0) code_pointwiseC u.1
    (fun _ v => v) (fun _ s v => plain_served code_pointwiseC v s) (fun _ => Law.spends_of_calls (many_calls (Law.calls_map.2 (quiet'
      (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _))) le_rfl fun _ _ _ => own _ _)
    fun _ _ => trivial).1
  rwa [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
theorem lifted_alikeC (u : Joined.Quantum.Counts 𝒜 q d h M) (f i) : Alike (reduceC G n 𝒜.shadow i) ((liftedC G n 𝒜 f h).shadow i) := by
  rw [code_runC, liftedC]
  exact (inside_alike 𝒜 _ code_pointwiseC u.1 i).trans (trimmed_alike (code_withinC u) f i)
attribute [local irreducible] Lean
theorem runsC {ι β : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((later G Q Z C R).underC (rules n) pre post accept) q d h M := by
  let L := (later G Q Z C R).underC (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.underC]; erw [Joined.Quantum.answer_oracleC]; rfl⟩
  have own (i s) (hs : Lean s.1.2) : Law.Own (isOracle Q) (fun _ => true) L.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s => Lean s.1.2) (fun x t hx ht => by
      have := serve_around (cnt_modeC (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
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
      exact Law.spends_bind.2 (Law.spends_of_calls (serve_around (cnt_trapdoor fun _ _ => rfl) _) (Nat.zero_le _) fun π _ _ => own _ _ (hf _))
  · refine calls_lower (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_)))
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
attribute [local irreducible] Runs
theorem runs_solvingC {ι : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((later G Q Z C R).solvingC (rules n) i back pre) q d h M :=
  runsC u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybridC (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybridC _ π i y.2 back⟩
theorem runs_trapdoorC (u : Joined.Quantum.Counts 𝒜 q d h M) (r) : Runs 𝒜 ((later G Q Z C R).forTrapdoorC (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoorC
  refine runsC u _ _ fun y => ⟨_, rfl, fun π => lean_realC _⟩
theorem quantumSecureC (hG : Gives) (hT : Translates) (hQ : MoulinUnaided.Quantum.ManySecure) : QuantumSecureC :=
  fun G Q Z C R n 𝒜 f α q d h M ok h1 h2 u le => by
  have caps : (liftedC G n 𝒜 f h).Caps Move.isOracle 1 q d h := trimmed_caps (code_withinC u) f
  have sends : Sends Move.isOracle (liftedC G n 𝒜 f h).shadow M := fun i => ((lifted_alikeC u f i).calls_iff _).1 (reduce_sendsC u.2 i)
  have run (A) : forgeryMany G Q C A = (Env.random Oracle.law).Pr ((manyGame C G Q).run A ()) := by
    simp only [Code.run, manyGame, forgeryMany, Model.adv, Model.game, Model.play, bind_map_left]
    exact congrArg _ (Law.bind_assoc ..)
  have e : forgeryMany G Q C (reduceC G n 𝒜.shadow) = forgeryMany G Q C (liftedC G n 𝒜 f h).shadow := by
    rw [run, run]; exact (run_alike (manyGame C G Q) (lifted_alikeC u f) ()).pr _
  exact ⟨⟨caps, sends, fun i => same_of_alike (lifted_alikeC u f i)⟩, ⟨runs_trapdoorC u, fun i back => ⟨runs_solvingC u i back _,
    fun _ => runs_solvingC u i back _, runs_solvingC u i back _, runs_solvingC u i back _⟩⟩,
    (toMany'C hG hT ok _).trans (total_monoC (e.trans_le (hQ G Q C _ f α q d h M h1 h2 caps sends le)))⟩
end MoulinUnaided.Joined.Many
