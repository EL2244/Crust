import MoulinUnaided.Carries.Proof.Joined.BoardMore
import MoulinUnaided.Carries.Proof.Joined.Counts
import MoulinUnaided.Carries.Statement.JoinedQuantum
import MoulinUnaided.Proof.Joined.Quantum
/-! # The game, the reduction and the solvers around a quantum adversary -/
noncomputable section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem answer_oracleC (s μ z w) : Engine.answerC (F := (rest Q Z C R).face) (rules n) s μ (.base (.inl (.oracle z))) w =
    (fun r => (some r, w)) <$> Coin.call (Top.base (F := (rest Q Z C R).face) (Sum.inl (.oracle z))) := if_pos rfl

/-! ## The game -/
theorem game_pointwiseC : Law.Pointwise (isOracle Q) (fun _ => true) 1 (gameC Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call z, ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [gameC]; erw [answer_oracleC]; rfl⟩
theorem game_runC (A) : forgeryC Q n A = (Env.random Oracle.law).Pr ((gameC Q Z C R n).run A ()) := by
  refine real_wholeC A _ ?_
  simp only [Game.play, Hop.play, Engine.After.realC, Engine.After.underC, (Hop.plays.1 _ _ _).1, Code.run, gameC]
  erw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun t : (gameC Q Z C R n).σ => t.1 = s) (φ := fun t => ((s, Engine.realC (rules n) s), t.2)) (h := (gameC Q Z C R n).host)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC (rules n) t.1.1 t.1.2 x t.2.1)).serve (after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ h => Leaves.map _ (Leaves.of_forall (fun _ => h) _)) (fun _ t _ h => by subst h; simp only [gameC, Functor.map_map])
    (A (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (s, (begin Q Z C R n).2) rfl).left fun r => (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> (model Q).unanswered 4 r.1 r.2.2.2.1.1
  refine .trans this (.of_eq ?_)
  simp only [bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  symm; erw [_root_.map_bind, pure_bind, _root_.map_bind]; rfl
theorem playedC : PlayedC := fun Q Z C R n => by
  refine ⟨game_runC, game_pointwiseC, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (gameC Q Z C R n)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served game_pointwiseC v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((gameC Q Z C R n).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (gameC Q Z C R n)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ game_pointwiseC u ()).lawWith_eq _ s))
  rw [game_runC, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]

/-! ## The reduction -/
theorem code_runC (A) : reduceC Q n A = (codeC Q Z C R n).run A := funext fun i => by
  have := run_plain (σ := Unit) ⟨_, fun i => calling Q Z C R do
      let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Engine.World _)),
    fun x t => calling Q Z C R ((fun r => (r.1, t.1, r.2)) <$> Engine.answerC (rules n) t.1.1 (Engine.hybridC (rules n) t.1.1 t.1.2 n) x t.2),
    fun a _ => pure a⟩ (fun _ => pure ()) A i
  simp only [← ideal_calling] at this
  rw [reduceC, translate]
  erw [this]
  simp only [Code.run, codeC, serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left]; rfl
theorem code_pointwiseC : Law.Pointwise (isOracle Q) Move.isOracle 1 (codeC Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [codeC]; erw [answer_oracleC]; rfl⟩
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
theorem code_withinC (u : Counts 𝒜 q d h M) : (𝒜.inside (codeC Q Z C R n)).Within Move.isOracle (Law.Plain Move.isOracle · 1) q d h := by
  have own (i s) : Law.Own (isOracle Q) Move.isOracle (codeC Q Z C R n).host (𝒜.shadow i) s (0 * M) :=
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_map.2 (Law.spends_of_calls (quiet (.map _ (cnt_answerC (e := asks)
      (fun _ _ => rfl) asks_box (fun _ _ => rfl) _ _ _ _ _ _ x (asks_base hx) _)) _) le_rfl fun _ _ _ => trivial)) (u.2 _) _ trivial
  have := (served_plain 𝒜 (codeC Q Z C R n) (ok' := (Law.Plain Move.isOracle · (1 * 1))) (n₁ := 0) (n₂ := 0 * M) (n₃ := 0) code_pointwiseC u.1
    (fun _ v => v) (fun _ s v => plain_served code_pointwiseC v s) (fun _ => Law.spends_map.2 (Law.spends_of_calls (quiet
      (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _) le_rfl fun _ _ _ => own _ _))
    fun _ _ => trivial).1
  rwa [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
theorem lifted_alikeC (u : Counts 𝒜 q d h M) (i) : Alike (reduceC Q n 𝒜.shadow i) ((liftedC n 𝒜 h).shadow i) := by
  rw [code_runC, liftedC]
  exact (inside_alike 𝒜 _ code_pointwiseC u.1 i).trans (trimmed_alike (code_withinC u) _ i)
theorem lifted_countsC (u : Counts 𝒜 q d h M) : MoulinUnaided.Quantum.Counts Q (liftedC n 𝒜 h) q d h M :=
  ⟨trimmed_caps (code_withinC u) _, fun i => ((lifted_alikeC u i).calls_iff _).1
    (reduce_callsC (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun x => by cases x <;> rfl)
      (fun x _ h => by rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) u.2 n i)⟩
theorem lifted_usualC (u : Counts 𝒜 q d h M) (enc : (β : Type) → β → 𝒜.S.V)
    (v : 𝒜.Usual (isOracle Q) (fun x => enc x.Reply) q d h) :
    (liftedC n 𝒜 h).Usual Move.isOracle (fun y r => enc (Option y.Reply) (some r)) q d h := by
  have own (i s) : Law.Own (isOracle Q) Move.isOracle (codeC Q Z C R n).host (𝒜.shadow i) s (0 * M) :=
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_map.2 (Law.spends_of_calls (quiet (.map _ (cnt_answerC (e := asks)
      (fun _ _ => rfl) asks_box (fun _ _ => rfl) _ _ _ _ _ _ x (asks_base hx) _)) _) le_rfl fun _ _ _ => trivial)) (u.2 _) _ trivial
  have := (served_plain 𝒜 (codeC Q Z C R n) (ok' := Once Move.isOracle (fun y r => enc (Option y.Reply) (some r))) (n₁ := 0) (n₂ := 0 * M) (n₃ := 0) code_pointwiseC v
    (fun _ e => e.plain) (by
      rintro _ s ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := oracle_of hx
      refine ⟨.oracle z, rfl, ?_⟩
      simp only [Prog.serve, Joined.Quantum.codeC]; erw [Joined.Quantum.answer_oracleC]; rfl) (fun _ => Law.spends_map.2 (Law.spends_of_calls (quiet
      (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _) le_rfl fun _ _ _ => own _ _))
    fun _ _ => trivial).1
  rw [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
  exact (trims _ _ _ _ _ _ _ _ _ _ _ this).1
theorem liftedClaimC : LiftedC := fun _ _ _ _ _ => ⟨code_runC, fun _ _ _ _ _ u =>
  ⟨fun i => same_of_alike (lifted_alikeC u i), lifted_countsC u, lifted_usualC u⟩⟩

/-! ## The engine's solvers -/
theorem lean_hybridC (s π i own back) : Lean (Engine.hybridC (F := (rest Q Z C R).face) (rules n) s π i own back) := fun w j a v => by
  show Cnt moves ((if _ then _ else _ : Entry → _) v) 0
  split
  · unfold Engine.World.finalCall
    split
    · split
      exacts [moves_box _ _, trivial]
    · trivial
  · exact cnt_realC (fun _ _ => rfl) _ s w j a v
theorem lean_realC (s) : Lean (Engine.realC (F := (rest Q Z C R).face) (rules n) s) := fun w i a v => cnt_realC (fun _ _ => rfl) _ s w i a v
attribute [local irreducible] Lean
theorem runsC {ι β : Type} (u : Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((drawn Q Z C R).underC (rules n) pre post accept) q d h M := by
  let L := (drawn Q Z C R).underC (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.underC]; erw [answer_oracleC]; rfl⟩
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
theorem runs_solvingC {ι : Type} (u : Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((drawn Q Z C R).solvingC (rules n) i back pre) q d h M :=
  runsC u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybridC (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybridC _ π i y.2 back⟩
theorem runs_trapdoorC (u : Counts 𝒜 q d h M) (r) : Runs 𝒜 ((drawn Q Z C R).forTrapdoorC (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoorC
  refine runsC u _ _ fun y => ⟨_, rfl, fun π => lean_realC _⟩
theorem solversC : SolversC := fun _ _ _ _ _ _ _ _ _ _ u => ⟨runs_trapdoorC u, fun i back =>
  ⟨runs_solvingC u i back _, fun _ => runs_solvingC u i back _, runs_solvingC u i back _, runs_solvingC u i back _⟩⟩
theorem secureC (hS : ToSchemeC) (hQ : MoulinUnaided.Quantum.Secure) : SecureC := fun Q Z C R n 𝒜 α q d h M ok h1 h2 u le => by
  have s := hQ Q C (liftedC n 𝒜 h) α q d h M ⟨h1, h2, lifted_countsC u, le⟩
  have e := forgery_alike (C := C) (lifted_alikeC (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_monoC (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_monoC (e.trans_le s.2))⟩
theorem figureC (hS : ToSchemeC) (hQ : MoulinUnaided.Quantum.Figure) : FigureC := fun Q Z C R n 𝒜 q d h M ok z u => by
  have s := hQ Q C (liftedC n 𝒜 h) q d h M z (lifted_countsC u)
  have e := forgery_alike (C := C) (lifted_alikeC (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_monoC (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_monoC (e.trans_le s.2))⟩
end MoulinUnaided.Joined.Quantum
