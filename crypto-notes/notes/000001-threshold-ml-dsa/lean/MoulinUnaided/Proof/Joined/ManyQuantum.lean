import MoulinUnaided.Proof.Joined.ManyEnd
import MoulinUnaided.Proof.Many.Quantum
/-! # Many keys on the engine, around a quantum adversary -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum Joined.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Joined.Quantum.Forger Q Z C R} {q d h M : ℕ}

theorem code_run (A) : reduce G n A = (code G Q Z C R n).run A := funext fun i => by
  have := run_plain (σ := Unit) ⟨_, fun i => calling Q Z C R do
      let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Engine.World _)),
    fun x t => calling Q Z C R ((fun r => (r.1, t.1, r.2)) <$> Engine.answer (rules n) t.1.1 (Engine.hybrid (rules n) t.1.1 t.1.2 n) x t.2),
    fun a _ => pure a⟩ (fun _ => pure ()) A i
  simp only [← ideal_calling] at this
  rw [reduce, translate]
  erw [this]
  simp only [Code.run, serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left]
  rw [via_bind]
  symm
  simp only [code]
  erw [via_map, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [via_bind, via_serve]; rfl
theorem code_pointwise : Law.Pointwise (isOracle Q) Move.isOracle 1 (code G Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [code]; erw [Joined.Quantum.answer_oracle]; rfl⟩
theorem many_calls {β : Type} {p : Prog (Move (scheme Q)) Move.Reply β} {k} (h : Law.Calls Move.isOracle p k) :
    Law.Calls Move.isOracle (p.via (toMany (G := G))) k := via_calls (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) h
theorem quiet' {β : Type} {p : Engine.Mid (rest Q Z C R).face β} (h : Cnt asks p 0) (w) :
    Law.Calls Move.isOracle ((calling Q Z C R p).serve (translator G Q Z C R) w) 0 :=
  serve_calls (c := Sum.elim Move.isOracle fun _ => false) (translator_calls (fun _ => rfl) fun _ _ _ _ => le_rfl) (via_calls (fun
    | .base (.inl y) => ⟨by cases y <;> exact le_rfl, fun _ => trivial⟩ | .base (.inr _) => ⟨le_rfl, fun _ => trivial⟩
    | .draw .. => fun _ _ => trivial | .enter .. => trivial) h) w
theorem code_within (u : Joined.Quantum.Counts 𝒜 q d h M) :
    (𝒜.inside (code G Q Z C R n)).Within Move.isOracle (Law.Plain Move.isOracle · 1) q d h := by
  have own (i s) : Law.Own (isOracle Q) Move.isOracle (code G Q Z C R n).host (𝒜.shadow i) s (0 * M) :=
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_of_calls (many_calls (Law.calls_map.2 (quiet' (.map _ (cnt_answer (e := asks)
      (fun _ _ => rfl) asks_box (fun _ _ => rfl) _ _ _ _ _ _ x (asks_base hx) _)) _))) le_rfl fun _ _ _ => trivial) (u.2 _) _ trivial
  have := (served_plain 𝒜 (code G Q Z C R n) (ok' := (Law.Plain Move.isOracle · (1 * 1))) (n₁ := 0) (n₂ := 0 * M) (n₃ := 0) code_pointwise u.1
    (fun _ v => v) (fun _ s v => plain_served code_pointwise v s) (fun _ => Law.spends_of_calls (many_calls (Law.calls_map.2 (quiet'
      (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _))) le_rfl fun _ _ _ => own _ _)
    fun _ _ => trivial).1
  rwa [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
theorem lifted_alike (u : Joined.Quantum.Counts 𝒜 q d h M) (f i) : Alike (reduce G n 𝒜.shadow i) ((lifted G n 𝒜 f h).shadow i) := by
  rw [code_run, lifted]
  exact (inside_alike 𝒜 _ code_pointwise u.1 i).trans (trimmed_alike (code_within u) f i)
theorem around_calls (x w) : Law.Calls (fun _ => true) ((later G Q Z C R).around x w) (39 * (moves x).toNat) := by
  have adm (sid t L p k) : Law.Calls (fun _ => true) (admit G Q Z C R sid t L p w) k := by
    simp only [admit]; split_ifs; exacts [fun _ _ => trivial, trivial]
  rcases x with (x | ⟨_ | v, _ | ⟨a, u, out⟩⟩) | _ | ⟨v, e⟩
  · exact Joined.Quantum.around_calls (.base (.inl x)) w
  · exact Joined.Quantum.around_calls (.base (.inr (none, .toss _ _))) w
  · trivial
  · trivial
  · by_cases hc : Engine.Consistent layout w.2 a u out
    · exact (show (later G Q Z C R).around (.base (.inr (some v, .final a u out))) w = _ from if_pos hc).symm ▸ adm ..
    · exact (show (later G Q Z C R).around (.base (.inr (some v, .final a u out))) w = _ from if_neg hc).symm ▸ trivial
  · exact fun _ _ => trivial
  · exact adm ..
theorem serve_around {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {k} (h : Cnt moves p k) (w) :
    Law.Calls (fun _ => true) (Hop.lower ((ofCoins p).serve (later G Q Z C R).around w)) (39 * k) := by
  refine calls_lower ?_
  unfold Cnt at h
  generalize ofCoins p = p at h
  induction p generalizing k w with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b w (h b hb)
  | ask x f ih => exact Hop.calls_le (around_calls x w) (fun r => ih r.1 r.2 (h.2 r.1)) (by have := h.1; omega)
attribute [local irreducible] Lean
theorem runs {ι β : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((later G Q Z C R).under (rules n) pre post accept) q d h M := by
  let L := (later G Q Z C R).under (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.under]; erw [Joined.Quantum.answer_oracle]; rfl⟩
  have own (i s) (hs : Lean s.1.2) : Law.Own (isOracle Q) (fun _ => true) L.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s => Lean s.1.2) (fun x t hx ht => by
      have := serve_around (cnt_mode (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
        (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
      simp only [L, Engine.After.under, Hop.lower, via_map] at this ⊢
      exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)) (u.2 _) s hs
  have := served_plain 𝒜 ⟨L.σ, L.first, L.host, L.last⟩ (ok' := (Law.Plain (fun _ => true) · (1 * 1))) (n₁ := 0) (n₂ := 39 * M) (n₃ := 5) pw u.1
    (fun _ v => v) (fun _ s v => plain_served pw v s) (fun j => ?_) fun r s => ?_
  · rw [show 0 + 39 * M + 5 + 1 * h = h + 39 * M + 5 by omega] at this
    exact ⟨fun i σ g s => by
      have e := (show Prog.Same _ _ from this.2 i).serve (keeps L.ν) fun _ => none
      exact (e.map Prod.fst) σ g s, this.1⟩
  · simp only [L, Engine.After.under, Hop.lower, via_bind]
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
theorem runs_solving {ι : Type} (u : Joined.Quantum.Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((later G Q Z C R).solving (rules n) i back pre) q d h M :=
  runs u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybrid _ π i y.2 back⟩
theorem runs_trapdoor (u : Joined.Quantum.Counts 𝒜 q d h M) (r) : Runs 𝒜 ((later G Q Z C R).forTrapdoor (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoor
  refine runs u _ _ fun y => ⟨_, rfl, fun π => lean_real _⟩
theorem quantumSecure (hG : Gives) (hT : Translates) (hQ : MoulinUnaided.Quantum.ManySecure) : QuantumSecure :=
  fun G Q Z C R n 𝒜 f α q d h M ok h1 h2 u le => by
  have caps : (lifted G n 𝒜 f h).Caps Move.isOracle 1 q d h := trimmed_caps (code_within u) f
  have sends : Sends Move.isOracle (lifted G n 𝒜 f h).shadow M := fun i => ((lifted_alike u f i).calls_iff _).1 (reduce_sends u.2 i)
  have run (A) : forgeryMany G Q C A = (Env.random Oracle.law).Pr ((manyGame C G Q).run A ()) := by
    simp only [Code.run, manyGame, forgeryMany, Model.adv, Model.game, Model.play, bind_map_left]
    exact congrArg _ (Law.bind_assoc ..)
  have e : forgeryMany G Q C (reduce G n 𝒜.shadow) = forgeryMany G Q C (lifted G n 𝒜 f h).shadow := by
    rw [run, run]; exact (run_alike (manyGame C G Q) (lifted_alike u f) ()).pr _
  exact ⟨⟨caps, sends, fun i => same_of_alike (lifted_alike u f i)⟩, ⟨runs_trapdoor u, fun i back => ⟨runs_solving u i back _,
    fun _ => runs_solving u i back _, runs_solving u i back _, runs_solving u i back _⟩⟩,
    (toMany' hG hT ok _).trans (total_mono (e.trans_le (hQ G Q C _ f α q d h M h1 h2 caps sends le)))⟩
end MoulinUnaided.Joined.Many
