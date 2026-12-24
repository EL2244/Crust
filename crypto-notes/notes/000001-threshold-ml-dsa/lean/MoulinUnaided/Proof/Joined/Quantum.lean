import MoulinUnaided.Statement.JoinedQuantum
import MoulinUnaided.Proof.Joined.Board
import MoulinUnaided.Proof.Quantum.Lift
import MoulinUnaided.Proof.CheapParty
/-! # The game, the reduction and the solvers around a quantum adversary -/
noncomputable section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor

theorem own_of {X G α σ : Type} {RX : X → Type} {RG : G → Type} {o : X → Bool} {a : G → Bool} {h : (x : X) → σ → Prog G RG (RX x × σ)}
    {B : σ → Prop} {w} (l : ∀ x s, ¬ o x → B s → Law.Spends a (h x s) w fun r _ => B r.2) {p : Prog X RX α} {N : ℕ}
    (hp : Law.Calls (!o ·) p N) (s : σ) (hs : B s) : Law.Own o a h p s (w * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s hs
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (law_mono (hp.2 r) (Nat.sub_le ..)) s hs
    · have h1 : 1 ≤ N := by simpa [hx] using hp.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (if_neg hx).mpr ?_
      rw [Nat.mul_succ, add_comm]
      exact ((l x s hx hs).add (w * N)).imp fun r m hm => by
        obtain ⟨m', hb, rfl⟩ := hm
        exact (ih r.1 (by simpa [hx] using hp.2 r.1) r.2 hb).mono (Nat.le_add_left ..)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem oracle_of {x : Engine.Move (rest Q Z C R).face} (h : isOracle Q x) : ∃ z, x = .base (.inl (.oracle z)) := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases h
theorem answer_oracle (s μ z w) : Engine.answer (F := (rest Q Z C R).face) (rules n) s μ (.base (.inl (.oracle z))) w =
    (fun r => (some r, w)) <$> Coin.call (Top.base (F := (rest Q Z C R).face) (Sum.inl (.oracle z))) := if_pos rfl

/-! ## The game -/
theorem game_pointwise : Law.Pointwise (isOracle Q) (fun _ => true) 1 (game Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call z, ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [game]; erw [answer_oracle]; rfl⟩
theorem game_run (A) : forgery Q n A = (Env.random Oracle.law).Pr ((game Q Z C R n).run A ()) := by
  refine real_whole A _ ?_
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1, Code.run, game]
  erw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun t : (game Q Z C R n).σ => t.1 = s) (φ := fun t => ((s, Engine.real (rules n) s), t.2)) (h := (game Q Z C R n).host)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) t.1.1 t.1.2 x t.2.1)).serve (after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ h => Leaves.map _ (Leaves.of_forall (fun _ => h) _)) (fun _ t _ h => by subst h; simp only [game, Functor.map_map])
    (A (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (s, (begin Q Z C R n).2) rfl).left fun r => (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> (model Q).unanswered 4 r.1 r.2.2.2.1.1
  refine .trans this (.of_eq ?_)
  simp only [bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  symm; erw [_root_.map_bind, pure_bind, _root_.map_bind]; rfl
theorem played : Played := fun Q Z C R n => by
  refine ⟨game_run, game_pointwise, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (game Q Z C R n)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served game_pointwise v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((game Q Z C R n).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (game Q Z C R n)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ game_pointwise u ()).lawWith_eq _ s))
  rw [game_run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]

theorem covers : Covers := fun Q Z C R A h M c s => by
  let 𝒜 : Forger Q Z C R := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => _root_.Quantum.after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
  exact ⟨𝒜, e, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩, e ▸ s⟩

/-! ## The reduction -/
theorem ideal_calling {β : Type} (p : Engine.Mid (rest Q Z C R).face β) :
    Engine.inIdeal p = (calling Q Z C R p).via fun y => call (R := Two _ Nothing) (.inl y) := by
  rw [calling, via_via, Engine.inIdeal]
  congr 1; funext x; cases x <;> rfl
theorem run_plain {I X α J G β σ : Type} {RX : X → Type} {RG : G → Type} (c : Code I RX α J RG β) (ν) (A j) :
    let up {γ : Type} (p : Prog G RG γ) := p.via fun y => call (R := Two RG Nothing) (.inl y)
    Layer.run ⟨c.σ, Empty, Nothing, ν, fun i => up (c.first i), fun x s => up (c.host x s), fun a s => up (c.last a s)⟩ A j = c.run A j := by
  intro up
  have := keeps_left ν (c.run A j) fun _ => none
  simp only [Code.run, via_bind, via_serve] at this
  simp only [Layer.run, aside, up, this, Functor.map_map, Code.run]; exact id_map _
theorem code_run (A) : reduce Q n A = (code Q Z C R n).run A := funext fun i => by
  have := run_plain (σ := Unit) ⟨_, fun i => calling Q Z C R do
      let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Engine.World _)),
    fun x t => calling Q Z C R ((fun r => (r.1, t.1, r.2)) <$> Engine.answer (rules n) t.1.1 (Engine.hybrid (rules n) t.1.1 t.1.2 n) x t.2),
    fun a _ => pure a⟩ (fun _ => pure ()) A i
  simp only [← ideal_calling] at this
  rw [reduce, translate]
  erw [this]
  simp only [Code.run, code, serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left]; rfl
theorem code_pointwise : Law.Pointwise (isOracle Q) Move.isOracle 1 (code Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [code]; erw [answer_oracle]; rfl⟩
/-- The mark of the scheme's oracle calls, on the calls of the engine's steps. -/
def asks : Top (rest Q Z C R).face → Bool | .base (.inl (.oracle _)) => true | _ => false
theorem quiet {β : Type} {p : Engine.Mid (rest Q Z C R).face β} (h : Cnt asks p 0) (w) :
    Law.Calls Move.isOracle ((calling Q Z C R p).serve (translator Q Z C R) w) 0 := by
  refine serve_calls (c := Sum.elim Move.isOracle fun _ => false) (fun x w => ?_) (via_calls (fun
    | .base (.inl y) => ⟨by cases y <;> exact le_rfl, fun _ => trivial⟩ | .base (.inr _) => ⟨le_rfl, fun _ => trivial⟩
    | .draw .. => fun _ _ => trivial | .enter .. => trivial) h) w
  rcases x with x | ⟨_ | v, _ | _⟩
  · have : Law.Calls Move.isOracle ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) x.isOracle.toNat :=
      ⟨le_rfl, fun _ => trivial⟩
    cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
  · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translator]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
theorem asks_base {x : Engine.Move (rest Q Z C R).face} (hx : ¬ isOracle Q x) (y) (e : x = .base y) : (asks (.base y)).toNat ≤ 0 := by
  subst e; rcases y with (_ | _ | _ | _) | _ <;> first | exact absurd rfl hx | exact le_rfl
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
theorem asks_box (v y) : Cnt asks (Engine.inTop _ ((rest Q Z C R).face.box v y)) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem code_within (u : Counts 𝒜 q d h M) : (𝒜.inside (code Q Z C R n)).Within Move.isOracle (Law.Plain Move.isOracle · 1) q d h := by
  have own (i s) : Law.Own (isOracle Q) Move.isOracle (code Q Z C R n).host (𝒜.shadow i) s (0 * M) :=
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_map.2 (Law.spends_of_calls (quiet (.map _ (cnt_answer (e := asks)
      (fun _ _ => rfl) asks_box (fun _ _ => rfl) _ _ _ _ _ _ x (asks_base hx) _)) _) le_rfl fun _ _ _ => trivial)) (u.2 _) _ trivial
  have := (served_plain 𝒜 (code Q Z C R n) (ok' := (Law.Plain Move.isOracle · (1 * 1))) (n₁ := 0) (n₂ := 0 * M) (n₃ := 0) code_pointwise u.1
    (fun _ v => v) (fun _ s v => plain_served code_pointwise v s) (fun _ => Law.spends_map.2 (Law.spends_of_calls (quiet
      (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _) le_rfl fun _ _ _ => own _ _))
    fun _ _ => trivial).1
  rwa [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
theorem trimmed_alike {I Y β : Type} {V : Y → Type} {B : _root_.Quantum.Attacker I Y V β} {o ok} (w : B.Within o ok q d h) (f i) :
    Alike (B.shadow i) ((B.trimmed o f h).shadow i) := (Log.cutOff _ _ _ _ _ _ _ _ _ _ _ q d 0 (w.2 i) (w.1.2 i)).1.symm
theorem trimmed_caps {I Y β : Type} {V : Y → Type} {B : _root_.Quantum.Attacker I Y V β} {o j} (w : B.Within o (Law.Plain o · j) q d h) (f) :
    (B.trimmed o f h).Caps o j q d h := (trims _ _ _ _ _ _ _ _ _ _ f w).1
theorem lifted_alike (u : Counts 𝒜 q d h M) (i) : Alike (reduce Q n 𝒜.shadow i) ((lifted n 𝒜 h).shadow i) := by
  rw [code_run, lifted]
  exact (inside_alike 𝒜 _ code_pointwise u.1 i).trans (trimmed_alike (code_within u) _ i)
theorem lifted_counts (u : Counts 𝒜 q d h M) : MoulinUnaided.Quantum.Counts Q (lifted n 𝒜 h) q d h M :=
  ⟨trimmed_caps (code_within u) _, fun i => ((lifted_alike u i).calls_iff _).1
    (reduce_calls (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun x => by cases x <;> rfl)
      (fun x _ h => by rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) u.2 n i)⟩
theorem lifted_usual (u : Counts 𝒜 q d h M) (enc : (β : Type) → β → 𝒜.S.V)
    (v : 𝒜.Usual (isOracle Q) (fun x => enc x.Reply) q d h) :
    (lifted n 𝒜 h).Usual Move.isOracle (fun y r => enc (Option y.Reply) (some r)) q d h := by
  have own (i s) : Law.Own (isOracle Q) Move.isOracle (code Q Z C R n).host (𝒜.shadow i) s (0 * M) :=
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_map.2 (Law.spends_of_calls (quiet (.map _ (cnt_answer (e := asks)
      (fun _ _ => rfl) asks_box (fun _ _ => rfl) _ _ _ _ _ _ x (asks_base hx) _)) _) le_rfl fun _ _ _ => trivial)) (u.2 _) _ trivial
  have := (served_plain 𝒜 (code Q Z C R n) (ok' := Once Move.isOracle (fun y r => enc (Option y.Reply) (some r))) (n₁ := 0) (n₂ := 0 * M) (n₃ := 0) code_pointwise v
    (fun _ e => e.plain) (by
      rintro _ s ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := oracle_of hx
      refine ⟨.oracle z, rfl, ?_⟩
      simp only [Prog.serve, Joined.Quantum.code]; erw [Joined.Quantum.answer_oracle]; rfl) (fun _ => Law.spends_map.2 (Law.spends_of_calls (quiet
      (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _) le_rfl fun _ _ _ => own _ _))
    fun _ _ => trivial).1
  rw [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
  exact (trims _ _ _ _ _ _ _ _ _ _ _ this).1
theorem liftedClaim : Lifted := fun _ _ _ _ _ => ⟨code_run, fun _ _ _ _ _ u =>
  ⟨fun i => same_of_alike (lifted_alike u i), lifted_counts u, lifted_usual u⟩⟩

/-! ## The engine's solvers -/
theorem answer_calls (x) (g : Cfg Q) : Law.Calls (fun _ => true) ((model Q).answer x g) 39 := by
  by_cases hn : Move.names x
  · rcases x with _ | _ | _ | ⟨c, (_ | _) | _⟩ <;> first | exact hn.elim | skip
    rw [answer_name]; split_ifs <;> trivial
  by_cases hs : Move.steps x
  · rcases x with _ | ⟨i, k, x⟩ | _ | _ <;> first | exact hs.elim | skip
    rw [step_eq]
    split_ifs
    · refine fun _ _ => Law.calls_map.2 (serve_calls (c := fun | .inl (.inl _) => true | _ => false) (fun y z => ?_)
        (Machine.calls_step (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i k _ x).law _)
      rcases y with (y | _ | ⟨sid, t, new⟩) | y
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
      · simp only [link, Protocol.route, Prog.serve, Scheme.link, Prep.answer]
        cases z.1.1.may g.log.Corrupt i sid t new
        · trivial
        · cases z.1.1.drawn sid
          exacts [fun _ _ _ _ => trivial, trivial]
      · rw [link_act]; trivial
    · trivial
  · rcases x with z | _ | _ | ⟨c, (_ | _) | y | y⟩ <;> first | exact absurd trivial hs | exact absurd trivial hn | skip
    · exact ⟨(by decide : 1 ≤ 39), fun _ => trivial⟩
    · trivial
    · simp only [Model.answer]; split_ifs with h
      · rcases c with _ | c
        · trivial
        · simp only [Prep.answer, Prep.may, h c rfl, not_true, false_and, and_false, if_false, Option.bind_fun_none]; trivial
      · trivial
    · simp only [Model.answer]; split_ifs <;> trivial
    · simp only [Model.answer]; split_ifs <;> trivial
/-- The calls of the later game that may reach an oracle. -/
def moves : Top (rest Q Z C R).face → Bool | .base (.inl _) => true | _ => false
theorem around_calls (x w) : Law.Calls (fun _ => true) ((drawn Q Z C R).around x w) (39 * (moves x).toNat) := by
  rcases x with (x | ⟨_ | v, _ | ⟨a, u, out⟩⟩) | _ | ⟨v, e⟩
  · refine Law.calls_map.2 (Law.calls_map.2 ?_)
    cases x <;> simp only [gate] <;> (try split_ifs) <;> first | exact answer_calls .. | trivial
  · show Law.Calls _ ((rest Q Z C R).functionality layout (.inr (none, .toss _ _)) w) _
    simp only [Engine.Rest.functionality]; split <;> first | exact fun _ _ => trivial | trivial
  · trivial
  · trivial
  · show Law.Calls _ ((draw Q Z C R).functionality layout (.inr (some v, .final a u out)) w) _
    simp only [Engine.Draw.functionality, draw]; split_ifs; exacts [fun _ _ => trivial, trivial, trivial]
  · exact fun _ _ => trivial
  · show Law.Calls _ ((rest Q Z C R).handOver v e w) _
    rw [show (rest Q Z C R).handOver v e w = (fun r => (some r.1, r.2, w.2)) <$> (rest Q Z C R).enter v (Engine.honestPart e) w.1 from
      if_pos trivial]
    refine Law.calls_map.2 ?_
    show Law.Calls _ (ite (Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) _ _) _
    split_ifs; exacts [fun _ _ => trivial, trivial]
theorem calls_lower {β : Type} {p : Prog Oracle Oracle.Answer β} {k} (h : Law.Calls (fun _ => true) p k) :
    Law.Calls (fun _ => true) (Hop.lower p) k := by
  induction p generalizing k with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem serve_around {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {k} (h : Cnt moves p k) (w) :
    Law.Calls (fun _ => true) (Hop.lower ((ofCoins p).serve (drawn Q Z C R).around w)) (39 * k) := by
  refine calls_lower ?_
  unfold Cnt at h
  generalize ofCoins p = p at h
  induction p generalizing k w with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b w (h b hb)
  | ask x f ih => exact Hop.calls_le (around_calls x w) (fun r => ih r.1 r.2 (h.2 r.1)) (by have := h.1; omega)
/-- The mode passes a session by one call of the functionality at most. -/
def Lean (μ : Mode (rest Q Z C R).face) : Prop := ∀ w i a v, Cnt moves (μ.pass w i a v) 0
theorem moves_box (v y) : Cnt moves (Engine.inTop _ ((rest Q Z C R).face.box v y)) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem lean_hybrid (s π i own back) : Lean (Engine.hybrid (F := (rest Q Z C R).face) (rules n) s π i own back) := fun w j a v => by
  show Cnt moves ((if _ then _ else _ : Entry → _) v) 0
  split
  · unfold Engine.World.finalCall
    split
    · split
      exacts [moves_box _ _, trivial]
    · trivial
  · exact cnt_real (fun _ _ => rfl) _ s w j a v
theorem lean_real (s) : Lean (Engine.real (F := (rest Q Z C R).face) (rules n) s) := fun w i a v => cnt_real (fun _ _ => rfl) _ s w i a v
attribute [local irreducible] Lean
theorem Lean.pass {μ : Mode (rest Q Z C R).face} (h : Lean μ) (w i a v) : Cnt moves (μ.pass w i a v) 0 := by unfold Lean at h; exact h w i a v
theorem runs {ι β : Type} (u : Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((drawn Q Z C R).under (rules n) pre post accept) q d h M := by
  let L := (drawn Q Z C R).under (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.under]; erw [answer_oracle]; rfl⟩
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
theorem runs_solving {ι : Type} (u : Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((drawn Q Z C R).solving (rules n) i back pre) q d h M :=
  runs u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybrid _ π i y.2 back⟩
theorem runs_trapdoor (u : Counts 𝒜 q d h M) (r) : Runs 𝒜 ((drawn Q Z C R).forTrapdoor (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoor
  refine runs u _ _ fun y => ⟨_, rfl, fun π => lean_real _⟩
theorem solvers : Solvers := fun _ _ _ _ _ _ _ _ _ _ u => ⟨runs_trapdoor u, fun i back =>
  ⟨runs_solving u i back _, fun _ => runs_solving u i back _, runs_solving u i back _, runs_solving u i back _⟩⟩
theorem run_alike {I X α J G β : Type} {RX : X → Type} {RG : G → Type} (c : Code I RX α J RG β) {A B} (h : ∀ i, Alike (A i) (B i)) (j) :
    Prog.Same (c.run A j) (c.run B j) := Prog.Same.right _ fun y => (Prog.Same.serve (.of_alike (h y.1)) _ _).left _
theorem forgery_alike {A B : Adversary (scheme Q) (Forgery τ)} (h : ∀ i, Alike (A i) (B i)) : MoulinUnaided.forgery Q C A = MoulinUnaided.forgery Q C B := by
  rw [(MoulinUnaided.Quantum.played Q C).1, (MoulinUnaided.Quantum.played Q C).1]
  exact (run_alike (MoulinUnaided.Quantum.game Q C) h ()).pr _
theorem secure (hS : ToScheme) (hQ : MoulinUnaided.Quantum.Secure) : Secure := fun Q Z C R n 𝒜 α q d h M ok h1 h2 u le => by
  have s := hQ Q C (lifted n 𝒜 h) α q d h M ⟨h1, h2, lifted_counts u, le⟩
  have e := forgery_alike (C := C) (lifted_alike (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_mono (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_mono (e.trans_le s.2))⟩
theorem atStock (hS : ToScheme) (hQ : MoulinUnaided.Quantum.AtStock) : AtStock := fun Q Z C R n 𝒜 α q d h M pre S N L ok h1 h2 u le l l' =>
  (hS Q Z C R n _ ok).trans (total_mono ((forgery_alike (C := C) (lifted_alike (n := n) u)).trans_le
    (hQ Q C (lifted n 𝒜 h) α q d h M pre S N L ⟨h1, h2, lifted_counts u, le⟩ l l')))
theorem figure (hS : ToScheme) (hQ : MoulinUnaided.Quantum.Figure) : Figure := fun Q Z C R n 𝒜 q d h M ok z u => by
  have s := hQ Q C (lifted n 𝒜 h) q d h M z (lifted_counts u)
  have e := forgery_alike (C := C) (lifted_alike (n := n) u)
  exact ⟨(hS Q Z C R n _ ok).trans (total_mono (e.trans_le s.1)), (hS Q Z C R n _ ok).trans (total_mono (e.trans_le s.2))⟩
end MoulinUnaided.Joined.Quantum
