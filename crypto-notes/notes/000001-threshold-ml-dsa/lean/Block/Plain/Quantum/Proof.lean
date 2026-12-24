import Block.Plain.Quantum.Statement
import Block.Plain.Main
import Block.Refused.Forms.Main
import Block.Refused.Main
import Block.Joined.Proof.Path.Real
import MoulinUnaided.Proof.Joined.Quantum
/-! # The game, the reduction and the solvers around a quantum adversary -/
noncomputable section
namespace Block.Plain.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting Block.Joined
open MoulinBlock.Engine (Crs Mode Top)
open MoulinUnaided.Joined (serve_calls via_calls Cnt serve_hosts pr_decide ofCoins_bind')
open MoulinUnaided.Joined.Quantum (own_of calls_lower run_alike trimmed_alike trimmed_caps)
open MoulinUnaided.Quantum (inside_alike)
open IdealSigner (Oracle)
set_option linter.unusedSectionVars false
attribute [local irreducible] layout handed redrawn names MoulinBlock.Engine.crs MoulinBlock.Engine.trapdoor
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}

theorem oracle_of {x : Play Q Z C R} (h : isOracle Q x) : ∃ z, x = .base (.inl (.oracle z)) := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases h
theorem answer_oracle (s μ z w) : MoulinBlock.Engine.answer (F := face Q Z C R) (rules n) s μ (.base (.inl (.oracle z))) w =
    (fun r => (some r, w)) <$> Coin.call (Top.base (F := face Q Z C R) (Sum.inl (.oracle z))) := if_pos rfl
section
variable {J G β : Type} {RG : G → Type} (c : Around Q Z C R J RG β)
theorem ruled_run (A j) : (ruled c).run A j = c.run (admitted A) j := by
  simp only [Code.run, ruled, admitted, Common.serve_map, serve_serve_pair, bind_map_left]
theorem ruled_oracle (z u) : (ruled c).host (.base (.inl (.oracle z))) u = (fun r => (r.1, u.1, r.2)) <$> c.host (.base (.inl (.oracle z))) u.2 := by
  simp only [ruled, admit, Common.serve_map, serve_call, Functor.map_map]
end

/-! ## The game -/
theorem game_pointwise : Law.Pointwise (isOracle Q) (fun _ => true) 1 (game Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call z, ⟨rfl, one_pos, fun _ => trivial⟩, by
    refine (ruled_oracle ..).trans ?_; dsimp only; erw [answer_oracle]; rfl⟩
theorem judged_pr {α : Type} (win : Goal (scheme Q) α) (B) (p) (h : Prog.Same (((Path.judged Q Z C R win).real (rules n)).play B) ((decide ·) <$> p)) :
    ((Path.judged Q Z C R win).real (rules n)).chance B = (Env.random Oracle.law).Pr p :=
  (Path.chance_judged n win B _ h).trans (pr_decide ..).symm
theorem game_run (A) : joined Q n A = (Env.random Oracle.law).Pr ((game Q Z C R n).run A ()) := by
  rw [game, ruled_run]
  refine judged_pr (early _) _ _ ((Path.play_real n (early _) _).trans ?_)
  simp only [Code.run]
  erw [LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t => (s, t)) (h := Path.real (Q := Q) s n)
    (h' := fun x (t : Crs (Z.setup C R) × Path.Under Q Z C R) => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (MoulinBlock.Engine.answer (rules n) t.1
      (MoulinBlock.Engine.real (rules n) t.1) x t.2.1)).serve (after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [Path.real, Functor.map_map])
    (admitted A (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (Path.start Q Z C R) trivial).left fun r => (decide ·) <$> early _ r.1 r.2.2.2.1.1
  refine .trans (.of_eq ?_) (this.symm.trans (.of_eq ?_))
  · simp only [bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  · symm; erw [pure_bind, _root_.map_bind]; rfl
omit [Params] in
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
omit [Params] in
theorem covers : Covers := fun Q Z C R A h M c s => by
  let 𝒜 : Forger Q Z C R := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => _root_.Quantum.after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
  exact ⟨𝒜, e, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩, e ▸ s⟩

/-! ## The reduction -/
theorem aside_calling {β : Type} (ν) (p : Prog ((face Q Z C R).Q ⊕ Empty) (Two (face Q Z C R).R Nothing) β) : aside ν p = calling p := by
  suffices ∀ T, p.serve (keeps ν) T = (·, T) <$> calling p by rw [aside, this, Functor.map_map]; exact id_map _
  induction p with
  | ret a => exact fun _ => rfl
  | draw d k ih => exact fun T => congrArg (Prog.draw d) (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | e
    exacts [fun T => congrArg (Prog.ask x) (funext fun r => ih r T), e.elim]
theorem served {I α σ σ' : Type} {X G : Type} {RX : X → Type} {RG : G → Type} (first : Prog ((face Q Z C R).Q ⊕ Empty) (Two (face Q Z C R).R Nothing) (I × σ))
    (host : (x : X) → σ → Prog ((face Q Z C R).Q ⊕ Empty) (Two (face Q Z C R).R Nothing) (RX x × σ)) (t : (x : (face Q Z C R).Q) → σ' → Prog G RG (_ × σ'))
    (B : I → Prog X RX α) (w) : Prod.fst <$> (calling (first >>= fun y => (B y.1).serve host y.2 >>= fun r => pure r.1)).serve t w =
    Code.run (J := Unit) ⟨σ × σ', fun _ => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling first).serve t w,
      fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling (host x u.1)).serve t u.2, fun f _ => pure f⟩ B () := by
  simp only [calling, via_bind, via_serve, Code.run, serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left]; rfl
theorem code_run (A) : Joined.reduce Q n A = (code Q Z C R n).run A := funext fun i => by
  refine .trans ?_ (ruled_run ..).symm
  unfold Joined.reduce Joined.translate Layer.run
  erw [aside_calling]
  exact served ((tossing Q n).first i) (tossing Q n).host (translator Q Z C R) (admitted A) _
theorem tossing_oracle (z t) : calling ((tossing Q n).host (.base (.inl (.oracle z)) : Play Q Z C R) t) =
    (fun r => (some r, t)) <$> call (R := (face Q Z C R).R) (Sum.inl (Move.oracle z)) := by
  show calling (MoulinBlock.Engine.inIdeal (_ <$> MoulinBlock.Engine.answer _ _ _ _ _)) = _
  rw [answer_oracle]; rfl
theorem code_pointwise : Law.Pointwise (isOracle Q) Move.isOracle 1 (code Q Z C R n).host := fun x t hx => by
  obtain ⟨z, rfl⟩ := oracle_of hx
  exact ⟨some <$> call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, by
    refine (ruled_oracle ..).trans ?_; dsimp only; rw [tossing_oracle]; rfl⟩
theorem quiet {β : Type} {p : Prog ((face Q Z C R).Q ⊕ Empty) (Two (face Q Z C R).R Nothing) β} {k}
    (h : Law.Calls (onBelow (onIdeal true false)) p k) (w) : Law.Calls Move.isOracle ((calling p).serve (translator Q Z C R) w) k := by
  have e : onScheme (Q := Q) true false = Move.isOracle := funext fun x => by unfold onScheme; cases x.isOracle <;> rfl
  exact e ▸ serve_calls (translator_calls true false) (via_calls (fun | .inl _ => ⟨le_rfl, fun _ => trivial⟩ | .inr e => e.elim) h) w
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
theorem code_first (u : Counts 𝒜 q d h M) (j) : Law.Spends Move.isOracle ((code Q Z C R n).first j) 0 fun y _ =>
    Law.Own (isOracle Q) Move.isOracle (code Q Z C R n).host (𝒜.shadow y.1) y.2 (0 * M) :=
  Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (quiet (ideal_calls true false
    (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _)) _) le_rfl fun _ _ _ =>
    own_of (B := fun _ => True) (fun x s hx _ => Law.spends_map.2 (Law.spends_of_calls (k := 0) (serve_calls (c := onPlay true false)
      (fun y (t : _ × _) => Law.calls_map.2 (quiet (tossing_calls true false n y t.1) _)) (by simpa [hx] using admit_calls true false x s.1) _)
      le_rfl fun _ _ _ => trivial)) (u.2 _) _ trivial))
theorem code_within (u : Counts 𝒜 q d h M) : (𝒜.inside (code Q Z C R n)).Within Move.isOracle (Law.Plain Move.isOracle · 1) q d h := by
  have := (served_plain 𝒜 (code Q Z C R n) (ok' := (Law.Plain Move.isOracle · (1 * 1))) (n₃ := 0) code_pointwise u.1
    (fun _ v => v) (fun _ s v => plain_served code_pointwise v s) (code_first u) fun _ _ => trivial).1
  rwa [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
theorem lifted_alike (u : Counts 𝒜 q d h M) (i) : Alike (Joined.reduce Q n 𝒜.shadow i) ((lifted n 𝒜 h).shadow i) := by
  rw [code_run, lifted]
  exact (inside_alike 𝒜 _ code_pointwise u.1 i).trans (trimmed_alike (code_within u) _ i)
theorem lifted_counts (u : Counts 𝒜 q d h M) : Block.Quantum.Counts Q (lifted n 𝒜 h) q d h M := by
  have e {X : Type} (f : X → Bool) : (fun x => bif f x then false else true) = (!f ·) := funext fun x => by cases f x <;> rfl
  exact ⟨trimmed_caps (code_within u) _, fun i => ((lifted_alike u i).calls_iff _).1
    (e Move.isOracle ▸ reduce_calls false true (by rw [e]; exact u.2) n i)⟩
theorem lifted_usual (u : Counts 𝒜 q d h M) (enc : (β : Type) → β → 𝒜.S.V)
    (v : 𝒜.Usual (isOracle Q) (fun x => enc x.Reply) q d h) :
    (lifted n 𝒜 h).Usual Move.isOracle (fun y r => enc (Option y.Reply) (some r)) q d h := by
  have := (served_plain 𝒜 (code Q Z C R n) (ok' := Once Move.isOracle (fun y r => enc (Option y.Reply) (some r))) (n₃ := 0) code_pointwise v
    (fun _ e => e.plain) (by
      rintro _ s ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := oracle_of hx
      refine ⟨.oracle z, rfl, ?_⟩
      simp only [Prog.serve]
      erw [ruled_oracle]; dsimp only; rw [tossing_oracle]; rfl) (code_first u) fun _ _ => trivial).1
  rw [show 0 + 0 * M + 0 + 1 * h = h by omega] at this
  exact (trims _ _ _ _ _ _ _ _ _ _ _ this).1
omit [Params] in
theorem liftedClaim : Lifted := fun _ _ _ _ _ => ⟨code_run, fun _ _ _ _ _ u =>
  ⟨fun i => same_of_alike (lifted_alike u i), lifted_counts u, lifted_usual u⟩⟩

/-! ## The engine's solvers -/
theorem answer_calls (x) (g : Cfg Q) : Law.Calls (fun _ => true) ((model Q).answer x g) 39 := by
  have ideal (bad c y z) : Law.Calls (fun _ => true) ((protocol Q).ideal bad c y z) 0 := by
    obtain ⟨b, s⟩ := z
    rcases y with ⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid <;> rcases c with _ | c <;> try trivial
    · simp only [Prep.answer]
      cases b.may bad c sid t new
      · trivial
      · cases b.drawn sid
        exacts [fun _ _ _ _ => trivial, trivial]
    all_goals simp only [Prep.answer]; split_ifs <;> first | trivial | exact fun _ _ => trivial
  rcases x with z | ⟨i, k, x⟩ | _ | ⟨c, y | y | y⟩
  · exact ⟨(by decide : 1 ≤ 39), fun _ => trivial⟩
  · rw [step_eq]
    split_ifs
    · refine fun _ _ => Law.calls_map.2 (serve_calls (c := fun | .inl (.inl _) => true | _ => false) (fun y z => ?_)
        (Machine.calls_step (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i k _ x).law _)
      rcases y with (y | y) | y
      · exact ⟨le_rfl, fun _ => trivial⟩
      · exact Hop.calls_le (n := 0) (m := 0) (Law.calls_map.2 (ideal _ _ y z.1)) (fun _ => trivial) le_rfl
      · rw [link_act]; trivial
    · trivial
  · simp only [Model.answer, model, capped, Model.static, false_and, if_false]; trivial
  · simp only [Model.answer]; split_ifs
    exacts [Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (ideal _ _ y _) (Nat.zero_le _))), trivial]
  · simp only [Model.answer]; split_ifs <;> trivial
  · simp only [Model.answer]; split_ifs <;> trivial
/-- The calls of the later game that may reach an oracle, and the moves that may lead to one. -/
def moves : Top (face Q Z C R) → Bool | .base (.inl _) => true | _ => false
def leads : Play Q Z C R → Bool | .base (.inl _) => true | _ => false
theorem admit_leads (x : Play Q Z C R) (k : ℕ) : Law.Calls leads (admit Q x k) 1 := by
  have one (y : Play Q Z C R) {γ : Type} (f : y.Reply → γ) {k : ℕ} (h : (leads y).toNat ≤ k) :
      Law.Calls leads (f <$> (call y : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply _)) k := ⟨h, fun _ => trivial⟩
  rcases x with (x | x) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | _ | _ | _
  · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact one _ _ le_rfl | trivial
  any_goals exact one _ _ (Nat.zero_le _)
  · refine ⟨Nat.zero_le _, fun l => ⟨le_rfl, fun r => ?_⟩⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ (Nat.zero_le _), trivial]
  · exact ⟨Nat.zero_le _, fun l => one _ _ (Nat.zero_le _)⟩
  · refine ⟨Nat.zero_le _, fun l => ?_⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ (Nat.zero_le _), trivial, one _ _ (Nat.zero_le _)]
abbrev K (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) := Joined.Refused.drawn Q false Z C R
theorem around_calls (x w) : Law.Calls (fun _ => true) ((K Q Z C R).around x w) (39 * (moves x).toNat) := by
  rcases x with (x | ⟨_ | v, _ | ⟨a, u, out⟩⟩) | _ | ⟨v, e⟩
  · refine Law.calls_map.2 (Law.calls_map.2 ?_)
    cases x <;> simp only [gate] <;> (try split_ifs) <;> first | exact answer_calls .. | trivial
  · show Law.Calls _ ((rest Q Z C R).functionality layout (.inr (none, .toss _ _)) w) _
    simp only [MoulinBlock.Engine.Rest.functionality]; split <;> first | exact fun _ _ => trivial | trivial
  · trivial
  · trivial
  · show Law.Calls _ ((draw Q false Z C R).functionality layout (.inr (some v, .final a u out)) w) _
    simp only [MoulinBlock.Engine.Draw.functionality, draw]; split_ifs; exacts [fun _ _ => trivial, trivial, trivial]
  · exact fun _ _ => trivial
  · show Law.Calls _ ((rest Q Z C R).handOver v e w) _
    rw [show (rest Q Z C R).handOver v e w = _ from if_pos trivial]
    refine Law.calls_map.2 ?_
    dsimp only
    split_ifs; exacts [fun _ _ => trivial, trivial]
theorem weigh {X O β σ : Type} {RX : X → Type} {RO : O → Type} {c : X → Bool} {e : O → Bool} {h : (x : X) → σ → Prog O RO (RX x × σ)} {B : σ → Prop} {w}
    (l : ∀ x s, B s → Law.Spends e (h x s) (w * (c x).toNat) fun r _ => B r.2) {p : Prog X RX β} {k} (hp : Law.Calls c p k) (s) (hs : B s)
    {m} (hm : w * k ≤ m) : Law.Spends e (p.serve h s) m fun r _ => B r.2 := by
  induction p generalizing k s m with
  | ret b => exact hs
  | draw q f ih => exact fun b hb => ih b (hp b hb) s hs hm
  | ask x f ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp.1
    rw [Nat.mul_add] at hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hm)
    refine Law.spends_bind.2 (((l x s hs).add j).imp fun r m ⟨m', hb, e⟩ => ?_)
    exact ih r.1 (k := k) (by simpa using hp.2 r.1) r.2 hb (by omega)
theorem serve_around {β : Type} {p : MoulinBlock.Engine.Mid (face Q Z C R) β} {k} (h : Cnt moves p k) (w) :
    Law.Calls (fun _ => true) (Hop.lower ((ofCoins p).serve (K Q Z C R).around w)) (39 * k) := by
  refine calls_lower ?_
  unfold Cnt at h
  generalize ofCoins p = p at h
  induction p generalizing k w with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b w (h b hb)
  | ask x f ih => exact Hop.calls_le (around_calls x w) (fun r => ih r.1 r.2 (h.2 r.1)) (by have := h.1; omega)
/-- The mode passes a session with no call that may reach an oracle. -/
def Spare (μ : Mode (face Q Z C R)) : Prop := ∀ w i a v, Cnt moves (μ.pass w i a v) 0
theorem moves_box (v y) : Cnt moves (MoulinBlock.Engine.inTop _ ((face Q Z C R).box v y)) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem spare_real (s) : Spare (MoulinBlock.Engine.real (F := face Q Z C R) (rules n) s) := fun w i a v => by
  simp only [MoulinBlock.Engine.real]
  cases w.entry (rules n) s a
  exacts [trivial, .call le_rfl]
theorem spare_hybrid (s π i own back) : Spare (MoulinBlock.Engine.hybrid (F := face Q Z C R) (rules n) s π i own back) := fun w j a v => by
  show Cnt moves ((if _ then _ else _ : Entry → _) v) 0
  split
  · unfold MoulinBlock.Engine.World.finalCall
    split
    · split
      exacts [moves_box _ _, trivial]
    · trivial
  · exact spare_real s w j a v
attribute [local irreducible] Spare
theorem Spare.pass {μ : Mode (face Q Z C R)} (h : Spare μ) (w i a v) : Cnt moves (μ.pass w i a v) 0 := by unfold Spare at h; exact h w i a v
theorem runs {ι β : Type} (u : Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → MoulinBlock.Engine.Mid (face Q Z C R) _} (accept)
    (hp : ∀ b, ∃ f : MoulinBlock.Engine.Trapdoor _ → Crs _ × Mode _, post b = (MoulinBlock.Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Spare (f π).2) :
    Runs 𝒜 ((K Q Z C R).under (rules n) pre post accept) q d h M := by
  let L := (K Q Z C R).under (rules n) pre post accept
  let c := ruled (⟨L.σ, L.first, L.host, L.last⟩ : Around Q Z C R _ _ _)
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 c.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by
      refine (ruled_oracle ..).trans ?_; simp only [L, MoulinBlock.Engine.After.under]; erw [answer_oracle]; rfl⟩
  have own (i s) (hs : Spare s.2.1.2) : Law.Own (isOracle Q) (fun _ => true) c.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s : c.σ => Spare s.2.1.2) (fun x t _ ht => Law.spends_map.2 (weigh (w := 39) (B := fun s : L.σ => Spare s.1.2) (fun y t ht => by
      have := serve_around (cnt_mode (e := moves) (n := (leads y).toNat) (fun _ _ => rfl) (fun _ _ => moves_box _ _) (rules n) t.1.1 y
        (fun i v _ w a => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) (fun z e _ => by subst e; cases z <;> exact le_rfl) t.2.1) t.2.2
      simp only [L, MoulinBlock.Engine.After.under, Hop.lower, via_map] at this ⊢
      exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)) (admit_leads x t.1) _ ht le_rfl)) (u.2 _) s hs
  have := served_plain 𝒜 c (ok' := (Law.Plain (fun _ => true) · (1 * 1))) (n₁ := 0) (n₂ := 39 * M) (n₃ := 5) pw u.1
    (fun _ v => v) (fun _ s v => plain_served pw v s) (fun j => ?_) fun r s => ?_
  · rw [show 0 + 39 * M + 5 + 1 * h = h + 39 * M + 5 by omega] at this
    exact ⟨fun i σ g s => by
      have e := (show Prog.Same _ _ from ruled_run _ _ i ▸ this.2 i).serve (keeps L.ν) fun _ => none
      exact (e.map Prod.fst) σ g s, this.1⟩
  · refine Law.spends_map.2 ?_
    simp only [L, MoulinBlock.Engine.After.under, Hop.lower, via_bind]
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
theorem runs_solving {ι : Type} (u : Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((K Q Z C R).solving (rules n) i back pre) q d h M :=
  runs u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, MoulinBlock.Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => spare_hybrid _ π i y.2 back⟩
theorem runs_trapdoor (u : Counts 𝒜 q d h M) (r) : Runs 𝒜 ((K Q Z C R).forTrapdoor (rules n) r) q d h M := by
  unfold MoulinBlock.Engine.After.forTrapdoor
  refine runs u _ _ fun y => ⟨_, rfl, fun π => spare_real _⟩
omit [Params] in
theorem solvers : Solvers := fun _ _ _ _ _ _ _ _ _ _ u => ⟨runs_trapdoor u, fun i back =>
  ⟨runs_solving u i back _, fun _ => runs_solving u i back _, runs_solving u i back _, runs_solving u i back _⟩⟩

/-! ## The bounds -/
theorem to_scheme (ok : Z.Ok C) (u : Counts 𝒜 q d h M) {x} (b : Block.Refused.forgery Q C (lifted n 𝒜 h).shadow ≤ x) :
    joined Q n 𝒜.shadow ≤ Joined.Refused.total Q n 𝒜.shadow x := by
  have e : Block.Refused.forgery Q C (Joined.reduce Q n 𝒜.shadow) = Block.Refused.forgery Q C (lifted n 𝒜 h).shadow := by
    rw [(Block.Refused.played Q C).1, (Block.Refused.played Q C).1]
    exact (run_alike (Block.Refused.game Q C) (lifted_alike u) ()).pr _
  exact (onEngine Z C R Q n _).1.trans ((joined_to_schemeBorn Q Z C R n _ ok).trans (total_monoBorn (e.trans_le b)))
theorem secure {N l} (a : Block.Refused.QuantumSecure N l) (b : Block.Quantum.Refused.AtStock N l) : Secure N l :=
  fun Q _ C _ n 𝒜 α q d h M ok h1 h2 h3 h4 h5 u le =>
    have s := a Q C (lifted n 𝒜 h) α q d h M ⟨h1, h2⟩ ⟨h3, h4, h5, lifted_counts u, le⟩
    ⟨to_scheme ok u s.1, to_scheme ok u s.2, fun pre S probes L l l' =>
      to_scheme ok u (b Q C (lifted n 𝒜 h) α q d h M ⟨h1, h2⟩ ⟨h3, h4, h5, lifted_counts u, le⟩ pre S probes L l l')⟩
omit [Params] in
theorem lines : Lines :=
  have a := Block.Refused.secure_quantum; have b := Block.Refused.Forms.quantum_at_stock
  ⟨⟨@secure .small _ _ a.1.1 b.1.1, @secure .small _ _ a.1.2 b.1.2⟩, @secure .large _ _ a.2.1 b.2.1, @secure .large _ _ a.2.2 b.2.2⟩
theorem whole {κ κ' e : ℝ} {E} (H : Block.Quantum.Refused.InNumbers (2 ^ 60) κ e E) (hE : 128 ≤ E) (k0 : 0 ≤ κ) (hκ : 1.0012 * κ ≤ κ') : Whole κ' e := by
  intro Q Z C R n 𝒜 q d h M r m ok hZ hn hb z u r0 m0 hard B Y hY
  obtain ⟨s, s', -⟩ := H Q C (lifted n 𝒜 h) q d h M (show 238 * _ ≤ _ by omega) z (lifted_counts u)
  have ex := (Block.Quantum.small Q q d h M z).1
  obtain ⟨t, v⟩ := Sizes.terms m0 hard
  rw [Sizes.tail] at v
  have hid : 0 ≤ (K Q Z C R).hidingTerms (rules n) (admitted 𝒜.shadow) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  have fac := (Block.Joined.small.2 n hn 0 (Nat.zero_le _) 0 (by positivity)).1
  have fin {Y : ℝ} (y0 : 0 ≤ Y) (w : Block.Refused.forgery Q C (lifted n 𝒜 h).shadow ≤ κ * Y ^ e + 1.05 / 2 ^ E + Block.Quantum.added Q q d h M) :
      joined Q n 𝒜.shadow ≤ κ' * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.05 / 2 ^ 66 := by
    have a := to_scheme ok u (w.trans (add_le_add le_rfl ex))
    have b := Sizes.add_up r0 m0 (Real.rpow_nonneg y0 e) (Nat.cast_nonneg Z.n) (by exact_mod_cast hn) (by exact_mod_cast hZ) hκ t v
      (sum_le (f := joined Q n 𝒜.shadow - MoulinBlock.Engine.factor n * (0.19 / 2 ^ 71)) Block.Joined.small.2 hn hE hid
        (mul_nonneg k0 (Real.rpow_nonneg y0 e)) le_rfl (by unfold Joined.Refused.total at a; dsimp only at a; linarith))
    have c : MoulinBlock.Engine.factor n * (0.19 / 2 ^ 71) ≤ 0.01 / 2 ^ 66 := (mul_le_mul_of_nonneg_right fac (by positivity)).trans (by norm_num)
    linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl
  exacts [fin (MoulinTracked.Signer.positive _ _) s', fin (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity)) s]
omit [Params] in
theorem priced : Priced := have f := Block.Refused.Forms.quantum_in_numbers
  ⟨@whole .small _ _ _ _ f.1.1 (by norm_num) (by norm_num) (by norm_num), @whole .large _ _ _ _ f.2.1 le_rfl (by norm_num) (by norm_num)⟩
end Block.Plain.Quantum
