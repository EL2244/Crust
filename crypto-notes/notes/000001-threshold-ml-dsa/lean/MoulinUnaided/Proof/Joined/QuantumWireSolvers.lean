import MoulinUnaided.Proof.Joined.QuantumWire
/-! # The solvers on the engine and on real messages, as quantum programs -/
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_steps quantumMove_cases)
open MoulinUnaided.QuantumWire (sim_moves' board_reads board_facts signer_reads signer_steps carry carry_pointwise carry_run)
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle Instance Output State Table)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}

theorem weigh_right {G Z₀ Z₁ β : Type} {RG : G → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} {o : G → Bool} {k m : ℕ}
    {p : Prog (G ⊕ Z₁) (Two RG V₁) β} (h : Weigh o k p m) : Weigh o k (right (V₀ := V₀) p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q g ih => exact h
  | ask x g ih =>
    cases x with
    | inl y => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    | inr z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem right_map {G Z₀ Z₁ β γ : Type} {RG : G → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} (g : β → γ)
    (p : Prog (G ⊕ Z₁) (Two RG V₁) β) : right (V₀ := V₀) (g <$> p) = g <$> right p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)
theorem lowered_moves : (plain (lowered Q Z C R n)).Steps Move.isOracle (onBelow (!isOracle Q ·)) (fun _ => True) 1 :=
  plain_steps _ (a := (!isOracle Q ·)) (fun _ => rfl) (fun _ => trivial) (lowering_calls fun _ _ => Bool.toNat_le _) fun _ _ => trivial
theorem solves_of {ι G β T : Type} {RG : G → Type} [Nonempty β]
    (L : Layer (Joined.Quantum.Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) ι RG β) (data : L.σ → T) (fits : T → Prop)
    (read : T → (z : Oracle) → Prog (G ⊕ L.Z) (Two RG L.V) (Oracle.Answer z)) {Inv : L.σ → Prop} {w : ℕ}
    (hr : ∀ s z, L.host (.base (.inl (.oracle z))) s = (fun r => (some r, s)) <$> read (data s) z)
    (hw : ∀ t z k, Weigh (fun _ => true) k (read t z) (max k 1)) (st : L.Steps (isOracle Q) (Sum.elim (fun _ => true) fun _ => true) Inv w)
    (fit : ∀ s, Inv s → fits (data s)) (uni : Uniform (solver f n L).ν [Octets 64, Bits, Out, Mat, Weights])
    (small : Hop.Small (fun _ => true) RG) : Solves f n L data fits read (512 + 12 * w) := by
  have pL : L.Profile (isOracle Q) (fun _ => true) (max · 1) := fun x s hx => by
    obtain ⟨z, rfl⟩ := Joined.Quantum.oracle_of hx
    exact ⟨some <$> read (data s) z, (hr s z).trans (Functor.map_map some (·, s) (read (data s) z)).symm, fun k => weigh_map _ (hw _ z k)⟩
  have r₂ : ((plain (lowered Q Z C R n)).comp L).Reads Move.isOracle (fun _ => true) (fun s => data s.2)
      (fun u => onOracle Q Z C R n fun z => right (read u z)) (max · 1) := by
    refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩ <;> cases x <;> cases hx
    · rename_i z
      show (fun r => (r.1.1, r.1.2, r.2)) <$> (right (L.host (.base (.inl (.oracle z))) s.2) >>= fun r =>
        pure ((r.1.getD (Oracle.law z).support_nonempty.some, s.1), r.2)) = (·, s) <$> right (read (data s.2) z)
      rw [hr, right_map, bind_map_left, bind_pure_comp, Functor.map_map]
      rfl
    · exact weigh_right (hw _ _ k)
  have r := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sim_reads (τ := τ) (P := joined Q Z C R n) (Γ := suite f) (α := Forgery τ) 2)).2.1
    _ _ _ _ _ _ _ _ _ _ r₂
  have s₂ := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pL (lowered_quiet (n := n) fun _ => rfl) lowered_moves st
  have s := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r₂).1
    (sim_steps (τ := τ) (P := joined Q Z C R n) (Γ := suite f) (α := Forgery τ) 2) (sim_moves' 2) s₂
  rw [show 2 * rounds.N * max 1 (max 1 1) + (2 + 3 + 1) * (0 * max 1 (max 1 1) + (1 + 1) * w) = 512 + 12 * w by
    show 2 * 256 * 1 + _ = _; omega] at s
  have := Hop.reduces_layer _ _ _ _ _ _ _ _ _ (solver f n L) _ _ _ (fun t => fits t.2) _ [Octets 64, Bits, Out, Mat, Weights] _ _ (512 + 12 * w) 4 r s
    (fun u hu => fit _ hu.2.2) uni (Hop.small_of_kinds [Out, Mat, Weights, Option (suite f).Com] (by
      simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, nofun⟩) ?small) small (.inl le_rfl)
  · rwa [show (solver f n L).run = fun A => L.run (inEngine A) from funext fun A => by
      rw [solver, Hop.composes, Hop.composes, plain_run, lowered_run]; rfl] at this
  case small =>
    refine quantumMove_cases (fun y => ?_) fun _ _ _ _ => .tail _ (.tail _ (.tail _ (.head _)))
    rcases y with _ | _ | _
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]

/-! ## The engine's solvers -/
open Joined.Quantum in
theorem under_steps {ι β : Type} (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    ((drawn Q Z C R).under (rules n) pre post accept).Steps (isOracle Q) (fun _ => true) (fun s => Lean s.1.2) 39 := by
  refine ⟨fun j => ?_, fun x t hx ht => ?_, fun r s _ => ?_⟩
  · simp only [Engine.After.under, Hop.lower, Common.via_bind]
    refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) ?_ (Nat.zero_le _) fun b m _ => ?_)
    · refine calls_lower (via_calls (c := fun _ => false) (fun
        | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law)
    · obtain ⟨f, e, hf⟩ := hp b
      show Law.Spends _ (Prog.bind (Hop.lower ((ofCoins (post b)).serve _ _)) _) m _
      rw [e]
      erw [ofCoins_bind', serve_seq]
      simp only [Hop.lower, Common.via_bind]
      erw [Prog.bind_assoc]
      exact Law.spends_bind.2 (Law.spends_of_calls (serve_around (cnt_trapdoor fun _ _ => rfl) _) (Nat.zero_le _) fun π _ _ => hf _)
  · have := serve_around (cnt_mode (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
      (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
    simp only [Engine.After.under, Hop.lower, Common.via_map] at this ⊢
    exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)
  · refine Law.calls_mono (n := 5) (calls_lower (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_)))) (by omega)
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
open Joined.Quantum in
theorem under_solves {ι β : Type} (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Solves f n ((drawn Q Z C R).under (rules n) pre post accept) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 := by
  refine solves_of (w := 39) ((drawn Q Z C R).under (rules n) pre post accept) (Inv := fun s => Lean s.1.2) _ _ _ (fun s z => ?_) (fun _ _ _ => ⟨le_max_right .., fun _ => trivial⟩) ?_
    (fun _ _ => trivial) ⟨?flat, ?kinds⟩ ⟨0, fun x => x.elim⟩
  · simp only [Engine.After.under]; erw [answer_oracle]; rfl
  · convert under_steps (n := n) pre accept hp using 1
    exact funext fun | .inl _ => rfl | .inr _ => rfl
  case flat =>
    rintro ((_ | _) | z | _ | _ | _)
    case inr.inl => exact z.elim
    all_goals exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case kinds =>
    rintro ((_ | _) | z | _ | _ | _)
    exacts [.head _, .tail _ (.head _), z.elim, .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _))),
      .tail _ (.tail _ (.tail _ (.tail _ (.head _))))]

/-! ## The ideal signer's solvers -/
/-- The marks of moves that are no calls of an oracle, on the calls of the engine's steps. -/
def talks : Top (rest Q Z C R).face → Bool | .base y => Sum.elim (!Move.isOracle ·) (fun _ => true) y | _ => false
theorem loud {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {k} (h : Cnt talks p k) (w) :
    Law.Calls (!Move.isOracle ·) ((Joined.Quantum.calling Q Z C R p).serve (translator Q Z C R) w) k := by
  refine serve_calls (c := Sum.elim (!Move.isOracle ·) fun _ => true) (fun x w => ?_) (via_calls (fun
    | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h) w
  rcases x with x | ⟨_ | v, _ | _⟩
  · have : Law.Calls (!Move.isOracle ·) ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (!x.isOracle).toNat :=
      ⟨le_rfl, fun _ => trivial⟩
    cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
  · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translator]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
theorem code_moves : (plain (Joined.Quantum.code Q Z C R n)).Steps (isOracle Q) (onBelow (!Move.isOracle ·)) (fun _ => True) 1 :=
  plain_steps _ (a := (!Move.isOracle ·)) (fun _ => rfl) (fun _ => Law.calls_map.2 (Law.calls_mono (loud (cnt_crs.bind (m := 0) fun _ =>
      (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _) _) (Nat.zero_le _)))
    (fun x _ _ => Law.calls_map.2 (loud (.map _ (cnt_answer (e := talks) (n := 1) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ => rfl) _ _ _ _ _ _ x (fun _ _ => Bool.toNat_le _) _)) _)) fun _ _ => trivial
variable {β : Type} {last : Output → Instance → State × Table → IdealSigner.Code β}
theorem signs [Nonempty β] (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Signs f Q Z C R n last := by
  have r₂ := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (board_reads Q C)).2.1 _ _ _ _ _ _ _ _ _ _ (signer_reads last Q.signer)
  have s₂ := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (signer_reads last Q.signer)).1 (board_facts Q C).2.1 (board_facts Q C).2.2 (signer_steps last Q.signer h)
  have s₃ := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r₂).1
    (code_quiet (Z := Z) (C := C) (R := R) (n := n) fun _ => rfl) code_moves s₂
  refine ⟨fun B => ?_, solves_of (w := 13340) _ _ _ _ (fun s z => ?_) (fun t z k => weigh_right (weigh_right
    ((signer_reads last Q.signer).weigh t (.oracle z) k rfl))) s₃
    (fun u hu => hu.2.2.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hu.2.2.cap)) ⟨?flat, ?kinds⟩ (Hop.small_const Out)⟩
  · rw [toSigner, Hop.composes, Hop.composes, plain_run, ← Joined.Quantum.code_run, (board_facts Q C).1]
  · have e : (plain (Joined.Quantum.code Q Z C R n)).host (.base (.inl (.oracle z))) s.1 =
        .ask (.inl (.oracle z)) fun r => .ret (some r, s.1) := by
      simp only [plain, Joined.Quantum.code]; erw [Joined.Quantum.answer_oracle]; rfl
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((plain (Joined.Quantum.code Q Z C R n)).host (.base (.inl (.oracle z))) s.1).serve _ s.2 = _
    rw [e]
    show (fun r => (r.1.1, r.1.2, r.2)) <$> (right (((MoulinUnaided.QuantumWire.board Q C).comp (IdealSigner.reduction Q.signer last)).host (.oracle z) s.2)
      >>= fun r => pure ((some r.1, s.1), r.2)) = _
    rw [r₂.host s.2 (.oracle z) rfl, right_map, bind_map_left, bind_pure_comp, Functor.map_map]
    show _ <$> right (right (IdealSigner.reading (s.2.2.1, s.2.2.2.2) (.oracle z)) >>= pure) = _
    rw [bind_pure]
    rfl
  case flat =>
    rintro ((_ | _) | z | z | z | _ | _ | _)
    case inr.inl | inr.inr.inl | inr.inr.inr.inl => exact z.elim
    all_goals exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case kinds =>
    rintro ((_ | _) | z | z | z | _ | _ | _)
    exacts [.head _, .tail _ (.head _), z.elim, z.elim, z.elim, .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _))),
      .tail _ (.tail _ (.tail _ (.tail _ (.head _))))]
variable {pre S N} {F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig)}
theorem carries {w} (l : Signs f Q Z C R n last) (hF : ∀ D k, F D k = D k >>= fun b => F (fun _ => pure b) k)
    (hw : ∀ b k, (F (fun _ => pure b) k).Calls (fun _ => true) w) : Carries f Q Z C R n last pre S N F w := fun 𝒜 s q d h M u => by
  have r := ((l.2.2.2.2.2.2.2 𝒜 q d h M u.2.1).1 u.1).1
  have a (i) : _root_.Quantum.Same ((IdealSigner.reduction Q.signer last).run (caller 𝒜.shadow) i)
      (aside (solver f n (toSigner Q Z C R n last)).ν ((𝒜.through (solver f n (toSigner Q Z C R n last))).shadow i)) := by
    have := (r i).1
    beta_reduce at this
    rw [l.1] at this
    exact this
  have m : (𝒜.through (solver f n (toSigner Q Z C R n last))).Meets (fun _ => false)
      (Law.Plain (Sum.elim (fun _ => true) fun _ => true) · 2) q d 0 := ⟨u.1.1, fun i => (r i).2.1.2 ()⟩
  have live (i) : ((𝒜.through (solver f n (toSigner Q Z C R n last))).tree i).Live (Sum.elim (fun _ => true) fun _ => true) 𝒜.start
      (160592 * (M + 2) + 2 * h) := (r i).2.2.2
  generalize solver f n (toSigner Q Z C R n last) = L at a m live ⊢
  refine ⟨fun k => ?_, ⟨m.1, fun k => caps_after_none fun y => caps_serve _ (m.2 y.1)
    (fun f s v => plain_served carry_pointwise v s) _⟩, fun k => ?_⟩
  · have b : Alike ((carry pre S N F _).run (𝒜.through L).shadow k) (((𝒜.through L).inside (carry pre S N F _)).shadow k) := by
      refine (congrArg (Alike _) (shadow_after _ _ _)).mpr ?_
      exact Alike.bind_right _ fun y => shadow_serve _ (m.2 y.1) (fun f v => stays_plain carry_pointwise v) _ _
    refine Prog.Same.trans ?_ (.of_alike (Alike.fmap (Alike.serve_left b _ _) _))
    refine Prog.Same.trans ?_ (.of_eq (carry_run _ hF _ k).symm)
    refine Prog.Same.right _ fun rows => Prog.Same.via ?_ _
    exact (Prog.Same.of_eq (hF _ _)).trans ((Prog.Same.left (a _) _).trans (.of_eq (hF (fun i => aside L.ν ((𝒜.through L).shadow i)) _).symm))
  · rw [add_assoc]
    refine live_after (Law.spends_map.2 ((Law.calls_iff.1 (MoulinUnaided.Quantum.calls_up ?_)).imp fun _ _ _ =>
      (MoulinUnaided.Quantum.live_passed (by rintro (_ | _) <;> rfl) carry_pointwise (fun b k => ?_) (m.2 _) (live _)).mono (Nat.le_add_left ..)))
    · refine (Prog.Calls.each (a := 1) fun _ => ?_).mono (by omega)
      refine fun m => ⟨Nat.zero_le _, ?_⟩
      rintro (_ | s)
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · refine law_mono (Prog.Calls.via (k := 1) (fun y => ?_) (hw b k)).law (by omega)
      exact ⟨le_rfl, fun _ => trivial⟩
open Joined.Quantum in
theorem solving_solves {ι : Type} (i back) (pre : ι → _) :
    Solves f n ((drawn Q Z C R).solving (rules n) i back pre) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 :=
  under_solves pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybrid _ π i y.2 back⟩
theorem trapdoor_solves (r) : Solves f n ((drawn Q Z C R).forTrapdoor (rules n) r) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 :=
  under_solves _ _ fun _ => ⟨_, rfl, fun _ => Joined.Quantum.lean_real _⟩
attribute [local irreducible] Solves Signs
theorem solvers : Solvers := fun _ _ _ _ _ _ =>
  ⟨⟨trapdoor_solves, fun i back => ⟨solving_solves i back _, fun _ => solving_solves i back _, solving_solves i back _, solving_solves i back _⟩⟩,
    ⟨signs fun _ _ _ _ => trivial, signs fun _ _ _ _ => trivial, signs MoulinUnaided.QuantumWire.calls_verdict,
      signs MoulinUnaided.QuantumWire.calls_target⟩, fun pre S N L =>
    ⟨carries (signs fun _ _ _ _ => trivial) (fun D k => (bind_pure _).symm) fun _ _ => trivial,
      carries (signs fun _ _ _ _ => trivial) (fun _ _ => rfl) fun b k => Prog.Calls.sample_bind fun m => Prog.Calls.bind_le
        (Prog.Calls.sign (k := 1) (fun _ => Prog.Calls.call_one _) 55 L k.1 b m) (fun _ => Prog.Calls.pure _ 0) (by omega)⟩⟩
end MoulinUnaided.Joined.QuantumWire
