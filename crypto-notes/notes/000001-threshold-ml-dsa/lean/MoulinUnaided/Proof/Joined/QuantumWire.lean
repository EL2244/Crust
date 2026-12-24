import MoulinUnaided.Statement.JoinedQuantumWire
import MoulinUnaided.Proof.QuantumWire.Top
import MoulinUnaided.Proof.Joined.Quantum
import MoulinUnaided.Proof.Joined.Board
/-! # The bound on the engine and on real messages, against quantum adversaries -/
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_moves root extra)
open MoulinUnaided.QuantumWire (added searched gains moves sim_quiet board_reads board_own board_facts small_gains)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor

/-! ## Code as a layer -/
section
variable {I X α J G β γ : Type} {RX : X → Type} {RG : G → Type} (c : Code I RX α J RG β)
theorem plain_run (A) : (plain c).run A = c.run A := funext fun j => Joined.Quantum.run_plain (σ := Unit) c _ A j
theorem calls_up {a : G → Bool} {m : G ⊕ Empty → Bool} (e : ∀ y, m (.inl y) = a y) {p : Prog G RG γ} {k} (h : Law.Calls a p k) :
    Law.Calls m (p.via fun y => call (R := Two RG Nothing) (.inl y)) k :=
  via_calls (c := a) (c' := m) (h := fun y => call (R := Two RG Nothing) (.inl y))
    (fun y => show (m (.inl y)).toNat ≤ _ ∧ _ from ⟨(e y).symm ▸ le_rfl, fun _ => trivial⟩) h
theorem plain_steps {o : X → Bool} {a : G → Bool} {m : G ⊕ Empty → Bool} (e : ∀ y, m (.inl y) = a y) {w}
    (h₁ : ∀ i, Law.Calls a (c.first i) w) (h₂ : ∀ x s, ¬ o x → Law.Calls a (c.host x s) w) (h₃ : ∀ r s, Law.Calls a (c.last r s) w) :
    (plain c).Steps o m (fun _ => True) w :=
  ⟨fun i => spends_of (calls_up e (h₁ i)) (Hop.leaves_true _), fun x s hx _ => spends_of (calls_up e (h₂ x s hx)) (Hop.leaves_true _),
    fun r s _ => calls_up e (h₃ r s)⟩
end
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Forger f Q Z C R n} {s q d h M : ℕ}

theorem lowered_run (B) : (lowered Q Z C R n).run B = lower B := funext fun i => by
  have e := serve_abs (fun w : Book Q Z C R n => (i.2, w)) (h := lowering Q Z C R n i.2) (h' := (lowered Q Z C R n).host)
    (fun _ _ => rfl) (B ((), fun j => (i.1.2 j).map (·, ∅))) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
  refine (congrArg (· >>= fun r => pure r.1) e).symm.trans ?_
  simp only [bind_pure_comp]
  exact Functor.map_map _ _ _
theorem lowered_profile : (plain (lowered Q Z C R n)).Profile Move.isOracle (isOracle Q) id := fun x u hx => by
  cases x <;> cases hx
  exact ⟨.ask (.inl (.base (.inl (.oracle _)))) fun r => .ret (r.getD (Oracle.law _).support_nonempty.some), rfl,
    fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem lowering_calls {c : Engine.Move (rest Q Z C R).face → Bool} {k} (h : ∀ y, ¬ isOracle Q y → (c y).toNat ≤ k) (x u)
    (hx : ¬ x.isOracle) : Law.Calls c ((lowered Q Z C R n).host x u) k := by
  refine Law.calls_map.2 ?_
  rcases x with z | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact absurd rfl hx
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with e
      exacts [trivial, ⟨h _ (by cases y <;> first | exact absurd rfl e | exact nofun), fun _ => trivial⟩]
    · trivial
  · exact ⟨h _ nofun, fun _ => trivial⟩
theorem lowered_quiet {m : _ ⊕ Empty → Bool} (e : ∀ y, m (.inl y) = isOracle Q y) :
    (plain (lowered Q Z C R n)).Steps Move.isOracle m (fun _ => True) 0 :=
  plain_steps _ e (fun _ => trivial) (lowering_calls fun y h => by simp [h]) fun _ _ => trivial
theorem code_profile : (plain (Joined.Quantum.code Q Z C R n)).Profile (isOracle Q) Move.isOracle id := fun x u hx => by
  obtain ⟨z, rfl⟩ := Joined.Quantum.oracle_of hx
  exact ⟨.ask (.inl (.oracle z)) fun r => .ret (some r), by simp only [plain, Joined.Quantum.code]; erw [Joined.Quantum.answer_oracle]; rfl,
    fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem code_quiet {m : _ ⊕ Empty → Bool} (e : ∀ y, m (.inl y) = Move.isOracle y) :
    (plain (Joined.Quantum.code Q Z C R n)).Steps (isOracle Q) m (fun _ => True) 0 :=
  plain_steps _ e (fun _ => Law.calls_map.2 (Joined.Quantum.quiet (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => .pure _) _))
    (fun x _ hx => Law.calls_map.2 (Joined.Quantum.quiet (.map _ (cnt_answer (e := Joined.Quantum.asks) (fun _ _ => rfl) Joined.Quantum.asks_box
      (fun _ _ => rfl) _ _ _ _ _ _ x (Joined.Quantum.asks_base hx) _)) _)) fun _ _ => trivial

theorem onWire_of (real : Channels.Quantum.Realizes) (hB : OnBoard) : OnWire := fun f Q Z C R n 𝒜 s q d h M u => by
  have := (Channels.Quantum.forgeries_of real τ _ _ rounds (joined Q Z C R n) (suite f) (board Q Z C R n) Oracle.law C 4 s q d h 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)).2.1 𝒜 u.1
    ⟨fun w => (u.2.2 w).of_le fun x => by cases x <;> exact id, acts_joined⟩
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f 𝒜.shadow) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Near at this
  unfold Reaches Near
  refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (hB Q Z C R n _) le_rfl)) le_rfl))
  unfold wireForgery solved toHash Channels.Quantum.solved
  unfold leftOpen at r ⊢
  exact sub_le_sub (by convert le_rfl) (add_le_add (by convert le_rfl) (by convert r))
theorem Reaches.mono {x y : ℝ} (u : Reaches 𝒜 s q d h x) (l : x ≤ y) : Reaches 𝒜 s q d h y :=
  le_trans u (add_le_add (Real.sqrt_le_sqrt (add_le_add l le_rfl)) le_rfl)

/-- The gains and the count of messages pass to the caller of the ideal signer. -/
theorem passed (u : Counts 𝒜 s q d h M) : (gains q d h M).Bounds IdealSigner.Call.isOracle (caller 𝒜.shadow) ∧
    Sends IdealSigner.Call.isOracle (caller 𝒜.shadow) (96 * moves M) := by
  have p₁ := Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (sim_reads (τ := τ) (P := joined Q Z C R n) (Γ := suite f) (α := Forgery τ) 2)).1
  have s₁ : Sends Move.isOracle (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) (moves M) :=
    p₁.2.1 _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ u.2.1).1 _ _ (sim_moves 2))
  have s₂ : Sends (isOracle Q) (inEngine 𝒜.shadow) (moves M) :=
    lower_calls (d := (!Move.isOracle ·)) (fun _ => rfl) (fun y x h h' => by simp [h, h']) s₁
  have s₃ : Sends Move.isOracle (reduce Q n (inEngine 𝒜.shadow)) (moves M) :=
    reduce_calls (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun x => by cases x <;> rfl)
      (fun x _ h => by rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) s₂ n
  have b₁ := p₁.1 ⟨.init fun _ => False⟩ _ _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ u.2.1).1 _ _ (sim_quiet 2))
    ((Hop.meets _ _ _ _ _).2 𝒜 q d h u.1)
  have b₂ := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (lowered_profile (Q := Q) (Z := Z) (C := C) (R := R) (n := n))).1
    ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨(), []⟩, fun _ => ∅⟩ _ _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ s₁).1 _ _ (lowered_quiet fun _ => rfl)) b₁
  rw [plain_run, lowered_run] at b₂
  obtain ⟨π⟩ : Nonempty (Engine.Trapdoor (Z.setup C R)) := inferInstance
  have b₃ := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (code_profile (Q := Q) (Z := Z) (C := C) (R := R) (n := n))).1
    ⟨((⟨0, 0, 0, 0, 0, 0, 0⟩, π), ⟨[], [], [], []⟩), fun _ _ => False, [], .empty⟩ _ _ _
    ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ s₂).1 _ _ (code_quiet fun _ => rfl)) b₂
  rw [plain_run, ← Joined.Quantum.code_run] at b₃
  have b₄ := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (board_reads Q C)).1).1
    ⟨(⟨⟨(), []⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)⟩ _ _ _
    ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ s₃).1 _ _ (board_own Q C)) b₃
  rw [(board_facts Q C).1] at b₄
  refine ⟨?_, MoulinUnaided.Quantum.code_sends C s₃⟩
  have e : gains q d h M = ((((Gains.quantum q d h).under (max · 2) (0 * (M + 2))).under id (0 * (moves M + 2))).under id
      (0 * (moves M + 2))).under id (462 * (moves M + 2)) := by
    simp only [gains, Gains.under, id, zero_mul, mul_zero, add_zero]
  exact e ▸ b₄
attribute [local irreducible] caller
theorem signer {α} (r : IdealSigner.Range Q.signer α) (u : Counts 𝒜 s q d h M) (cap : q + h + M ≤ 2 ^ 256) :
    IdealSigner.Secure Q.signer (caller 𝒜.shadow) α (gains q d h M) (96 * moves M) :=
  IdealSigner.secure _ r _ _ _ (passed u).1 (passed u).2 (small_gains cap r.1) (sq_nonneg _)
theorem to_mu (on : ToSigner) {α} (u : Inside 𝒜 α s q d h M) {x : ℝ} (l : (IdealSigner.game Q.signer .mu).chance (caller 𝒜.shadow) ≤ x) :
    forgery Q n (inEngine 𝒜.shadow) ≤ total Q n (inEngine 𝒜.shadow) (x + added Q q d h M) := by
  have m := (signer u.2.2.1 u.2.2.2.1 u.2.2.2.2).2.2
  refine (on Q Z C R n _ u.1 u.2.1).trans (total_mono ?_)
  rw [show reduction Q C (reduce Q n (inEngine 𝒜.shadow)) = caller 𝒜.shadow by unfold caller; rfl]
  unfold added
  linarith

theorem secure_of (on : ToSigner) (wire : OnWire) : Secure := fun f Q Z C R n 𝒜 α s q d h M u => by
  have w := wire f Q Z C R n 𝒜 s q d h M u.2.2.2.1
  obtain ⟨a, b, -⟩ := signer u.2.2.1 u.2.2.2.1 u.2.2.2.2
  exact ⟨w.mono (to_mu on u b), w.mono (to_mu on u a)⟩
theorem atStock_of (on : ToSigner) (wire : OnWire) : AtStock := fun f Q Z C R n 𝒜 α s q d h M pre S N L u l l' => by
  obtain ⟨hv, hs⟩ := passed u.2.2.2.1
  refine (wire f Q Z C R n 𝒜 s q d h M u.2.2.2.1).mono (to_mu on u ?_)
  refine IdealSigner.bound_of _ u.2.2.1 _ _ _ hv hs (small_gains u.2.2.2.2 u.2.2.1.1) ((IdealSigner.to_forgery _ _ _ _ hv hs).trans ?_)
  rw [max_eq_right (show 0 ≤ (gains q d h M).search 1 _ _ from sq_nonneg _)]
  exact (add_le_add (IdealSigner.toStock_holds _ _ pre S N L l l') le_rfl).trans (le_add_of_nonneg_right (by positivity))
theorem chance_range {I X α : Type} {RX : X → Type} (G : Game I RX α) (A) : 0 ≤ G.chance A ∧ G.chance A ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩
theorem linear_of (wire : OnWire) (u : Counts 𝒜 s q d h M) (hn : s ≤ 2 ^ 128) (hd : d ≤ q) (hq : q + h ≤ 2 ^ 140) :
    wireForgery f 𝒜.shadow - solved 𝒜.shadow ≤ forgery Q n (inEngine 𝒜.shadow) + 1 / 2 ^ 87 := by
  have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  exact Channels.Quantum.linear_holds τ rounds (suite f) s q d h 2 _ _ (card 32) (card 64) (card 64)
    le_rfl (by norm_num) hn hd hq (chance_range _ _).1 (chance_range _ _).2 (wire f Q Z C R n 𝒜 s q d h M u)
set_option exponentiation.threshold 6000 in
theorem signer_figure (z : MoulinUnaided.Quantum.Sized Q q d h M) (u : Counts 𝒜 s q d h M) : let D := caller 𝒜.shadow
    (IdealSigner.game Q.signer .mu).chance D ≤ 1.02 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 137 ∧
    (IdealSigner.game Q.signer .mu).chance D ≤ 1.02 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 137 := by
  have sz := (MoulinUnaided.QuantumWire.sizes z).2
  obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
  have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
  obtain ⟨x, y, -⟩ := signer range u (by omega)
  have one := (chance_range (IdealSigner.game Q.signer .mu) (caller 𝒜.shadow)).2
  have f0 : 0 ≤ IdealSigner.toForgery Q.signer (caller 𝒜.shadow) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have s0 : 0 ≤ searched q d h M := sq_nonneg _
  exact ⟨IdealSigner.bound_figure (Z := IdealSigner.toForgery Q.signer (caller 𝒜.shadow) + 1 / 2 ^ 148) hr range.1 one
    (add_nonneg (add_nonneg f0 s0) (by positivity)) (by
      have : (1 / 2 ^ 227 + 1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
      change _ + searched q d h M + _ ≤ _
      linarith) x, IdealSigner.bound_figure hr range.1 one (IdealSigner.positive _ _) le_rfl y⟩
theorem shift {x a : ℝ} (l : a + 1 / 2 ^ 87 + 1 / 2 ^ 137 ≤ 1 / 2 ^ 71) : x + 1 / 2 ^ 137 + a ≤ x + 1 / 2 ^ 71 := by
  have : (0 : ℝ) ≤ 1 / 2 ^ 87 := by positivity
  linarith
theorem figure_of (on : ToSigner) (wire : OnWire) : Figure := fun f Q Z C R n 𝒜 s q d h M ok z hn u => by
  have a := MoulinUnaided.QuantumWire.added_le z
  obtain ⟨x, y⟩ := signer_figure z u
  obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
  have inside : Inside 𝒜 4096 s q d h M :=
    ⟨ok, h1, ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩, u, by omega⟩
  have lin := linear_of wire u hn hd hq
  exact ⟨lin.trans (add_le_add ((to_mu on inside x).trans (total_mono (shift a))) le_rfl),
    lin.trans (add_le_add ((to_mu on inside y).trans (total_mono (shift a))) le_rfl)⟩
end MoulinUnaided.Joined.QuantumWire
