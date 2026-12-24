import Block.Sets.Late.Proof.Composed
import Block.Sets.Proof.Quantum
import Block.Proof.Quantum.Top
/-! # The bounds with late approval, the figures, and calls in superposition -/
noncomputable section
namespace Block.Sets.Late
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle)
open MoulinUnaided (Light law_map)
open MoulinUnaided.Quantum (inside_alike)
open MoulinTracked.Signer (Loss bound lines18)
open BlockSigner (Form Holds toLattices toForgery)
open Block.Quantum (searched added gains)
set_option exponentiation.threshold 6000
attribute [local instance] lines18
variable [U : Rules]

theorem rows_of {S : ℕ → Loss → Prop} (h : ∀ {N l}, (Holds U.D N fun _ => l) → S N l) : Rows S := ⟨fun d =>
    have := BlockSigner.Main.four_maps.1 U.D (by revert d; cases U.D <;> simp)
    ⟨h this.1, h this.2⟩, fun d => ⟨h (d ▸ BlockSigner.Main.four_maps.2.1), h (d ▸ BlockSigner.Main.four_maps.2.2)⟩⟩
theorem secure_of {N : ℕ} {l : Loss} (H : Holds U.D N fun _ => l) : Secure N l := by
  intro Q C A α n M fit hb ha a1 a2 calls sends cap
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, k, m⟩ := (H .late U.R (signer Q) α (fit.2 ▸ hb) ha a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := online_holds Q C A fit
  have r (x y z : ℝ) : x + y + z = x + (y + z) := add_assoc ..
  exact ⟨o.trans ((add_le_add (m.trans (add_le_add k le_rfl)) le_rfl).trans_eq (r ..)),
    o.trans ((add_le_add (m.trans (add_le_add f le_rfl)) le_rfl).trans_eq (r ..))⟩
omit U in
theorem maps : Maps := fun {_} => rows_of secure_of
theorem numbers {a E r : ℕ} {c k k' p w e s : ℝ} {C B} (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131) (hk : 1.0175 * (1.0001 * c) ≤ k)
    (hk' : Form.late.factor U.D * k ≤ k') (p0 : 0 ≤ p) (p1 : p ≤ 1) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) (hr : r ≤ 2 ^ 22)
    (one : w - e ≤ 1) (u0 : 0 ≤ s) (u : s ≤ 1 / 2 ^ 199)
    (x : w ≤ bound ⟨a, c, 1 / 2 ^ E⟩ r 4096 (Form.late.price U.D (toLattices .late U.D U.R C B)) + e)
    (y : w ≤ bound ⟨a, c, 1 / 2 ^ E⟩ r 4096 (Form.late.price U.D (toForgery .late U.D U.R C B + s)) + e) :
    ∀ Y ∈ [toLattices .late U.D U.R C B, toForgery .late U.D U.R C B], 0 ≤ Y + 1 / 2 ^ 198 ∧ w ≤ k' * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + e := by
  have t : (1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 199 ∧ (1 / 2 ^ 198 : ℝ) = 1 / 2 ^ 199 + 1 / 2 ^ 199 ∧ (0 : ℝ) ≤ 1 / 2 ^ 4000 := by norm_num
  have fin {Y Y' : ℝ} (y0 : 0 ≤ Y' + 1 / 2 ^ 4000) (hZ : Y' + 1 / 2 ^ 199 ≤ Y + 1 / 2 ^ 198)
      (h : w ≤ bound ⟨a, c, 1 / 2 ^ E⟩ r 4096 (Form.late.price U.D Y') + e) :
      0 ≤ Y + 1 / 2 ^ 198 ∧ w ≤ k' * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + e := by
    have z : 0 ≤ Y + 1 / 2 ^ 198 := (y0.trans (add_le_add le_rfl t.1)).trans hZ
    exact ⟨z, sub_le_iff_le_add.1 ((BlockSigner.priced hr a1 c1 hE hk p0 p1 hp one y0 (add_le_add hZ le_rfl) (sub_le_iff_le_add.2 h)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hk' (Real.rpow_nonneg z _)) le_rfl))⟩
  have f0 : 0 ≤ toForgery .late U.D U.R C B := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fin (BlockSigner.positive ..) (add_le_add le_rfl (by norm_num)) x, fin (add_nonneg (add_nonneg f0 u0) t.2.2) ?_ y⟩
  rw [t.2.1, ← add_assoc]; exact add_le_add (add_le_add le_rfl u) le_rfl
theorem forgery_le (Q C A) : forgery Q C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
/-- A claim at the maps gives its figure. -/
def Gives (S : ℕ → Loss → Prop) (T : ℕ → ℝ → ℝ → ℕ → Prop) : Prop := ∀ {N a E : ℕ} {c k k' p : ℝ}, S N ⟨a, c, 1 / 2 ^ E⟩ → 1 ≤ a → 1 ≤ c → E ≤ 131 →
  1.0175 * (1.0001 * c) ≤ k → Form.late.factor U.D * k ≤ k' → 0 ≤ p → p ≤ 1 → p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096) → T N k' p E
theorem figures_of {S T} (h : Gives S T) (m : Rows S) : Figures T := by
  refine ⟨fun d => ⟨h (k := 1.06) (m.1 ?_).1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, h (k := 1.24) (m.1 ?_).2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    fun d => ⟨h (k := 1.06) (m.1 ?_).1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, h (k := 1.24) (m.1 ?_).2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    fun d => ⟨h (k := 1.09) (m.2 d).1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, h (k := 1.37) (m.2 d).2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩⟩
  all_goals first | (rw [d]; decide) | norm_num [d, Form.factor, BlockSigner.KeySet.most]
theorem inNumbers : Gives Secure InNumbers := by
  intro N a E c k k' p H a1 c1 hE hk hk' p0 p1 hp Q C A n M fit hr hb ha calls sends le
  obtain ⟨x, y⟩ := H Q C A 4096 n M fit hb ha (by norm_num) (by norm_num) calls sends (by omega)
  obtain ⟨h0, h1⟩ := hashed_le le
  have e0 : 0 ≤ Q.extra n M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  exact numbers a1 c1 hE hk hk' p0 p1 hp hr ((sub_le_self _ e0).trans (forgery_le ..)) (div_nonneg (by linarith) (by positivity))
    ((div_le_div_of_nonneg_right h1 (by positivity)).trans (by norm_num)) x y
omit U in
theorem figure : Figure := fun {_} => figures_of inNumbers maps

/-! ## Calls in superposition -/
theorem game_run (Q C A) : (game Q C).run A () = (model Q).game C ((model Q).bearing.unreleased 4) A := by
  simp only [Code.run, game, Model.game, Model.play, bind_map_left]
  exact (Law.bind_assoc ..).symm
theorem game_pointwise (Q C) : Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host := fun x s hx => by
  cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
omit U in
theorem played : Played := fun Q C => by
  have run (A) : forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ()) := by rw [game_run]; rfl
  refine ⟨run, game_pointwise Q C, tabled_random _ _, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (game Q C)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served (game_pointwise Q C) v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((game Q C).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (game Q C)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ (game_pointwise Q C) u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]

theorem code_run (Q C A) : reduction Q C A = (code Q C).run A := funext fun _ => by
  simp only [reduction, Core.simulator, toCore, Model.play, pure_bind, serve_via, Common.serve_map, Code.run, code, Functor.map_map, coreHost]
  rw [serve_serve_pair]
  simp only [Functor.map_map, bind_pure_comp]
theorem code_light (Q C) : Light Move.isOracle BlockSigner.Call.isOracle (code Q C).host 462 48 :=
  (late_light Q).nest (Core.cheap Q)
variable {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ}
theorem within (u : Counts Q 𝒜 q d h M) {ok ok'} (v : 𝒜.Meets Move.isOracle ok q d h) (plain : ∀ f, ok f → Law.Plain Move.isOracle f 1)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve (code Q C).host s)) :
    (𝒜.inside (code Q C)).Within BlockSigner.Call.isOracle ok' q d (h + 462 * M) := by
  have := (served_plain 𝒜 (code Q C) (n₁ := 0) (n₃ := 0) (code_light Q C).pointwise v plain hok
    (fun _ => (code_light Q C).own (u.2 _) _) fun _ _ => trivial).1
  rwa [show 0 + 462 * M + 0 + 1 * h = h + 462 * M by omega] at this
theorem within_plain (u : Counts Q 𝒜 q d h M) :
    (𝒜.inside (code Q C)).Within BlockSigner.Call.isOracle (Law.Plain BlockSigner.Call.isOracle · 1) q d (h + 462 * M) :=
  within C u u.1 (fun _ v => v) fun _ s v => plain_served (code_light Q C).pointwise v s
theorem circuit_alike (u : Counts Q 𝒜 q d h M) (i) : Alike (reduction Q C 𝒜.shadow i) ((circuit Q C 𝒜 h M).shadow i) := by
  have w := within_plain C u
  rw [code_run]
  exact (inside_alike 𝒜 _ (code_light Q C).pointwise u.1 i).trans
    (Log.cutOff _ _ _ _ _ _ _ _ _ _ _ q d 0 (w.2 i) (w.1.2 i)).1.symm
theorem circuit_caps (u : Counts Q 𝒜 q d h M) : (circuit Q C 𝒜 h M).Caps BlockSigner.Call.isOracle 1 q d (h + 462 * M) :=
  (trims _ _ _ _ _ _ _ _ _ _ _ (within_plain C u)).1
theorem code_sends {A : Adversary (scheme Q) (Forgery τ)} (u : Sends Move.isOracle A M) :
    Sends BlockSigner.Call.isOracle (reduction Q C A) (48 * M) := fun i => by
  rw [code_run]
  exact law_map (fun r : Forgery τ × (code Q C).σ => (⟨some (r.1.msg, r.1.sig), r.2.2.2.guesses⟩ : IdealSigner.Output))
    ((code_light Q C).sends (u _) _)
theorem circuit_sends (u : Counts Q 𝒜 q d h M) : Sends BlockSigner.Call.isOracle (circuit Q C 𝒜 h M).shadow (48 * M) :=
  fun i => ((circuit_alike C u i).calls_iff _).1 (code_sends C u.2 i)
omit U in
theorem lifted : Lifted := fun Q C => ⟨code_run Q C, code_light Q C, fun 𝒜 q d h M u =>
  ⟨same_of_alike (circuit_alike C u ()), circuit_caps C u, circuit_sends C u, fun enc v => by
    refine (trims _ _ _ _ _ _ _ _ _ _ _ (within C u v (fun _ e => e.plain) ?_)).1
    rintro _ s ⟨x, hx, rfl⟩
    cases x <;> cases hx
    exact ⟨.oracle _, rfl, rfl⟩⟩⟩
theorem quantum_of {N : ℕ} {l : Loss} (ideal : Holds U.D N fun _ => l) : QuantumSecure N l := by
  intro Q C 𝒜 α q d h M fit hb ha a1 a2 counts room
  obtain ⟨f, t, m⟩ := (ideal .late U.R (signer Q) α (fit.2 ▸ hb) ha a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)
  have o := online_holds Q C 𝒜.shadow fit
  rw [MoulinUnaided.Quantum.chance_alike _ (circuit_alike C counts)] at o
  have u : forgery Q C 𝒜.shadow ≤ (BlockSigner.lateGame U.D U.R (signer Q) .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M :=
    o.trans ((add_le_add m le_rfl).trans_eq (add_assoc ..))
  exact ⟨u.trans (add_le_add t le_rfl), u.trans (add_le_add f le_rfl)⟩
omit U in
theorem quantumMaps : QuantumMaps := fun {_} => rows_of quantum_of
theorem quantumInNumbers : Gives QuantumSecure QuantumInNumbers := by
  intro N a E c k k' p H a1 c1 hE hk hk' p0 p1 hp Q C 𝒜 q d h M fit hb z u
  have s := (Block.Quantum.sizes z).2
  obtain ⟨-, hr, -, ha, z⟩ := z
  obtain ⟨x, y⟩ := H Q C 𝒜 4096 q d h M fit hb ha (by norm_num) (by norm_num) u (by omega)
  have e0 : 0 ≤ added Q q d h M := add_nonneg (by simp only [gains, Gains.quantum]; positivity) (by unfold Caps.checks; positivity)
  exact numbers a1 c1 hE hk hk' p0 p1 hp hr ((sub_le_self _ e0).trans (forgery_le ..)) (sq_nonneg _) (s.trans (by norm_num)) x y
omit U in
theorem quantumFigure : QuantumFigure := fun {_} => figures_of quantumInNumbers quantumMaps
omit U in
theorem covers : Covers := fun Q A h M c s => by
  let 𝒜 : Forger Q := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
  exact ⟨𝒜, e, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩, e ▸ s⟩
theorem solves {β : Type} {last : BlockSigner.Last β} (l : ∀ C, BlockSigner.Light U.D U.R C last) : Solves last := fun Q C 𝒜 q d h M u => by
  obtain ⟨-, caps, sends, usual⟩ := (lifted Q C).2.2 𝒜 q d h M u
  have r := (l (signer Q)).2.2.2.2.2.2.2 _ q d (h + 462 * M) _ sends
  have a := (r.1 caps).1
  have e : Block.Quantum.calls h M = 64 * (48 * M + 2) + 1 * (h + 462 * M) := by unfold Block.Quantum.calls; omega
  refine ⟨(l (signer Q)).2.2.1, fun i => (a i).1, ⟨⟨u.1.1, fun i => (a i).2.1.2 ()⟩, fun i => e ▸ (a i).2.2.2⟩, fun i => (a i).2.2.1, fun enc c v => ?_⟩
  obtain ⟨G, _, _, enc', side, -, z⟩ := r.2 enc (fun y hy => by cases y <;> first | exact c (.oracle _) rfl | cases hy) (usual enc v)
  rw [one_mul q, one_mul d, ← e] at z
  exact ⟨G, _, _, enc', side, z⟩
omit U in
theorem programs : Programs := fun {U} =>
  have c := fun C => BlockSigner.Main.cheap U.D U.R C
  ⟨solves fun C => (c C).1, solves fun C => (c C).2.1, solves fun C => (c C).2.2.2.1, solves fun C => (c C).2.2.2.2⟩
end Block.Sets.Late
