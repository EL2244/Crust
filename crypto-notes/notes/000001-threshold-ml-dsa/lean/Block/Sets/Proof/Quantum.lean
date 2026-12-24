import Block.Sets.Statement.Quantum
import Block.Sets.Proof.Composed
import MoulinUnaided.Proof.Quantum.Lift
/-! # The game and the reduction around a quantum adversary -/
noncomputable section
namespace Block.Sets.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle)
open MoulinUnaided (Light law_map)
open MoulinUnaided.Quantum (inside_alike)
open MoulinTracked.Signer (Loss lines18)
open Block.Quantum (searched added gains calls)
attribute [local instance] lines18
variable [U : Rules]

theorem game_run (Q C A) : (game Q C).run A () = (model Q).game C ((model Q).bearing.unanswered 4) A := by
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
  (cheapToCore Q).nest (Core.cheap Q)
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
theorem solves {β : Type} {last : BlockSigner.Last β} (l : ∀ C, BlockSigner.Light U.D U.R C last) : Solves last := fun Q C 𝒜 q d h M u => by
  obtain ⟨-, caps, sends, usual⟩ := (lifted Q C).2.2 𝒜 q d h M u
  have r := (l (signer Q)).1.2.2.2.2.2.2 _ q d (h + 462 * M) _ sends
  have a := (r.1 caps).1
  have e : calls h M = 64 * (48 * M + 2) + 1 * (h + 462 * M) := by unfold calls; omega
  refine ⟨(l (signer Q)).1.2.1, fun i => (a i).1, ⟨⟨u.1.1, fun i => (a i).2.1.2 ()⟩, fun i => e ▸ (a i).2.2.2⟩, fun i => (a i).2.2.1, fun enc c v => ?_⟩
  obtain ⟨G, _, _, enc', side, -, z⟩ := r.2 enc (fun y hy => by cases y <;> first | exact c (.oracle _) rfl | cases hy) (usual enc v)
  rw [one_mul q, one_mul d, ← e] at z
  exact ⟨G, _, _, enc', side, z⟩
omit U in
theorem programs : Programs :=
  fun {U} => have c := fun C => BlockSigner.Main.cheap U.D U.R C
  ⟨solves fun C => (c C).1, solves fun C => (c C).2.1, solves fun C => (c C).2.2.1, solves fun C => (c C).2.2.2.2⟩
theorem secure_of (on : Online) {N : ℕ} {l : Loss} (ideal : BlockSigner.Holds U.D N fun _ => l) : Secure N l := by
  intro Q C 𝒜 α q d h M fit hb ha a1 a2 counts room
  obtain ⟨f, t, m⟩ := (ideal .signing U.R (signer Q) α (fit.2 ▸ hb) ha a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)
  simp only [BlockSigner.Form.price, BlockSigner.Form.factor, one_mul, add_zero, BlockSigner.Form.game] at f t m
  have o := on Q C 𝒜.shadow fit
  rw [MoulinUnaided.Quantum.chance_alike _ (circuit_alike C counts)] at o
  have u : forgery Q C 𝒜.shadow ≤ (BlockSigner.game U.D U.R (signer Q) .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
    unfold added gains
    linarith
  exact ⟨u.trans (add_le_add t le_rfl), u.trans (add_le_add f le_rfl)⟩
omit U in
theorem maps_of (on : Online) : Maps := fun {U} => ⟨fun h =>
    have := BlockSigner.Main.four_maps.1 U.D (by revert h; cases U.D <;> simp)
    ⟨secure_of on this.1, secure_of on this.2⟩,
  fun h => ⟨secure_of on (h ▸ BlockSigner.Main.four_maps.2.1), secure_of on (h ▸ BlockSigner.Main.four_maps.2.2)⟩⟩
end Block.Sets.Quantum
