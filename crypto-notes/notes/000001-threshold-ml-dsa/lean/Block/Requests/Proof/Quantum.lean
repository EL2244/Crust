import Block.Requests.Statement.Quantum
import Block.Requests.Proof.Top
import Block.Proof.Quantum.Top
/-! # The reduction to single attempts around a quantum adversary -/
noncomputable section
namespace Block.Requests
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting Block.Quantum
open MoulinUnaided.Quantum (chance_alike inside_alike)
open MoulinUnaided (law_map)
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Loss Holds lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem game_run (Q C A) : (game Q C).run A () = (model' Q).game C ((model' Q).bearing.unanswered 4) A := by
  simp only [Code.run, game, Model.game, Model.play, bind_map_left]
  exact (Law.bind_assoc ..).symm
omit kit in
theorem played : Played := fun Q C 𝒜 q d h T u => by
  have pw : Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host := fun x s hx => by
    cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
  have run : forgery' Q C 𝒜.shadow = (Env.random Oracle.law).Pr ((game Q C).run 𝒜.shadow ()) := by rw [game_run]; rfl
  have meets : (𝒜.inside (game Q C)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((game Q C).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (game Q C)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ pw u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
section
variable {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} (f : Forgery τ) {q d h M : ℕ} (c : 𝒜.Caps Move.isOracle 1 q d h) (u : Sends Move.isOracle 𝒜.shadow M)
include u
theorem within {ok ok'} (v : 𝒜.Meets Move.isOracle ok q d h) (plain : ∀ f, ok f → Law.Plain Move.isOracle f 1)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve (code Q C).host s)) : (𝒜.inside (code Q C)).Within Move.isOracle ok' q d (h + M) := by
  have := (served_plain 𝒜 (code Q C) (n₁ := 0) (n₃ := 0) (cheap Q).pointwise v plain hok (fun _ => (cheap Q).own (u _) _) fun _ _ => trivial).1
  rwa [show 0 + 1 * M + 0 + 1 * h = h + M by omega] at this
include c
theorem within_plain : (𝒜.inside (code Q C)).Within Move.isOracle (Law.Plain Move.isOracle · 1) q d (h + M) :=
  within C u c (fun _ v => v) fun _ s v => plain_served (cheap Q).pointwise v s
theorem like (i) : Alike (unlist C 𝒜.shadow i) ((unlisted Q C 𝒜 f h M).shadow i) :=
  have w := within_plain C c u
  (inside_alike 𝒜 (code Q C) (cheap Q).pointwise c i).trans (Log.cutOff _ _ _ _ _ _ _ _ _ _ _ q d 0 (w.2 i) (w.1.2 i)).1.symm
end
omit kit in
theorem unlisted_counts : Unlisted := fun Q C 𝒜 f q d h M c u => by
  refine ⟨⟨(trims _ _ _ _ _ _ _ _ _ _ _ (within_plain C c u)).1, fun i => ((like C f c u i).calls_iff _).1 (law_map _ ((cheap Q).sends (u _) _))⟩,
    fun enc v => (trims _ _ _ _ _ _ _ _ _ _ _ (within C u v (fun _ e => e.plain) ?_)).1⟩
  rintro _ s ⟨x, hx, rfl⟩
  cases x <;> cases hx
  exact ⟨.oracle _, rfl, rfl⟩
omit kit in
theorem covers : Covers := fun Q A h M c => by
  let 𝒜 : Forger Q := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_pure (m := Prog _ _) _)
  exact ⟨𝒜, e, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩, e ▸ id⟩
theorem quantumSecure {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) : QuantumSecure N l := by
  intro Q C 𝒜 f α q d h M M' r h1 a1 a2 c u cap B
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  obtain ⟨a, b, m⟩ := (ideal Q.signer α r a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)
  have o := (toCore_holds Q C 𝒜.shadow h1).trans (Core.simulated Q _)
  rw [show Core.simulator Q (toCore Q C (unlist C 𝒜.shadow)) = reduction Q C (unlist C 𝒜.shadow) from rfl,
    chance_alike (B := B) _ fun i => .trans (by
      rw [code_run, code_run]; exact Alike.bind_left (Alike.serve_left (like C f c u _) _ _) _) (circuit_alike C counts i)] at o
  have mu : forgery' Q C 𝒜.shadow ≤ (MoulinTracked.Signer.game Q.signer .mu).chance B + added Q q d (h + M) M' := by
    unfold added gains; linarith
  exact ⟨mu.trans (add_le_add b le_rfl), mu.trans (add_le_add a le_rfl)⟩
omit kit
theorem quantumLines : QuantumLines :=
  ⟨⟨@quantumSecure lines18 _ _ MoulinTracked.Signer.Main.lines18.1, @quantumSecure lines18 _ _ MoulinTracked.Signer.Main.lines18.2⟩,
    @quantumSecure wide18 _ _ wideSigner.1, @quantumSecure wide18 _ _ wideSigner.2⟩
theorem quantumSmall : QuantumSmall := fun Q q d h M a b c e f g i => Quantum.small Q q d _ _ ⟨a, b, c, e, .inl ⟨f, by omega, by omega⟩⟩
end Block.Requests
