import MoulinUnaided.Statement.ListsQuantum
import MoulinUnaided.Proof.Lists.Top
import MoulinUnaided.Proof.Quantum.Top
/-! # The reduction to single attempts around a quantum adversary -/
noncomputable section
namespace MoulinUnaided.Lists
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open IdealSigner (Oracle)

theorem game_run (Q C A) : (game Q C).run A () = (model' Q).game C ((model' Q).unanswered 4) A := by
  simp only [Code.run, game, Model.game, Model.play, bind_map_left]
  exact (Law.bind_assoc ..).symm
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
theorem unlisted_counts : Unlisted := fun Q C 𝒜 f q d h M c u => by
  refine ⟨⟨(trims _ _ _ _ _ _ _ _ _ _ _ (within_plain C c u)).1, fun i => ((like C f c u i).calls_iff _).1 (law_map _ ((cheap Q).sends (u _) _))⟩,
    fun enc v => (trims _ _ _ _ _ _ _ _ _ _ _ (within C u v (fun _ e => e.plain) ?_)).1⟩
  rintro _ s ⟨x, hx, rfl⟩
  cases x <;> cases hx
  exact ⟨.oracle _, rfl, rfl⟩
theorem covers : Covers := fun Q A h M c => by
  let 𝒜 : Forger Q := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_pure (m := Prog _ _) _)
  exact ⟨𝒜, e, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩, e ▸ id⟩
theorem to_mu (ideal : IdealSigner.Quantum) {Q C} {𝒜 : Forger Q} (f) {α q d h M} (h1 : Q.names = 1) (range : IdealSigner.Range Q.signer α)
    (c : 𝒜.Caps Move.isOracle 1 q d h) (u : Sends Move.isOracle 𝒜.shadow M) (cap : q + h + M + 558 * (64 * M) ≤ 2 ^ 256) :
    forgery' Q C 𝒜.shadow ≤ (IdealSigner.game Q.signer .mu).chance (circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow +
      added Q q d (h + M) (64 * M) := by
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := (toCore_holds Q C 𝒜.shadow h1).trans (Core.simulated Q _)
  rw [show Core.simulator Q (toCore Q C (unlist C 𝒜.shadow)) = reduction Q C (unlist C 𝒜.shadow) from rfl,
    chance_alike (B := (circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow) _ fun i => .trans (by
      rw [code_run, code_run]; exact Alike.bind_left (Alike.serve_left (like C f c u _) _ _) _) (circuit_alike C counts i)] at o
  unfold added gains; linarith
theorem quantumSecure_of (ideal : IdealSigner.Quantum) (stock : IdealSigner.AtStock) : QuantumSecure := fun Q C 𝒜 f α q d h M h1 range c u cap => by
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  obtain ⟨a, b, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
  have mu := to_mu (C := C) ideal f h1 range c u cap
  exact ⟨mu.trans (add_le_add b le_rfl), mu.trans (add_le_add a le_rfl), fun pre S N L l l' => mu.trans (add_le_add
    (stock Q.signer α _ _ _ _ _ pre S N L range (circuit_caps C counts) (circuit_sends C counts) (by omega) l l') le_rfl)⟩
theorem figure_of (ideal : IdealSigner.Quantum) (figure : IdealSigner.Figure) : Figure := fun Q C 𝒜 f q d h M h1 hr hb ha hd hq hM c u => by
  have a := added_le (Q := Q) (q := q) (d := d) (h := h + M) (M := 64 * M) ⟨h1, hr, hb, ha, hd, by omega, by omega⟩
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
  have m := to_mu (C := C) ideal f h1 range c u (by omega)
  obtain ⟨x, y⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C counts) (circuit_sends C counts) hd (by omega)
  exact ⟨by linarith, by linarith⟩
theorem quantumSmall : QuantumSmall := fun Q q d h M a b c e f g i => Quantum.small Q q d _ _ ⟨a, b, c, e, f, by omega, by omega⟩
end MoulinUnaided.Lists
