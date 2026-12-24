import MoulinUnaided.Statement.StrongQuantum
import MoulinUnaided.Proof.Strong.ToCore
import MoulinUnaided.Proof.Quantum.Top
/-! # The strong form against quantum adversaries -/
noncomputable section
namespace MoulinUnaided.Strong.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle Instance Output State Table)
open MoulinUnaided.Quantum (calls searched added gains Sized inside_alike chance_alike added_le)

theorem game_run (Q C A) : (game Q C).run A () = (Released.model Q).game C ((Released.model Q).strong (marking _) 4) A := by
  simp only [Code.run, game, Model.game, Model.play, bind_map_left]
  exact (Law.bind_assoc ..).symm
theorem game_pointwise (Q C) : Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host := fun x s hx => by
  cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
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
theorem covers : Covers := fun Q A h M c s => by
  let 𝒜 : Forger Q := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
  exact ⟨𝒜, e, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩, e ▸ s⟩
theorem code_run (Q C A) : reduction Q C A = (code Q C).run A := funext fun _ => by
  simp only [reduction, simulator, toCore, Model.play, pure_bind, serve_via, Common.serve_map, Code.run, code, Functor.map_map]
  rw [serve_serve_pair]
  simp only [Functor.map_map, bind_pure_comp]
  rfl
theorem code_light (Q C) : Light Move.isOracle IdealSigner.Call.isOracle (code Q C).host 462 96 :=
  (Released.late_light Q).nest (Core.cheap Q)
section
variable {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ}
theorem within (u : Counts Q 𝒜 q d h M) {ok ok'} (v : 𝒜.Meets Move.isOracle ok q d h) (plain : ∀ f, ok f → Law.Plain Move.isOracle f 1)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve (code Q C).host s)) :
    (𝒜.inside (code Q C)).Within IdealSigner.Call.isOracle ok' q d (h + 462 * M) := by
  have := (served_plain 𝒜 (code Q C) (n₁ := 0) (n₃ := 0) (code_light Q C).pointwise v plain hok
    (fun _ => (code_light Q C).own (u.2 _) _) fun _ _ => trivial).1
  rwa [show 0 + 462 * M + 0 + 1 * h = h + 462 * M by omega] at this
theorem within_plain (u : Counts Q 𝒜 q d h M) :
    (𝒜.inside (code Q C)).Within IdealSigner.Call.isOracle (Law.Plain IdealSigner.Call.isOracle · 1) q d (h + 462 * M) :=
  within C u u.1 (fun _ v => v) fun _ s v => plain_served (code_light Q C).pointwise v s
theorem circuit_alike (u : Counts Q 𝒜 q d h M) (i) : Alike (reduction Q C 𝒜.shadow i) ((circuit Q C 𝒜 h M).shadow i) := by
  have w := within_plain C u
  rw [code_run]
  exact (inside_alike 𝒜 _ (code_light Q C).pointwise u.1 i).trans
    (Log.cutOff _ _ _ _ _ _ _ _ _ _ _ q d 0 (w.2 i) (w.1.2 i)).1.symm
theorem circuit_caps (u : Counts Q 𝒜 q d h M) : (circuit Q C 𝒜 h M).Caps IdealSigner.Call.isOracle 1 q d (h + 462 * M) :=
  (trims _ _ _ _ _ _ _ _ _ _ _ (within_plain C u)).1
theorem circuit_sends (u : Counts Q 𝒜 q d h M) : Sends IdealSigner.Call.isOracle (circuit Q C 𝒜 h M).shadow (96 * M) := fun i => by
  refine ((circuit_alike C u i).calls_iff _).1 ?_
  rw [code_run]
  exact law_map (fun r : (Forgery τ × Sig) × (code Q C).σ => ((⟨some (r.1.1.msg, r.1.1.sig), r.2.2.2.guesses⟩ : IdealSigner.Output), r.1.2))
    ((code_light Q C).sends (u.2 _) _)
end
theorem lifted : Lifted := fun Q C => ⟨code_run Q C, code_light Q C, fun 𝒜 q d h M u =>
  ⟨same_of_alike (circuit_alike C u ()), circuit_caps C u, circuit_sends C u, fun enc v => by
    refine (trims _ _ _ _ _ _ _ _ _ _ _ (within C u v (fun _ e => e.plain) ?_)).1
    rintro _ s ⟨x, hx, rfl⟩
    cases x <;> cases hx
    exact ⟨.oracle _, rfl, rfl⟩⟩⟩

section
variable {β : Type} {last : Output × Sig → Instance → State × Table → IdealSigner.Code β}
theorem solves (l : ∀ C, IdealSigner.Strong.Light C last) : Solves last := fun Q C 𝒜 q d h M u => by
  have r := (l Q.signer).2.2.2.2.2.2 _ q d (h + 462 * M) _ (circuit_sends C u)
  have a := (r.1 (circuit_caps C u)).1
  have e : calls h M = 64 * (96 * M + 2) + 1 * (h + 462 * M) := by unfold calls; omega
  refine ⟨fun i => (a i).1, ⟨⟨u.1.1, fun i => (a i).2.1.2 ()⟩, fun i => e ▸ (a i).2.2.2⟩, fun i => (a i).2.2.1, fun enc c v => ?_⟩
  obtain ⟨G, _, _, enc', side, -, z⟩ := r.2 enc (fun y hy => by cases y <;> first | exact c (.oracle _) rfl | cases hy)
    (((lifted Q C).2.2 𝒜 q d h M u).2.2.2 enc v)
  rw [one_mul q, one_mul d, ← e] at z
  exact ⟨G, _, _, enc', side, z⟩
end
theorem solvers : Solvers := fun c => ⟨solves fun C => (c C).1, solves fun C => (c C).2.1, solves fun C => (c C).2.2.1,
  solves fun C => (c C).2.2.2.1, solves fun C => (c C).2.2.2.2⟩

/-- Up to the added terms, a forger wins as often as the circuit does in the game on digests. -/
theorem to_mu {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ} (ideal : IdealSigner.Strong.Quantum) {α} (u : Inside Q 𝒜 α q d h M) :
    forgery Q C 𝒜.shadow ≤ (IdealSigner.Strong.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, range, counts, cap⟩ := u
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := online_holds Q C 𝒜.shadow h1
  rw [chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem composes : Composes := fun ideal => by
  refine ⟨fun Q C 𝒜 α q d h M u => ?_, fun figure Q C 𝒜 q d h M z u => ?_⟩
  · have m := to_mu C ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    obtain ⟨f, l, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
    exact ⟨m.trans (add_le_add l le_rfl), m.trans (add_le_add f le_rfl)⟩
  · have a := added_le z
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_mu C ideal ⟨h1, range, u, by omega⟩
    obtain ⟨f, l⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C u) (circuit_sends C u) hd (by omega)
    exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Strong.Quantum
