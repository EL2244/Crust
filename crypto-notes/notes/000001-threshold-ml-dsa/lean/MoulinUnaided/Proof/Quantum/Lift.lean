import MoulinUnaided.Statement.Quantum
import MoulinUnaided.Proof.CheapToCore
import Quantum.Lift.Proof.Serve
import Common.OracleGames.Proof.AlikeLaw
/-! # The game and the reduction around a quantum adversary -/
noncomputable section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle)
section
variable {I J Q G Q'' α β σ σ' : Type} {R : Q → Type} {RG : G → Type} {R'' : Q'' → Type} {o : Q → Bool} {a : G → Bool}

theorem _root_.MoulinUnaided.Light.pointwise {h : (x : Q) → σ → Prog G RG (R x × σ)} {w m} (l : Light o a h w m) : Law.Pointwise o a 1 h :=
  fun x s hx => let ⟨y, e, hy, eq⟩ := l.forward x hx; ⟨.ask y fun v => .ret (e v), ⟨hy, one_pos, fun _ => trivial⟩, eq s⟩
theorem _root_.MoulinUnaided.Light.own {h : (x : Q) → σ → Prog G RG (R x × σ)} {w m} (l : Light o a h w m) {p : Prog Q R α} {N : ℕ}
    (hp : Law.Calls (!o ·) p N) (s : σ) : Law.Own o a h p s (w * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (law_mono (hp.2 r) (Nat.sub_le ..)) s
    · have h1 : 1 ≤ N := by simpa [hx] using hp.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (if_neg hx).mpr (Law.spends_of_calls (l.oracles x s).law (by rw [Nat.mul_succ]; omega) fun r n hn => ?_)
      exact (ih r.1 (by simpa [hx] using hp.2 r.1) r.2).mono (by rw [Nat.mul_succ] at hn; omega)
/-- One light host served by another is light. -/
theorem _root_.MoulinUnaided.Light.nest {o'' : Q'' → Bool} {g : (x : Q) → σ → Prog G RG (R x × σ)} {h : (y : G) → σ' → Prog Q'' R'' (RG y × σ')}
    {w m w' m'} (l : Light o a g w m) (l' : Light a o'' h w' m') :
    Light o o'' (fun x (u : σ × σ') => (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2) (w + w' * m) (m' * m) := by
  refine ⟨fun x hx => ?_, fun x u => ?_, fun x u => ?_⟩
  · obtain ⟨y, e, hy, eq⟩ := l.forward x hx
    obtain ⟨z, e', hz, eq'⟩ := l'.forward y hy
    exact ⟨z, e ∘ e', hz, fun u => by rw [eq, Common.serve_map, serve_call, eq']; rfl⟩
  · refine (Prog.Calls.serve_two (k := 1) (k' := w') (fun y s => ?_) (l.oracles x u.1) (l.messages x u.1) u.2).map.mono (by omega)
    split_ifs with e
    · obtain ⟨z, f, -, hz⟩ := l'.forward y e; rw [hz]; exact (Prog.Calls.call_one z).map
    · exact l'.oracles y s
  · refine (Prog.Calls.serve_two (k := 0) (k' := m') (fun y s => ?_) (l.oracles x u.1) (l.messages x u.1) u.2).map.mono (by omega)
    split_ifs with e
    · obtain ⟨z, f, hz', hz⟩ := l'.forward y e; rw [hz]; exact (Prog.Calls.call_zero (by simp [hz']) 0).map
    · exact l'.messages y s
/-- Pointwise code around the shadow is alike the shadow of the circuit. -/
theorem inside_alike (A : _root_.Quantum.Attacker I Q R α) (c : Code I R α J RG β) {k j q d h} (pw : Law.Pointwise o a k c.host)
    (u : A.Caps o j q d h) (i : J) : Alike (c.run A.shadow i) ((A.inside c).shadow i) := by
  refine (congrArg (Alike _) (shadow_after (c.first i) _ A.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve c.last (u.2 y.1) (fun f v => stays_plain pw v) _ _
theorem chance_alike (Γ : Game I R α) {A B : I → Prog Q R α} (u : ∀ i, Alike (A i) (B i)) : Γ.chance A = Γ.chance B := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Alike.fixed_eq (Alike.fmap (Alike.serve_left ?_ _ _) _) _)
  exact Alike.bind_right _ fun y => Alike.bind_left (Alike.serve_left (u y.1) _ _) _
theorem _root_.MoulinUnaided.Light.sends {h : (x : Q) → σ → Prog G RG (R x × σ)} {w m} (l : Light o a h w m) {p : Prog Q R α} {N : ℕ}
    (hp : Law.Calls (!o ·) p N) (s : σ) : Law.Calls (!a ·) (p.serve h s) (m * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    by_cases hx : o x
    · obtain ⟨y, f, hy', hy⟩ := l.forward x hx
      have z : (h x s).Calls (!a ·) 0 := by rw [hy]; exact (Prog.Calls.call_zero (by simp [hy']) 0).map
      exact law_mono (law_bind z fun r => ih r.1 (law_mono (hp.2 r.1) (Nat.sub_le ..)) r.2) (by omega)
    · have h1 : 1 ≤ N := by simpa [hx] using hp.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact law_mono (law_bind (l.messages x s) fun r => ih r.1 (N := N) (by simpa [hx] using hp.2 r.1) r.2)
        (by rw [Nat.mul_succ]; omega)
end

theorem game_run (Q C A) : (game Q C).run A () = (model Q).game C ((model Q).unanswered 4) A := by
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
  simp only [reduction, Core.simulator, toCore, Model.play, pure_bind, serve_via, Common.serve_map, Code.run, code, Functor.map_map]
  rw [serve_serve_pair]
  simp only [Functor.map_map, bind_pure_comp]
  rfl
theorem code_light (Q C) : Light Move.isOracle IdealSigner.Call.isOracle (code Q C).host 462 96 :=
  (cheapToCore Q).nest (Core.cheap Q)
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
theorem code_sends {A : Adversary (scheme Q) (Forgery τ)} (u : Sends Move.isOracle A M) :
    Sends IdealSigner.Call.isOracle (reduction Q C A) (96 * M) := fun i => by
  rw [code_run]
  exact law_map (fun r : Forgery τ × (code Q C).σ => (⟨some (r.1.msg, r.1.sig), r.2.2.2.guesses⟩ : IdealSigner.Output))
    ((code_light Q C).sends (u _) _)
theorem circuit_sends (u : Counts Q 𝒜 q d h M) : Sends IdealSigner.Call.isOracle (circuit Q C 𝒜 h M).shadow (96 * M) :=
  fun i => ((circuit_alike C u i).calls_iff _).1 (code_sends C u.2 i)
theorem lifted : Lifted := fun Q C => ⟨code_run Q C, code_light Q C, fun 𝒜 q d h M u =>
  ⟨same_of_alike (circuit_alike C u ()), circuit_caps C u, circuit_sends C u, fun enc v => by
    refine (trims _ _ _ _ _ _ _ _ _ _ _ (within C u v (fun _ e => e.plain) ?_)).1
    rintro _ s ⟨x, hx, rfl⟩
    cases x <;> cases hx
    exact ⟨.oracle _, rfl, rfl⟩⟩⟩
end MoulinUnaided.Quantum
