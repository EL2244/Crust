import Common.Channels.Quantum.Proof.SolversGame
import Common.Channels.Quantum.Proof.Named
import Common.Channels.Proof.Goals
import Common.Hops.Main
import Common.Hops.Proof.ExpandA.Exact
import Quantum.Lift.Proof.Serve
/-! # The real game and the solvers around a quantum adversary, and the claim for forgeries -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Prog Hashing _root_.Quantum _root_.Quantum.Lifting
variable {τ : Types} [LinearOrder τ.Id] {O O' α β : Type} {RO : O → Type} {RO' : O' → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ}

theorem through_alike {I Q G : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} (L : Layer I R α Unit RG β) {m k j q d h}
    (pw : Law.Pointwise o m k L.host) (𝒜 : _root_.Quantum.Attacker I Q R α) (u : 𝒜.Caps o j q d h) :
    Alike (L.first () >>= fun y => (𝒜.shadow y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2) ((𝒜.through L).shadow ()) := by
  refine (congrArg (Alike _) (shadow_after (L.first ()) _ 𝒜.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve L.last (u.2 y.1) (fun f v => stays_plain pw v) _ _
theorem lifts {G : Type} {RG : G → Type} {L : Layer (Start P Γ) (Move.Reply (S := Real P Γ)) α Unit RG β} {o : G → Bool}
    (pw : Law.Pointwise quantumMove (Sum.elim o fun _ : L.Z => true) 1 L.host) (un : Hop.Uniform L.ν [Γ.Com]) : Lifts L o :=
  ⟨pw, un, fun 𝒜 _ _ _ u => ⟨same_of_alike (Alike.fmap (Alike.serve_left (through_alike L pw 𝒜 u) _ _) _),
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun _ s v => plain_served pw v s) _⟩,
    (skel_after ..).trans (congrArg (Prog.bind _) (funext fun _ => skel_served ..))⟩⟩
variable (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α)
/-- At a call of `G` the game calls its private oracle, or it refuses. -/
theorem host_hash (ora : (x : O) → Prog O' RO' (RO x)) (src : Γ.Source O' RO') (c a j r) (g : Config (P.onWire Γ ora src)) :
    gameHost ora src M (.ideal c (.inr (.G a j r))) g = (·, g) <$>
      if ∀ i ∈ c, g.log.Corrupt i then .ask (.inr (a, j, r)) fun y => .ret (some y) else .ret none := by
  rw [gameHost]; split_ifs <;> rfl
theorem real_lifts : Lifts (realLayer (Γ := Γ) M C win) fun _ => true := by
  refine lifts (fun x g hx => ?_) ⟨fun _ => ⟨inferInstanceAs (Fintype Γ.Com), inferInstanceAs (Nonempty Γ.Com), rfl⟩, fun _ => List.mem_singleton_self _⟩
  revert x
  refine quantumMove_cases (fun y => ⟨.ask (.inl y) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) fun c a j r => ?_
  refine ⟨_, ?_, host_hash M _ _ c a j r g⟩
  split_ifs
  exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
theorem below_lifts {G σ : Type} {RG : G → Type} {o : G → Bool} (s : σ)
    (host : (y : O ⊕ Γ.Handle × Γ.Input) → σ → Prog G RG (Two RO (fun _ => Γ.Stream) y × σ)) (last : Prop → σ → β)
    (e : (y : O) → G) (back : ∀ y, RG (e y) → RO y) (he : ∀ y, o (e y)) (h : ∀ y u, host (.inl y) u = .ask (e y) fun r => .ret (back y r, u)) :
    Lifts ((openLayer (Γ := Γ) M C win).comp (below s host last)) o := by
  refine lifts (fun x g hx => ?_) ⟨fun | .inl _ => ⟨inferInstanceAs (Fintype Γ.Com), inferInstanceAs (Nonempty Γ.Com), rfl⟩ | .inr z => z.elim,
    fun | .inl _ => List.mem_singleton_self _ | .inr z => z.elim⟩
  revert x
  refine quantumMove_cases (fun y => ⟨.ask (.inl (e y)) fun r => .ret (back y r), ⟨he y, one_pos, fun _ => trivial⟩, ?_⟩) fun c a j r => ?_
  · show _ <$> Prog.bind (right (Prog.via _ (host (.inl y) g.2))) _ = _
    erw [h]; rfl
  · refine ⟨if ∀ i ∈ c, g.1.log.Corrupt i then .ask (.inr (.inl (a, j, r))) fun y => .ret (some y) else .ret none, ?_, ?_⟩
    · split_ifs
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
    · show _ <$> Prog.serve _ (gameHost _ _ M _ g.1) g.2 = _
      erw [host_hash]
      split_ifs <;> rfl
theorem below_run {G σ : Type} {RG : G → Type} (s : σ)
    (host : (y : O ⊕ Γ.Handle × Γ.Input) → σ → Prog G RG (Two RO (fun _ => Γ.Stream) y × σ)) (last : Prop → σ → β)
    (D : Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) Prop) :
    (below s host last).run (fun _ => D) () = (fun r => last r.1 r.2) <$> D.serve host s := by
  have up {γ : Type} (p : Prog G RG γ) (T) : (p.via fun x => Prog.ask (R := Two RG Nothing) (.inl x) .ret).serve
      (keeps fun _ => .pure ()) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  have one (T) (u : σ) : (D.serve (below s host last).host u).serve (keeps fun _ => .pure ()) T = (·, T) <$> D.serve host u := by
    induction D generalizing u with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u)
    | ask x k ih =>
      show Prog.serve _ (Prog.via _ (host x u) >>= _) T = _ <$> (host x u >>= _)
      erw [serve_seq, up, bind_map_left, _root_.map_bind]
      exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
  show Prod.fst <$> Prog.serve _ (D.serve (below s host last).host s >>= _) _ = _
  erw [serve_seq, one, bind_map_left, _root_.map_bind, ← bind_pure_comp]
  rfl

theorem played : Played := fun τ _ O α RO ρ P Γ M C win => by
  refine ⟨real_own M C win, real_lifts M C win, fun ν => ⟨tabled_random _ _, fun 𝒜 q d h T u => ?_⟩⟩
  obtain ⟨same, meets, -⟩ := (real_lifts M C win).2.2 𝒜 q d h u
  have all : (Sum.elim (fun _ : O => true) fun _ : (realLayer (Γ := Γ) M C win).Z => true) = fun _ => true :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  rw [all] at meets
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  rw [Model.adv, real_own, Env.Pr, law_random, ExpandA.Swap.lazy_same ν same, ExpandA.Swap.lazy_aside, ← law_random]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
theorem solvers : Solvers := fun τ _ O α RO ρ P Γ M C win v₀ => by
  refine ⟨⟨fun A => ?_, below_lifts M C win _ _ _ .inl (fun _ r => r) (fun _ => rfl) fun _ _ => rfl⟩,
    fun A => ?_, below_lifts M C win _ _ _ id (fun _ r => r) (fun _ => rfl) fun _ _ => rfl⟩
  · rw [prfLayer, Hop.composes, show (openLayer M C win).run A = fun _ => openGame M C win A from funext fun _ => (open_own ..).symm,
      below_run, toPrf, ← id_map (Prog.via _ _)]
    refine .of_eq ?_
    erw [← Functor.map_map (f := Prog _ _) (fun b : Prop => (b, ())) Prod.fst, ← serve_still]
    congr
    funext x u
    cases x <;> rfl
  · rw [digestLayer, Hop.composes, show (openLayer M C win).run A = fun _ => openGame M C win A from funext fun _ => (open_own ..).symm,
      below_run]
    exact .of_eq (bind_pure_comp _ _)
theorem covers : Covers := fun τ _ O α RO ρ P Γ A h c => by
  let 𝒜 : Attacker P Γ α := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  have e : 𝒜.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
  exact ⟨𝒜, e, by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩
theorem forgeries_of (real : Realizes) : Forgeries := by
  intro τ _ O RO ρ P Γ M ν C level n q d h b v₀ z
  have step {α : Type} (win : Goal P.onBoard α) (win' : Goal (Real P Γ) α)
      (e : (onLog win z).onBoard = win) (e' : ∀ a g, win' a g = onLog win z a (plain g.log)) (𝒜 : Attacker P Γ α)
      (u : 𝒜.Caps quantumMove 1 q d h) (B : Budget P Γ 𝒜 n b) :
      Near ((wired M).adv (.random ν) C win' 𝒜.shadow - solved M C (.random ν) (onLog win z) 𝒜.shadow v₀)
        (M.adv (.random ν) C win (simulator b 𝒜.shadow)) (root Γ n q d h b) (extra Γ n q d h b) := by
    have := real τ O α RO ρ P Γ M ν C (onLog win z) 𝒜 n q d h b v₀ u B
    simp only [e, show (onLog win z).onWire = win' from funext fun a => funext fun g => (via_self _).trans (e' a g).symm] at this
    rwa [solved, ← sub_sub]
  refine ⟨step _ _ rfl fun a g => ?_, step _ _ rfl fun a g => ?_, step _ _ rfl fun a g => ?_, fun K => step _ _ rfl fun a g => ?_⟩
  · simp only [Model.unapproved, Model.forged, onLog, valid_eq, new_eq, approved_eq]
  · simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]
  · simp only [Model.unreleased, Model.forged, onLog, valid_eq, new_eq, released_eq]
  · simp only [Model.strong, onLog, valid_eq, new_eq, released_eq, realMarks, via_self]; rfl
end Common.Channels.Quantum
