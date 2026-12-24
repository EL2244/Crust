import Graupel.Adaptive.Keys.Witness.Limit
import Graupel.Adaptive.Quantum.Witness.AfterSpec
import Graupel.Adaptive.Quantum.Witness.Claims
/-! # After influenced keys, with calls in superposition: the witnesses, proved -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Control Graupel.KeySeed Graupel.Proof
open Graupel.Adaptive.Control (Bad)
open Graupel.Adaptive.Steady (small_query small_cell small_place)
theorem covers : Covers := fun S E F T N A qH M b => by
  refine ⟨funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y)), ?_, fun y => ?_⟩
  · show ∑ z : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · exact Quantum.caps_after.2 (Law.spends_of_calls (b y).1 le_rfl fun _ _ _ => trivial)
attribute [local irreducible] Leaves in
theorem small_of {S : Source} {E : Evaluator} {F : Primitives E} {T N C C' d msg rel ε q l h M} (apart : Disjoint C C') (one : 1 ≤ T)
    (size : #C + #C' = T) (D : Drift S) (table : Bool → Caller S → ℝ) (c) (zero : ∀ B, (∀ i, Leaves Bad (B i)) → table rel B = 0) :
    limit F T N (thief S F T N C C' c d msg) D table rel ε q l h M = Adaptive.Steady.size q l h M ε := by
  have b : ∀ i, Leaves Bad (central F T N (thief S F T N C C' c d msg) i) :=
    leaves_through (fun _ h => h) bad_none (leaves_through (fun _ h => h) bad_none (thief_front F T N c d msg apart one size))
  unfold limit Adaptive.Steady.size
  dsimp only
  generalize central F T N (thief S F T N C C' c d msg) = B at b ⊢
  rw [no_collision, zero B b, (no_lower D b rel).1, (no_lower D b rel).2, no_key D b rel, add_zero, add_zero, mul_zero]
attribute [local irreducible] Leaves Dealt.table in
theorem small : Steady.Small := fun _ _ _ _ _ _ _ _ rel _ _ _ _ _ apart one size =>
  small_of apart one size dealt Dealt.table () fun _ => no_dealt rel
theorem thrice {I Q α : Type} {R : Q → Type} {c : Q → Bool} (B : Quantum.Attacker I Q R α) (x y z : Q) (l) (r : B.S.X → Prog Q R B.S.V) (a)
    (e : ∀ i, B.tree i = .ask x fun _ => .ask y fun _ => .ask z fun _ => .layer l r (.ret a)) (w : ∀ u, Law.Calls c (r u) 0) (i) :
    Law.Calls c (B.shadow i) 3 := by
  unfold Quantum.Attacker.shadow; rw [e]
  have t (u) := Bool.toNat_le (c u)
  have := t x; have := t y; have := t z
  exact ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => Law.calls_mono (layer_zero l r a _ w) (Nat.zero_le _)⟩⟩⟩
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ}
theorem oracle_silent (z : Query) : Law.Calls (!isOracle (S := S) F T N ·)
    (call (R := Reply S F T N) (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) z)))) 0 := by
  unfold call Law.Calls; exact ⟨Nat.le_refl 0, fun _ => trivial⟩
attribute [local irreducible] Law.Calls in
theorem probe_sends (c : S.Choice) (d i j f x) : Law.Calls (!isOracle F T N ·) ((probe F T N c d i j f).shadow x) 3 :=
  thrice (probe F T N c d i j f) (.inl (.inl (.corrupt i))) (.inr c) (.inl (.inr d)) univ (fun (view : Digest) =>
    call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (d.keys (min i j, max i j), .gate (min i j) (max i j) view j)))))) f
    (by intro _; rfl) (fun _ => oracle_silent _) x
theorem probe_caps (c : S.Choice) (d i j f) :
    (probe F T N c d i j f).Caps (isOracle F T N) 1 1 1 0 ∧ ¬ (probe F T N c d i j f).Caps (isOracle F T N) 1 0 1 0 :=
  ⟨⟨Adaptive.Steady.probe_mass (F := F) (T := T) (N := N) i j f, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ =>
      ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩⟩⟩⟩,
    fun h => absurd ((((h.2 (.above (Classical.arbitrary _), fun _ => none)).2 none).2 none).2 ()).2.1
      (show ¬ #(univ : Finset (Fin 1)) ≤ 0 by decide)⟩
theorem pointwise (test) : Law.Pointwise (isOracle F T N) (fun _ => true) 1 (answer S F T N test) := by
  rintro ((x | _) | _) ⟨a, b, κ, g, l⟩ u <;> try cases u
  rcases x with z | _ | _ | _ <;> cases u
  exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, by cases b <;> rfl⟩
theorem clear (κ) : Law.Pointwise Move.isOracle (fun _ => true) 1 fun x (g : Config (scheme F T N) × List Release.Entry) =>
    (fun r => (r.1, r.2, entries F T N Tamper.Release.Clear κ g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1 := fun x s u => by
  rcases x with z | _ | _ | _ <;> cases u
  exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
namespace Probe
open Graupel.Adaptive.Control (Long top fixed_false)
open Graupel.Key (leaves_run leaves_served)
variable (F T N)
theorem mute_each {β : Type} : ∀ n (p : Fin n → Player S F T N β), (∀ j, Mute F T N (p j)) → Mute F T N (each n p)
  | 0, _, _ => fun _ e => e
  | n + 1, _, w => (w 0).bind fun _ => (mute_each n _ fun j => w j.succ).bind fun _ _ e => e
theorem shape (B : QuantumAdversary S F T N) (x y z : Call S F T N) (l) (r : B.S.X → Player S F T N B.S.V) (f)
    (e : ∀ i, B.tree i = .ask x fun _ => .ask y fun _ => .ask z fun _ => .layer l r (.ret f))
    (hx : Mute F T N (call x)) (hy : Mute F T N (call y)) (hz : Mute F T N (call z)) (w : ∀ u, Mute F T N (r u)) (i) :
    Mute F T N (B.shadow i) ∧ Leaves (· = f) (B.shadow i) := by
  unfold Quantum.Attacker.shadow; rw [e]
  have ret {β : Type} (a : β) : Mute (S := S) F T N (.ret a) := fun _ e => e
  have mp {β γ : Type} (g : β → γ) (p : Player S F T N β) (h : Mute F T N p) : Mute F T N (g <$> p) :=
    Mute.bind (k := fun v => .ret (g v)) h fun _ => ret _
  have ev : Mute F T N (Quantum.every r) := by
    unfold Quantum.every; exact mp _ _ (mute_each F T N _ _ fun _ => w _)
  have lay : Mute F T N ((Quantum.Tree.layer l r (.ret f)).shadow B.start) := Mute.bind (k := fun _ => .ret f) ev fun _ => ret _
  exact ⟨Mute.bind hx fun _ => Mute.bind hy fun _ => Mute.bind hz fun _ => lay, fun _ _ _ => (top _).bind fun _ _ => rfl⟩
theorem no_collision_of (A : Adversary S F T N) (mute : ∀ x, Mute F T N (A x)) : advCollision F T N A = 0 := by
  unfold advCollision Graupel.collision odds
  rw [fixed_false]; · rfl
  refine Leaves.bind (P := (· = none)) ?_ fun o h => by subst h; show decide _ = false; simp
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => r.1 = none) (leaves_served (P := (· = none)) _ ?_ _) fun r h => (show r.1 = none from h)
  refine Leaves.bind (P := fun y : Given E × (toCollision S F T N).σ => Control.Empty F T N y.2)
    (Leaves.map _ (.of_forall (fun _ => trivial) _)) fun y h => ?_
  refine (mute y.1 y.2 h).bind fun r e => ?_
  obtain ⟨_, _ | ⟨_ | _, g, l⟩⟩ := r
  any_goals rfl
  show (l ×ˢ l).find? _ = none
  rw [show l = [] from e]; rfl
attribute [local irreducible] Leaves Dealt.table in
theorem small_of (A : Adversary dealer F T N) (mute : ∀ x, Mute F T N (A x))
    (a : ∀ i, Leaves Bad ((front dealer F T N).run A i)) (rel ε q d h M) :
    limit F T N A dealt Dealt.table rel ε q d h M = Adaptive.Steady.size q d h M ε := by
  have b : ∀ i, Leaves Bad (central F T N A i) := leaves_through (fun _ h => h) bad_none (leaves_through (fun _ h => h) bad_none a)
  unfold limit Adaptive.Steady.size
  dsimp only
  generalize central F T N A = B at b ⊢
  rw [no_collision_of F T N A mute, no_dealt rel b, (no_lower dealt b rel).1, (no_lower dealt b rel).2, no_key dealt b rel, add_zero, add_zero, mul_zero]
theorem front_bad (A : Adversary S F T N) (f : Forgery types) (long : Long f.sig) (out : ∀ x, Leaves (· = f) (A x)) :
    ∀ i, Leaves Bad ((front S F T N).run A i) := leaves_run (front S F T N) out fun a s h => by
  subst h
  rcases s with _ | ⟨_ | _, _⟩
  · exact bad_none
  · exact bad_none
  show Bad (if Common.weight a.sig.h ≤ 55 then some (a.msg, a.sig) else none)
  split_ifs
  exacts [by rintro _ ⟨rfl⟩; exact long, nofun]
attribute [local irreducible] Mute Leaves in
/-- After the altered dealer the bound is small for the probe, which calls the PRF in superposition under the picked key. -/
theorem probe_small (d i j f) (long : Long f.sig) (rel ε q l h M) :
    limit F T N (probe (S := dealer) F T N () d i j f).shadow dealt Dealt.table rel ε q l h M = Adaptive.Steady.size q l h M ε :=
  have s := shape F T N (probe (S := dealer) F T N () d i j f) (.inl (.inl (.corrupt i))) (.inr ()) (.inl (.inr d)) univ (fun (view : Digest) =>
    call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (d.keys (min i j, max i j), .gate (min i j) (max i j) view j)))))) f
    (by intro _; rfl) (mute_call F T N _ fun _ _ _ e => nomatch e) (mute_call F T N _ fun _ _ _ e => nomatch e)
    (mute_call F T N _ fun _ _ _ e => nomatch e) (fun _ => mute_call F T N _ fun _ _ _ e => nomatch e)
  small_of F T N _ (fun x => (s x).1) (front_bad F T N _ f long fun x => (s x).2) rel ε q l h M
end Probe
theorem probed : Probed := fun _ F T N d i j f long => Probe.probe_small F T N d i j f long
attribute [local irreducible] Law.Calls Quantum.Attacker.shadow in
theorem met : Met := fun _ _ _ _ _ c d i j f => ⟨(probe_caps c d i j f).1, (probe_caps c d i j f).2, probe_sends c d i j f, pointwise, clear⟩
theorem small_central (S) : KeySeed.Small (Solver.central S F T N).V :=
  (small_nothing.comp ((KeySeed.Small.const Key).two small_cell)).comp small_place
set_option exponentiation.threshold 500 in
theorem coded : Steady.Coded := fun E F T N rel => by
  have central := small_central (F := F) (T := T) (N := N)
  have top := (small_inner.two small_label).two small_fixed
  refine ⟨fun S D => ?_, Coded.none.two ((central _).comp top), Coded.none.two ((central _).comp top)⟩
  have tableless : KeySeed.Small (Solver.tableless D F T N).V := (central S).comp small_fixed
  have fresh : KeySeed.Small (Solver.freshBlocks D F T N).V := tableless.comp small_label
  have last : KeySeed.Small (toForger rel D).V := by cases rel <;> exact small_inner
  have f : KeySeed.Small (Solver.forger D F T N rel).V := (fresh.comp small_nothing).comp last
  have g : KeySeed.Small (Solver.generator D F T N rel).V := tableless.comp (small_inner.two small_label)
  exact ⟨Coded.none.two small_query, Coded.none.two g, fun _ => Coded.none.two ((fresh.comp small_nothing).comp small_inner),
    Coded.two (KeySeed.Small.const Out) f, Coded.two (KeySeed.Small.const Out) (f.comp small_nothing),
    Coded.two (KeySeed.Small.const Out) (f.comp small_nothing), fun _ => Coded.none.two (g.comp small_nothing)⟩
end Graupel.Adaptive.After.Steady
