import Graupel.Adaptive.Quantum.Witness.Sizes
import Graupel.KeySeed.Solvers
/-! # Adaptive corruption with calls in superposition: programs that meet the premises, and the classical layers -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.Control Graupel.Control
open Graupel.Key (leaves_run leaves_served)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}

theorem covers : Covers := fun E F T N A qH M b => by
  refine ⟨funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y)), ?_, fun y => ?_⟩
  · show ∑ z : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · exact Quantum.caps_after.2 (Law.spends_of_calls (b y).1 le_rfl fun _ _ _ => trivial)
set_option exponentiation.threshold 600 in
theorem probe_mass (i j f) : Quantum.mass (probe F T N i j f).start = 1 := by
  show ∑ z : (Fin 1 → Digest) × (Fin 1 → Key) × Unit, ‖(if z.2.1 = 0 then 1 / 2 ^ 256 else 0 : ℂ)‖ ^ 2 = 1
  have e (z : (Fin 1 → Key)) : ‖(if z = 0 then 1 / 2 ^ 256 else 0 : ℂ)‖ ^ 2 = if z = 0 then 1 / 2 ^ 512 else 0 := by
    split_ifs <;> norm_num
  simp only [Fintype.sum_prod_type, e, Fintype.sum_unique, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
/-- A program that calls oracles alone leaves the state of the game. -/
theorem sure_still {α : Type} {g} {p : Adaptive.Control.Player F T N α} (h : Law.Calls (!Move.isOracle ·) p 0) (w : Adaptive.Control.Conf F T N) :
    Sure g (p.serve (model F T N).answer w) fun r => r.2 = w := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    rcases x with z | _ | _ | _ <;> first | exact ih _ (h.2 _) | exact absurd h.1 (by simp [Move.isOracle])
theorem asks_then {I Q α : Type} {R : Q → Type} {c : Q → Bool} (B : Quantum.Attacker I Q R α) (x : Q) (l) (r : R x → B.S.X → Prog Q R B.S.V) (a)
    (e : ∀ i, B.tree i = .ask x fun b => .layer l (r b) (.ret a)) (w : ∀ b y, Law.Calls c (r b y) 0) (i) :
    ∃ k, B.shadow i = .ask x k ∧ ∀ b, Law.Calls c (k b) 0 := by
  unfold Quantum.Attacker.shadow; rw [e]; exact ⟨_, rfl, fun b => KeySeed.layer_zero l (r b) a _ (w b)⟩
theorem oracle_silent (z : Query) : Law.Calls (!Move.isOracle ·) (call (R := Move.Reply) (Move.oracle (S := scheme F T N) z)) 0 := by
  unfold call Law.Calls; exact ⟨Nat.le_refl 0, fun _ => trivial⟩
attribute [local irreducible] Law.Calls in
/-- The probe corrupts i, and then it calls oracles alone. -/
theorem probe_shadow (i j f x) : ∃ k : Option (History E) → Adaptive.Control.Player F T N (Forgery types),
    (probe F T N i j f).shadow x = .ask (.corrupt i) k ∧ ∀ r, Law.Calls (!Move.isOracle ·) (k r) 0 :=
  asks_then (probe F T N i j f) (.corrupt i) univ (fun (r : Option (History E)) (view : Digest) => call (Move.oracle (S := scheme F T N)
    (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) f (by intro _; rfl) (fun _ _ => oracle_silent _) x
theorem probe_caps (i j f) : (probe F T N i j f).Caps Move.isOracle 1 1 1 0 ∧ ¬ (probe F T N i j f).Caps Move.isOracle 1 0 1 0 :=
  ⟨⟨probe_mass i j f, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩⟩,
    fun h => absurd ((h.2 (.above (Classical.arbitrary _), fun _ => none)).2 none).2.1 (show ¬ #(univ : Finset (Fin 1)) ≤ 0 by decide)⟩
theorem falls_surely {α : Type} {A : Threshold.Adversary (scheme F T N) α} {i} (two : 2 ≤ T)
    (h : ∀ x, ∃ k : Option (History E) → Adaptive.Control.Player F T N α, A x = .ask (.corrupt i) k ∧ ∀ r, Law.Calls (!Move.isOracle ·) (k r) 0) :
    (model F T N).adv (.random Query.law) ∅ (fun _ g => pure (g.log.Corrupt i)) A = 1 := chance_one _ fun g => Adaptive.Control.sure_game fun D _ => by
  obtain ⟨k, e, h⟩ := h (D.table, fun _ => none)
  rw [e]
  have clean (k) : ¬ (start F T N (D.table, D.state E T N)).log.Corrupt k := by simp [Log.Corrupt, start]
  refine sure_bind.2 (sure_pure.2 ?_)
  rw [if_pos ⟨can_real _ _ (by rw [eq_empty_of_forall_notMem (s := fallen _) fun k m => clean k (mem_fallen.1 m), card_empty]; omega), clean i⟩]
  refine Sure.mono (P := fun r => r.2 = _) (sure_still (h _) _) fun r e => sure_pure.2 ?_
  show r.2.log.Corrupt i
  rw [e]; exact corrupt_fall.2 (.inl rfl)
theorem once {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {x} (h : ∃ k, p = .ask x k ∧ ∀ r, Law.Calls c (k r) 0) :
    Law.Calls c p 1 := by
  obtain ⟨k, rfl, h⟩ := h
  exact ⟨Bool.toNat_le _, fun r => Law.calls_mono (h r) (Nat.zero_le _)⟩
theorem pointwise : Law.Pointwise Move.isOracle (fun _ => true) 1 (model F T N).answer ∧
    Law.Pointwise Move.isOracle (fun _ => true) 1 (answer F T N) := by
  refine ⟨fun x s u => ?_, fun x s u => ?_⟩
  all_goals
    rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
section
variable (F T N)
theorem mute_each {β : Type} : ∀ n (p : Fin n → Adaptive.Control.Player F T N β), (∀ j, Mute F T N (p j)) → Mute F T N (each n p)
  | 0, _, _ => fun _ => rfl
  | n + 1, _, w => (w 0).bind fun _ => (mute_each n _ fun j => w j.succ).bind fun _ _ => rfl
theorem shape (B : QuantumAdversary F T N) (i) (l) (r : Option (History E) → B.S.X → Adaptive.Control.Player F T N B.S.V) (f)
    (e : ∀ x, B.tree x = .ask (.corrupt i) fun b => .layer l (r b) (.ret f)) (w : ∀ b y, Mute F T N (r b y)) (x) :
    Mute F T N (B.shadow x) ∧ Leaves (· = f) (B.shadow x) := by
  unfold Quantum.Attacker.shadow; rw [e]
  have ret {β : Type} (a : β) : Mute F T N (.ret a) := fun _ => rfl
  have mp {β γ : Type} (g : β → γ) (p : Adaptive.Control.Player F T N β) (h : Mute F T N p) : Mute F T N (g <$> p) :=
    Mute.bind (k := fun v => .ret (g v)) h fun _ => ret _
  have ev (b) : Mute F T N (Quantum.every (r b)) := by
    unfold Quantum.every; exact mp _ _ (mute_each F T N _ _ fun _ => w b _)
  have lay (b) : Mute F T N ((Quantum.Tree.layer l (r b) (.ret f)).shadow B.start) := Mute.bind (k := fun _ => .ret f) (ev b) fun _ => ret _
  exact ⟨Mute.bind (k := fun b => (Quantum.Tree.layer l (r b) (.ret f)).shadow B.start)
    (mute_call F T N (.corrupt i) fun _ _ _ e => nomatch e) lay, fun b => (Adaptive.Control.top _).bind fun _ _ => rfl⟩
theorem no_collision_of (A : Adversary F T N) (mute : ∀ x, Mute F T N (A x)) : advCollision F T N A = 0 := by
  unfold advCollision Graupel.collision odds
  rw [fixed_false]; · rfl
  refine Leaves.bind (P := (· = none)) ?_ fun o h => by subst h; show decide _ = false; simp
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => r.1 = none) (leaves_served (P := (· = none)) _ ?_ _) fun r h => (show r.1 = none from h)
  refine Leaves.bind (P := fun y : Falls.Given E × (Config (scheme F T N) × List (HashInput E)) => y.2.2 = [])
    ((Adaptive.Control.top _).bind fun d _ => (show ([] : List (HashInput E)) = [] from rfl)) fun y h => ?_
  refine (mute y.1 y.2).bind fun r e => ?_
  show (r.2.2 ×ˢ r.2.2).find? _ = none
  rw [e, h]; rfl
theorem small_of (A : Adversary F T N) (f : Forgery types) (long : Long f.sig) (mute : ∀ x, Mute F T N (A x)) (out : ∀ x, Leaves (· = f) (A x))
    (rel ε q d h M) : limit F T N A rel ε q d h M = size q d h M ε := by
  have a : ∀ i, Leaves Bad ((front F T N).run A i) := leaves_run (front F T N) out fun a s h => by
    subst h
    show Bad (if Common.weight a.sig.h ≤ 55 then some (a.msg, a.sig) else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact long, nofun]
  have b : ∀ i, Leaves Bad ((Wide.Steady.imitate F T N).run ((front F T N).run A) i) :=
    leaves_run (Wide.Steady.imitate F T N) a fun a s h => (show Bad a from h)
  have c : ∀ i, Leaves Bad (central F T N A i) := leaves_run (Sums.Steady.toSign E T) b fun a s h => (show Bad a from h)
  have z : Signer.machinery rel (central F T N A) = 0 ∧ Signer.advForgery rel (central F T N A) = 0 := by
    generalize central F T N A = B at c ⊢
    exact ⟨no_machinery c rel, no_key c rel⟩
  rw [limit, z.1, z.2, no_collision_of F T N A mute, mul_zero, Steady.size]
attribute [local irreducible] Mute Leaves in
/-- The limit is small for a program that calls the PRF in superposition under a shown key, although its shadow reads 2 ^ 512 points. -/
theorem probe_small (i j f) (long : Long f.sig) (rel ε q d h M) :
    limit F T N (probe F T N i j f).shadow rel ε q d h M = size q d h M ε :=
  have s := shape F T N (probe F T N i j f) i univ
    (fun (r : Option (History E)) (view : Digest) => call (Move.oracle (S := scheme F T N)
      (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) f (by intro _; rfl)
    (fun _ _ => mute_call F T N (.oracle _) fun _ _ _ e => nomatch e)
  small_of F T N _ f long (fun x => (s x).1) (fun x => (s x).2) rel ε q d h M
end
attribute [local irreducible] Law.Calls Quantum.Attacker.shadow limit in
theorem met : Met := fun _ _ _ _ i j f => ⟨(probe_caps i j f).1, (probe_caps i j f).2, fun x => once (x := .corrupt i) (probe_shadow i j f x),
  fun two => falls_surely two (probe_shadow i j f), probe_small _ _ _ i j f, pointwise⟩
/-- The program begins with a draw. -/
def Draws {Q α : Type} {R : Q → Type} : Prog Q R α → Prop | .draw .. => True | _ => False
theorem draws (n N) (o c) : ¬ (Wide.imitate F n N).Profile Wide.Call.isOra o c := fun h => by
  obtain ⟨f, e, w⟩ := h (.ora (.inr (0, .gate 0 0 0 0))) (.above (Classical.arbitrary _), { (Wide.Memory.start : Wide.Memory E) with keys := fun _ => some 0 },
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩) rfl
  have d := congrArg Draws e
  simp only [Wide.imitate, Wide.Code.serve, Wide.Code.oracle, if_true] at d
  cases f with
  | ret a => exact d.mp trivial
  | draw q g => exact w 0
  | ask x g => exact d.mp trivial
theorem sends (n c) : ¬ (Sums.toSign E n).Profile Sums.Steady.looks Signer.Call.isOra c := fun h => by
  obtain ⟨f, e, w⟩ := h (.look ⟨0, 0, .unlock, ⟨0, 0, 0⟩⟩) (.above (Classical.arbitrary _), { (Sums.Tries.start : Sums.Tries _) with fallen := univ },
    ⟨fun _ => none, [], fun _ => none, fun _ => some (0, 0)⟩) rfl
  simp only [Sums.toSign, Sums.Code.serve, mem_univ, if_true] at e
  cases f with
  | ret a => cases e
  | draw q g => exact w 0
  | ask x g =>
    obtain rfl : Sum.inl (Signer.Call.round (.string (0, 0) 0)) = x := by injection e
    exact nomatch (w 0).1
end Graupel.Adaptive.Steady
