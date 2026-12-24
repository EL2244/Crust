import Graupel.Adaptive.Quantum.Witness.AfterMoreGames
import Graupel.Adaptive.Quantum.Witness.AfterMoreProbe
import Graupel.Adaptive.Quantum.Witness.StrongProbe
/-! # After an altered dealer: hashes against points, a call in superposition on seeds, and private cells that count -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof KeySeed
open Common (Layer Nothing)
open Graupel.Adaptive.Strong (hashGoal)
open Graupel.Proof.Solver (Lifts)
open Graupel.Tamper.Release (Test Opens)
set_option exponentiation.threshold 600
namespace Seeking
section
open Graupel.Control
theorem off_hash_off_point (E : Evaluator) (F : Primitives E) (T N : ℕ) (test : Test E) (A : Adversary dealer F T N) :
    (fromKeys dealer F T N test (hashGoal F T N)).chance (fun y => (fun f => (f, f.sig)) <$> A y) ≤
      Strong.forge F T N test (Strong.Control.copies F T N 1 A) := by
  have a := Hash.hashes_le F T N (fun y => (fun f : Forgery types => (f, f.sig)) <$> A y) test
  have b : Strong.success F T N Opens (Hash.twiceGoal F T N) (fun y => (fun f : Forgery types => (f, f.sig)) <$> A y) = 0 := by
    unfold Strong.success
    simp only [Proof.Text.serve_map, bind_map_left, Hash.twiceGoal, ne_eq, not_true_eq_false, and_false]
    refine chance_zero _ fun g => sure_bind.2 (sure_all _ fun y => sure_bind.2 (sure_all _ fun r => sure_map.2
      (sure_bind.2 (sure_all _ fun _ => sure_bind.2 (sure_all _ fun _ => fun u => u.2.2)))))
  have c : (listing F T N false).run (fun y => (fun f : Forgery types => (f, f.sig)) <$> A y) = Strong.Control.copies F T N 1 A := by
    rw [Hash.run_listing]; funext y; simp only [Strong.Control.copies, Functor.map_map]; rfl
  rw [b, add_zero, c] at a
  exact a
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
section
open Graupel.Proof.Whole (sided costs_add costs_right)
theorem not_free_of {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (B : Quantum.Attacker I Q R α) (l f out)
    (tree : ∀ y, B.tree y = .layer l f (.ret out)) (i : I') (ne : ∀ x, Nonempty (R' x))
    (c1 : Proof.Whole.Costs (sided (fun _ => 0) 1) (L.first i) 3) (c0 : Proof.Whole.Costs (sided (fun _ => 1) 0) (L.first i) 0)
    (bad : ∀ s, ∃ x, ¬ Law.Plain (Proof.Solver.oracles fun _ => false) (Prod.fst <$> (f x).serve L.host s) 0) (a) (q d M m : ℕ) (three : 3 ≤ M) :
    ¬ Lifts L (fun _ => false) B a 0 q d M m := fun h => by
  have quiet : Law.Calls (Graupel.Proof.Solver.messages (Z := L.Z) fun _ : Q' => false) (L.first i) 0 := by
    generalize L.first i = p at c0
    induction p with
    | ret _ => trivial
    | draw _ _ ih => exact fun b mb => ih b (c0 b mb)
    | ask y _ ih =>
      rcases y with y | y
      · exact absurd c0.1 (by show ¬ 1 ≤ 0; omega)
      · exact ⟨le_rfl, fun r => ih r (by simpa using c0.2 r)⟩
  obtain ⟨b, N', h', u⟩ := Adaptive.Strong.Control.Probe.reach (c := Proof.Solver.oracles fun _ => false) (c' := Graupel.Proof.Solver.messages fun _ => false)
    (fun | .inl x => ne x | .inr z => ⟨(L.ν z).support_nonempty.some⟩) (sided (fun _ => 0) 1)
    (by rintro (_ | _) e; exacts [absurd e Bool.false_ne_true, Nat.le_refl 1]) _ (L.first i) _ M M c1 quiet three (h.1.1.2 i)
  rw [tree] at u
  obtain ⟨x, hx⟩ := bad b.2
  exact hx (u.1 x)
theorem first_msis (w e) (i) : Proof.Whole.Costs (sided w e) ((Solver.msis F T N).first i) (e * 3 + 0) :=
  costs_add (costs_right ((Strong.Count.pays_toMsis dealer F T N 2 (w := w) (e := e)).first i)) fun _ => trivial
theorem first_kept (w e) (i) : Proof.Whole.Costs (sided w e)
    (((privately (Given E) (Forgery types × Sig) (Reply dealer F T N)).comp (Solver.msis F T N)).first i) (e * 3 + 0 + 0) :=
  costs_add (costs_right (first_msis F T N w e i)) fun _ => trivial
theorem reader_caps (f : Forgery types) (s) : (reader F T N (f, s)).Caps (isOracle F T N) 1 1 1 0 :=
  ⟨Adaptive.Steady.probe_mass (F := F) (T := T) (N := N) 0 0 f,
    fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩
/-- Control: the solver of MSIS by hashes does not lift with routines that call nothing. -/
theorem not_free (x a) (q d M m : ℕ) (three : 3 ≤ M) : ¬ Lifts (Solver.msis F T N) (fun _ => false) (reader F T N x) a 0 q d M m :=
  not_free_of (Solver.msis F T N) (reader F T N x) univ
    (fun view : Digest => call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (0, .gate 0 1 view 1)))))) x (by intro _; rfl)
    (Classical.arbitrary _) (fun _ => inferInstance) (first_msis F T N _ 1 _) (first_msis F T N _ 0 _)
    (by rintro ⟨u, a, c, _ | _, κ, g, r⟩ <;> exact ⟨(0 : Digest), fun u => absurd u.2.1 (Nat.lt_irrefl 0)⟩) a q d M m three
/-- Control on seeds: below the layer that keeps the two oracles, a call on all seeds is not free either. -/
theorem not_free_seeds (x : Forgery types × Sig) (a) (q d M m : ℕ) (three : 3 ≤ M) :
    ¬ Lifts ((privately (Given E) (Forgery types × Sig) (Reply dealer F T N)).comp (Solver.msis F T N)) (fun _ => false)
      (KeySeed.probe (Given E) (Reply dealer F T N) x) a 0 q d M m :=
  not_free_of ((privately (Given E) (Forgery types × Sig) (Reply dealer F T N)).comp (Solver.msis F T N))
    (KeySeed.probe (Given E) (Reply dealer F T N) x) univ (fun ξ : Key => call (Sum.inr (Expand.seed ξ))) x (by intro _; rfl)
    (Classical.arbitrary _) (fun _ => inferInstance) (first_kept F T N _ 1 _) (first_kept F T N _ 0 _)
    (fun _ => ⟨(0 : Key), fun u => absurd u.2.1 (Nat.lt_irrefl 0)⟩) a q d M m three
end
open Graupel.Adaptive.After.Control
/-- No path, inside supports or not, sends a step. -/
def Calm {α : Type} : Prog (Call dealer F T N ⊕ Expand) (Two (Reply dealer F T N) Expand.Ans) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Calm (k b)
  | .ask x k => (∀ i run y, x ≠ .inl (.inl (.inl (.step i run y)))) ∧ ∀ r, Calm (k r)
theorem Calm.bind {α β : Type} {p : Prog _ _ α} {k : α → Prog _ _ β} (h : Calm F T N p) (h' : ∀ a, Calm F T N (k a)) : Calm F T N (p >>= k) := by
  induction p with
  | ret a => exact h' a
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calm_each {β : Type} : ∀ n (p : Fin n → Prog _ _ β), (∀ j, Calm F T N (p j)) → Calm F T N (each n p)
  | 0, _, _ => trivial
  | n + 1, _, w => Calm.bind F T N (w 0) fun _ => Calm.bind F T N (calm_each n _ fun j => w j.succ) fun _ => trivial
theorem mute_draw {α β : Type} (μ : PMF β) (k : β → Player dealer F T N α) (h : ∀ b, Mute F T N (k b)) : Mute F T N (.draw μ k) :=
  fun s e b => h b s e
theorem mute_keeps {α : Type} (P : α → Prop) (p : Prog _ _ α) (h : Calm F T N p) (l : Leaves P p) :
    ∀ t, Mute F T N (p.serve (keeps Expand.dist) t) ∧ Leaves (fun r => P r.1) (p.serve (keeps Expand.dist) t) := by
  induction p with
  | ret a => exact fun _ => ⟨fun _ e => e, l⟩
  | draw μ k ih => exact fun t => ⟨mute_draw F T N μ _ fun b => (ih b (h b) (l b) t).1, fun b => (ih b (h b) (l b) t).2⟩
  | ask x k ih =>
    intro t
    rcases x with x | z
    · exact ⟨Mute.bind (k := fun r => (k r).serve (keeps Expand.dist) t) (mute_call F T N x fun i run y e => h.1 i run y (by rw [e]))
        fun r => (ih r (h.2 r) (l r) t).1, fun r => (ih r (h.2 r) (l r) t).2⟩
    · show Mute F T N (keeps Expand.dist (.inr z) t >>= fun r => (k r.1).serve (keeps Expand.dist) r.2) ∧
        Leaves _ (keeps Expand.dist (.inr z) t >>= fun r => (k r.1).serve (keeps Expand.dist) r.2)
      have m : Mute F T N (keeps (V := Reply dealer F T N) Expand.dist (.inr z) t) := by
        simp only [keeps]
        cases t z with
        | some v => exact fun _ e => e
        | none => exact mute_draw F T N _ _ fun v _ e => e
      exact ⟨m.bind fun r => (ih r.1 (h.2 _) (l _) _).1, (Adaptive.Control.top _).bind fun r _ => (ih r.1 (h.2 _) (l _) _).2⟩
theorem seeker_caps (d i f) : (seeker F T N d i f).Caps (Sum.elim (isOracle F T N) fun _ => true) 1 1 1 0 :=
  ⟨KeySeed.probe_mass (I := Unit) (Q := Empty) (R := Nothing) (a := ()), fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩⟩⟩⟩
attribute [local irreducible] Law.Calls in
theorem seeker_moves (d i f x) : Law.Calls (Sum.elim (!isOracle F T N ·) fun _ => false) ((seeker F T N d i f).shadow x) 3 :=
  Steady.thrice (seeker F T N d i f) (.inl (.inl (.inl (.corrupt i)))) (.inl (.inr ())) (.inl (.inl (.inr d))) univ
    (fun ξ : Key => call (Sum.inr (Expand.seed ξ))) _ (by intro _; rfl) (fun _ => by with_unfolding_all exact ⟨le_rfl, fun _ => trivial⟩) x
theorem shape' (B : Quantum.Attacker (Given E) (Call dealer F T N ⊕ Expand) (Two (Reply dealer F T N) Expand.Ans) (Forgery types × Sig)) (x y z l r a)
    (e : ∀ i, B.tree i = .ask x fun _ => .ask y fun _ => .ask z fun _ => .layer l r (.ret a))
    (hx : ∀ i run u, x ≠ .inl (.inl (.inl (.step i run u)))) (hy : ∀ i run u, y ≠ .inl (.inl (.inl (.step i run u))))
    (hz : ∀ i run u, z ≠ .inl (.inl (.inl (.step i run u)))) (w : ∀ u, Calm F T N (r u)) (i) :
    Calm F T N (B.shadow i) ∧ Leaves (· = a) (B.shadow i) := by
  unfold Quantum.Attacker.shadow; rw [e]
  have ev : Calm F T N (Quantum.every r) := by
    unfold Quantum.every; exact Calm.bind F T N (k := fun v => .ret _) (calm_each F T N _ _ fun _ => w _) fun _ => trivial
  exact ⟨⟨hx, fun _ => ⟨hy, fun _ => ⟨hz, fun _ => Calm.bind F T N (k := fun _ => .ret a) ev fun _ => trivial⟩⟩⟩,
    fun _ _ _ => (Adaptive.Control.top _).bind fun _ _ => rfl⟩
attribute [local irreducible] Mute Leaves Calm Quantum.Attacker.shadow limit in
/-- On seeds, with a call in superposition after a change, all advantages in the bound by hashes are 0. -/
theorem seeker_small (d i) (f : Forgery types) (l : ¬ Common.size (centred f.sig.z) < 524288 - 196) (q p h M : ℕ) (ε) :
    let c := calls (q + (h + 11)) M; let D := p * q + c
    limit F T N (advantage Graupel.generator) (World.rom.nma65 true) (unseeded (seeker F T N d i f).shadow) q p h M ε =
      D * c / 2 ^ 379 + Adaptive.Steady.bound D ε 0 0 0 := by
  have s (x) := shape' F T N (seeker F T N d i f) (.inl (.inl (.inl (.corrupt i)))) (.inl (.inr ())) (.inl (.inl (.inr d))) univ
    (fun ξ : Key => call (Sum.inr (Expand.seed ξ))) (f, f.sig) (by intro _; rfl) (fun _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)
    (fun _ _ _ e => nomatch e) (fun _ => by with_unfolding_all exact ⟨fun _ _ _ e => (nomatch e), fun _ => trivial⟩) x
  have t (x) := mute_keeps F T N _ _ (s x).1 (s x).2 fun _ => none
  exact Probe.quiet F T N f l (fun x => Mute.bind (k := fun r => .ret r.1) (t x).1 fun _ => by with_unfolding_all exact fun _ e => e)
    (fun x => (t x).2.bind fun r u => by with_unfolding_all exact u) q p h M ε
end Seeking
theorem offHashOffPoint : OffHashOffPoint := Seeking.off_hash_off_point
attribute [local irreducible] Law.Calls Quantum.Attacker.shadow limit in
theorem sought : Sought := fun _ F T N d i f =>
  ⟨Seeking.seeker_caps F T N d i f, Seeking.seeker_moves F T N d i f, fun l => Seeking.seeker_small F T N d i f l⟩
theorem notFree : NotFree := fun _ F T N x => ⟨Seeking.reader_caps F T N x.1 x.2, fun a q d M m three =>
  ⟨Seeking.not_free F T N x a q d M m three, Seeking.not_free_seeds F T N x a q d M m three⟩⟩
end Graupel.Adaptive.After.More
