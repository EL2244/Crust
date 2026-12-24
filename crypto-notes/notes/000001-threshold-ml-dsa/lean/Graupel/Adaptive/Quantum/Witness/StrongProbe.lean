import Graupel.Adaptive.Quantum.Proof.Strong.More
import Graupel.Adaptive.Quantum.Witness.Programs
import Graupel.Adaptive.Quantum.Witness.StrongAfterSpec
import Graupel.Adaptive.Quantum.Witness.StrongSmall
/-! # The strong forms under adaptive corruption: programs with a call in superposition, and wins on seeds -/
noncomputable section
namespace Graupel.Adaptive.Strong.Control.Probe
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.Control Graupel.KeySeed Graupel.Proof
open Common (Layer)
open Graupel.Proof.Solver (Lifts capped served oracles)
set_option exponentiation.threshold 600
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
theorem probe_caps (i j) (a : α) (f : Forgery types) : (probe F T N i j a).Caps Move.isOracle 1 1 1 0 ∧ ¬ (probe F T N i j a).Caps Move.isOracle 1 0 1 0 :=
  ⟨⟨Steady.probe_mass (F := F) (T := T) (N := N) i j f, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩⟩,
    fun h => absurd ((h.2 (.above (Classical.arbitrary _), fun _ => none)).2 none).2.1 (show ¬ #(univ : Finset (Fin 1)) ≤ 0 by decide)⟩
theorem shape (B : Strong.Player F T N α) (i) (l) (r : Option (History E) → B.S.X → Adaptive.Control.Player F T N B.S.V) (f : α)
    (e : ∀ x, B.tree x = .ask (.corrupt i) fun b => .layer l (r b) (.ret f)) (w : ∀ b y, Mute F T N (r b y)) (x) :
    Mute F T N (B.shadow x) ∧ Leaves (· = f) (B.shadow x) := by
  unfold Quantum.Attacker.shadow; rw [e]
  have ret {β : Type} (a : β) : Mute F T N (.ret a) := fun _ => rfl
  have mp {β γ : Type} (g : β → γ) (p : Adaptive.Control.Player F T N β) (h : Mute F T N p) : Mute F T N (g <$> p) :=
    Mute.bind (k := fun v => .ret (g v)) h fun _ => ret _
  have ev (b) : Mute F T N (Quantum.every (r b)) := by
    unfold Quantum.every; exact mp _ _ (Steady.mute_each F T N _ _ fun _ => w b _)
  have lay (b) : Mute F T N ((Quantum.Tree.layer l (r b) (.ret f)).shadow B.start) := Mute.bind (k := fun _ => .ret f) (ev b) fun _ => ret _
  exact ⟨Mute.bind (k := fun b => (Quantum.Tree.layer l (r b) (.ret f)).shadow B.start)
    (mute_call F T N (.corrupt i) fun _ _ _ e => nomatch e) lay, fun b => (Adaptive.Control.top _).bind fun _ _ => rfl⟩
attribute [local irreducible] Mute Leaves in
theorem probe_shape (i j) (a : α) (x) : Mute F T N ((probe F T N i j a).shadow x) ∧ Leaves (· = a) ((probe F T N i j a).shadow x) :=
  shape F T N (probe F T N i j a) i univ
    (fun (r : Option (History E)) (view : Digest) => call (Move.oracle (S := scheme F T N)
      (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) a (by intro _; rfl)
    (fun _ _ => mute_call F T N (.oracle _) fun _ _ _ e => nomatch e) x
attribute [local irreducible] Law.Calls in
theorem probe_moves (i j) (a : α) (x) : Law.Calls (!Move.isOracle ·) ((probe F T N i j a).shadow x) 1 :=
  Steady.once (x := .corrupt i) (Steady.asks_then (probe F T N i j a) (.corrupt i) univ (fun (r : Option (History E)) (view : Digest) => call (Move.oracle (S := scheme F T N)
    (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) a (by intro _; rfl) (fun _ _ => Steady.oracle_silent _) x)
theorem limit_void (A : Adversary F T N) (mute : ∀ x, Mute F T N (A x)) (out : ∀ x, Leaves (·.sig.ct = []) (A x)) (D ε) :
    limit F T N A D ε = Steady.bound D ε 0 0 0 := by
  have a : ∀ i, Leaves Control.Void ((front F T N).run A i) := Graupel.Key.leaves_run (front F T N) out fun a s h => by
    show Control.Void (if Common.weight a.sig.h ≤ 55 then some (a.msg, a.sig) else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact h, nofun]
  have b : ∀ i, Leaves Control.Void ((Wide.Steady.imitate F T N).run ((front F T N).run A) i) :=
    Graupel.Key.leaves_run (Wide.Steady.imitate F T N) a fun a s h => (show Control.Void a from h)
  have c : ∀ i, Leaves Control.Void (Steady.central F T N A i) := Graupel.Key.leaves_run (Sums.Steady.toSign E T) b fun a s h => (show Control.Void a from h)
  have z : machinery (Steady.central F T N A) = 0 ∧ advForgery (Steady.central F T N A) = 0 := by
    generalize Steady.central F T N A = B at c ⊢
    exact ⟨Control.no_machinery c, Control.no_key c⟩
  rw [limit, z.1, z.2, Steady.no_collision_of F T N A mute, mul_zero]
theorem quiet (A : Threshold.Adversary (scheme F T N) Many) (h : Threshold.Holding types) (msg : Bytes) (n D ε)
    (s : ∀ x, Mute F T N (A x) ∧ Leaves (· = ((h, msg, []) : Many)) (A x)) : World.rom.msis65 ((msis F T N n).run A) = 0 ∧
    limit F T N ((sorted F T N n).run A) D ε = Steady.bound D ε 0 0 0 := by
  have sift (x) : (sifting F T N n).run A x = A x >>= fun a => ((fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
      (a.2.2.take n).mapM fun s => (·, s) <$> accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 x.1.pk a.2.1 s).via (Control.hashing F T N) := by
    refine Control.run_ending F T N (fun pk (a : Many) => (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
      (a.2.2.take n).mapM fun s => (·, s) <$> accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 pk a.2.1 s) (fun hash pk a => ?_) _ x
    rw [Hop.via_map]
    congr 1
    induction a.2.2.take n with
    | nil => rfl
    | cons s l ih =>
      rw [List.mapM_cons, List.mapM_cons, Hop.via_bind, ih]
      simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, accepts, verify, recompute, digest, via_call]
  have e (x) : Leaves (fun a : Many => a.2.2 = []) ((sifting F T N n).run A x) := by
    rw [sift]
    refine (s x).2.bind fun a u => ?_
    subst u
    simp only [List.take_nil]
    exact rfl
  have m (x) : Mute F T N ((sifting F T N n).run A x) := by
    rw [sift]; exact (s x).1.bind fun _ => Control.mute_hash F T N _
  have packed (x) : (packing F T N n).run ((sifting F T N n).run A) x = (sifting F T N n).run A x >>= fun a =>
      (OneMore.Up.boxed a <$> OneMore.marked n (call : Bytes → Prog Bytes (fun _ => Out) Out) x.1.pk a).via (Control.hashing F T N) :=
    Control.run_ending F T N (fun pk a => OneMore.Up.boxed a <$> OneMore.marked n (call : Bytes → Prog Bytes (fun _ => Out) Out) pk a)
      (fun hash pk a => by rw [Hop.via_map, OneMore.Up.via_marked]; simp only [via_call]; rfl) _ x
  refine ⟨(congrArg _ (Hop.composes ..)).trans (Control.no_msis F T N n fun x => (e x).mono fun a u => ⟨0, by simp [u]⟩), ?_⟩
  refine limit_void F T N _ (fun x => ?_) (fun x => ?_) D ε
  · refine (congrArg (Mute F T N) ((congrFun (Hop.composes ..) x).trans (packed x))).mpr ((m x).bind fun _ => Control.mute_hash F T N _)
  · refine (congrArg (Leaves _) ((congrFun (Hop.composes ..) x).trans (packed x))).mpr ((e x).bind fun a u => ?_)
    obtain ⟨o, mm, L⟩ := a
    obtain rfl : L = [] := u
    simp only [OneMore.marked, List.take_nil]
    show (OneMore.Up.boxed _ []).sig.ct = []
    unfold OneMore.Up.boxed
    dsimp only
    split_ifs <;> rfl
attribute [local irreducible] Mute Leaves Law.Calls Quantum.Attacker.shadow limit in
/-- A program with one call in superposition meets all premises of ByPoints, not with no slot, and all terms are 0. -/
theorem probed' (i j) (h : Threshold.Holding types) (msg : Bytes) (f : Forgery types) (n D ε) : let B := probe F T N i j ((h, msg, []) : Many)
    B.Caps Move.isOracle 1 1 1 0 ∧ ¬ B.Caps Move.isOracle 1 0 1 0 ∧ (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) 1) ∧
    (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) ∧ World.rom.msis65 ((msis F T N n).run B.shadow) = 0 ∧
    limit F T N ((sorted F T N n).run B.shadow) D ε = Steady.bound D ε 0 0 0 :=
  have s := probe_shape F T N i j ((h, msg, []) : Many)
  ⟨(probe_caps F T N i j _ f).1, (probe_caps F T N i j _ f).2, probe_moves F T N i j _,
    fun x => (s x).2.mono fun a u => by subst u; exact Nat.zero_le _, quiet F T N _ h msg n D ε s⟩

section
variable {Q β γ : Type} {R : Q → Type} {S : Quantum.Regs} {c c' o : Q → Bool} {ok : Prog Q R S.V → Prop} {a : γ} {q d m : ℕ}
/-- Behind a classical start with few calls, some branch reaches the tree that follows, in spite of the two stops. -/
theorem reach (ne : ∀ x, Nonempty (R x)) (w : Q → ℕ) (hw : ∀ x, c x → 1 ≤ w x) (k : β → Quantum.Tree S Q R γ) (p : Prog Q R β) :
    ∀ n N h, Whole.Costs w p n → Law.Calls c' p 0 → n ≤ N → (((Quantum.after p k).cut c a N).cut c' a m).Caps o ok q d h →
      ∃ b N' h', (((k b).cut c a N').cut c' a m).Caps o ok q d h' := by
  induction p with
  | ret b => exact fun _ N h _ _ _ u => ⟨b, N, h, u⟩
  | draw p f ih =>
    intro n N h s s' l u
    obtain ⟨b, mb⟩ := p.support_nonempty
    exact ih b n N h (s b mb) (s' b mb) l (u b mb)
  | ask x f ih =>
    intro n N h s s' l u
    obtain ⟨r⟩ := ne x
    have nc : c' x = false := by have := s'.1; cases e : c' x <;> simp_all
    have s'' : Law.Calls c' (f r) 0 := by simpa using s'.2 r
    simp only [Quantum.after, Quantum.Tree.cut] at u
    by_cases e : c x
    · have : N ≠ 0 := by have := hw x e; have := s.1; omega
      simp only [e, this, if_true, if_false, Quantum.Tree.cut, nc, Bool.false_eq_true] at u
      exact ih r _ _ _ (s.2 r) s'' (by have := hw x e; have := s.1; omega) (u.2 r)
    · simp only [e, if_false, Quantum.Tree.cut, nc, Bool.false_eq_true] at u
      exact ih r _ _ _ (s.2 r) s'' (by omega) (u.2 r)
end
theorem reader_caps (a : α) (f : Forgery types) : (reader F T N a).Caps Move.isOracle 1 1 1 0 :=
  ⟨Steady.probe_mass (F := F) (T := T) (N := N) 0 0 f,
    fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩
attribute [local irreducible] Law.Calls in
theorem reader_moves (a : α) (x) : Law.Calls (!Move.isOracle ·) ((reader F T N a).shadow x) 0 :=
  KeySeed.layer_zero (S := (reader F T N a).S) univ _ a _ fun _ => Steady.oracle_silent _
theorem probe_served (i j) (a : α) (two : 2 ≤ T) :
    (model F T N).adv (.random Query.law) ∅ (fun _ g => pure (g.log.Corrupt i)) (probe F T N i j a).shadow = 1 :=
  Steady.falls_surely two (Steady.asks_then (probe F T N i j a) (.corrupt i) univ (fun (r : Option (History E)) (view : Digest) =>
    call (Move.oracle (S := scheme F T N) (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) a (by intro _; rfl)
    (fun _ _ => Steady.oracle_silent _))

theorem not_free_named (n) (x : Many) (a) (q d M m : ℕ) (three : 3 ≤ M) : ¬ Lifts (msis F T N n) (fun _ => false) (reader F T N x) a 0 q d M m := fun h => by
  have i : Rho × Mat := Classical.arbitrary _
  have p := (Count.pays_sifting F T N (d := 1) (g := 16384 * 1) (e := 1) n).comp (Count.pays_toMsis F T N n (w := fun _ => 0) (e := 1))
  have p' := (Count.pays_sifting F T N (d := 0) (g := 16384 * 0) (e := 0) n).comp (Count.pays_toMsis F T N n (w := fun _ => 1) (e := 0))
  have quiet : Law.Calls (Graupel.Proof.Solver.messages (Z := (msis F T N n).Z) fun _ : Bytes => false) ((msis F T N n).first i) 0 := by
    have := p'.first i
    unfold msis
    generalize ((sifting F T N n).comp (toMsis F T N n)).first i = f at this
    simp only [zero_mul, add_zero] at this
    induction f with
    | ret _ => trivial
    | draw _ _ ih => exact fun b mb => ih b (this b mb)
    | ask y _ ih =>
      rcases y with y | y
      · exact absurd this.1 (by show ¬ 1 ≤ 0; omega)
      · exact ⟨le_rfl, fun r => ih r (by simpa using this.2 r)⟩
  obtain ⟨b, N', h', u⟩ := reach (c := oracles fun _ => false) (c' := Graupel.Proof.Solver.messages fun _ => false)
    (fun | .inl _ => inferInstance | .inr z => ⟨((msis F T N n).ν z).support_nonempty.some⟩) (Whole.sided (fun _ => 0) 1)
    (by rintro (_ | _) e; exacts [absurd e Bool.false_ne_true, Nat.le_refl 1]) _ ((msis F T N n).first i) _ M M (p.first i) quiet three (h.1.1.2 i)
  exact absurd (u.1 (0 : Digest)).2.1 (Nat.lt_irrefl 0)
section
open Graupel.Control
open Graupel.OneMore (marked)
theorem quiet_hashes (A : Threshold.Adversary (scheme F T N) (Forgery types × Sig)) (f : Forgery types) (l : Long f.sig) (D ε)
    (s : ∀ x, Mute F T N (A x) ∧ Leaves (· = (f, f.sig)) (A x)) : World.rom.msis65 ((msisBoth F T N).run A) = 0 ∧
    limit F T N ((alone F T N).run A) D ε = Steady.bound D ε 0 0 0 := by
  let box (k) (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) (Forgery types) := OneMore.Up.boxed a <$> marked k call pk a
  have packed (k) (B) (i) : (packing F T N k).run B i = B i >>= fun a => (box k i.1.pk a).via (hashing F T N) :=
    run_ending F T N (box k) (fun hash pk a => by rw [Hop.via_map, OneMore.Up.via_marked]; simp only [via_call]; rfl) B i
  have listed (f : Forgery types × Sig → Many) (B) (i) : (ending F T N fun _ _ y => pure (f y)).run B i = B i >>= fun y => pure (f y) :=
    run_ending F T N (fun _ y => pure (f y)) (fun _ _ _ => rfl) B i
  have refuse (pk m) {s : Sig} (l : Long s) : Leaves Not (accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 pk m s) :=
    Leaves.bind (P := Not) (refused _ _ _ (.inl l)) fun _ h e => h e.1
  refine ⟨(congrArg _ (Hop.composes ..)).trans (no_msis F T N 2 fun i => ?_), limit_void F T N _ (fun i => ?_) (fun i => ?_) D ε⟩
  · refine (congrArg (Leaves _) (listed _ _ i)).mpr ((s i).2.bind fun y u => ?_)
    subst u; exact ⟨f.sig.z, by simp⟩
  · refine (congrArg (Mute F T N) ((congrFun (Hop.composes ..) i).trans (packed 1 _ i))).mpr (Mute.bind ?_ fun _ => mute_hash F T N _)
    exact (congrArg (Mute F T N) (listed _ _ i)).mpr ((s i).1.bind fun _ _ => rfl)
  · refine (congrArg (Leaves _) ((congrFun (Hop.composes ..) i).trans (packed 1 _ i))).mpr ?_
    refine Leaves.bind (P := (· = ((f.origin, f.msg, [f.sig]) : Many))) ((congrArg (Leaves _) (listed _ _ i)).mpr ((s i).2.bind fun y u => by subst u; rfl)) fun a u => ?_
    subst u
    refine Release.via_leaves _ ?_
    refine Commit.leaves_then (P := fun m : List (Prop × OneMore.High × Sig) => ∃ e ∈ m, ¬ e.1) ?_ fun m ⟨e, v, u⟩ => if_neg fun c => u (c.1 e v)
    exact Commit.leaves_bind (P := fun e : Prop × OneMore.High × Sig => ¬ e.1)
      ((refuse _ _ l).bind fun v u => (Adaptive.Control.top _).bind fun _ _ => u) fun e u => ⟨e, .head _, u⟩
attribute [local irreducible] Mute Leaves Law.Calls Quantum.Attacker.shadow limit in
theorem probed_hashes (i j) (f : Forgery types) (l : Long f.sig) (D ε) : let B := probe F T N i j (f, f.sig)
    B.Caps Move.isOracle 1 1 1 0 ∧ (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) 1) ∧ World.rom.msis65 ((msisBoth F T N).run B.shadow) = 0 ∧
    limit F T N ((alone F T N).run B.shadow) D ε = Steady.bound D ε 0 0 0 :=
  ⟨(probe_caps F T N i j _ f).1, probe_moves F T N i j _, quiet_hashes F T N _ f l D ε (probe_shape F T N i j (f, f.sig))⟩
end
/-- Each win on ciphertexts carries over to the game on seeds, up to the classical loss. So that game can be won. -/
theorem seeded_wins (win : List Mark → Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) (k : ℕ) :
    success F T N win A - loss 0 k ≤ (fromKeys F T N false win).seeded k fun i => (A i).via fun x => call (Sum.inl x) := by
  have none (p : Adaptive.Control.Player F T N α) : Law.Calls Sum.isRight
      (p.via fun x => call (R := Two Move.Reply Expand.Ans) (Sum.inl x)) 0 := by
    induction p with
    | ret _ => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask x _ ih => exact ⟨le_rfl, fun r => ih r⟩
  obtain ⟨c, c'⟩ := converse _ _ _ _ _ _ (fromKeys F T N false win) (fun i => (A i).via fun x => call (Sum.inl x)) 0 k fun i => none _
  have e : unseeded (R := Move.Reply) (fun i => (A i).via fun x => call (Sum.inl x)) = A := funext fun _ => Standard.aside_up _ _
  rw [← ((tied E F T N).2 α win A).1]
  erw [e] at c
  exact c.trans c'
end Graupel.Adaptive.Strong.Control.Probe
namespace Graupel.Adaptive
attribute [local irreducible] Common.Leaves Common.Law.Calls Quantum.Attacker.shadow Strong.limit
theorem Strong.Control.probed : Strong.Control.Probed := fun _ F T N i j D ε => by
  refine ⟨fun h msg n => ?_, fun f l => Strong.Control.Probe.probed_hashes F T N i j f l D ε⟩
  obtain ⟨a, b, c, d, e, f⟩ := Strong.Control.Probe.probed' F T N i j h msg ⟨h, msg, Reuse.void⟩ n D ε
  exact ⟨a, b, c, d, e, f, Strong.Control.Probe.probe_served F T N i j _⟩
theorem Strong.Control.notFree : Strong.Control.NotFree := fun _ F T N n x =>
  ⟨Strong.Control.Probe.reader_caps F T N x ⟨x.1, [], Reuse.void⟩, Strong.Control.Probe.reader_moves F T N x,
    Strong.Control.Probe.not_free_named F T N n x⟩
theorem After.Strong.Control.seededWins : After.Strong.Control.SeededWins := fun _ F T N _ => Strong.Control.Probe.seeded_wins F T N
end Graupel.Adaptive
