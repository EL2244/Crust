import Graupel.Adaptive.Quantum.Proof.SeededStandard
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Solvers
import Graupel.Adaptive.Quantum.Statement.AfterMore
import Graupel.Adaptive.Quantum.Witness.After
/-! # After an altered dealer, by hashes and on seeds: quantum programs for the reductions -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.KeySeed Graupel.Proof
open Common (Layer Nothing Sends)
open Graupel.Adaptive.Steady (small_query)
open Graupel.Adaptive.Steady.Seeds (counted opened calls_opened spends_map spends_mono spends_right calls_right)
open Graupel.Solver (Counted)
set_option exponentiation.threshold 600
namespace Fits
section
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (f : α → β)
/-- The layer that passes every call on and applies f to the output. -/
abbrev mapping (I : Type) (R : Q → Type) : Layer I R α I R β :=
  ⟨Unit, Empty, Nothing, fun e => e.elim, fun i => pure (i, ()), fun x u => (·, u) <$> call (R := Two R Nothing) (Sum.inl x), fun y _ => pure (f y)⟩
variable {f} {L : Layer I R β I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {A : I → Prog Q R α} {k n : ℕ}
theorem profile_mapping : (mapping f I R).Profile o o id := fun x _ u => ⟨call (Sum.inl x), rfl, fun _ => ⟨u, le_rfl, fun _ => trivial⟩⟩
theorem sends_mapping (h : Sends o A n) : Sends o ((mapping f I R).run A) n := by
  have mine (p : Prog Q R α) : ∀ n, Law.Calls (!o ·) p n → (mapping f I R).Mine o (onBelow (!o ·)) p () n := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw q g ih => exact fun n u b m => ih b n (u b m)
    | ask x g ih =>
      intro n u
      by_cases hx : o x
      · exact (if_pos hx).mpr fun r => ih r n (by simpa [hx] using u.2 r)
      · exact (if_neg hx).mpr ⟨u.1, fun r => ih r _ (u.2 r)⟩
  exact Pass.sends_layer profile_mapping fun i => mine _ _ (h i)
/-- Below it, a layer makes the own calls that it makes for the program with the mapped output. -/
theorem counted_mapping (h : Counted L o o' (fun i => f <$> A i) k n) : Counted ((mapping f I R).comp L) o o' A k n := by
  obtain ⟨⟨c, p, e⟩, own⟩ := h
  have mine (p : Prog Q R α) : ∀ s n, L.Mine o (Proof.Solver.oracles o') (f <$> p) s n →
      ((mapping f I R).comp L).Mine o (Proof.Solver.oracles o') p ((), s) n := by
    induction p with
    | ret a => exact fun s n u => calls_right u
    | draw q g ih => exact fun s n u b m => ih b s n (u b m)
    | ask x g ih =>
      intro s n u
      by_cases hx : o x
      · exact (if_pos hx).mpr fun r => ih r s n ((if_pos hx).mp u r)
      · exact (if_neg hx).mpr (spends_map (spends_map (f := fun r : R x × L.σ => ((r.1, ()), r.2))
          (spends_right (spends_mono ((if_neg hx).mp u) fun r m e => ih r.1 r.2 m e))))
  exact ⟨⟨_, Pass.profile_comp profile_mapping p, e⟩, fun i =>
    spends_map (f := fun y : I × L.σ => (y.1, (), y.2)) (spends_right (spends_mono (own i) fun y m e => mine _ _ m e))⟩
theorem sends_map (h : Sends o A n) : Sends o (fun i => f <$> A i) n := fun i => Law.calls_map.2 (h i)
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- What a row needs: a code, counted calls for each program with M messages, and the calls to the problem. -/
structure Fit {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Reply dealer F T N) α I R β) (o : Bool) (k m M own : ℕ) : Prop where
  one : 1 ≤ k
  below : KeySeed.Coded R fun _ => o
  small : KeySeed.Small L.V
  counts : ∀ A, Sends (isOracle F T N) A M → ∃ n ≤ own, Counted L (isOracle F T N) (fun _ => o) A k n
  asks : ∀ A, Sends (isOracle F T N) A M → Sends (fun _ => o) (L.run A) m
variable {F T N} {I Q β : Type} {R : Q → Type} {o : Bool} {k m M own q d h : ℕ}
theorem Fit.row {L : Layer (Given E) (Reply dealer F T N) α I R β} (u : Fit F T N L o k m M own)
    {B : Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) α} (caps : B.Caps (isOracle F T N) 1 q d h)
    (s : Sends (isOracle F T N) B.shadow M) : KeySeed.Coded (Two R L.V) (Proof.Solver.oracles fun _ => o) ∧
      ∀ a, Proof.Solver.Lifts L (fun _ => o) B a k q d (own + k * h) m :=
  let ⟨_, l, c⟩ := u.counts _ s
  ⟨u.below.two u.small, c.row caps l (u.asks _ s)⟩
theorem Fit.kept {L : Layer (Given E) (Reply dealer F T N) α I R β} (u : Fit F T N L o k m M own)
    {B : Quantum.Attacker (Given E) (Call dealer F T N ⊕ Expand) (Two (Reply dealer F T N) Expand.Ans) α}
    (caps : B.Caps (Sum.elim (isOracle F T N) fun _ => true) 1 q d h)
    (s : ∀ x, Law.Calls (Sum.elim (!isOracle F T N ·) fun _ => false) (B.shadow x) M) : Kept F T N B q d h own L o k m :=
  have run (i) := KeySeed.below (privately_run B.shadow) L i
  let ⟨_, l, c⟩ := u.counts (fun i => opened (B.shadow i)) fun i => calls_opened (s i)
  ⟨run, u.below.two (small_box.two u.small), (counted u.one c).row caps l fun i =>
    ((run i).calls_iff _).2 (u.asks _ (fun i => Law.calls_map.2 (aside_calls _ _ M _ (s i))) i)⟩
theorem Fit.listed {L : Layer (Given E) (Reply dealer F T N) Many I R β} (u : Fit F T N L o k m M own) (both : Bool) :
    Fit F T N ((listing F T N both).comp L) o k m M own :=
  ⟨u.one, u.below, small_nothing.comp u.small, fun _ s => let ⟨n, l, c⟩ := u.counts _ (sends_map s); ⟨n, l, counted_mapping c⟩,
    fun A s => (composes _ _ _ _ _ _ _ _ _ _ _ _ (listing F T N both) L A).symm ▸ u.asks _ (sends_mapping s)⟩
variable (F T N M)
theorem small_fresh : KeySeed.Small (Steady.Solver.central dealer F T N).V ∧ KeySeed.Small (Steady.Solver.tableless dealt F T N).V ∧
    KeySeed.Small (Steady.Solver.freshBlocks dealt F T N).V :=
  have c := Steady.small_central (F := F) (T := T) (N := N) dealer
  ⟨c, c.comp small_fixed, (c.comp small_fixed).comp small_label⟩
attribute [local irreducible] Law.Calls in
/-- The reductions for the plain counts. -/
theorem plain (rel : Bool) : let own := Adaptive.Steady.Solver.own M
    Fit F T N (toCollision dealer F T N) false 1 0 M own ∧
    Fit F T N ((Steady.Solver.central dealer F T N).comp (Dealt.toOpening rel)) false 2 1 M own ∧
    Fit F T N ((Steady.Solver.central dealer F T N).comp (Dealt.toCircular rel)) false 2 1 M own ∧
    Fit F T N (Steady.Solver.generator dealt F T N rel) false 2 (2 ^ 64) M own ∧
    (∀ j, Fit F T N (Steady.Solver.lock dealt F T N rel j) false 2 (2 ^ 60 * 768 * 64) M own) ∧
    Fit F T N (Steady.Solver.forger dealt F T N rel) true 2 0 M own := by
  intro own
  have room : 2 ^ 35 * (M + 1) ≤ own := by unfold own Adaptive.Steady.Solver.own; omega
  obtain ⟨c, t, f⟩ := small_fresh F T N
  have top := (small_inner.two small_label).two small_fixed
  have last : KeySeed.Small (toForger rel dealt).V := by cases rel <;> exact small_inner
  refine ⟨⟨le_rfl, .none, small_query, fun _ s => ⟨_, by omega, Steady.Solver.counted_collision F T N s⟩,
      fun _ _ _ => Graupel.Solver.calls_closed _⟩,
    ⟨one_le_two, .none, c.comp top, fun _ s => ⟨_, room, Steady.Solver.counted_table F T N s (Steady.Count.profile_later rel _ _)
      (Steady.Count.pays_later rel _ _)⟩, fun A _ => ?_⟩,
    ⟨one_le_two, .none, c.comp top, fun _ s => ⟨_, room, Steady.Solver.counted_table F T N s (Steady.Count.profile_later rel _ _)
      (Steady.Count.pays_later rel _ _)⟩, fun A _ => ?_⟩,
    ⟨one_le_two, .none, t.comp (small_inner.two small_label), fun _ s => ⟨_, room, Steady.Solver.counted_generator dealt F T N rel s⟩, fun A _ => ?_⟩,
    fun j => ⟨one_le_two, .none, (f.comp small_nothing).comp small_inner, fun _ s => ⟨_, room, Steady.Solver.counted_lock dealt F T N rel s j⟩,
      fun A _ => ?_⟩,
    ⟨one_le_two, KeySeed.Small.const Out, (f.comp small_nothing).comp last,
      fun _ s => ⟨_, room, Steady.Solver.counted_forger dealt F T N rel s⟩, fun _ _ _ => calls_none _⟩⟩
  · exact (Steady.Solver.run_table F T N A (Dealt.toOpening rel)).symm ▸ fun _ => (asks_dealt rel _).1
  · exact (Steady.Solver.run_table F T N A (Dealt.toCircular rel)).symm ▸ fun _ => (asks_dealt rel _).2
  · rw [Steady.Solver.run_generator dealt F T N rel A]; exact fun _ => asks_blocks rel dealt _
  · rw [Steady.Solver.run_lock dealt F T N rel A]; exact fun _ => asks_lock dealt rel _ j
attribute [local irreducible] Law.Calls in
/-- The reductions for the form by points. -/
theorem points (n : ℕ) : let own := Adaptive.Steady.Solver.own M + 22 * n
    Fit F T N (Strong.Solver.msis F T N n) false 1 0 M own ∧ Fit F T N (Strong.Solver.collision F T N n) false 1 0 M own ∧
    Fit F T N (Strong.Solver.opening F T N n) false 2 1 M own ∧ Fit F T N (Strong.Solver.circular F T N n) false 2 1 M own ∧
    Fit F T N (Strong.Solver.generator F T N n) false 2 (2 ^ 64) M own ∧
    (∀ j, Fit F T N (Strong.Solver.lock F T N n j) false 2 (2 ^ 60 * 768 * 64) M own) ∧
    Fit F T N (Strong.Solver.forger F T N n) true 2 0 M own := by
  intro own
  have room : 2 ^ 35 * (M + 1) + 22 * n ≤ own := by unfold own Adaptive.Steady.Solver.own; omega
  obtain ⟨c, t, f⟩ := small_fresh F T N
  have p : KeySeed.Small (Strong.sorted dealer F T N n).V := small_nothing.comp small_nothing
  have top := (small_inner.two small_label).two small_fixed
  exact ⟨⟨le_rfl, .none, small_nothing.comp small_query, fun _ s => ⟨_, room, (Strong.Solver.counted_msis F T N n s).1⟩,
      fun _ s => (Strong.Solver.counted_msis F T N n s).2⟩,
    ⟨le_rfl, .none, p.comp small_query, fun _ s => ⟨_, room, Strong.Solver.counted_collision F T N n s⟩,
      fun _ _ _ => Graupel.Solver.calls_closed _⟩,
    ⟨one_le_two, .none, (p.comp c).comp top, fun _ s => ⟨_, room, Strong.Solver.counted_opening F T N n s⟩,
      fun A _ => Strong.Solver.opening_sends F T N n A⟩,
    ⟨one_le_two, .none, (p.comp c).comp top, fun _ s => ⟨_, room, Strong.Solver.counted_circular F T N n s⟩,
      fun A _ => Strong.Solver.circular_sends F T N n A⟩,
    ⟨one_le_two, .none, (p.comp t).comp (small_inner.two small_label), fun _ s => ⟨_, room, Strong.Solver.counted_generator F T N n s⟩,
      fun A _ _ => Strong.Solver.generator_asks F T N n A⟩,
    fun j => ⟨one_le_two, .none, ((p.comp f).comp small_nothing).comp small_inner,
      fun _ s => ⟨_, room, Strong.Solver.counted_lock F T N n s j⟩, fun A _ => Strong.Solver.lock_sends F T N n A j⟩,
    ⟨one_le_two, KeySeed.Small.const Out, ((p.comp f).comp small_nothing).comp small_inner,
      fun _ s => ⟨_, room, Strong.Solver.counted_forger F T N n s⟩, fun _ _ _ => calls_none _⟩⟩
/-- The reduction to MSIS on two signatures. -/
theorem two : Fit F T N (Strong.toMsis dealer F T N 2) false 1 0 M (Adaptive.Steady.Solver.own M + 22) :=
  have pr := Strong.Count.profile_toMsis dealer F T N 2
  ⟨le_rfl, .none, small_query, fun _ s => ⟨_, le_rfl, ⟨_, pr, rfl⟩, (Strong.Count.pays_toMsis dealer F T N 2 (w := fun _ => 0) (e := 1)).own
      (k := 16384 * 1) s (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by unfold Adaptive.Steady.Solver.own; omega)⟩,
    fun _ s => Pass.sends_layer pr ((Strong.Count.pays_toMsis dealer F T N 2 (w := fun _ => 1) (e := 0)).own
      (k := 0) (n := 0) s (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega))⟩
end Fits
open Fits
attribute [local irreducible] Law.Calls in
theorem lifted : Lifted := fun E F T N B q d h M _ _ _ caps s => by
  intro own Row
  obtain ⟨-, a, b, c, g, l, f⟩ := points F T N M 1
  have p := Pass.profile_comp (profile_mapping (f := fun y : Forgery types × Sig =>
    ((y.1.origin, y.1.msg, if false then [y.1.sig, y.2] else [y.1.sig]) : Many))) (Strong.Solver.profile_forger F T N 1)
  have f' := (f.listed false).small
  exact ⟨((two F T N M).listed true).row caps s, (a.listed false).row caps s, (b.listed false).row caps s, (c.listed false).row caps s,
    (g.listed false).row caps s, fun j => ((l j).listed false).row caps s, (f.listed false).row caps s,
    fun a k m => Proof.Solver.parted _ _ _ _ _ _ _ _ (Solver.forger F T N) _ _ _ B 1 q d h 2 1 k m a p caps (by decide),
    Standard.solved caps ⟨2 ^ 35 * (M + 1) + 22 * 1, by unfold own Adaptive.Steady.Solver.own; omega,
      counted_mapping (Strong.Solver.counted_forger F T N 1 (sends_map s))⟩ p ((g.listed false).counts _ s) ((g.listed false).asks _ s ()),
    Coded.two (KeySeed.Small.const Out) (f'.comp small_nothing), Coded.two (KeySeed.Small.const Out) (f'.comp small_nothing),
    fun _ => Coded.none.two ((g.listed false).small.comp small_nothing)⟩
attribute [local irreducible] Law.Calls in
theorem seededLifted : SeededLifted := by
  refine ⟨fun E F T N B _ q d h M _ _ _ _ _ caps s rel => ?_, fun E F T N B _ q d h M _ _ _ _ _ caps s n => ?_,
    fun E F T N B _ q d h M _ _ _ _ _ caps s => ?_⟩ <;>
    have s' : Sends (isOracle F T N) (fun i => opened (B.shadow i)) M := fun i => calls_opened (s i)
  · obtain ⟨a, b, c, g, l, f⟩ := Fits.plain F T N M rel
    exact ⟨a.kept caps s, b.kept caps s, c.kept caps s, g.kept caps s, fun j => (l j).kept caps s, f.kept caps s,
      Adaptive.Seeds.ends_of caps (by unfold Adaptive.Steady.Solver.own; omega) (Steady.Solver.profile_forger dealt F T N rel)
        (Steady.Solver.counted_forger dealt F T N rel s') (Steady.Solver.counted_generator dealt F T N rel s')
        (g.asks _ (fun i => Law.calls_map.2 (aside_calls _ _ M _ (s i))) ()) f.small g.small⟩
  · obtain ⟨m, a, b, c, g, l, f⟩ := points F T N M n
    exact ⟨m.kept caps s, a.kept caps s, b.kept caps s, c.kept caps s, g.kept caps s, fun j => (l j).kept caps s, f.kept caps s,
      Adaptive.Seeds.ends_of caps (by unfold Adaptive.Steady.Solver.own; omega) (Strong.Solver.profile_forger F T N n)
        (Strong.Solver.counted_forger F T N n s') (Strong.Solver.counted_generator F T N n s')
        (g.asks _ (fun i => Law.calls_map.2 (aside_calls _ _ M _ (s i))) ()) f.small g.small⟩
  · obtain ⟨-, a, b, c, g, l, f⟩ := points F T N M 1
    exact ⟨((two F T N M).listed true).kept caps s, (a.listed false).kept caps s, (b.listed false).kept caps s, (c.listed false).kept caps s,
      (g.listed false).kept caps s, fun j => ((l j).listed false).kept caps s, (f.listed false).kept caps s,
      Adaptive.Seeds.ends_of (n := 2 ^ 35 * (M + 1) + 22 * 1) caps (by unfold Adaptive.Steady.Solver.own; omega)
        (Pass.profile_comp profile_mapping (Strong.Solver.profile_forger F T N 1))
        (counted_mapping (Strong.Solver.counted_forger F T N 1 (sends_map s'))) (counted_mapping (Strong.Solver.counted_generator F T N 1 (sends_map s')))
        ((g.listed false).asks _ (fun i => Law.calls_map.2 (aside_calls _ _ M _ (s i))) ()) (f.listed false).small (g.listed false).small⟩
end Graupel.Adaptive.After.More
