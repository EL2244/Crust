import Graupel.Adaptive.Keygen.Statement.Cell
import Graupel.Adaptive.Keygen.Proof.All
import Graupel.Keygen.Program.Main
/-! # Key generation on the lattice engine under adaptive corruption: the calls of a cell, and the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Names checks price)
open Graupel.Keygen.Whole.Counting (serve_two)
open Graupel.Keygen.Program (netMark reduce)
open Counting
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  {a : Solo.Call T N F → Bool} {b : Bool}

theorem toss_calls (e d) : Law.Calls (netMark (H := alone T N F c h) a b) (toss T N F c h e d) 0 :=
  Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
theorem look_calls (w p e d) : Law.Calls (netMark (H := alone T N F c h) a b) (look T N F c h w p e d) 0 := by
  unfold look
  cases w.tags.find? _
  · cases p (e, root d)
    exacts [fun _ _ => trivial, trivial]
  · exact Law.calls_map.2 (toss_calls ..)
theorem watch_calls (i d w m) : Law.Calls (netMark (H := alone T N F c h) a b) (watch T N F c h i d w m) 0 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- The moves of the engine make no marked call. -/
theorem engine_calls {Q : Type} {R : Q → Type} {m : Q → Bool} {C toss begin goes} (t : ∀ e d, Law.Calls m (toss e d) 0)
    (s : ∀ j i w, Law.Calls m (begin j i w) 0) (g : ∀ j i r x a w, Law.Calls m (goes j i r x a w) 0) (y w) :
    Law.Calls m (engine (R := R) N n C toss begin goes y w) 0 := by
  rcases y with j | ⟨j, i, r, held⟩
  · exact calls_ite (s ..) trivial
  · simp only [engine]
    cases (w.runs j)[i]?.filter fun _ => j.party ∉ C
    · trivial
    rename_i u
    simp only [Option.elim_some]
    cases u.wait
    · trivial
    rename_i y
    refine calls_ite (calls_add (n := 0) (m := 0) ?_ fun _ => g ..) trivial
    cases y.1.filter Opens
    exacts [trivial, t ..]
theorem serving_calls {k k' : ℕ} (play : ∀ x s, Law.Calls (Sum.elim a fun _ => b) (playing T N h.party F loads D x s)
      (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k') (s x u) :
    Law.Calls (netMark (H := alone T N F c h) a b) (serving T N loads D F c n h s x u)
      (k * (isOracle T N F x).toNat + k' * (isLate T N F x).toNat) := by
  have go (C y w) := engine_calls (n := n) (C := C) (toss_calls (c := c) (h := h) (a := a) (b := b))
    (begin := fun j i w => if j ≠ h then sample (begin N s j i w) else static T N F c h (.start h (task _)) >>= watch T N F c h i [] w)
    (goes := fun j i r x a w => if j ≠ h then sample (goes N j i r x a w) else
      static T N F c h (.reply i (heard h r) x.held 0) >>= watch T N F c h i (r :: a.dg) w)
    (fun _ _ _ => calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => watch_calls ..⟩)
    (fun _ _ _ _ _ _ => calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => watch_calls ..⟩) y w
  obtain ⟨w, u, p⟩ := u
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  · refine Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (play x u) fun z => ?_) ?_)
    · rcases z with z | z
      exacts [Law.calls_map.2 ⟨(one_mul _).ge, fun _ => trivial⟩, trivial]
    · simp only [isOracle, isLate]
      cases Keygen.isOracle T N F (.inl x) <;> simp
  · exact Law.calls_map.2 (Law.calls_mono (go ..) (Nat.zero_le _))
  · exact Law.calls_map.2 (Law.calls_mono (go ..) (Nat.zero_le _))
  · exact calls_ite (Law.calls_map.2 (Law.calls_mono (look_calls ..) (Nat.zero_le _))) trivial
  · exact calls_ite (Law.calls_map.2 ⟨by simpa [netMark, isOracle, isLate] using pass, fun _ => trivial⟩) trivial
  · trivial
variable {k k' qH M : ℕ} {A : Adversary T N D F}
theorem cell_calls (play : ∀ x s, Law.Calls (Sum.elim a fun _ => b)
      (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k')
    (u : Counted T N D F A qH M) (y) :
    Law.Calls (netMark (H := alone T N F c h) a b) (cell T N loads D F c n h A y) (k * qH + k' * M) := fun s _ =>
  calls_add (m := 0) (p := (A _).serve (serving T N loads D F c n h _) (_, s, _))
    (serve_pair (serving_calls play pass _) (u _).1 (u _).2 _) fun _ => trivial
attribute [local irreducible] Law.Calls reduce cell
theorem soloist_calls {m : Solo.Call T N F ⊕ Names → Bool} (e : ∀ σ, m (.inr σ) = b) (play : ∀ x s, Law.Calls m
      (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k')
    (u : Counted T N D F A qH M) : Law.Calls m (soloist T N loads D F c n h A ()) (k * qH + k' * M) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = Sum.elim a fun _ => b := ⟨m ∘ .inl, funext fun | .inl _ => rfl | .inr σ => e σ⟩
  exact Keygen.Program.Main.network_counts _ (alone T N F c h) N N _ 0 n _ a b _ (cell_calls play pass u) ()
theorem first_eq (h : Seat N) (A : Adversary T N D F) : Keygen.Program.everyChance (alone T N F c h) N (rivals N h)
    (reduce (alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A)) =
    (solo T N h.party F c).chance N (others N h.party) (soloist T N loads D F c n h A) := Keygen.Program.Main.first_session ..
attribute [local irreducible] soloist
theorem costs : Costs := fun T N loads D E F c n A qH M h u => by
  have := forger_calls (B := soloist T N loads D F c n h A) (soloist_calls (fun _ => rfl) playing_asks (Nat.zero_le _) u)
    (soloist_calls (fun _ => rfl) playing_steps (Nat.zero_le _) u) (soloist_calls (fun _ => rfl) playing_moves (Nat.zero_le _) u)
  rwa [show 1 * qH + 3 * M + 3 * (0 * qH + 1 * M) = qH + 6 * M by ring, show 0 * qH + 1 * M + 1 = M + 1 by ring] at this
theorem within (u : Counted T N D F A qH M) : Law.Calls (fun _ => true) (soloist T N loads D F c n h A ()) (qH + 6 * M) :=
  Law.calls_mono (soloist_calls (b := true) (fun _ => rfl) playing_all (by simp) u) (by omega)
theorem party_val (hN : N ≤ 128) (h : Seat N) : h.party.val = h.val := Nat.mod_eq_of_lt (h.2.trans_le hN)
theorem sized (h2 : 2 ≤ N) (hN : N ≤ 128) (h : Seat N) : Keygen.Program.Sized N N (rivals N h) := by
  refine ⟨h2, le_rfl, hN, ?_⟩
  have : #(rivals N h) < #({j | j.val < N} : Finset Party) := card_lt_card ⟨fun j m => mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.1⟩,
    fun s => (mem_filter.1 (s (mem_filter.2 ⟨mem_univ h.party, (party_val hN h).trans_lt h.2⟩))).2.2 rfl⟩
  exact this.trans_le ((Fin.card_filter_val_lt ..).trans_le (min_le_right ..))
/-- Each bound after one party gives a bound on the lattice engine. -/
theorem onNetwork_of (splits : Splits) {b : Bound} (one : ∀ T N (h : Party) (E : Evaluator) (F : Primitives E) c B ε n q m, Fit T N h →
    IdealKeygen.Blind E → 0 ≤ ε → IdealKeygen.Correct E ε → Law.Calls (fun _ => true) (B ()) n →
    After.Bounded F T N (Solo.forger T N F c h B) q m → (solo T N h F c).chance N (others N h) B ≤
      checks n + price (b T N F c ε (Solo.forger T N F c h B) q m)) : OnNetwork b :=
  fun T N loads D E F c n A ε qH M h1 h2 h3 ε0 blind right u => by
  refine (splits T N loads D E F c n A (one_le_two.trans h1) h2 h3).trans (sum_le_sum fun h m => ?_)
  refine (Keygen.Program.Main.on_network _ _ N N _ 0 n _ (sized (h1.trans h2) h3 h)).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (by unfold Moulin.Engine.factor; positivity)) _)
  have := one T N h.party E F c _ ε _ _ _ ⟨h1, h2, h3, (party_val h3 h).trans_lt (mem_filter.1 m).2⟩ blind ε0 right
    (within (loads := loads) (c := c) (n := n) u) (costs T N loads D E F c n A qH M h u)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  exact (add_le_add_right ((first_eq h A).trans_le this) _).trans_eq (add_assoc ..).symm
theorem plain_of (splits : Splits) : OnNetwork plain := onNetwork_of splits fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
  Join.solo_le All.oneParty fit blind ε0 right u v
theorem fromStandard_of (splits : Splits) : FromStandard := fun x m =>
  ⟨fun y l => onNetwork_of splits fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x m).1 y l),
    fun p pre S a b => onNetwork_of splits fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x m).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Net
