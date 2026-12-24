import Quantum.LowBits.Statement
import Quantum.Proof.BaseServe
import Common.LowBits.Proof.GameHashes
import Common.LowBits.Proof.GameAsks
import Common.LowBits.Proof.AnyKeys
/-! # The probing forger is a quantum algorithm, and its shadow is the classical reduction -/
noncomputable section
namespace Quantum.LowBits
open Classical Common Common.LowBits
variable {W : World} (pre : Bytes) (S : Solver) (N : ℕ) (A : QuantumForger W)

theorem shadow_probing : (probing W pre S N A).shadow = reduce W pre S N A.shadow :=
  funext fun _ => shadow_after _ _ A.start
theorem law_of_calls {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) :
    Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem probe_hashes (one : ∀ x, (W.hash x).Calls (fun _ => true) 1) (k : (Rho × Mat) × Vec 6 Fq) :
    (probe W pre k).Calls Sum.isLeft 1 := by
  unfold probe
  refine calls_bind (m := 0) (n := 1) (by exact fun _ => trivial) fun m =>
    calls_bind (m := 0) (n := 1) (by exact ⟨le_rfl, fun _ => trivial⟩) fun answer => ?_
  cases answer with
  | none => trivial
  | some s => exact calls_bind (m := 1) (n := 0) (calls_left (one s.ct)) fun _ => trivial
theorem usual_probing (one : ∀ x, (W.hash x).Calls (fun _ => true) 1) {enc q d h} (c : A.Usual Sum.isLeft enc q d h) :
    (probing W pre S N A).Usual Sum.isLeft enc q d (N + h) :=
  ⟨c.1, fun k => caps_after.2 (Law.spends_of_calls (law_of_calls (calls_each (probe_hashes pre one k))) (Nat.le_add_right ..)
    fun _ _ hm => (c.2 _).mono (fun _ u => u) le_rfl le_rfl (by omega))⟩
theorem passes {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) : Passes Γ := by
  rintro k (y | m) s h
  · exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · cases h
theorem costs (one : ∀ x, (W.hash x).Calls (fun _ => true) 1) : Costs W pre S N A :=
  ⟨shadow_probing pre S N A, fun _ _ _ _ c => usual_probing pre S N A one c,
    fun n h => shadow_probing pre S N A ▸ asks W pre S N A.shadow n h⟩

theorem claim (stock : ForStockKeys) : Claim := by
  refine ⟨fun L lo hi pre S N A => ?_, fun _ _ ν L lo hi pre S N A => ?_⟩
  · refine ⟨fun _ => passes _, costs pre S N A fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
    rw [shadow_probing]
    exact (stock L lo hi).1 pre S N A.shadow
  · refine ⟨fun _ => passes _, costs pre S N A fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
    rw [shadow_probing]
    exact (stock L lo hi).2 _ _ ν pre S N A.shadow
theorem anyMatrix (h : ForAnyMatrix) : AnyMatrix := fun Z V ν law χ L pre S N short lo hi A => by
  refine ⟨fun _ => passes _, costs pre S N A fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
  rw [shadow_probing]
  exact h Z V ν law χ L pre S N short lo hi A.shadow
section Fixed
variable (H : Bytes → Out) (E : Rho → Mat) {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
def settlesFixed : Settles (fixedWith H E ν) ((unif Rho).map fun rho => (rho, E rho)) where
  forgets := forgets_tabled _
  matrix s := by
    rw [PMF.map_comp]
    exact congrArg (unif Rho).bind (funext fun _ => rfl)
  Has _ x o := H x = o
  known _ _ _ h := by subst h; rfl
  learns s x r hr := by
    obtain rfl : r = (H x, s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, fun _ _ h => h⟩
/-- The probes call no oracle, so they miss as often as in `World.plain`. -/
theorem miss_fixed (L : ℕ) (a : Rho × Mat) (k : Pair) (s) :
    missAt (fixedWith H E ν) pre L S N a k s = missAt (.plain H E) pre L S N a k () := by
  have n := Narrow.each fun _ : Fin N => narrow_probeAt pre L a k
  obtain ⟨D, w⟩ := n.within
  unfold missAt
  rw [← probeAt_via (fixedWith H E ν).hash, ← via_each, ← probeAt_via (World.plain H E).hash, ← via_each]
  exact ((settlesFixed H E ν).settled (fun _ _ => rfl) _ w _).trans (val_plain H E n _).symm
end Fixed
theorem anyKeys (fits : AlwaysFits) (pinned : Pinned) (h : ForAnyKeys) : AnyKeys := fun κ L pre S N short => by
  obtain ⟨-, random⟩ := h κ L pre S N short
  refine ⟨fun H E Z V ν A => ?_, fun lo hi => ⟨fun A => ?_, fun Z V ν A => ?_⟩⟩
  · refine ⟨fun _ => passes _, costs pre S N A fun _ => trivial, ?_⟩
    rw [shadow_probing]
    refine joint_both (settlesFixed H E ν) pre S N
      (fun a s => 1 / 2 < failKey (.plain H E) pre L a s ∨ 1 < L * 2 ^ 27 * Regularity.fine a.2) le_rfl (fun s _ k hk => ?_) A.shadow
    rw [zero_add, miss_fixed]
    exact miss_typical H E fits pinned pre L S N k.1 (short k hk) ()
  · refine ⟨fun _ => passes _, costs pre S N A fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
    rw [shadow_probing]
    exact (random lo hi).1 A.shadow
  · refine ⟨fun _ => passes _, costs pre S N A fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
    rw [shadow_probing]
    exact (random lo hi).2 Z V ν A.shadow

/-! ## The counts beside fixed functions -/
theorem spends_some {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop}
    (some : ∀ x, Nonempty (R x)) (h : Law.Spends o p n P) : ∃ a m, P a m := by
  induction p generalizing n with
  | ret a => exact ⟨a, n, h⟩
  | draw q k ih => obtain ⟨b, hb⟩ := q.support_nonempty; exact ih b (h b hb)
  | ask x k ih => obtain ⟨r⟩ := some x; exact ih r (h.2 r)
theorem caps_none {α : Type} {R : Empty ⊕ Bytes → Type} {T : Regs} {enc} (some : Nonempty T.Basis)
    {t : Tree T (Empty ⊕ Bytes) R α} {q d h : ℕ} (c : t.Caps Sum.isLeft (Once Sum.isLeft enc) q d h) :
    t.Caps Sum.isLeft (Once Sum.isLeft enc) 0 d 0 := by
  induction t generalizing q d h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact x.elim
    · exact ⟨le_rfl, fun r => ih r (c.2 r)⟩
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih =>
    refine ⟨c.1, ?_, c.2.2.1, by simpa using ih c.2.2.2⟩
    rcases l.eq_empty_or_nonempty with rfl | ⟨i, -⟩
    · exact le_rfl
    · obtain ⟨z⟩ := some
      obtain ⟨x | x, hx, -⟩ := c.1 (z.1 i)
      · exact x.elim
      · cases hx
theorem counted : Counted := by
  refine fun H E => ⟨fun Z V ν z pre S N => ?_, fun A enc q d h c => ⟨c.1, fun k => caps_none ?_ (c.2 k)⟩⟩
  · refine ⟨⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .layer Finset.univ
      (fun _ => .ask (.inl z) fun _ => .ret ()) (.ret ([], ⟨[], 0, fun _ => false⟩))⟩, fun _ _ => (),
      ⟨by simp [mass], fun _ => ⟨fun _ => ⟨.inl z, rfl, rfl⟩, by simp, le_rfl, trivial⟩⟩, fun enc d h c => ?_⟩
    obtain ⟨_, _, c⟩ := spends_some (by
      rintro (x | x)
      exacts [⟨(ν x).support_nonempty.some⟩, ⟨none⟩]) (caps_after.1 (c.2 ((fun _ => 0, fun _ _ _ => 0), 0)))
    exact absurd c.2.1 (by show ¬ (Finset.univ : Finset (Fin 1)).card ≤ 0; simp)
  · by_contra e
    have := not_nonempty_iff.1 e
    simpa [mass] using c.1
end Quantum.LowBits
