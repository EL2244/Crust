import Flurry.Statement.Quantum
import Flurry.Proof.QuantumBase
import Flurry.Proof.CountSim
/-! # The simulator and the parties' code: calls of all oracles, and finite tables -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Hop
variable {G : Setting} {Q Z J σ α β φ : Type} {R : Q → Type} {V : Z → Type}

def tables (K : Kept G) : Tables G := (K.cells, K.set)
/-- Both tables are finite. -/
def Tables.Finite (t : Tables G) : Prop := {x | t.1 x ≠ none}.Finite ∧ {x | t.2 x ≠ none}.Finite
theorem Tables.Finite.size {t : Tables G} (h : t.Finite) : t.size < ⊤ := max_lt h.1.encard_lt_top h.2.encard_lt_top
abbrev Fin' (K : Kept G) : Prop := (tables K).Finite
theorem finite_update {X Y : Type} [DecidableEq X] {t : X → Option Y} (h : {x | t x ≠ none}.Finite) (x : X) (v : Option Y) :
    {y | update t x v y ≠ none}.Finite :=
  (h.insert x).subset fun y hy => by
    by_cases e : y = x
    · exact .inl e
    · exact .inr (by simpa [update_of_ne e] using hy)
section
variable {m : Z ⊕ Own G → Bool} {p : ℕ} (hp : ∀ x, (m (.inr x)).toNat ≤ p)
include hp
theorem own_within {I : σ → Prop} (x : Own G) : Within m I p _ (up (own (V := V) x)) := .up ⟨hp x, fun _ => trivial⟩
theorem byPair_within {I : σ → Prop} (M : Mem G) (i j x) : Within m I p _ (byPair (V := V) M i j x) := by
  refine .up ?_
  split_ifs <;> exact ⟨hp _, fun _ => trivial⟩
theorem readG_calls (x : GIn G) (K : Kept G) : Law.Calls m (readG (V := V) x K) (2 * p) := by
  have o (x : Own G) : Law.Calls m (own (V := V) x) p := ⟨hp x, fun _ => trivial⟩
  cases x with
  | commit st sd =>
    show Law.Calls _ ((K.cells (st, sd)).elim _ _) _
    cases K.cells (st, sd)
    · exact Law.calls_mono (calls_add (o _) fun _ => calls_add (b := 0) (o _) fun _ => trivial) (by omega)
    · trivial
  | _ => exact Law.calls_mono (o _) (by omega)
theorem sim_within (A : Mat) (core : Core G V) {a r : ℕ} (hf : ∀ y, Law.Calls m (core.h y) a)
    (hk : ∀ t, Within m Fin' 0 _ (act (core.key t))) (he : ∀ i, Within m Fin' r _ (act (core.early i)))
    (hl : ∀ τ i c, Within m Fin' r _ (act (core.last τ i c))) (M : Mem G) :
    Parts (Within m Fin') (sim A core) ⟨2 * p, a, G.N * p, p + G.N * p, G.N * p + p, G.N * p + p, 0, p + (G.N * p + (a + r)),
      G.N * p + p, p, p⟩ M := by
  have H := graded_within (R := Over G V) m (Fin' (G := G))
  have n {α} (x : Option α) := H.need α x
  have z {α} (y : α) (k) : Within (R := Over G V) m (Fin' (G := G)) k α (pure y) := H.mono _ _ _ _ (H.pure y) (Nat.zero_le _)
  have s {α} (l : PMF α) (k) : Within (R := Over G V) m (Fin' (G := G)) k α (up (sample l)) := .up fun _ _ => trivial
  have o (x : Own G) := own_within (V := V) (I := Fin' (G := G)) hp x
  have b (i j x) := byPair_within (V := V) (I := Fin' (G := G)) hp M i j x
  have base (k g sum) : Within m (Fin' (G := G)) (G.N * p) _ (baseOf (V := V) M k g sum) :=
    H.bind _ _ _ _ (G.N * p) 0 (H.each fun _ => Graded.ite _ (b _ _ _) (z _ _)) fun _ => H.pure _
  exact {
    h := fun x => ⟨fun K hK => Law.spends_map.2 (Law.spends_of_calls (readG_calls hp x K) le_rfl fun v _ _ => by
        cases mark x v <;> exact hK), .act fun K hK => Law.spends_map.2 (Law.spends_of_calls (readG_calls hp x K) le_rfl fun _ _ _ => hK)⟩
    f := fun y => ⟨fun K hK => by
        rw [lift_run, Code.callH, Functor.map_map]
        exact Law.spends_map.2 (Law.spends_of_calls (Count.readF_calls hf y K) le_rfl fun _ _ _ => hK),
      .act fun K hK => Law.spends_map.2 (Law.spends_of_calls (Count.readF_calls hf y K) le_rfl fun _ _ _ => hK)⟩
    offer := fun _ _ => H.front (s _ _) fun _ => H.bind _ _ _ _ _ 0 (H.each fun _ => Graded.ite _ (b _ _ _) (s _ _)) fun _ =>
      H.front (.modify fun _ h => h) fun _ => H.pure _
    «open» := fun _ _ => H.front (s _ _) fun _ => Graded.ite _ (H.bind _ _ _ _ _ _ (H.map (o _) _) fun _ => .get fun _ _ =>
      H.bind _ _ _ _ _ 0 (H.each fun _ => Graded.ite _ (o _) (z _ _)) fun _ => H.front (hk _) fun _ =>
      H.front (.modify fun _ h => ⟨finite_update h.1 _ _, h.2⟩) fun _ => H.pure _)
      (H.front (s _ _) fun _ => H.front (.modify fun _ h => ⟨finite_update h.1 _ _, h.2⟩) fun _ => z _ _)
    keep := fun _ _ _ _ _ => H.bind _ _ _ _ _ _ (base _ _ _) fun _ => H.front (.modify fun _ h => h) fun _ => b _ _ _
    enter := fun _ _ _ _ _ _ => H.bind _ _ _ _ _ _ (base _ _ _) fun _ => .get fun _ _ => H.bind _ _ _ _ _ 0 (b _ _ _) fun _ =>
      H.front (n _) fun _ => H.front (.modify fun _ h => h) fun _ => s _ _
    commit := fun _ => H.front (s _ _) fun _ => H.front (.modify fun _ h => h) fun _ => H.pure _
    reveal := fun _ _ _ _ => H.front (s _ _) fun _ => H.bind _ _ _ _ _ _ (H.map (o _) _) fun _ => Graded.ite _
      (H.front (n _) fun _ => .get fun _ _ => H.front (n _) fun _ => H.bind _ _ _ _ _ _
        (H.each fun _ => Graded.ite _ (o _) (.get fun _ _ => z _ _)) fun _ => H.front (s _ _) fun _ => .get fun _ _ =>
        H.bind _ _ _ _ _ _ (.up (Count.readF_calls hf _ _)) fun _ => H.bind _ _ _ _ _ 0 (hl _ _ _) fun _ =>
        H.front (.modify fun _ h => h) fun _ => H.front (n _) fun _ =>
        H.front (.modify fun _ h => ⟨finite_update h.1 _ _, finite_update h.2 _ _⟩) fun _ => H.pure _)
      (H.mono _ _ _ _ (H.bind _ _ _ _ _ 0 (he _) fun _ => H.front (.modify fun _ h => ⟨finite_update h.1 _ _, h.2⟩) fun _ =>
        H.pure _) (by omega))
    answer := fun _ _ _ _ _ _ _ => .get fun _ _ => H.front (n _) fun _ => H.bind _ _ _ _ _ _
      (H.each fun _ => Graded.ite _ (b _ _ _) (z _ _)) fun _ => H.bind _ _ _ _ _ 0 (H.map (o _) _) fun _ => .get fun _ h =>
      Graded.ite _ (H.pure _) (H.front (s _ _) fun _ => H.front (.set h) fun _ => H.pure _)
    give := fun _ _ _ => b _ _ _
    take := fun _ _ _ _ => H.back (b _ _ _) _ }
end
theorem putOff_within {m : Q → Bool} (i : Slot G) (n) : Within (R := R) m Fin' n _ (act (putOff i)) := .act fun _ h _ _ => h
theorem ownKey_within {m : Q → Bool} (make rest) : Within (R := R) m (Fin' (G := G)) 0 _ (act (ownKey make rest)) :=
  .act fun _ h _ _ _ _ => h
theorem ownHint_within {m : Q → Bool} (τ) (i : Slot G) (c n) : Within (R := R) m Fin' n _ (act (ownHint τ i c)) :=
  .act fun _ h _ _ => h

theorem uniform_own : Uniform (Own.law (G := G)) (kinds G) := by
  have pair (x : Paired G) : (∃ (_ : Fintype x.Ans) (_ : Nonempty x.Ans), x.law = unif x.Ans) ∧ x.Ans ∈ kinds G := by
    cases x <;> exact ⟨⟨inferInstance, inferInstance, rfl⟩, by simp [kinds]⟩
  have g (x : GIn G) : (∃ (_ : Fintype x.Ans) (_ : Nonempty x.Ans), x.law = unif x.Ans) ∧ x.Ans ∈ kinds G := by
    cases x with
    | pair p x => exact pair x
    | _ => exact ⟨⟨inferInstance, inferInstance, rfl⟩, by simp [kinds]⟩
  exact ⟨fun | .g x => (g x).1 | .pad .. => ⟨inferInstance, inferInstance, rfl⟩ | .hidden _ _ x => (pair x).1,
    fun | .g x => (g x).2 | .pad .. => by simp [kinds] | .hidden _ _ x => (pair x).2⟩
theorem uniform_gin : Uniform (GIn.law (G := G)) (kinds G) := ⟨fun x => uniform_own.1 (.g x), fun x => uniform_own.2 (.g x)⟩

/-- The guarded simulator on a core whose calls of H are one marked call each, and which sends at most one message at Reveal. -/
theorem above_sim {o' : Z → Bool} {A : J → Mat} {core : J → Core G V} {last : J → Last G φ (Kept G) (Over G V) α} {w j : ℕ}
    (hash : Bytes → Prog (Z ⊕ Own G) (Over G V) Out) (eh : ∀ j y, (core j).h y = hash y) (wh : ∀ y k, Weigh o' k (hash y) k)
    (hc : ∀ (m : Z ⊕ Own G → Bool) j, (∀ t, Within m Fin' 0 _ (act ((core j).key t))) ∧
      (∀ i, Within m Fin' 1 _ (act ((core j).early i))) ∧ ∀ τ i c, Within m Fin' 1 _ (act ((core j).last τ i c)))
    (h1 : ∀ y, Law.Calls (Sum.elim o' fun _ => true) (hash y) 1) (h0 : ∀ y, Law.Calls (onBelow (!o' ·)) (hash y) 0)
    (l1 : ∀ j rho f s, Law.Calls (Sum.elim o' fun _ => true) (last j rho f s) w)
    (l0 : ∀ j rho f s, Law.Calls (onBelow (!o' ·)) (last j rho f s) 0) :
    ShapedAbove (playL Own.law A (fun j => guard (sim (A j) (core j))) (fun _ => pure .empty) last) Call.isHash o'
      (fun s => tables s.2.2) Tables.Finite (fun k => max k 2) (3 * G.N + 7 + w) 1 j False := by
  have e : Fin' (Kept.empty (G := G)) := ⟨by simp [tables, Kept.empty], by simp [tables, Kept.empty]⟩
  refine ⟨_, fun s => Fin' s.2.2, reads_playL tables (fun t x => readG x { Kept.empty with cells := t.1 })
    (fun t y => (t.2 y).elim (hash y) pure) (fun _ x _ => by cases x <;> rfl) (fun j y s => by rw [← eh j]; rfl)
    (fun t x n => ?_) (fun t y n => ?_),
    steps_playL (fun _ => e) (fun j M => (sim_within (p := 1) (fun _ => le_rfl) _ _ (fun y => eh j y ▸ h1 y) (hc _ j).1 (hc _ j).2.1
      (hc _ j).2.2 M).guard (graded_within _ _)) (fun x hx => ?_) fun j rho f s => Law.calls_mono (l1 j rho f s) (by omega),
    steps_playL (fun _ => e) (fun j M => (sim_within (p := 0) (fun _ => le_rfl) _ _ (fun y => eh j y ▸ h0 y) (hc _ j).1 (hc _ j).2.1
      (hc _ j).2.2 M).guard (graded_within _ _)) (fun x hx => ?_) fun j rho f s => Law.calls_mono (l0 j rho f s) (by omega),
    fun _ h => h, False.elim⟩
  · cases x with
    | commit st sd =>
      show Weigh _ _ ((t.1 (st, sd)).elim _ _) _
      cases t.1 (st, sd)
      · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
      · trivial
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · cases t.2 y
    · exact weigh_mono (wh y n) (le_max_left ..)
    · trivial
  · cases x <;> simp only [Costs.step] <;> omega
  · cases x <;> simp only [Costs.step] <;> omega

/-- The parties' own code, with all calls marked. -/
theorem real_within (A : Mat) (M : Mem G) : Parts (Within (fun _ => true) fun _ => True) (real (G := G) A)
    ⟨1, 1, 1 + G.N * 1, 0, G.N * 1 + 1, G.N * 1 + 1, 1, 0, G.N * 1, 1, 1⟩ M := by
  have H := graded_within (R := Low G) (σ := Secrets G) (fun _ => true) fun _ => True
  have z {α} (y : α) (k) : Within (R := Low G) (σ := Secrets G) (fun _ => true) (fun _ => True) k α (pure y) :=
    H.mono _ _ _ _ (H.pure y) (Nat.zero_le _)
  have s {α} (l : PMF α) : Within (R := Low G) (σ := Secrets G) (fun _ => true) (fun _ => True) 0 α (up (sample l)) :=
    .up fun _ _ => trivial
  have g (x) : Within (σ := Secrets G) (fun _ => true) (fun _ => True) 1 _ (up (call (R := Low G) x)) := .up ⟨le_rfl, fun _ => trivial⟩
  have p (i j x) : Within (fun _ => true) (fun _ => True) 1 _ (paired M i j x) := .get fun _ _ => g _
  have c (st v) : Within (fun _ => true) (fun _ => True) 1 _ (close M st v) :=
    H.front (s _) fun _ => H.bind _ _ _ _ _ 0 (g _) fun _ => H.front (.modify fun _ h => h) fun _ => H.pure _
  have u (κ k r e v) : Within (fun _ => true) (fun _ => True) (G.N * 1 + 1) _ (share M κ k r e v) :=
    H.bind _ _ _ _ _ _ (H.each fun _ => Graded.ite _ (p _ _ _) (z _ _)) fun _ => H.front (.modify fun _ h => h) fun _ => p _ _ _
  exact {
    h := fun _ => ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
    f := fun _ => ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
    offer := fun _ _ => H.front (s _) fun _ => H.bind _ _ _ _ _ _ (c _ _) fun _ =>
      H.bind _ _ _ _ (G.N * 1) 0 (H.each fun _ => p _ _ _) fun _ => H.pure _
    «open» := fun _ _ => .get fun _ _ => H.pure _
    keep := u
    enter := fun _ _ _ _ _ _ => H.bind _ _ _ _ _ 0 (u _ _ _ _ _) fun _ => H.front (H.need _ _) fun _ => s _
    commit := fun _ => H.front (s _) fun _ => H.front (.modify fun _ h => h) fun _ => c _ _
    reveal := fun _ _ _ _ => .get fun _ _ => H.pure _
    answer := fun _ _ _ _ _ _ _ => H.bind _ _ _ _ (G.N * 1) 0 (H.each fun _ => Graded.ite _ (p _ _ _) (z _ _)) fun _ =>
      .get fun _ _ => H.pure _
    give := fun _ _ _ => p _ _ _
    take := fun _ _ _ _ => H.back (p _ _ _) _ }
end Flurry.Setup
