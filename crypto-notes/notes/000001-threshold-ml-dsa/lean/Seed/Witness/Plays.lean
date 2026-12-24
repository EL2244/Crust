import Seed.Witness.Run
/-! # Five adversaries and their runs, on any setup -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq
variable {F S U V P K Y α : Type} [Field F] {p : Setup F S U V P} (s : S)

/-- The dealing and the record of files. -/
def start (D : p.Deal) (X : p.Fix K) (k : p.Adversary K Y α) : p.Adversary K Y α :=
  .ask (.deal s D) fun _ => .ask (.fix s X) fun _ => k
/-- The state after both records. -/
def started (D : p.Deal) (X : p.Fix K) (σ : p.State K) : p.State K :=
  { σ with deal := Function.update σ.deal s D, fix := Function.update σ.fix s X, sound := insert s σ.sound }

variable {s} {rule : p.State K → S → V → Bool → Prop} {real : Bool} {ω : p.Draws K Y} {D : p.Deal} {X : p.Fix K}
theorem start_runs {σ : p.State K} (h0 : σ.deal s = none) (h0' : σ.fix s = none) (h1 : σ.seedTests = ∅)
    (h2 : σ.tailTests = ∅) (hD : DealOk σ s D) (hX : FixOk σ s X) (hc : #(corruptIn σ s) ≤ p.f s)
    {k : p.Adversary K Y α} {r} (h : Runs (host rule real ω) k (started s D X σ) r) :
    Runs (host rule real ω) (start s D X k) σ r := by
  have m1 : move σ (.deal s D) = { σ with deal := Function.update σ.deal s D } := by simp [move, h0, hD]
  have s1 : step σ rule (.deal s D) = { σ with deal := Function.update σ.deal s D } := by
    rw [step_free (by rw [m1]; exact h1) (by rw [m1]; exact h2), m1]
  have m2 : move { σ with deal := Function.update σ.deal s D } (.fix s X) = started s D X σ := by
    have a : FixOk { σ with deal := Function.update σ.deal s D } s X := hX
    have b : #(corruptIn { σ with deal := Function.update σ.deal s D } s) ≤ p.f s := hc
    simp only [move]
    rw [if_pos ⟨by simp, h0', a⟩, if_pos b]; rfl
  refine Runs.ask (Runs.ask ?_)
  dsimp only [host]
  rw [s1, step_free (by rw [m2]; exact h1) (by rw [m2]; exact h2), m2]
  exact h

theorem started_deal (σ : p.State K) : (started s D X σ).deal s = some D := by simp [started]
theorem started_fix (σ : p.State K) : (started s D X σ).fix s = some X := by simp [started]
theorem started_sound (σ : p.State K) : s ∈ (started s D X σ).sound := by simp [started]
/-- The calls that the claims count. -/
def keyOrPad : p.Call K → Bool | .hashKey .. | .hashPad .. => true | _ => false
def padCall : p.Call K → Bool | .hashPad .. => true | _ => false
def seedCall : p.Call K → Bool | .hashSeed .. => true | _ => false
theorem start_calls {mark : p.Call K → Bool} (h1 : mark (.deal s D) = false) (h2 : mark (.fix s X) = false)
    {k : p.Adversary K Y α} {n : ℕ} (h : k.Calls mark n) : (start s D X k).Calls mark n :=
  ⟨by simp [h1], fun _ => ⟨by simp [h2], fun _ => by rw [h1, h2]; exact h⟩⟩
theorem calls_congr {mark mark' : p.Call K → Bool} (e : ∀ x, mark x = mark' x) {k : p.Adversary K Y α} {n : ℕ}
    (h : k.Calls mark n) : k.Calls mark' n := funext e ▸ h

/-- A test of a seed on a state with no earlier test: it is taken if the rule allows it. -/
theorem test_step {σ : p.State K} {u : U} (hD : σ.deal s = some D) (h1 : σ.seedTests = ∅) (h2 : σ.tailTests = ∅) :
    step σ rule (.testSeed s u) = if rule { σ with seedTests := {(s, u)} } s (p.row u) false then
      { σ with seedTests := {(s, u)} } else σ := by
  have m : move σ (.testSeed s u) = { σ with seedTests := {(s, u)} } := by simp [move, hD, h1]
  unfold step
  rw [m]
  simp [h2]

/-- The test, then whether it was answered. -/
def answered (s : S) (u : U) : p.Adversary K Y Bool := .ask (.testSeed s u) fun r => .ret r.isSome
theorem answered_runs {σ : p.State K} {u : U} (hD : σ.deal s = some D) (h1 : σ.seedTests = ∅) (h2 : σ.tailTests = ∅) :
    ∃ r, Runs (host rule real ω) (answered s u) σ r ∧
      (r.1 = true ↔ rule { σ with seedTests := {(s, u)} } s (p.row u) false) := by
  refine ⟨(_, _), Runs.ask (Runs.ret ..), ?_⟩
  dsimp only [host]
  rw [test_step hD h1 h2]
  split_ifs with h <;> simp [reply, hD, h, h1]

/-- The test, then a call of H(seed; ·) on a guess y of the head of P(0), and whether the two agree. -/
def compare (s : S) (u : U) (y : p.Head) : p.Adversary K Y Bool :=
  .ask (.testSeed s u) fun r => .ask (.hashSeed s u y) fun z => .ret (decide (r = some z))
theorem compare_calls (u : U) (y : p.Head) :
    (compare (K := K) (Y := Y) s u y).Calls keyOrPad 0 ∧ (compare (K := K) (Y := Y) s u y).Calls seedCall 1 := by
  simp [compare, Prog.Calls, keyOrPad, seedCall]
theorem compare_runs {σ : p.State K} {u : U} (hD : σ.deal s = some D) (h1 : σ.seedTests = ∅) (h2 : σ.tailTests = ∅)
    (h : rule { σ with seedTests := {(s, u)} } s (p.row u) false) :
    ∃ r, Runs (host rule real ω) (compare s u (point ω s D (p.row u) 0).1) σ r ∧
      (r.1 = true ↔ real = true ∨ ω.freshSeed s u = ω.seed s u (point ω s D (p.row u) 0).1) := by
  refine ⟨(_, _), Runs.ask (Runs.ask (Runs.ret ..)), ?_⟩
  simp only [decide_eq_true_eq, test_step hD h1 h2, if_pos h]
  cases real <;> simp [reply, hD]

/-- The parties of the list erase all their state of the session, and are then corrupted. -/
def seize (s : S) : List F → p.Adversary K Y α → p.Adversary K Y α
  | [], k => k
  | j :: L, k => .ask (.erase s j true) fun _ => .ask (.corrupt (p.party s j)) fun _ => seize s L k
theorem seize_runs (hi : Set.InjOn (p.party s) (p.committee s)) : ∀ (L : List F) (σ : p.State K),
    σ.seedTests = ∅ → σ.tailTests = ∅ → (∀ j ∈ L, j ∈ p.committee s) →
      ∃ σ' : p.State K, σ'.deal = σ.deal ∧ σ'.votes = σ.votes ∧ σ'.exposed s = σ.exposed s ∧ σ'.seedTests = ∅ ∧
        σ'.tailTests = ∅ ∧ (∀ a, a ∈ σ'.corrupt ↔ a ∈ σ.corrupt ∨ ∃ j ∈ L, p.party s j = a) ∧
        ∀ (k : p.Adversary K Y α) r, Runs (host rule real ω) k σ' r → Runs (host rule real ω) (seize s L k) σ r
  | [], σ, h1, h2, _ => ⟨σ, rfl, rfl, rfl, h1, h2, by simp, fun _ _ h => h⟩
  | j :: L, σ, h1, h2, hL => by
    obtain ⟨σ', a1, a2, a3, a4, a5, a6, a7⟩ := seize_runs hi L (move (move σ (.erase s j true)) (.corrupt (p.party s j)))
      h1 h2 fun i hi => hL i (by simp [hi])
    refine ⟨σ', a1, a2, a3.trans ?_, a4, a5, fun a => ?_, fun k r h => Runs.ask (Runs.ask ?_)⟩
    · simp only [move, Function.update_self]
      refine union_eq_left.2 fun i hi' => ?_
      obtain ⟨b1, b2⟩ := mem_filter.1 hi'
      obtain ⟨b3, b4⟩ := mem_sdiff.1 b1
      exact absurd (hi b3 (hL j (by simp)) b2 ▸ mem_insert_self _ _) b4
    · rw [a6]
      simp only [move, mem_insert, List.mem_cons, exists_eq_or_imp]
      tauto
    · dsimp only [host]
      rw [step_free (x := .erase s j true) h1 h2, 
        step_free (σ := move σ (.erase s j true)) (x := .corrupt (p.party s j)) h1 h2]
      exact a7 k r h

/-- The parties of the list are corrupted before they erase, and show their points. -/
def peek (s : S) : List F → (F → F → p.Row) → ((F → F → p.Row) → p.Adversary K Y α) → p.Adversary K Y α
  | [], g, k => k g
  | j :: L, g, k => .ask (.corrupt (p.party s j)) fun _ => .ask (.inspect s j) fun r =>
      peek s L (Function.update g j ((r.map (·.1)).getD 0)) k
theorem peek_calls (mark : p.Call K → Bool) (hc : ∀ a, mark (.corrupt a) = false) (hn : ∀ j, mark (.inspect s j) = false)
    (n : ℕ) (k : (F → F → p.Row) → p.Adversary K Y α) (hk : ∀ g, (k g).Calls mark n) :
    ∀ (L : List F) g, (peek s L g k).Calls mark n
  | [], g => hk g
  | j :: L, g => ⟨by simp [hc], fun _ => ⟨by simp [hn], fun _ => by
      rw [hc, hn]; exact peek_calls mark hc hn n k hk L _⟩⟩
theorem peek_runs (hi : Set.InjOn (p.party s) (p.committee s)) : ∀ (L : List F) (g : F → F → p.Row) (σ : p.State K),
    σ.seedTests = ∅ → σ.tailTests = ∅ → σ.wiped s = ∅ → (∀ j ∈ L, j ∈ p.committee s) →
      ∃ (g' : F → F → p.Row) (σ' : p.State K), σ'.deal = σ.deal ∧ σ'.votes = σ.votes ∧
        (∀ j, j ∈ σ'.exposed s ↔ j ∈ σ.exposed s ∨ j ∈ L) ∧ σ'.seedTests = ∅ ∧
        σ'.tailTests = ∅ ∧ (∀ a, a ∈ σ'.corrupt ↔ a ∈ σ.corrupt ∨ ∃ j ∈ L, p.party s j = a) ∧
        (∀ j, g' j = if j ∈ L then (fun i => if i ∈ p.committee s then honest ω s i j else 0) else g j) ∧
        ∀ (k : (F → F → p.Row) → p.Adversary K Y α) r, Runs (host rule real ω) (k g') σ' r →
          Runs (host rule real ω) (peek s L g k) σ r
  | [], g, σ, h1, h2, _, _ => ⟨g, σ, rfl, rfl, by simp, h1, h2, by simp, by simp, fun _ _ h => h⟩
  | j :: L, g, σ, h1, h2, h3, hL => by
    have hj := hL j (by simp)
    have he : ∀ i, i ∈ (move σ (.corrupt (p.party s j))).exposed s ↔ i ∈ σ.exposed s ∨ i = j := fun i => by
      simp only [move, h3, sdiff_empty, mem_union, mem_filter]
      exact or_congr_right ⟨fun b => hi b.1 hj b.2, fun b => by subst b; exact ⟨hj, rfl⟩⟩
    obtain ⟨g', σ', a1, a2, a3, a4, a5, a6, a7, a8⟩ := peek_runs hi L
      (Function.update g j fun i => if i ∈ p.committee s then honest ω s i j else 0)
      (move σ (.corrupt (p.party s j))) h1 h2 h3 fun i hi => hL i (by simp [hi])
    refine ⟨g', σ', a1, a2, fun i => ?_, a4, a5, fun a => ?_, fun i => ?_, fun k r h => Runs.ask (Runs.ask ?_)⟩
    · rw [a3, he, List.mem_cons, or_assoc]
    · rw [a6]
      simp only [move, mem_insert, List.mem_cons, exists_eq_or_imp]
      tauto
    · rw [a7]
      by_cases e : i = j
      · subst e; simp
      · simp [e]
    · dsimp only [host]
      rw [step_free (x := .corrupt (p.party s j)) h1 h2, 
        step_free (σ := move σ (.corrupt (p.party s j))) (x := .inspect s j) h1 h2]
      have : (reply (move (move σ (.corrupt (p.party s j))) (.inspect s j)) real ω (.inspect s j)) =
          some (fun i => if i ∈ p.committee s then honest ω s i j else 0, ω.coef s j, ω.part s j) :=
        if_pos ((he j).2 (.inr rfl))
      rw [this]
      exact a8 k r h

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
/-- A fresh value meets the true seed on a share 1/|Y| of the draws at most. -/
theorem fresh_share (s : S) (u : U) (D : p.Deal) : share (fun ω : p.Draws K Y =>
    ω.freshSeed s u = ω.seed s u (point ω s D (p.row u) 0).1) ≤ 1 / Fintype.card Y := by
  have := Tree.card_meets_le (Ω := p.Draws K Y) (fun ω => ω.freshSeed s u)
    (fun ω g => { ω with freshSeed := Function.update ω.freshSeed s (Function.update (ω.freshSeed s) u g) })
    (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) univ (fun _ _ _ => mem_univ _)
    (fun ω => {ω.seed s u (point ω s D (p.row u) 0).1}) (fun _ _ _ => rfl) 1 (fun _ _ => by simp)
  simp only [mem_singleton, card_univ] at this
  have h : (#{ω : p.Draws K Y | ω.freshSeed s u = ω.seed s u (point ω s D (p.row u) 0).1} : ℝ) * Fintype.card Y ≤
      1 * Fintype.card (p.Draws K Y) := by exact_mod_cast this
  unfold share
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]
  convert h
/-- An adversary that always reaches compare on the true head tells the two worlds apart but for 1/|Y|. -/
theorem gap_of_compare {A : p.Adversary K Y Bool} {u : U} (h : ∀ real (ω : p.Draws K Y), ∃ r,
    Runs (host rule real ω) A {} r ∧
      (r.1 = true ↔ real = true ∨ ω.freshSeed s u = ω.seed s u (point ω s D (p.row u) 0).1)) :
    1 - 1 / Fintype.card Y ≤ |play rule true A (fun b _ _ => b = true) - play rule false A fun b _ _ => b = true| := by
  have h1 : play rule true A (fun b _ _ => b = true) = 1 :=
    (chance_of_runs (G := fun _ => True) fun ω => (h true ω).imp fun _ a => ⟨a.1, by simpa using a.2⟩).trans share_true
  have h2 : play rule false A (fun b _ _ => b = true) ≤ 1 / Fintype.card Y :=
    (chance_of_runs fun ω => (h false ω).imp fun _ a => ⟨a.1, by simpa using a.2⟩).trans_le (fresh_share s u D)
  exact le_trans (by linarith) (le_abs_self _)
end Seed.Witness
