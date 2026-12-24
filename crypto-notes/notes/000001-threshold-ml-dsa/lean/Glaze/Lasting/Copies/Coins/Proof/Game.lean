import Glaze.Lasting.Copies.Coins.Proof.Tree
import Glaze.Lasting.Copies.Coins.Proof.Delivered
import Glaze.Lasting.Copies.Proof.Claims
import Glaze.Lasting.Copies.Proof.Fresh

/-! # All parties on equal tables, and the plain game as a program that reads new cells -/

noncomputable section

namespace Glaze.Lasting.Copies.Coins

open MeasureTheory
open scoped Classical

variable {P Mem File Coins : Type}

/-- One party is in step in both games, and each value in its record has shown in a view. -/
def InStep (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (seen : Hist → Prop) (s : State Mem File)
    (w : State Unit Unit × Plain Mem File) : Prop :=
  ∃ g, Good σ κ coins s g ∧ Sync σ κ coins s g w.2 ∧ w.1 = s.outside ∧ ∀ c H m₀, g c = some (H, m₀) → seen H

theorem InStep.step {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {seen : Hist → Prop} {s : State Mem File}
    {w : State Unit Unit × Plain Mem File} (h : InStep σ κ coins seen s w) (m : Move) :
    (real σ rules κ coins s m).2 = (ideal σ rules κ coins w m).2 ∧
      InStep σ κ coins (fun H => H ∈ (ideal σ rules κ coins w m).2.1.log.entries ∨ seen H) (real σ rules κ coins s m).1
        (ideal σ rules κ coins w m).1 := by
  obtain ⟨g, go, sy, e, sn⟩ := h
  obtain ⟨g', D⟩ := does σ (κ.local coins) w.2.shown s g m
  have out := move_outside σ (κ.local coins) ((asks σ rules s.outside w.2.shown m).foldl (Plain.move σ κ coins) w.2).shown s m
    fun i p hm hp u => by rw [hm]; exact sy.repeats go hp u
  simp only [real, ideal, e, out]
  exact ⟨trivial, g', go.step D, sy.step go D, rfl, fun c H m₀ e => ((go.adds D).last c H m₀ e).imp_right (sn c H m₀)⟩

theorem InStep.mono {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {seen seen' : Hist → Prop} {s : State Mem File}
    {w : State Unit Unit × Plain Mem File} (h : InStep σ κ coins seen s w) (hs : ∀ H, seen H → seen' H) : InStep σ κ coins seen' s w :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun c H m₀ e => hs H (h.2.2.2 c H m₀ e)⟩

theorem in_step [DecidableEq P] (G : Parties P Mem File Coins) (coins : P → Hist → ℕ → Coins) (t : ℕ) :
    (G.logged rules coins t).2 = (G.reduced rules coins t).2 ∧ ∀ i, InStep (G.σ i) (G.κ i) (coins i)
      (fun H => ∃ v, (i, v) ∈ (G.reduced rules coins t).2 ∧ H ∈ v.1.log.entries) ((G.logged rules coins t).1 i)
      ((G.reduced rules coins t).1 i) := by
  induction t with
  | zero => exact ⟨rfl, fun i => ⟨_, .first _, .first _, (first_outside _).symm, by simp⟩⟩
  | succ t ih =>
    obtain ⟨e, h⟩ := ih
    unfold Parties.logged Parties.reduced at e h ⊢
    simp only [plays, e]
    obtain ⟨e', h'⟩ := (h (G.A _).1).step (G.A _).2
    refine ⟨by rw [e'], fun i => ?_⟩
    by_cases hi : i = (G.A (G.reduced rules coins t).2).1
    · subst hi
      unfold Parties.reduced
      rw [Function.update_self, Function.update_self]
      exact h'.mono fun H hH => hH.elim (fun m => ⟨_, List.mem_cons_self .., m⟩) fun ⟨v, a, b⟩ => ⟨v, List.mem_cons_of_mem _ a, b⟩
    · unfold Parties.reduced at hi
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact (h i).mono fun H ⟨v, a, b⟩ => ⟨v, List.mem_cons_of_mem _ a, b⟩

/-- One party is in step in both games, and its record lies above each value that has shown. -/
def Above (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (seen : Hist → Prop) (s : State Mem File)
    (w : State Unit Unit × Plain Mem File) : Prop :=
  ∃ g, Good σ κ coins s g ∧ Sync σ κ coins s g w.2 ∧ w.1 = s.outside ∧ ∀ H, seen H → ∃ H' m₀, g H.count = some (H', m₀) ∧ H.Below H'

theorem Above.step {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {seen : Hist → Prop} {s : State Mem File}
    {w : State Unit Unit × Plain Mem File} (h : Above σ κ coins seen s w) (m : Move) :
      Above σ κ coins (fun H => H ∈ (ideal σ rules κ coins w m).2.1.log.entries ∨ seen H) (real σ rules κ coins s m).1
        (ideal σ rules κ coins w m).1 := by
  obtain ⟨g, go, sy, e, sn⟩ := h
  obtain ⟨g', D⟩ := does σ (κ.local coins) w.2.shown s g m
  have out := move_outside σ (κ.local coins) ((asks σ rules s.outside w.2.shown m).foldl (Plain.move σ κ coins) w.2).shown s m
    fun i p hm hp u => by rw [hm]; exact sy.repeats go hp u
  simp only [real, ideal, e, out]
  refine ⟨g', go.step D, sy.step go D, rfl, fun H hH => hH.elim (fun mem => ?_) fun old => ?_⟩
  · obtain ⟨m₀, e⟩ := (go.step D).entry H mem
    exact ⟨H, m₀, e, .refl _⟩
  · obtain ⟨H', m₀, e, b⟩ := sn H old
    obtain ⟨H'', e', b'⟩ := (go.adds D).le _ _ _ e
    exact ⟨H'', m₀, e', b.trans b'⟩

theorem Above.mono {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {seen seen' : Hist → Prop} {s : State Mem File}
    {w : State Unit Unit × Plain Mem File} (h : Above σ κ coins seen s w) (hs : ∀ H, seen' H → seen H) : Above σ κ coins seen' s w :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun H e => h.2.2.2 H (hs H e)⟩

theorem above [DecidableEq P] (G : Parties P Mem File Coins) (coins : P → Hist → ℕ → Coins) (t : ℕ) :
    ∀ i, Above (G.σ i) (G.κ i) (coins i)
      (fun H => ∃ v, (i, v) ∈ (G.reduced rules coins t).2 ∧ H ∈ v.1.log.entries) ((G.logged rules coins t).1 i)
      ((G.reduced rules coins t).1 i) := by
  induction t with
  | zero => exact fun i => ⟨_, .first _, .first _, (first_outside _).symm, by simp [Parties.reduced, plays]⟩
  | succ t ih =>
    have e := (in_step G coins t).1
    have h := ih
    unfold Parties.logged Parties.reduced at e h ⊢
    simp only [plays, e]
    have h' := (h (G.A (G.reduced rules coins t).2).1).step (G.A (G.reduced rules coins t).2).2
    intro i
    by_cases hi : i = (G.A (G.reduced rules coins t).2).1
    · subst hi
      unfold Parties.reduced at h' ⊢
      rw [Function.update_self, Function.update_self]
      refine h'.mono fun H ⟨v, a, b⟩ => ?_
      rcases List.mem_cons.1 a with a | a
      · obtain rfl := (Prod.mk.inj a).2
        exact .inl b
      · exact .inr ⟨v, a, b⟩
    · unfold Parties.reduced at hi
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
      refine (h i).mono fun H ⟨v, a, b⟩ => ?_
      rcases List.mem_cons.1 a with a | a
      · exact absurd (Prod.mk.inj a).1 hi
      · exact ⟨v, a, b⟩

theorem manyClaim : ManyClaim := by
  intro P Mem File Coins _ G coins t
  refine ⟨(in_step G coins t).1, fun i c ρ hr => ?_, fun i y m => ?_⟩
  swap
  · obtain ⟨h, ⟨v, a, b⟩, c⟩ := (delivered_seen G coins t).2 i y m
    refine ⟨⟨v, a, h, b, c⟩, fun ρ hr => ?_⟩
    obtain ⟨g, go, sy, -, sn⟩ := above G coins t i
    obtain ⟨H', m₀, e, bl⟩ := sn h ⟨v, a, b⟩
    obtain ⟨H, m₁, eg, Pa, -⟩ := sy.runs _ ρ hr
    rw [callsOf_count _ _ _ _ y c, e] at eg
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj eg)
    rw [Pa.task, callsOf_task _ _ _ _ y c, bl.2.1]
  obtain ⟨g, go, sy, -, sn⟩ := (in_step G coins t).2 i
  obtain ⟨H, m₀, eg, Pa, -⟩ := sy.runs c ρ hr
  obtain ⟨v, a, b⟩ := sn c H m₀ eg
  exact ⟨v, a, H, b, (go.bound c H m₀ eg).1, Pa.task.symm, Pa.parts ▸ (List.take_prefix _ _).map _⟩

/-- One act of the plain party `i`, as a program on the table. -/
def askReads (σ : Shape) (κ : Code Mem File Coins) (x₀ : Coins) (i : P) (π : Plain Mem File) (a : Ask) :
    Reads (P × Hist × ℕ) Coins (Plain Mem File) :=
  match π.cell a with
  | some y => .read (i, y) fun r => .ret (π.move σ κ (fun _ _ => r) a)
  | none => .ret (π.move σ κ (fun _ _ => x₀) a)

/-- A list of acts. -/
def asksReads (σ : Shape) (κ : Code Mem File Coins) (x₀ : Coins) (i : P) :
    List Ask → Plain Mem File → Reads (P × Hist × ℕ) Coins (Plain Mem File)
  | [], π => .ret π
  | a :: as, π => (askReads σ κ x₀ i π a).bind (asksReads σ κ x₀ i as)

theorem asksReads_eval (σ : Shape) (κ : Code Mem File Coins) (x₀ : Coins) (i : P) (T : P × Hist × ℕ → Coins) (as : List Ask) :
    ∀ π, (asksReads σ κ x₀ i as π).eval T = as.foldl (Plain.move σ κ (table T i)) π := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro π
    rw [asksReads, Reads.eval_bind, ih, List.foldl_cons]
    congr 1
    unfold askReads
    split
    · rename_i y e
      exact (freshClaim _ _ _ σ κ (fun _ _ => T (i, y)) π).1 (table T i) a fun h n e' => by
        obtain rfl : y = (h, n) := Option.some.inj (e.symm.trans e')
        rfl
    · rename_i e
      exact (freshClaim _ _ _ σ κ (fun _ _ => x₀) π).1 (table T i) a fun h n e' => by simp [e] at e'

/-- The plain game under the reduction, as a program on the table. -/
def playReads [DecidableEq P] (G : Parties P Mem File Coins) (off : Test → Bool) (x₀ : Coins) :
    ℕ → Reads (P × Hist × ℕ) Coins ((P → State Unit Unit × Plain Mem File) × List (P × View))
  | 0 => .ret (G.reduced off (fun _ _ _ => x₀) 0)
  | t + 1 => (playReads G off x₀ t).bind fun r =>
    let a := G.A r.2
    (asksReads (G.σ a.1) (G.κ a.1) x₀ a.1 (asks (G.σ a.1) off (r.1 a.1).1 (r.1 a.1).2.shown a.2) (r.1 a.1).2).bind fun π =>
      let y := move (G.σ a.1) off (repeats π.shown) (r.1 a.1).1 a.2
      .ret (Function.update r.1 a.1 (y.1, π), (a.1, y) :: r.2)

theorem playReads_eval [DecidableEq P] (G : Parties P Mem File Coins) (off : Test → Bool) (x₀ : Coins) (T : P × Hist × ℕ → Coins)
    (t : ℕ) : (playReads G off x₀ t).eval T = G.reduced off (table T) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [playReads, Reads.eval_bind, Reads.eval_bind, ih, asksReads_eval]
    rfl

section
variable {K : Type} {k : P × Hist × ℕ → K} (hk : ∀ a b, k a = k b → a.1 = b.1 ∧ a.2.1.count = b.2.1.count ∧ a.2.2 = b.2.2)

include hk in
theorem asksReads_new (σ : Shape) (κ : Code Mem File Coins) (x₀ : Coins) (i : P) (Q : P × Hist × ℕ → Prop) (as : List Ask) :
    ∀ (π : Plain Mem File) (s : Finset K), (∀ b, k b ∈ s → (b.1 = i → Beyond π b.2.1.count b.2.2) ∧ (b.1 ≠ i → Q b)) →
      (asksReads σ κ x₀ i as π).New k s fun π' s' => ∀ b, k b ∈ s' → (b.1 = i → Beyond π' b.2.1.count b.2.2) ∧ (b.1 ≠ i → Q b) := by
  induction as with
  | nil => exact fun _ _ h => h
  | cons a as ih =>
    intro π s h
    refine Reads.New.bind ih ?_
    unfold askReads
    split
    · rename_i y e
      obtain ⟨x, h', ρ, m, rfl, e1, e2, rfl⟩ := cell_some e
      refine ⟨fun hm => ?_, fun r b hb => ?_⟩
      · obtain ⟨ρ', e3, h3⟩ := (h _ hm).1 rfl
        obtain rfl : ρ = ρ' := Option.some.inj (e1.symm.trans e3)
        simp [e2] at h3
      · rcases Finset.mem_insert.1 hb with hb | hb
        · obtain ⟨b1, b2, b3⟩ := hk _ _ hb
          obtain ⟨ρ', er, h3⟩ := step_runs (σ := σ) (κ := κ) (coins := fun _ _ => r) π x h' e1 e2
          exact ⟨fun _ => ⟨ρ', by rw [er, b2]; simp, b3 ▸ h3⟩, fun ne => absurd b1 ne⟩
        · exact ⟨fun e => ((h b hb).1 e).move _, (h b hb).2⟩
    · exact fun b hb => ⟨fun e => ((h b hb).1 e).move _, (h b hb).2⟩

include hk in
theorem playReads_new [DecidableEq P] (G : Parties P Mem File Coins) (off : Test → Bool) (x₀ : Coins) (t : ℕ) :
    (playReads G off x₀ t).New k ∅ fun r s => ∀ b, k b ∈ s → Beyond (r.1 b.1).2 b.2.1.count b.2.2 := by
  induction t with
  | zero => exact fun b hb => absurd hb (Finset.notMem_empty _)
  | succ t ih =>
    refine Reads.New.bind (fun r s h => Reads.New.bind (fun π s' h' b hb => ?_)
      (asksReads_new hk _ _ x₀ _ (fun b => Beyond (r.1 b.1).2 b.2.1.count b.2.2) _ _ s fun b hb => ⟨fun e => e ▸ h b hb, fun _ => h b hb⟩)) ih
    by_cases e : b.1 = (G.A r.2).1
    · simpa [e] using (h' b hb).1 e
    · simpa [e] using (h' b hb).2 e

end

/-- An event on the plain game under the reduction has one chance on tables and on tapes. -/
theorem table_tapes [DecidableEq P] [Fintype Coins] [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] (ν : Measure Coins)
    [IsProbabilityMeasure ν] (G : Parties P Mem File Coins) (off : Test → Bool) (t : ℕ)
    (E : (P → State Unit Unit × Plain Mem File) × List (P × View) → Prop) :
    chance ν (fun T => E (G.reduced off (table T) t)) = chance ν fun T => E (G.reduced off (tapes T) t) := by
  obtain ⟨x₀⟩ : Nonempty Coins := nonempty_of_isProbabilityMeasure ν
  have h1 := Reads.chance_eq ν id E _ (playReads_new (k := id) (by rintro a _ rfl; simp) G off x₀ t)
  have h2 := Reads.chance_eq ν (fun a : P × Hist × ℕ => (a.1, a.2.1.count, a.2.2)) E _
    (playReads_new (fun a b e => by simpa using e) G off x₀ t)
  simp only [playReads_eval] at h1 h2
  exact h1.trans h2.symm

theorem coinsClaim : CoinsClaim := by
  intro P Mem File Coins _ _ _ _ ν _ G t E
  rw [← table_tapes ν G _ t fun r => E r.2]
  exact congrArg _ (funext fun T => by rw [(manyClaim _ _ _ _ G _ t).1])

theorem winClaim : WinClaim := by
  intro P Mem File Coins _ _ _ _ ν _ G t forged holds
  refine (coinsClaim _ _ _ _ ν G t fun vs =>
    ∃ μ, forged vs μ ∧ ∀ v ∈ vs, ∀ h ∈ v.2.1.log.entries, ∀ y ∈ h.calls, ¬ holds h.task y.1 μ).le.trans (measure_mono ?_)
  rintro T ⟨μ, hf, hn⟩
  refine ⟨(manyClaim _ _ _ _ G (tapes T) t).2.1, μ, hf, fun i y m => ?_⟩
  obtain ⟨v, hv, h, hh, c⟩ := ((manyClaim _ _ _ _ G (tapes T) t).2.2 i y m).1
  rw [callsOf_task _ _ _ _ y c]
  exact hn _ hv h hh y c

theorem sameClaim : SameClaim := by
  refine ⟨fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun S f A s₀ t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [plays, play] at ih ⊢
    rw [← ih]
    simp

theorem tapeClaim : TapeClaim := by
  rintro P Mem File Coins σ κ T i π x ⟨c, t, b, q⟩ ⟨c', t', b', q'⟩ e
  obtain rfl : c = c' := e
  rfl

end Glaze.Lasting.Copies.Coins

end
