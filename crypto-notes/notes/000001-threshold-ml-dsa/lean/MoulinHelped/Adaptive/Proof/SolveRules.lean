import MoulinHelped.Adaptive.Proof.SolvePlan
import MoulinHelped.Adaptive.Static.Proof.Programs.Rules
/-! # Where the kept masks of a program lie -/
open Moulin
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {α β : Type} {p : Program Affine α} {q : Program Affine β} {n : ℕ}

section
variable {c c' : List (Relation Affine)} {r : List (Fp × Affine)}
theorem masksOf_cons (x : Relation Affine) (c : List (Relation Affine)) :
    masksOf (x :: c) true = masksOf c true + if x.mask = some true then 1 else 0 := by
  simp [masksOf, List.countP_cons]
theorem masksOf_append (c c' : List (Relation Affine)) : masksOf (c ++ c') true = masksOf c true + masksOf c' true := by
  simp [masksOf, List.countP_append]
theorem Placed.length (h : Placed c n r) : r.length = c.length := by
  induction c generalizing n r with
  | nil => simp only [Placed] at h; simp [h]
  | cons x c ih =>
    rcases r with _ | ⟨y, r⟩
    · exact h.elim
    · simp only [Placed] at h
      split_ifs at h
      · simp [ih h.2]
      · simp [ih h]
theorem tagged_plain (h0 : masksOf c true = 0) (h : r.length = c.length) (n : ℕ) : Placed c n r := by
  induction c generalizing r with
  | nil => exact List.length_eq_zero_iff.1 h
  | cons x c ih =>
    rcases r with _ | ⟨y, r⟩
    · simp at h
    · rw [masksOf_cons] at h0
      have hx : ¬ x.mask = some true := fun e => by simp [e] at h0
      simp only [Placed, if_neg hx]
      exact ih (by omega) (by simpa using h)
theorem Placed.split (h : Placed (c ++ c') n r) :
    Placed c n (r.take c.length) ∧ Placed c' (n + masksOf c true) (r.drop c.length) := by
  induction c generalizing n r with
  | nil => exact ⟨by simp [Placed], by simpa [masksOf] using h⟩
  | cons x c ih =>
    rcases r with _ | ⟨y, r⟩
    · exact h.elim
    · simp only [List.cons_append, Placed] at h
      simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, Placed, masksOf_cons]
      split_ifs at h ⊢
      · exact ⟨⟨h.1, (ih h.2).1⟩, by rw [show n + (masksOf c true + 1) = n + 1 + masksOf c true by omega]; exact (ih h.2).2⟩
      · exact ih h
theorem tagged_results (c : List (Relation Affine)) (m : Bool → ℕ) (y : List Fp) (hy : y.length = c.length) :
    Placed c (m true) (results c m y) ∧ (assign c m).2 true = m true + masksOf c true := by
  induction c generalizing m y with
  | nil => exact ⟨by simp [Placed, results, assign], rfl⟩
  | cons x c ih =>
    rcases y with _ | ⟨y, ys⟩
    · simp at hy
    have hres : results (x :: c) m (y :: ys) = (y, (x.mask.elim 0 fun b => cell b (m b)) + y • (1 : Affine)) ::
        results c (fun b => if x.mask = some b then m b + 1 else m b) ys := rfl
    have h2 : (assign (x :: c) m).2 = (assign c fun b => if x.mask = some b then m b + 1 else m b).2 := rfl
    obtain ⟨i1, i2⟩ := ih (fun b => if x.mask = some b then m b + 1 else m b) ys (by simpa using hy)
    rw [hres, h2, i2, masksOf_cons]
    simp only [Placed]
    by_cases hx : x.mask = some true
    · simp only [if_pos hx] at i1 ⊢
      exact ⟨⟨by rw [hx]; rfl, i1⟩, by omega⟩
    · simp only [if_neg hx] at i1 ⊢
      exact ⟨i1, rfl⟩
theorem Placed.cells (hc : ∀ x ∈ c, x.mask = some true) (h : Placed c n r) :
    masksOf c true = c.length ∧ ∀ i < c.length, (r.getD i 0).2 = cell true (n + i) + (r.getD i 0).1 • 1 := by
  induction c generalizing n r with
  | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons x c ih =>
    rcases r with _ | ⟨y, r⟩
    · exact h.elim
    have hx : x.mask = some true := hc x (by simp)
    simp only [Placed, if_pos hx] at h
    obtain ⟨i1, i2⟩ := ih (fun z hz => hc z (by simp [hz])) h.2
    refine ⟨by rw [masksOf_cons, if_pos hx, i1]; rfl, fun i hi => ?_⟩
    rcases i with _ | i
    · exact h.1
    · rw [List.getD_cons_succ, i2 i (by simpa using hi), show n + 1 + i = n + (i + 1) by omega]
theorem plain_step {k : List (Fp × Affine) → Program Affine α} : (Program.step c k).Plain ↔
    masksOf c true = 0 ∧ ∀ r : List (Fp × Affine), r.length = c.length → (k r).Plain :=
  ⟨fun h => ⟨(h 1).1, fun r hr s => (h (s + 1)).2 r hr⟩, fun h s => by
    rcases s with _ | s
    · trivial
    · exact ⟨h.1, fun r hr => h.2 r hr s⟩⟩
theorem Program.Waits.less {s : ℕ} (h : p.Waits (s + 1)) : p.Waits s := by
  induction s generalizing p with
  | zero => cases p <;> trivial
  | succ s ih =>
    cases p with
    | step c k => exact ⟨h.1, fun r hr => ih (h.2 r hr)⟩
    | _ => trivial
theorem Program.Plain.bind_waits {f : α → Program Affine β} {s : ℕ} (h : p.Plain) (hf : ∀ a, (f a).Waits s) : (p.bind f).Waits s := by
  induction p generalizing s with
  | done a => exact hf a
  | fail => cases s <;> trivial
  | step c k ih =>
    rcases s with _ | s
    · trivial
    · exact ⟨(plain_step.1 h).1, fun r hr => ih r ((plain_step.1 h).2 r hr) fun a => (hf a).less⟩
theorem par_fail : p.par (Program.fail : Program Affine β) = .fail := by cases p <;> rfl
theorem fail_par : (Program.fail : Program Affine α).par q = .fail := by cases q <;> rfl
end

variable [MoulinHelped.Adaptive.Bad]
set_option linter.unusedSectionVars false
theorem lays_walk {G : Setup} {m : Bool → ℕ} {seen₀ seen : List OpenedRelation} {γ γ' : List (Broadcast G)} {a : α} {last : ℕ → α → Prop}
    (hw : walk p m seen₀ γ = some (a, seen, γ')) (h : p.Lays (m true) last) : ∃ k, last k a := by
  induction p generalizing m seen₀ γ with
  | done b =>
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, -, -⟩ := hw
    exact ⟨_, h⟩
  | fail => simp [walk] at hw
  | step c k ih =>
    rcases γ with _ | ⟨r₀, γ⟩
    · simp [walk] at hw
    have hw' : walk (k (results c m ((List.range c.length).map fun j => (r₀.sum j).1))) (assign c m).2
      (seen₀ ++ (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c m).1).zip
        ((List.range c.length).map fun j => (r₀.sum j).1)) γ = some (a, seen, γ') := hw
    obtain ⟨h1, h2⟩ := tagged_results c m ((List.range c.length).map fun j => (r₀.sum j).1) (by simp)
    exact ih _ hw' (by rw [h2]; exact h _ h1)
theorem Program.Lays.mono {l l' : ℕ → α → Prop} (h : p.Lays n l) (hl : ∀ m a, l m a → l' m a) : p.Lays n l' := by
  induction p generalizing n with
  | done a => exact hl _ _ h
  | fail => trivial
  | step c k ih => exact fun r hr => ih r (h r hr)
theorem Program.lays_map_iff {f : α → β} {l : ℕ → β → Prop} : (f <$> p).Lays n l ↔ p.Lays n fun m a => l m (f a) := by
  induction p generalizing n with
  | done a => rfl
  | fail => rfl
  | step c k ih =>
    show (step c fun r => f <$> k r).Lays n l ↔ _
    simp only [Lays, ih]
theorem Program.Lays.bind {f : α → Program Affine β} {l : ℕ → β → Prop} (h : p.Lays n fun m a => (f a).Lays m l) : (p.bind f).Lays n l := by
  induction p generalizing n with
  | done a => exact h
  | fail => trivial
  | step c k ih => exact fun r hr => ih r (h r hr)
theorem Program.Uses.plain {l : α → Prop} {s w cl pr : ℕ} {m : Bool → ℕ} (h : p.Uses l s w cl pr m) (hm : m true = 0) : p.Plain := by
  induction p generalizing s cl pr m with
  | done a => intro s; cases s <;> trivial
  | fail => intro s; cases s <;> trivial
  | step c k ih =>
    obtain ⟨-, -, -, -, h4, h5⟩ := h
    exact plain_step.2 ⟨by have := h4 true; omega, fun r hr => ih r (h5 r hr) (by simp [hm])⟩
theorem Program.Plain.lays (h : p.Plain) : p.Lays n fun m _ => m = n := by
  induction p with
  | done a => exact rfl
  | fail => trivial
  | step c k ih =>
    intro r hr
    rw [(plain_step.1 h).1]
    exact ih r ((plain_step.1 h).2 r hr.length)
theorem Program.Plain.bind_lays {f : α → Program Affine β} {l : ℕ → β → Prop} (h : p.Plain) (hf : ∀ a, (f a).Lays n l) : (p.bind f).Lays n l :=
  Program.Lays.bind (h.lays.mono fun _ a e => e ▸ hf a)
theorem lays_need {P : Prop} {l : ℕ → Unit → Prop} (h : P → l n ()) : (need P : Program Affine Unit).Lays n l := by
  unfold need; split
  · exact h ‹_›
  · trivial
theorem Program.Lays.par_left {l : ℕ → α → Prop} (h : p.Lays n l) (hq : q.Plain) : (p.par q).Lays n fun m z => l m z.1 := by
  induction p generalizing q n with
  | done a =>
    show ((a, ·) <$> q).Lays n _
    rw [lays_map_iff]
    exact hq.lays.mono fun _ _ e => e ▸ h
  | fail => rw [fail_par]; trivial
  | step c k ih =>
    cases q with
    | done b =>
      show ((·, b) <$> step c k).Lays n _
      rw [lays_map_iff]; exact h
    | fail => trivial
    | step c' k' =>
      intro r hr
      obtain ⟨t1, t2⟩ := hr.split
      rw [masksOf_append, (plain_step.1 hq).1]
      exact ih _ (h _ t1) ((plain_step.1 hq).2 _ t2.length)
theorem Program.Lays.par_right {l : ℕ → β → Prop} (hp : p.Plain) (h : q.Lays n l) : (p.par q).Lays n fun m z => l m z.2 := by
  induction p generalizing q n with
  | done a =>
    show ((a, ·) <$> q).Lays n _
    rw [lays_map_iff]; exact h
  | fail => rw [fail_par]; trivial
  | step c k ih =>
    cases q with
    | done b =>
      show ((·, b) <$> step c k).Lays n _
      rw [lays_map_iff]
      exact hp.lays.mono fun _ _ e => e ▸ h
    | fail => trivial
    | step c' k' =>
      intro r hr
      obtain ⟨t1, t2⟩ := hr.split
      rw [(plain_step.1 hp).1] at t2
      rw [masksOf_append, (plain_step.1 hp).1, zero_add]
      exact ih _ ((plain_step.1 hp).2 _ t1.length) (h _ t2)
theorem Program.Lays.par_then {l₁ : α → Prop} {l₂ : ℕ → β → Prop} {u : α → Prop} {n₁ s w cl pr : ℕ} {m : Bool → ℕ}
    (hs : p.Uses u (s + 1) w cl pr m) (hq : q.Waits s) (h₁ : p.Lays n fun k a => k = n₁ ∧ l₁ a) (h₂ : q.Lays n₁ l₂) :
    (p.par q).Lays n fun k z => l₁ z.1 ∧ l₂ k z.2 := by
  induction p generalizing q n s cl pr m with
  | done a =>
    show ((a, ·) <$> q).Lays n _
    rw [lays_map_iff]
    obtain ⟨rfl, h⟩ : n = n₁ ∧ l₁ a := h₁
    exact h₂.mono fun _ _ e => ⟨h, e⟩
  | fail => rw [fail_par]; trivial
  | step c k ih =>
    cases q with
    | done b =>
      show ((·, b) <$> step c k).Lays n _
      rw [lays_map_iff]
      exact h₁.mono fun _ _ e => ⟨e.2, e.1 ▸ h₂⟩
    | fail => trivial
    | step c' k' =>
      intro r hr
      obtain ⟨t1, t2⟩ := hr.split
      have u1 := hs.2.2.2.2.2 _ t1.length
      have l1 := h₁ _ t1
      rw [masksOf_append]
      rcases s with _ | s
      · beta_reduce
        generalize k (r.take c.length) = p' at u1 l1
        cases p' with
        | done a =>
          obtain ⟨e, h⟩ : n + masksOf c true = n₁ ∧ l₁ a := l1
          show ((a, ·) <$> k' _).Lays _ _
          rw [lays_map_iff, ← add_assoc, e]
          exact (h₂ _ (e ▸ t2)).mono fun _ _ e => ⟨h, e⟩
        | fail => rw [fail_par]; trivial
        | step c'' k'' => exact absurd u1.1 (by simp)
      · have l2 := h₂ _ (tagged_plain hq.1 t2.length n₁)
        rw [hq.1] at l2 ⊢
        exact ih _ u1 (hq.2 _ t2.length) l1 l2
theorem lays_masked {c : ℕ} {P : Pairs Affine} {v : ℕ → Affine} : (maskedOpen true c P v).Lays n fun m x => m = n + c ∧ Cells n c x := by
  unfold maskedOpen
  rw [Program.lays_map_iff]
  intro r hr
  have hl := hr.length
  obtain ⟨h1, h2⟩ := hr.cells fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; rfl
  simp only [List.length_map, List.length_range] at hl h1 h2
  refine ⟨by rw [h1], fun i hi => ⟨_, h2 i hi⟩, fun i hi => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show r.length ≤ i by omega)]
theorem uses_masked_one {c : ℕ} {P : Pairs Affine} {v : ℕ → Affine} :
    (maskedOpen true c P v).Uses (fun _ => True) (0 + 1) c c (c * P.length) fun b => if some true = some b then c else 0 := by
  unfold maskedOpen
  rw [Program.uses_map_iff]
  exact uses_claims fun _ => trivial
theorem lays_fold_masked {c : ℕ} {P : ℕ → Pairs Affine} {v : ℕ → ℕ → Affine} (L : List ℕ) :
    ((L.map fun i => maskedOpen true c (P i) (v i)).foldr (fun (x : Program Affine (ℕ → Affine)) (y : Program Affine (List (ℕ → Affine))) =>
      (fun z : (ℕ → Affine) × List (ℕ → Affine) => z.1 :: z.2) <$> x.par y) (pure [])).Lays n
      fun m x => m = n + c * L.length ∧ x.length = L.length ∧ ∀ i < L.length, Cells (n + c * i) c (x.getD i 0) := by
  induction L generalizing n with
  | nil => exact ⟨rfl, rfl, fun i hi => by simp at hi⟩
  | cons a L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Program.lays_map_iff]
    refine (Program.Lays.par_then uses_masked_one (by cases (List.foldr _ _ _ : Program Affine _) <;> trivial) lays_masked ih).mono ?_
    rintro m z ⟨h1, h2, h3, h4⟩
    refine ⟨by rw [h2, List.length_cons]; ring, by simp [h3], fun i hi => ?_⟩
    rcases i with _ | i
    · exact h1
    · rw [List.getD_cons_succ, show n + c * (i + 1) = n + c + c * i by ring]
      exact h4 i (by simpa using hi)
theorem lays_all_masked {K c : ℕ} {P : ℕ → Pairs Affine} {v : ℕ → ℕ → Affine} :
    (all K fun i => maskedOpen true c (P i) (v i)).Lays n fun m x => m = n + c * K ∧ (∀ i < K, Cells (n + c * i) c (x i)) ∧ ∀ i ≥ K, x i = 0 := by
  unfold all
  rw [Program.lays_map_iff]
  refine (lays_fold_masked (List.range K)).mono ?_
  rintro m x ⟨h1, h2, h3⟩
  simp only [List.length_range] at h1 h2 h3
  refine ⟨h1, h3, fun i hi => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show x.length ≤ i by omega)]
theorem Program.Plain.waits_bind {f : α → Program Affine β} {s : ℕ} (h : p.Plain) (hm : p.Moves) (hf : ∀ a, (f a).Waits s) :
    (p.bind f).Waits (s + 1) := by
  cases p with
  | done a => exact absurd rfl (hm a)
  | fail => trivial
  | step c k => exact ⟨(plain_step.1 h).1, fun r hr => ((plain_step.1 h).2 r hr).bind_waits hf⟩
theorem Program.Moves.bind {f : α → Program Affine β} (h : p.Moves) : (p.bind f).Moves := by
  cases p with
  | done a => exact absurd rfl (h a)
  | fail => exact fun _ e => by cases e
  | step c k => exact fun _ e => by cases e
theorem Program.Moves.map {f : α → β} (h : p.Moves) : (f <$> p).Moves := h.bind
theorem Program.Moves.par_left (h : p.Moves) : (p.par q).Moves := by
  cases p with
  | done a => exact absurd rfl (h a)
  | fail => rw [fail_par]; exact fun _ e => by cases e
  | step c k => cases q <;> exact fun _ e => by cases e
theorem Program.Moves.par_right (h : q.Moves) : (p.par q).Moves := by
  cases p with
  | done a => exact h.map
  | fail => rw [fail_par]; exact fun _ e => by cases e
  | step c k => cases q <;> exact fun _ e => by cases e
theorem moves_all [Zero α] {K : ℕ} {P : ℕ → Program Affine α} (hK : 0 < K) (h : (P 0).Moves) : (all K P).Moves := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  unfold all
  rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons]
  exact h.par_left.map.map
theorem Cells.linear {c i : ℕ} {x : ℕ → Affine} (h : Cells n c x) (U : Dealt) : (x i).linear U = if i < c then U true (n + i) else 0 := by
  split_ifs with hi
  · obtain ⟨y, e⟩ := h.1 i hi
    have one : (1 : Affine).linear = 0 := rfl
    rw [e, AffineMap.add_linear, AffineMap.smul_linear, one, smul_zero, add_zero]
    rfl
  · rw [h.2 i (not_lt.1 hi)]; rfl
end MoulinHelped.Adaptive
