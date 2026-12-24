import ExactSeeds.SlotRuns.Proof.HonestDefs
import Common.Tools.CoupledDist
/-! Rules for programs against the parties and the oracle, up to an error. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Setup (Larger)
variable {Y : Trial} {α α' β β' : Type} {ε ε' : ℝ≥0∞} {s : Y.Full} {P : Y.Drive α} {p : PMF β} {m : Y.Mem} {st : Y.St} {T : Y.Tb}

theorem Near.mono {A B : α → Y.Full → β → Prop} (h : Y.Near ε P s p A) (i : ∀ a s' b, A a s' b → B a s' b) (e : ε ≤ ε' := by rfl) :
    Y.Near ε' P s p B := Coupled.mono h (fun _ _ => i _ _ _) le_rfl e
theorem Near.bind {A : α → Y.Full → β → Prop} {B : α' → Y.Full → β' → Prop} {f : α → Y.Drive α'} {g : β → PMF β'}
    (h : Y.Near ε P s p A) (k : ∀ a s' b, A a s' b → Y.Near ε' (f a) s' (g b) B) : Y.Near (ε + ε') (P >>= f) s (p.bind g) B := by
  unfold Near
  rw [lawWith_seq, ← one_mul (1 : ℝ≥0∞)]
  exact Coupled.bind h fun r b => k r.1 r.2 b
theorem Near.pure {a : α} {b : β} {A : α → Y.Full → β → Prop} (h : A a s b) : Y.Near ε (pure a) s (.pure b) A :=
  (Coupled.pure (Rel := fun r b => A r.1 r.2 b) (a := (a, s)) h).mono (fun _ _ => id) le_rfl zero_le
theorem Near.map {f : α → α'} {A : α' → Y.Full → β → Prop} (h : Y.Near ε P s p fun a => A (f a)) : Y.Near ε (f <$> P) s p A := by
  have := h.bind (ε' := 0) (f := fun a => Pure.pure (f a)) (g := PMF.pure) (B := A) fun _ _ _ => .pure
  rwa [add_zero, PMF.bind_pure, ← map_eq_pure_bind] at this
/-- A likely step before a coupling. -/
theorem Likely.near {A : α → Y.Full → Prop} {B : α' → Y.Full → β → Prop} {f : α → Y.Drive α'} (h : Y.Likely ε P s A)
    (k : ∀ a s', A a s' → Y.Near ε' (f a) s' p B) : Y.Near (ε + ε') (P >>= f) s p B := by
  have := Near.bind (g := fun _ => p) h fun a s' _ => k a s'
  rwa [PMF.pure_bind] at this
/-- A likely result is near a fixed value. -/
theorem Likely.toNear {b : β} {A : α → Y.Full → β → Prop} (h : Y.Likely ε P s fun a s' => A a s' b) : Y.Near ε P s (.pure b) A :=
  fun F F' h1 hF => by simpa using h F (fun _ => F' b) h1 fun r _ e => hF r b e
theorem Likely.mono {A B : α → Y.Full → Prop} (h : Y.Likely ε P s A) (i : ∀ a s', A a s' → B a s') (e : ε ≤ ε' := by rfl) :
    Y.Likely ε' P s B := Near.mono h (fun a s' _ => i a s') e
theorem Likely.bind {A : α → Y.Full → Prop} {B : α' → Y.Full → Prop} {f : α → Y.Drive α'} (h : Y.Likely ε P s A)
    (k : ∀ a s', A a s' → Y.Likely ε' (f a) s' B) : Y.Likely (ε + ε') (P >>= f) s B := h.near k
theorem Likely.then {A : α → Y.Full → Prop} {B : α' → Y.Full → Prop} {f : α → Y.Drive α'} (h : Y.Likely 0 P s A)
    (k : ∀ a s', A a s' → Y.Likely ε (f a) s' B) : Y.Likely ε (P >>= f) s B := by simpa using h.bind k
theorem Likely.pure {a : α} {A : α → Y.Full → Prop} (h : A a s) : Y.Likely ε (pure a) s A := Near.pure h
theorem Likely.map {f : α → α'} {A : α' → Y.Full → Prop} (h : Y.Likely ε P s fun a => A (f a)) : Y.Likely ε (f <$> P) s A :=
  Near.map h
theorem likely_of_mean {A : α → Y.Full → Prop} (h : mean (lawWith Y.play P s) (fun r => ind (¬ A r.1 r.2)) ≤ ε) :
    Y.Likely ε P s A := fun F F' h1 hF => by
  rw [one_mul, mean_pure]
  calc mean (lawWith Y.play P s) F ≤ mean (lawWith Y.play P s) fun r => F' () + ind (¬ A r.1 r.2) := mean_mono _ fun r _ => by
        by_cases c : A r.1 r.2
        · exact (hF r () c).trans le_self_add
        · rw [ind_pos c]; exact (h1 r).trans le_add_self
    _ ≤ _ := by rw [mean_add, mean_const]; gcongr
theorem Likely.mean_le {A : α → Y.Full → Prop} (h : Y.Likely ε P s A) :
    mean (lawWith Y.play P s) (fun r => ind (¬ A r.1 r.2)) ≤ ε := by
  simpa using h (fun r => ind (¬ A r.1 r.2)) (fun _ => 0) (fun _ => ind_le_one _) fun r _ c => (ind_neg (not_not.2 c)).le

/-! ## The table grows -/

theorem larger_ro {z} {r} (hr : r ∈ (ro Y.G.uniform z T).support) : Larger T r.2 := fun z' y e => by
  obtain ⟨e1, e2⟩ := mem_ro _ hr
  rw [e1]
  by_cases c : z' = z
  · subst c; rw [update_self, e2 y e]
  · rwa [update_of_ne c]
theorem larger_play {r} (hr : r ∈ (lawWith Y.play P s).support) : Larger s.2 r.2.2 :=
  lawWith_inv (Inv := fun s' : Y.Full => Larger s.2 s'.2) (fun x s' hs r hr => by
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (h := ro Y.G.uniform) (Inv := Larger s.2) (fun z T hT r hr y v e => larger_ro hr y v (hT y v e)) _ hs r' hr') P
    (fun _ _ => id) r hr
theorem Likely.larger {A : α → Y.Full → Prop} (h : Y.Likely ε P s A) : Y.Likely ε P s fun a s' => A a s' ∧ Larger s.2 s'.2 :=
  likely_of_mean ((mean_mono _ fun r hr => ind_mono fun c d => c ⟨d, larger_play hr⟩).trans h.mean_le)

/-! ## Asks -/

theorem law_ask (x : Y.G.Ask Y.ρ) : lawWith Y.play (ask Y.H Y.E x) ((m, st), T) =
    (lawWith (ro Y.G.uniform) (Y.acts (.inr x) (m, st)) T).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call _ _ _
/-- An ask that draws nothing and makes no call. -/
theorem likely_ask {x : Y.G.Ask Y.ρ} {o m' st'} {A : Y.G.Answer Y.ρ → Y.Full → Prop}
    (e : Y.acts (.inr x) (m, st) = pure (o, m', st')) (h : A o ((m', st'), T)) : Y.Likely ε (ask Y.H Y.E x) ((m, st), T) A := by
  unfold Likely Near
  rw [law_ask, e, lawWith_pure, PMF.pure_map]
  exact Near.pure (A := fun a s' _ => A a s') h
/-- An ask that makes one call, and after an answer that is not bad does nothing more. -/
theorem likely_call {x : Y.G.Ask Y.ρ} {A : Y.G.Answer Y.ρ → Y.Full → Prop} (z : Y.G.Hash)
    {K : z.Ans → Prog Y.G.Hash Hash.Ans (Y.G.Answer Y.ρ × Y.Mem × Y.St)} (e : Y.acts (.inr x) (m, st) = call z >>= K)
    (bad : z.Ans → Prop) (old : ∀ y, T z = some y → ¬ bad y) (new : T z = none → mean (Y.G.uniform z) (fun y => ind (bad y)) ≤ ε)
    (good : ∀ y, ¬ bad y → (∀ y', T z = some y' → y = y') → ∃ o s', K y = pure (o, s') ∧ A o (s', update T z (some y))) :
    Y.Likely ε (ask Y.H Y.E x) ((m, st), T) A := by
  refine likely_of_mean ?_
  rw [law_ask, e, mean_map, mean_lawWith_call_seq]
  refine le_trans (b := mean (ro Y.G.uniform z T) fun r => ind (bad r.1)) (mean_mono _ fun r hr => ?_) ?_
  · by_cases c : bad r.1
    · rw [ind_pos c]; exact mean_le_one _ fun _ => ind_le_one _
    · obtain ⟨e1, e2⟩ := mem_ro _ hr
      obtain ⟨o, s', e3, a⟩ := good r.1 c e2
      rw [e3, mean_lawWith_pure, e1, ind_neg (not_not.2 a)]; exact zero_le
  · rcases h : T z with _ | y
    · rw [ro_none _ h, mean_map]; exact new h
    · rw [ro_some _ h, mean_pure, ind_neg (old y h)]; exact zero_le
/-- A call of the coordinator at a point that the table holds. -/
theorem likely_hashes {z : Y.G.Hash} {y : z.Ans} {A : z.Ans → Y.Full → Prop} (e : s.2 z = some y) (h : A y s) :
    Y.Likely ε (hashes Y.H Y.E z) s A := by
  unfold Likely Near
  have : lawWith Y.play (hashes Y.H Y.E z) s = .pure (y, s) := by
    refine (lawWith_call _ _ _).trans ?_
    have : Y.acts (.inl (.inr z)) s.1 = (·, s.1) <$> call z := rfl
    rw [play, under, this, lawWith_map, lawWith_call, ro_some _ e, PMF.pure_map, PMF.pure_map]
  rw [this]
  exact Near.pure (A := fun a s' _ => A a s') h

/-! ## Loops -/

theorem likely_each : ∀ (n : ℕ) (f : Fin n → Y.Drive α) (δ : Fin n → ℝ≥0∞) (Got : Fin n → α → Y.Tb → Prop)
    (Inv : ℕ → Y.Full → Prop) (s : Y.Full), (∀ i x T T', Got i x T → Larger T T' → Got i x T') →
    (∀ i : Fin n, ∀ s, Inv i s → Y.Likely (δ i) (f i) s fun x s' => Got i x s'.2 ∧ Inv (i + 1) s') → Inv 0 s →
      Y.Likely (∑ i, δ i) (each n f) s fun v s' => (∀ i, Got i (v i) s'.2) ∧ Inv n s'
  | 0, _, _, _, _, _, _, _, h => .pure ⟨fun i => i.elim0, h⟩
  | n + 1, f, δ, Got, Inv, s, lasts, next, h => by
    rw [each_succ, Fin.sum_univ_succ]
    refine (next 0 s h).bind fun x s' h' => ?_
    refine ((likely_each n (fun i => f i.succ) (fun i => δ i.succ) (fun i => Got i.succ) (fun i => Inv (i + 1)) s'
      (fun i => lasts i.succ) (fun i s hs => next i.succ s hs) h'.2).larger.bind (ε' := 0) fun v s'' h'' => ?_).mono
      (fun _ _ => id) (add_zero _).le
    exact .pure ⟨fun i => Fin.cases (lasts 0 x _ _ h'.1 h''.2) h''.1.1 i, h''.1.2⟩
/-- A loop over the honest members of `S`, with an invariant on the set of those that have been asked. Only the first ask may
fail. -/
theorem likely_toAll (S : Finset Y.G.H) (x : Y.G.H → Y.G.Ask Y.ρ) (Got : Y.G.H → Y.G.Answer Y.ρ → Y.Tb → Prop)
    (Inv : Finset Y.G.H → Y.Full → Prop) (lasts : ∀ j o T T', Got j o T → Larger T T' → Got j o T') (h : Inv ∅ s)
    (next : ∀ D ⊆ S \ Y.C, ∀ j ∈ S \ Y.C, j ∉ D → ∀ s, Inv D s →
      Y.Likely (if D = ∅ then ε else 0) (ask Y.H Y.E (x j)) s fun o s' => Got j o s'.2 ∧ Inv (insert j D) s') :
    Y.Likely ε (toAll Y.H Y.E Y.C S x) s fun o s' => (∀ j ∈ S \ Y.C, Got j (o j) s'.2) ∧ Inv (S \ Y.C) s' := by
  let D (i : ℕ) : Finset Y.G.H := {j ∈ S \ Y.C | j.val < i}
  refine (likely_each Y.Γ.N _ (fun j => if j ∈ S \ Y.C ∧ D j = ∅ then ε else 0) (fun j o T => j ∈ S \ Y.C → Got j o T)
    (fun i => Inv (D i)) s (fun j o T T' g l c => lasts j o T T' (g c) l) (fun j s hs => ?_) (by simpa [D] using h)).mono
    (fun o s' r => ⟨r.1, ?_⟩) ?_
  · by_cases c : j ∈ S \ Y.C
    · have e : D (j + 1) = insert j (D j) := by
        ext i; simp only [D, mem_filter, mem_insert]
        exact ⟨fun ⟨a, b⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun b => .inr ⟨a, b⟩) fun b => .inl (Fin.ext b),
          fun a => a.elim (fun a => by rw [a]; exact ⟨c, Nat.lt_succ_self _⟩) fun a => ⟨a.1, Nat.lt_succ_of_lt a.2⟩⟩
      simp only [if_pos c, e, and_iff_right c]
      exact (next _ (filter_subset _ _) j c (by simp [D]) s hs).mono fun o s' r => ⟨fun _ => r.1, r.2⟩
    · have e : D (j + 1) = D j := by
        ext i; simp only [D, mem_filter]
        exact and_congr_right fun a => ⟨fun b => (Nat.lt_succ_iff_lt_or_eq.1 b).resolve_right fun b => c (Fin.ext b ▸ a),
          Nat.lt_succ_of_lt⟩
      rw [if_neg c, e]
      exact .pure ⟨fun d => absurd d c, hs⟩
  · have e : D Y.Γ.N = S \ Y.C := filter_true_of_mem fun j _ => j.2
    exact e ▸ r.2
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left zero_le (Nat.cast_le_one.2 (card_le_one.2 fun i hi j hj => ?_))
    simp only [mem_filter, mem_univ, true_and, D, filter_eq_empty_iff] at hi hj
    exact Fin.ext (le_antisymm (not_lt.1 (hi.2 hj.1)) (not_lt.1 (hj.2 hi.1)))
/-- A loop whose asks do not fail, and whose answers do not matter. -/
theorem sure_toAll (S : Finset Y.G.H) (x : Y.G.H → Y.G.Ask Y.ρ) (Inv : Finset Y.G.H → Y.Full → Prop) (h : Inv ∅ s)
    (next : ∀ D ⊆ S \ Y.C, ∀ j ∈ S \ Y.C, j ∉ D → ∀ s, Inv D s → Y.Likely 0 (ask Y.H Y.E (x j)) s fun _ => Inv (insert j D)) :
    Y.Likely 0 (toAll Y.H Y.E Y.C S x) s fun _ => Inv (S \ Y.C) :=
  (likely_toAll S x (fun _ _ _ => True) Inv (fun _ _ _ _ _ _ => trivial) h fun D hD j hj nj s hs =>
    (next D hD j hj nj s hs).mono (fun _ _ r => ⟨trivial, r⟩) zero_le).mono fun _ _ r => r.2
end ExactSeeds.SlotRuns.Proof.Trial
