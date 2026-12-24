import Refine.GlazeProof.Statement.Base
import Rust.Std.Spec
/-! # Rules for calls that may not end -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust
variable {α β γ δ : Type}

theorem Runs.ok {a : α} {y : β} {R : α → β → Prop} (h : R a y) : Runs (.ok a) (some y) R := by
  simpa [Runs] using h
theorem Runs.some {x : Result α} {y : β} {R : α → β → Prop} (h : x ⦃ r => R r y ⦄) : Runs x (some y) R := h
theorem Runs.mono {x : Result α} {s : Option β} {R R' : α → β → Prop} (h : Runs x s R)
    (h' : ∀ a, ∀ y ∈ s, R a y → R' a y) : Runs x s R' := by
  cases s with
  | none => exact h
  | some y => exact spec_mono h fun a ha => h' a y rfl ha
/-- One step that always returns. After it, the tactic step works on the first call. -/
theorem Runs.step {x : Result α} {f : α → Result γ} {s : Option β} {R : γ → β → Prop}
    (h : x ⦃ a => Runs (f a) s R ⦄) : Runs (x >>= f) s R := by
  obtain ⟨a, rfl, ha⟩ := spec_imp_exists h
  simpa using ha
/-- One step that may not end. -/
theorem Runs.bind {x : Result α} {f : α → Result γ} {s : Option β} {g : β → Option δ} {Q : α → β → Prop} {R : γ → δ → Prop}
    (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → Runs (f a) (g y) R) : Runs (x >>= f) (s >>= g) R := by
  cases s with
  | none => cases (show x = .div from h); show _ = _; simp
  | some y => exact Runs.step (spec_mono h fun a ha => h' a y rfl ha)
theorem Runs.map {x : Result α} {f : α → Result γ} {s : Option β} {g : β → δ} {Q : α → β → Prop} {R : γ → δ → Prop}
    (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → f a ⦃ r => R r (g y) ⦄) : Runs (x >>= f) (s.map g) R := by
  cases s with
  | none => cases (show x = .div from h); show _ = _; simp
  | some y => exact Runs.step (s := Option.some (g y)) (spec_mono h fun a ha => h' a y rfl ha)
/-- A call that computes a partial value never panics, and what it returns stands for the value. -/
theorem Runs.dspec {x : Result α} {s : Option β} {R : α → β → Prop} (h : Runs x s R) : x ⦃ r => ∃ y ∈ s, R r y ⦄div := by
  cases s with
  | none => cases (show x = .div from h); exact .div _
  | some y => exact spec_dspec _ _ _ (spec_mono h fun a ha => ⟨y, rfl, ha⟩)
theorem loop_turn {σ : Type} (body : σ → Result (ControlFlow σ γ)) (x : σ) : loop body x = body x >>= fun r =>
    match r with | cont x => loop body x | done x => .ok x := by
  refine (loop.eq_def body x).trans ?_
  show Std.bind _ _ = Std.bind _ _
  congr 1
  funext r
  cases r <;> rfl
/-- A loop whose body always goes on never returns. -/
theorem loop_div {σ : Type} (body : σ → Result (ControlFlow σ γ)) (I : σ → Prop)
    (h : ∀ x, I x → body x ⦃ r => ∃ x', r = cont x' ∧ I x' ⦄) (x : σ) (hx : I x) : loop body x = .div := by
  have : ∀ x, I x → dspec (loop body x) fun _ => False := by
    refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) fun _ => False) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun x y => I x → dspec y fun _ => False) fun x c hc hy hi => ?_
      exact dspec_admissible _ c hc fun y m => hy y m hi
    · intro g ih x hx
      obtain ⟨r, e, x', rfl, hx'⟩ := spec_imp_exists (h x hx)
      simp only [e, bind_ok]
      exact ih x' hx'
  have d := this x hx
  generalize loop body x = m at d
  cases d with
  | ret a => exact a.elim
  | div => rfl
/-- A loop on a..b whose turns may not end. The specification folds g over the numbers from a to b, and R k relates the two
states before the turn k. -/
theorem Runs.index_loop {σ τ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (g : τ → ℕ → Option τ)
    (R : ℕ → σ → τ → Prop) (post : γ → τ → Prop) (a b : Usize) (s : σ) (t : τ) (hab : a.val ≤ b.val) (h0 : R a.val s t)
    (hs : ∀ (i : Usize) it it' s t, a.val ≤ i.val → i.val < b.val → nextOf it = .ok (Option.some i, it') → R i.val s t →
      Runs (body (it, s)) (g t i.val) fun r t' => ∃ s', r = cont (it', s') ∧ R (i.val + 1) s' t')
    (hd : ∀ it it' s t, nextOf it = .ok (none, it') → R b.val s t → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y t ⦄) :
    Runs (loop body (⟨a, b⟩, s)) ((List.range' a.val (b.val - a.val)).foldlM g t) post := by
  have key : ∀ n (it : Span) s t, it.end = b → a.val ≤ it.start.val → it.start.val + n = b.val → R it.start.val s t →
      Runs (loop body (it, s)) ((List.range' it.start.val n).foldlM g t) post := by
    intro n
    induction n with
    | zero =>
      intro it s t h1 _ h3 h4
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [loop_turn]
      refine Runs.step (spec_mono (hd it it' s t e (by rwa [← h3])) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Runs.ok h
    | succ n ih =>
      intro it s t h1 h2 h3 h4
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [loop_turn, List.range'_succ, List.foldlM_cons]
      refine Runs.bind (hs _ it it' s t h2 (by omega) e h4) ?_
      rintro _ t' - ⟨s', rfl, h⟩
      rw [← e1] at h ⊢
      exact ih it' s' t' (e2.trans h1) (by omega) (by omega) h
  exact key _ ⟨a, b⟩ s t rfl le_rfl (by dsimp only; omega) h0
/-- A rejection loop: each turn reads one candidate of w bytes, and ends the loop if it is kept. -/
theorem Runs.firstKept {σ : Type} (body : σ → Result (ControlFlow σ γ)) (w : ℕ) (keep : Common.Bytes → Option α) (f : Flow)
    (At : σ → ℕ → Prop) (post : γ → α × ℕ → Prop) (s : σ) (i : ℕ) (h0 : At s i)
    (hs : ∀ s j, At s j → body s ⦃ r => match keep (Mldsa.read f j w) with
      | Option.some v => ∃ y, r = done y ∧ post y (v, j + w)
      | none => ∃ s', r = cont s' ∧ At s' (j + w) ⦄) :
    Runs (loop body s) (firstKept w keep f i) post := by
  unfold Glaze.firstKept
  split
  · rename_i h
    have key : ∀ t j s v, At s j → keep (Mldsa.read f (j + w * t) w) = Option.some v →
        (∀ u < t, ¬ (keep (Mldsa.read f (j + w * u) w)).isSome) →
        loop body s ⦃ r => post r (v, j + w * (t + 1)) ⦄ := by
      intro t
      induction t with
      | zero =>
        intro j s v a e _
        have := hs s j a
        rw [Nat.mul_zero, Nat.add_zero] at e
        simp only [e] at this
        obtain ⟨_, e', y, rfl, p⟩ := spec_imp_exists this
        rw [loop_turn, e']
        simpa using p
      | succ t ih =>
        intro j s v a e m
        have := hs s j a
        have n : keep (Mldsa.read f j w) = none := by simpa using m 0 (by omega)
        simp only [n] at this
        obtain ⟨_, e', s', rfl, p⟩ := spec_imp_exists this
        rw [loop_turn, e', bind_tc_ok]
        have := ih (j + w) s' v p (by rw [← e]; congr 2; ring) fun u hu => by
          have := m (u + 1) (by omega)
          rwa [show j + w * (u + 1) = j + w + w * u by ring] at this
        rwa [show j + w + w * (t + 1) = j + w * (t + 1 + 1) by ring] at this
    exact key _ i s _ h0 (Option.some_get _).symm fun u hu => Nat.find_min h hu
  · rename_i h
    refine loop_div body (fun s => ∃ t, At s (i + w * t)) ?_ s ⟨0, by simpa using h0⟩
    rintro s ⟨t, a⟩
    have := hs s _ a
    have n : keep (Mldsa.read f (i + w * t) w) = none := by
      by_contra c
      exact h ⟨t, Option.isSome_iff_ne_none.2 c⟩
    simp only [n] at this
    refine spec_mono this ?_
    rintro _ ⟨s', rfl, p⟩
    exact ⟨s', rfl, t + 1, by rwa [show i + w * (t + 1) = i + w * t + w by ring]⟩
/-- draws is the fold of one draw. -/
theorem draws_eq_foldlM (draw : ℕ → Option (α × ℕ)) (n i : ℕ) : draws draw n i =
    (List.range' 0 n).foldlM (fun (p : List α × ℕ) _ => (draw p.2).map fun q => (p.1 ++ [q.1], q.2)) ([], i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.foldlM_append, ← ih, draws]
    cases draws draw n i with
    | none => rfl
    | some p => cases h : draw p.2 <;> simp [h]
theorem draws_length {draw : ℕ → Option (α × ℕ)} {n i : ℕ} {p} (h : draws draw n i = Option.some p) : p.1.length = n := by
  induction n generalizing p with
  | zero => cases h; rfl
  | succ n ih =>
    rw [draws] at h
    cases e : draws draw n i with
    | none => simp [e] at h
    | some q =>
      cases e' : draw q.2 with
      | none => simp [e, e'] at h
      | some r =>
        simp [e, e'] at h
        rw [← h, List.length_append, ih e]; rfl
/-- A kept value is the reading of some candidate. -/
theorem firstKept_mem {w : ℕ} {keep : Common.Bytes → Option α} {f : Flow} {i : ℕ} {p}
    (h : firstKept w keep f i = Option.some p) : ∃ j, keep (Mldsa.read f j w) = Option.some p.1 ∧ p.2 = j + w := by
  unfold firstKept at h
  split at h
  · cases h
    exact ⟨_, (Option.some_get _).symm, by dsimp only; ring⟩
  · cases h
/-- If the first candidate is kept, it is the value. -/
theorem firstKept_first {w : ℕ} {keep : Common.Bytes → Option α} {f : Flow} {i : ℕ} {v}
    (h : keep (Mldsa.read f i w) = Option.some v) : firstKept w keep f i = Option.some (v, i + w) := by
  have e : ∃ t, (keep (Mldsa.read f (i + w * t) w)).isSome := ⟨0, by simp [h]⟩
  have z : Nat.find e = 0 := (Nat.find_eq_zero e).2 (by simp [h])
  rw [firstKept, dif_pos e]
  simp [z, h]
/-- A loop on 0..n that draws once in each turn. R xs j s says that the state s holds the values xs and stands at place j. -/
theorem Runs.draws_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (draw : ℕ → Option (α × ℕ))
    (R : List α → ℕ → σ → Prop) (post : γ → List α × ℕ → Prop) (n : Usize) (s : σ) (i : ℕ) (h0 : R [] i s)
    (hs : ∀ (k : Usize) it it' s xs j, k.val < n.val → nextOf it = .ok (Option.some k, it') → xs.length = k.val → R xs j s →
      Runs (body (it, s)) (draw j) fun r q => ∃ s', r = cont (it', s') ∧ R (xs ++ [q.1]) q.2 s')
    (hd : ∀ it it' s xs j, nextOf it = .ok (none, it') → xs.length = n.val → R xs j s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y (xs, j) ⦄) :
    Runs (loop body (⟨0#usize, n⟩, s)) (draws draw n.val i) post := by
  rw [draws_eq_foldlM]
  refine Runs.index_loop body _ (fun k s t => t.1.length = k ∧ R t.1 t.2 s) post 0#usize n s ([], i) (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' s ⟨xs, j⟩ - hk e ⟨h1, h2⟩
    have := hs k it it' s xs j hk e h1 h2
    dsimp only
    cases d : draw j with
    | none => simpa [d, Runs] using this
    | some q =>
      rw [d] at this
      refine spec_mono this ?_
      rintro _ ⟨s', rfl, h⟩
      exact ⟨s', rfl, by simpa using h1, h⟩
  · rintro it it' s ⟨xs, j⟩ e ⟨h1, h2⟩
    exact hd it it' s xs j e h1 h2
end Refine.Glaze
