import Refine.Yedoma.Statement.Basics
import Rust.Std.Spec
/-! # Running steps, and loops that follow them -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust
variable {σ τ α β γ : Type}

theorem ok_inj {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have : (ok a : Result α) ⦃ x => x = a ⦄ := by simp
  rw [h] at this
  simpa using Eq.symm (by simpa using this)
theorem returns_eq_some {r : Result α} {a : α} : returns r = some a ↔ r = ok a := by
  unfold returns
  split
  · next h =>
    have e := h.choose_spec
    exact ⟨fun h' => by rw [e, Option.some.inj h'], fun h' => congrArg some (ok_inj (e.symm.trans h'))⟩
  · next h => exact ⟨nofun, fun h' => (h ⟨a, h'⟩).elim⟩
@[simp] theorem returns_ok (a : α) : returns (ok a) = some a := returns_eq_some.2 rfl
theorem spec_of_eq {r : Result α} {a : α} {p : α → Prop} (h : r = ok a) (hp : p a) : r ⦃ p ⦄ := by rw [h]; simpa using hp

/-! ## One step -/
@[simp] theorem run_pure (a : α) (s : σ) : (pure a : Does σ α) s = some (a, s) := rfl
theorem run_bind' (x : Does σ α) (f : α → Does σ β) (s : σ) : (x >>= f) s = (x s).bind fun y => f y.1 y.2 := rfl
@[simp] theorem run_bind {x : Does σ α} {f : α → Does σ β} {s : σ} {r : β × σ} :
    (x >>= f) s = some r ↔ ∃ a t, x s = some (a, t) ∧ f a t = some r := by
  rw [run_bind', Option.bind_eq_some_iff]; simp
@[simp] theorem run_map {x : Does σ α} {f : α → β} {s : σ} {r : β × σ} :
    (f <$> x) s = some r ↔ ∃ a t, x s = some (a, t) ∧ r = (f a, t) := by
  rw [← bind_pure_comp, run_bind]; simp [eq_comm]
@[simp] theorem run_need {p : Prop} {s : σ} {r : Unit × σ} : need p s = some r ↔ p ∧ r = ((), s) := by
  unfold need; split <;> simp [*, eq_comm]
@[simp] theorem run_entry {l : List α} {i : ℕ} {s : σ} {r : α × σ} :
    entry l i s = some r ↔ ∃ h : i < l.length, r = (l[i], s) := by
  unfold entry
  by_cases h : i < l.length <;> simp [h, eq_comm]
@[simp] theorem run_failure (s : σ) : (failure : Does σ α) s = none := rfl
theorem run_ite {p : Prop} [Decidable p] (x y : Does σ α) (s : σ) : (if p then x else y) s = if p then x s else y s := by
  split <;> rfl

/-! ## Folds -/
theorem run_foldlM_cons {f : α → γ → Does σ α} {a : α} {c : γ} {l : List γ} {s : σ} {r : α × σ} :
    (c :: l).foldlM f a s = some r ↔ ∃ b t, f a c s = some (b, t) ∧ l.foldlM f b t = some r := by
  rw [List.foldlM_cons, run_bind]
theorem run_foldlM_append {f : α → γ → Does σ α} {a : α} {l m : List γ} {s : σ} {r : α × σ} :
    (l ++ m).foldlM f a s = some r ↔ ∃ b t, l.foldlM f a s = some (b, t) ∧ m.foldlM f b t = some r := by
  rw [List.foldlM_append, run_bind]
theorem run_mapM_cons {g : γ → Does σ β} {c : γ} {l : List γ} {s : σ} {r : List β × σ} :
    (c :: l).mapM g s = some r ↔ ∃ b t, g c s = some (b, t) ∧ ∃ m t', l.mapM g t = some (m, t') ∧ r = (b :: m, t') := by
  rw [List.mapM_cons, run_bind]; simp only [bind_pure_comp, run_map]
/-- mapM as a fold that appends. -/
theorem mapM_eq_foldlM (g : γ → Does σ β) (l : List γ) (a : List β) :
    (a ++ ·) <$> l.mapM g = l.foldlM (fun x c => (fun b => x ++ [b]) <$> g c) a := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => simp [List.mapM_cons, List.foldlM_cons, ← ih]
theorem mapM_as_fold (g : γ → Does σ β) (l : List γ) : l.mapM g = l.foldlM (fun x c => (fun b => x ++ [b]) <$> g c) [] := by
  rw [← mapM_eq_foldlM]; simp
/-- What holds before and after each turn holds after the fold. -/
theorem foldlM_keeps {f : α → γ → Does σ α} (P : ℕ → α → σ → Prop) {l : List γ} {a b : α} {s t : σ}
    (run : l.foldlM f a s = some (b, t)) (h0 : P 0 a s)
    (hs : ∀ i (h : i < l.length) a s b t, P i a s → f a l[i] s = some (b, t) → P (i + 1) b t) : P l.length b t := by
  induction l generalizing P a s with
  | nil => cases run; exact h0
  | cons c l ih =>
    obtain ⟨b', t', e, run⟩ := run_foldlM_cons.1 run
    exact ih (fun i => P (i + 1)) run (hs 0 (by simp) _ _ _ _ h0 e) fun i h a s b t hp e => hs (i + 1) (by simpa using h) _ _ _ _ hp e
theorem mapM_length {g : γ → Does σ β} {l : List γ} {m : List β} {s t : σ} (run : l.mapM g s = some (m, t)) : m.length = l.length := by
  rw [mapM_as_fold] at run
  refine foldlM_keeps (fun i a _ => a.length = i) run rfl fun i h a s b t hp e => ?_
  obtain ⟨x, _, _, e⟩ := run_map.1 e
  cases e; simp [hp]

/-! ## Loops -/
/-- A loop on a range a..b follows a fold over a list with one item for each turn. J k x y t joins the state x of the loop to the
value y and the state t of the fold before the turn k. -/
theorem list_follows (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : α → γ → Does τ α) (l : List γ)
    (J : ℕ → σ → α → τ → Prop) (post : β → Prop) (a b : Usize) (x : σ) {y y' : α} {t t' : τ} (len : l.length = b.val - a.val)
    (run : l.foldlM f y t = some (y', t')) (h0 : J a.val x y t)
    (hs : ∀ (i : Usize) it it' x y t z u, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → J i.val x y t →
      ∀ h : i.val - a.val < l.length, f y l[i.val - a.val] t = some (z, u) →
        body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J (i.val + 1) x' z u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J (max a.val b.val) x y' t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨a, b⟩, x) ⦃ post ⦄ := by
  refine span_loop stepsSize body (fun k x => ∃ z u, J k x z u ∧ (l.drop (k - a.val)).foldlM f z u = some (y', t')) post a b x
    ⟨y, t, h0, by simpa using run⟩ ?_ ?_
  · rintro i it it' x hai hib e ⟨z, u, hJ, rest⟩
    have h : i.val - a.val < l.length := by omega
    rw [List.drop_eq_getElem_cons h] at rest
    obtain ⟨z', u', e', rest⟩ := run_foldlM_cons.1 rest
    refine spec_mono (hs i it it' x z u z' u' hai hib e hJ h e') ?_
    rintro _ ⟨x', rfl, hJ'⟩
    exact .inl ⟨x', rfl, z', u', hJ', by rwa [show i.val + 1 - a.val = i.val - a.val + 1 by omega]⟩
  · rintro it it' x e ⟨z, u, hJ, rest⟩
    rw [List.drop_of_length_le (by omega)] at rest
    cases rest
    exact hd it it' x e hJ
/-- The same for a fold over the numbers of the turns. -/
theorem fold_follows (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : α → ℕ → Does τ α)
    (J : ℕ → σ → α → τ → Prop) (post : β → Prop) (a b : Usize) (x : σ) {y y' : α} {t t' : τ}
    (run : (List.range' a.val (b.val - a.val)).foldlM f y t = some (y', t')) (h0 : J a.val x y t)
    (hs : ∀ (i : Usize) it it' x y t z u, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → J i.val x y t →
      f y i.val t = some (z, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J (i.val + 1) x' z u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J (max a.val b.val) x y' t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨a, b⟩, x) ⦃ post ⦄ :=
  list_follows body f _ J post a b x (by simp) run h0 (fun i it it' x y t z u h1 h2 e hJ h e' =>
    hs i it it' x y t z u h1 h2 e hJ (by simpa [show a.val + (i.val - a.val) = i.val by omega] using e')) hd
/-- The same, with the ends as numbers. -/
theorem span_follows (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : α → ℕ → Does τ α)
    (J : ℕ → σ → α → τ → Prop) (post : β → Prop) (a b : Usize) (x : σ) {i j : ℕ} {y y' : α} {t t' : τ} (ha : a.val = i) (hb : b.val = j)
    (run : (List.range' i (j - i)).foldlM f y t = some (y', t')) (h0 : J i x y t)
    (hs : ∀ (k : Usize) it it' x y t z u, i ≤ k.val → k.val < j → nextOf it = ok (some k, it') → J k.val x y t →
      f y k.val t = some (z, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J (k.val + 1) x' z u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J (max i j) x y' t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨a, b⟩, x) ⦃ post ⦄ := by
  subst ha hb
  exact fold_follows body f J post a b x run h0 hs hd
/-- The same from 0. -/
theorem range_follows (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : α → ℕ → Does τ α)
    (J : ℕ → σ → α → τ → Prop) (post : β → Prop) (b : Usize) (x : σ) {n : ℕ} {y y' : α} {t t' : τ} (hn : b.val = n)
    (run : (List.range n).foldlM f y t = some (y', t')) (h0 : J 0 x y t)
    (hs : ∀ (i : Usize) it it' x y t z u, i.val < n → nextOf it = ok (some i, it') → J i.val x y t →
      f y i.val t = some (z, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J (i.val + 1) x' z u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J n x y' t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨0#usize, b⟩, x) ⦃ post ⦄ := by
  subst hn
  exact fold_follows body f J post 0#usize b x (by simpa [List.range_eq_range'] using run) h0
    (fun i it it' x y t z u _ h2 => hs i it it' x y t z u h2) fun it it' x e hJ => hd it it' x e (by simpa using hJ)
/-- A loop from 0 that follows mapM. The value of the fold is the list of results so far. -/
theorem map_follows (body : Span × σ → Result (ControlFlow (Span × σ) β)) (g : γ → Does τ α) (l : List γ)
    (J : σ → List α → τ → Prop) (post : β → Prop) (b : Usize) (x : σ) {m : List α} {t t' : τ} (len : b.val = l.length)
    (run : l.mapM g t = some (m, t')) (h0 : J x [] t)
    (hs : ∀ (i : Usize) it it' x y t z u (h : i.val < l.length), nextOf it = ok (some i, it') → y.length = i.val → J x y t →
      g l[i.val] t = some (z, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J x' (y ++ [z]) u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J x m t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨0#usize, b⟩, x) ⦃ post ⦄ := by
  rw [mapM_as_fold] at run
  refine list_follows body _ l (fun k x y t => y.length = k ∧ J x y t) post 0#usize b x (by simp [len]) run ⟨rfl, h0⟩ ?_
    fun it it' x e hJ => hd it it' x e hJ.2
  rintro i it it' x y t z u - hi e ⟨hl, hJ⟩ h e'
  obtain ⟨c, u', e', e''⟩ := run_map.1 e'
  cases e''
  refine spec_mono (hs i it it' x y t c u (by omega) e hl hJ (by simpa using e')) ?_
  rintro _ ⟨x', rfl, h'⟩
  exact ⟨x', rfl, by simp [hl], h'⟩

/-! ## Words and lists -/
theorem lanes_le : lanes ≤ Usize.max := by have := usize_big; simp only [lanes]; omega
theorem word_val {n : ℕ} (h : n ≤ Usize.max) : (word n).val = n := usize_mk_val n h
@[simp] theorem word_of_val (k : Usize) : word k.val = k := by
  apply UScalar.eq_of_val_eq; exact word_val (by scalar_tac)
theorem word32_val {n : ℕ} (h : n < 2 ^ 32) : (word32 n).val = n := u32_mk_val n h
@[simp] theorem word32_of_val (k : U32) : word32 k.val = k := by
  apply UScalar.eq_of_val_eq; exact word32_val k.hBounds
@[simp] theorem signed_of_val (k : Isize) : signed k.val = k := by
  cases k with | mk b => simp [signed, IScalar.val]
theorem vec_val {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by simp [vec, h]
theorem slice_val {l : List α} (h : l.length ≤ Usize.max) : (slice l).val = l := by simp [slice, h]
theorem slice_ext {a b : Slice α} (h : a.val = b.val) : a = b := Slice.ext _ _ h
theorem vec_ext {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b := by
  cases a with | mk a => cases b with | mk b => congr 1; exact slice_ext h
@[simp] theorem vec_of_val (v : alloc.vec.Vec α) : vec v.val = v := vec_ext (vec_val v.property)
@[simp] theorem slice_of_val (v : Slice α) : slice v.val = v := slice_ext (slice_val v.property)
@[simp] theorem words_of_nats (l : List U32) : (nats l).map word32 = l := by simp [nats, Function.comp_def]
@[step] theorem remove_spec (A : Type) (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove A v i ⦃ x w => x = v.val[i.val] ∧ w.val = v.val.eraseIdx i.val ⦄ := by
  simp [alloc.vec.Vec.remove, List.getElem?_eq_getElem h]

end Refine.Yedoma
