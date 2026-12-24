import Gyre.Engine.Proof.Slices
import Gyre.Engine.Proof.Natural
/-! # Redrawing the hidden values of a whole batch, in the clear -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup}

theorem walk_of_pass {α : Type} {τ : ℕ → Fq} {c : Circ Fq α} {k : α → Plan Fq} {V : View p} (h : (batch τ c k).Pass V) :
    walk c V = some c.run.2 := by
  obtain ⟨V', rfl, -⟩ := (pass_batch _ _ _ _).1 h
  exact walk_run c V'

theorem lastTrace_congr {B B' : ℕ → Ext Fq} (h : ∀ b < 184, B b = B' b) (X Y) (V : View p) (b : ℕ) (hb : b < 184) :
    lastTrace B X Y V b = lastTrace B' X Y V b := by
  unfold lastTrace
  split
  · simp only [h 182 (by omega), h 183 (by omega), h b hb]
  · exact h b hb
theorem trace_congr {B B' : ℕ → Ext Fq} (h : ∀ b < 184, B b = B' b) (i m X Y) (V : View p) (b : ℕ) (hb : b < 184) :
    trace B i m X Y V b = trace B' i m X Y V b := by
  induction i generalizing m X Y V with
  | zero => exact lastTrace_congr h X Y V b hb
  | succ i ih =>
    unfold trace
    split
    · exact lastTrace_congr h X Y V b hb
    split
    · simp only [h b hb, ih]
    · exact h b hb
/-- A batch reads its own tape below 2,944 alone, and its rest not at all. -/
theorem pass_congr {α : Type} {τ τ' : ℕ → Fq} (h : ∀ x < 2944, τ x = τ' x) {c : Circ Fq α} {k k' : α → Plan Fq} {V : View p}
    (hp : (batch τ' c k').Pass V) : (batch τ c k).Pass V := by
  obtain ⟨V', hV, hp⟩ := (pass_batch _ _ _ _).1 hp
  refine (pass_batch _ _ _ _).2 ⟨V', hV, check_pass rfl (trueClaims_true _) (fun b hb => ?_) hp⟩
  have hB : ∀ b < 184, blocks τ b = blocks τ' b := fun b hb => funext fun e => h _ (by have := e.isLt; omega)
  unfold checkTrace
  split
  · exact trace_congr hB _ _ _ _ _ b hb
  · exact hB b hb

theorem redraw_key {Δ : Type} {n : ℕ} (hn : 2944 + 11544 ≤ n) (V : View p) :
    ∃ Θ : (Fin n → Fq) × KeyDraw × Δ ≃ (Fin n → Fq) × KeyDraw × Δ, ∀ τ k d, (Θ (τ, k, d)).2.2 = d ∧
      ∀ r r', (batch (nth (Θ (τ, k, d)).1) (keyPrepare fun i => nth (Θ (τ, k, d)).1 (2944 + i)) r).Pass V →
        (batch (nth τ) (keyPrepare fun i => nth τ (2944 + i)) r').Pass V ∧
        ∀ m, (walk (keyPrepare fun i => nth (Θ (τ, k, d)).1 (2944 + i)) V).join = some m → m = k.material := by
  obtain ⟨Ψ, hΨ⟩ := Main.generates.1
  let Φ : (Fin n → Fq) × KeyDraw × Δ ≃ (Fin n → Fq) × KeyDraw × Δ := lensEquiv
    (fun x => (sliceOf 2944 11544 x.1, x.2.1)) (fun x a => (putSlice 2944 x.1 a.1, a.2, x.2.2))
    (fun x a => by simp only [slice_put hn]) (fun x => by simp only [put_slice]) (fun x a a' => by simp only [put_put]) Ψ
  obtain ⟨Θ, hΘ⟩ := redraw_core (by omega) (fun τ => keyPrepare fun i => τ (2944 + i))
    (fun τ τ' h => by congr 1; funext i; exact h _ (by omega)) Φ (fun τ δ x hx => if_neg (by omega)) V
  refine ⟨Θ, fun τ k d => ?_⟩
  obtain ⟨τ₀, -, h1, -, h3, h4⟩ := hΘ τ (k, d)
  have e : (keyPrepare fun i => nth (Φ (τ₀, k, d)).1 (2944 + i)) = keyPrepare (Ψ (sliceOf 2944 11544 τ₀, k)).1 :=
    congrArg _ (slice_put hn τ₀ _)
  refine ⟨by rw [h1]; rfl, fun r r' hp => ⟨h4 (by rw [e, hΨ]; rfl) r r' hp, fun m hm => ?_⟩⟩
  rw [walk_of_pass hp, h3, e, hΨ] at hm
  simp only [Option.join_some, Option.map_eq_some_iff] at hm
  obtain ⟨_, _, rfl⟩ := hm
  rfl

theorem filterMap_range_getElem? {β : Type} (l : List β) : (List.range l.length).filterMap (l[·]?) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.range_succ_eq_map, List.filterMap_map, ih]
variable {Γ : Suite} (G : Γ.Good)
/-- The slots of the prepared attempts, read from the shape of the transcript. -/
def slots (Γ : Suite) (A : Mat) (B : ℕ) (V : View p) : List ℕ :=
  let left := (walk (prepareAll (S := PUnit) Γ A B 0) V).getD []
  (List.range B).filter fun a => (readyIn (left[a]?).toList).head?.isSome
include G in
theorem slot_of_ready (A : Mat) (B : ℕ) (τ : ℕ → Fq) (V : View p) (hV : walk (prepareAll Γ A B τ) V = some (prepareAll Γ A B τ).run.2)
    (i : ℕ) (r : Γ.Ready Fq) (h : (readyIn (prepareAll Γ A B τ).run.2)[i]? = some r) :
    ∃ a, (slots Γ A B V)[i]? = some a ∧ (Γ.prepare A fun j => τ (2944 + Γ.len * a + j)).run.2 = some r := by
  set left := (prepareAll Γ A B τ).run.2 with hl
  have h2 : left.map (·.run.2) = (List.range B).map fun a => (Γ.prepare A fun j => τ (2944 + Γ.len * a + j)).run.2 := by
    rw [hl, prepareAll, together_run_snd, List.map_map]; rfl
  have hlen : left.length = B := by simpa using congrArg List.length h2
  have h3 : readyIn left = (List.range B).filterMap fun a => (readyIn (left[a]?).toList).head? := by
    conv_lhs => rw [show left = (List.range B).filterMap (left[·]?) by rw [← hlen]; exact (filterMap_range_getElem? left).symm]
    rw [readyIn, List.filterMap_filterMap]
    congr 1; funext a
    rcases left[a]? with _ | _ | _ <;> try rfl
    rename_i y; cases y <;> rfl
  rw [h3] at h
  obtain ⟨a, ha, hr⟩ := filterMap_place _ _ _ _ h
  have hw := walk_map (forget Fq) (List.map (Circ.image (forget Fq) (Option.map (G.map (forget Fq))))) (prepareAll Γ A B τ) V
  rw [← prepareAll_map, hV] at hw
  refine ⟨a, ?_, ?_⟩
  · rw [← ha, slots, show (0 : ℕ → PUnit) = forget Fq ∘ τ from rfl, hw]
    congr 2; funext a
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    rcases left[a]? with _ | _ | _ <;> try rfl
    rename_i y; cases y <;> rfl
  · have ha' : a < B := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? ha)).1
    have := congrArg (·[a]?) h2
    simp only [List.getElem?_map, List.getElem?_range ha', Option.map_some] at this
    rcases hc : left[a]? with _ | c | c <;> rw [hc] at hr this
    · simp [readyIn] at hr
    · cases c <;> simp_all [readyIn, Circ.run]
    · simp [readyIn] at hr

theorem redraw_slices {K : Type} {N n B : ℕ} (A : Mat) (hn : 2944 + Γ.len * B ≤ n) (L : List (Fin N)) (hL : L.Nodup) (σ : Fin N → ℕ)
    (hσ : ∀ j ∈ L, σ j < B) (inj : ∀ j ∈ L, ∀ j' ∈ L, σ j = σ j' → j = j') :
    ∃ Φ : (Fin n → Fq) × K × (Fin N → G.Draw) ≃ (Fin n → Fq) × K × (Fin N → G.Draw), ∀ τ k δ,
      (∀ y : Fin n, (∀ j ∈ L, ¬ (2944 + Γ.len * σ j ≤ y.val ∧ y.val < 2944 + Γ.len * σ j + Γ.len)) → (Φ (τ, k, δ)).1 y = τ y) ∧
      (Φ (τ, k, δ)).2.1 = k ∧ (∀ j ∉ L, (Φ (τ, k, δ)).2.2 j = δ j) ∧ ∀ j ∈ L, sliceOf (2944 + Γ.len * σ j) Γ.len (Φ (τ, k, δ)).1 =
        (G.redraw A (sliceOf (2944 + Γ.len * σ j) Γ.len τ, δ j)).1 := by
  let X := (Fin n → Fq) × K × (Fin N → G.Draw)
  let get : (c : Fin n ⊕ Unit ⊕ Fin N) → X → Fq ⊕ K ⊕ G.Draw
    | .inl y, x => .inl (x.1 y) | .inr (.inl _), x => .inr (.inl x.2.1) | .inr (.inr j), x => .inr (.inr (x.2.2 j))
  let touch (j : Fin N) : Fin n ⊕ Unit ⊕ Fin N → Prop
    | .inl y => 2944 + Γ.len * σ j ≤ y.val ∧ y.val < 2944 + Γ.len * σ j + Γ.len | .inr (.inl _) => False | .inr (.inr j') => j' = j
  have hs (j) (x y : X) (h : ∀ c, touch j c → get c x = get c y) (hj : j ∈ L) :
      sliceOf (2944 + Γ.len * σ j) Γ.len x.1 = sliceOf (2944 + Γ.len * σ j) Γ.len y.1 := by
    funext i
    have hi := i.isLt
    have : Γ.len * (σ j + 1) ≤ Γ.len * B := Nat.mul_le_mul_left _ (hσ j hj)
    have hlt : 2944 + Γ.len * σ j + i < n := by rw [Nat.mul_succ] at this; omega
    simp only [sliceOf, nth_lt _ _ hlt]
    exact Sum.inl.inj (h (.inl ⟨_, hlt⟩) ⟨by simp only; omega, by simp only; omega⟩)
  obtain ⟨Φ, hΦ⟩ := exists_compose (T := fun _ => Fq ⊕ K ⊕ G.Draw) get touch
    (fun j x x' => sliceOf (2944 + Γ.len * σ j) Γ.len x'.1 = (G.redraw A (sliceOf (2944 + Γ.len * σ j) Γ.len x.1, x.2.2 j)).1)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) L hL
    (by
      rintro j hj j' hj' (y | _ | j'') h h'
      · refine inj j hj j' hj' ?_
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_left Γ.len (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this
          have := h.2; have := h'.1; omega
        · have := Nat.mul_le_mul_left Γ.len (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this
          have := h.1; have := h'.2; omega
      · exact h.elim
      · exact (Eq.symm h).trans h')
    (fun j hj x x' y y' h h' hf => by
      have : x.2.2 j = y.2.2 j := Sum.inr.inj (Sum.inr.inj (h (.inr (.inr j)) rfl))
      rw [← hs j _ _ h hj, ← hs j _ _ h' hj, ← this]; exact hf)
    (fun j hj => by
      have : Γ.len * (σ j + 1) ≤ Γ.len * B := Nat.mul_le_mul_left _ (hσ j hj)
      have hle : 2944 + Γ.len * σ j + Γ.len ≤ n := by rw [Nat.mul_succ] at this; omega
      refine ⟨lensEquiv (X := X) (fun x => (sliceOf (2944 + Γ.len * σ j) Γ.len x.1, x.2.2 j))
        (fun x a => (putSlice (2944 + Γ.len * σ j) x.1 a.1, x.2.1, Function.update x.2.2 j a.2))
        (fun x a => by simp only [slice_put hle, Function.update_self]) (fun x => by simp only [put_slice, Function.update_eq_self]; rfl)
        (fun x a a' => by simp only [put_put, Function.update_idem]) (G.redraw A), fun x => ⟨?_, slice_put hle _ _, trivial⟩⟩
      rintro (y | _ | j') hc
      · exact congrArg Sum.inl (if_neg hc)
      · rfl
      · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Function.update_of_ne hc _ _))
  refine ⟨Φ, fun τ k δ => ?_⟩
  obtain ⟨h1, h2, -⟩ := hΦ (τ, k, δ)
  exact ⟨fun y hy => Sum.inl.inj (h1 (.inl y) hy), Sum.inl.inj (Sum.inr.inj (h1 (.inr (.inl ())) fun _ _ h => h)),
    fun j hj => Sum.inr.inj (Sum.inr.inj (h1 (.inr (.inr j)) fun i hi h => hj (h ▸ hi))), h2⟩

theorem redraw_sign {K : Type} {N n B : ℕ} (A : Mat) (hn : 2944 + Γ.len * B ≤ n) (V : View p) (L : List (Fin N)) (hL : L.Nodup)
    (σ : Fin N → ℕ) (hσ : ∀ j ∈ L, σ j < B) (inj : ∀ j ∈ L, ∀ j' ∈ L, σ j = σ j' → j = j') :
    ∃ Θ : (Fin n → Fq) × K × (Fin N → G.Draw) ≃ (Fin n → Fq) × K × (Fin N → G.Draw), ∀ τ k δ,
      (Θ (τ, k, δ)).2.1 = k ∧ (∀ j ∉ L, (Θ (τ, k, δ)).2.2 j = δ j) ∧
      ∀ r r', (batch (nth (Θ (τ, k, δ)).1) (prepareAll Γ A B (nth (Θ (τ, k, δ)).1)) r).Pass V →
        (batch (nth τ) (prepareAll Γ A B (nth τ)) r').Pass V ∧ ∀ j ∈ L, ∀ x,
          (Γ.prepare A fun i => nth (Θ (τ, k, δ)).1 (2944 + Γ.len * σ j + i)).run.2 = some x → x = G.ready A (Γ.pub x) (δ j) := by
  obtain ⟨Φ, hΦ⟩ := redraw_slices G (K := K) A hn L hL σ hσ inj
  obtain ⟨Θ, hΘ⟩ := redraw_core (by omega) (prepareAll Γ A B)
    (fun τ τ' h => by
      unfold prepareAll; congr 2; funext b; congr 1; funext i; exact h _ (by omega)) Φ
    (fun τ δ x hx => (hΦ τ δ.1 δ.2).1 x fun j _ h => by omega) V
  refine ⟨Θ, fun τ k δ => ?_⟩
  obtain ⟨τ₀, -, h1, h2, -, h4⟩ := hΘ τ (k, δ)
  obtain ⟨g1, g2, g3, g4⟩ := hΦ τ₀ k δ
  refine ⟨h1 ▸ g2, fun j hj => h1 ▸ g3 j hj, fun r r' hp => ⟨h4 ?_ r r' hp, fun j hj x hx => ?_⟩⟩
  · refine together_run_fst _ _ _ ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show (Γ.prepare A (sliceOf (2944 + Γ.len * a) Γ.len (Φ (τ₀, k, δ)).1)).run.1 =
      (Γ.prepare A (sliceOf (2944 + Γ.len * a) Γ.len τ₀)).run.1
    by_cases ha : ∃ j ∈ L, σ j = a
    · obtain ⟨j, hj, rfl⟩ := ha
      rw [g4 j hj, G.redraw_run]
    · congr 3; funext i
      have hi := i.isLt
      unfold sliceOf nth
      split
      · refine g1 _ fun j hj h => ?_
        have hne : σ j ≠ a := fun h => ha ⟨j, hj, h⟩
        simp only at h
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
          (have := Nat.mul_le_mul_left Γ.len (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this; omega)
      · rfl
  · have e : (fun i : Fin Γ.len => nth (Θ (τ, k, δ)).1 (2944 + Γ.len * σ j + i)) =
        sliceOf (2944 + Γ.len * σ j) Γ.len (Φ (τ₀, k, δ)).1 := by
      funext i; unfold sliceOf nth; split
      · exact h2 _ (by simp only; omega)
      · rfl
    rw [e, g4 j hj, G.redraw_run] at hx
    obtain ⟨r₀, hr₀, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [G.pub_ready A _ _ r₀ hr₀]
end Gyre.Engine
