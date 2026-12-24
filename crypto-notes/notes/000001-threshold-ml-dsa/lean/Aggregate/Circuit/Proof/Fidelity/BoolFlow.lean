import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.BoolMeaning
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

def vals (φ : R →ₐ[K] E) (σ : ℕ → K) (l : List (Lc R)) (i : ℕ) : E := Walk.val φ σ (l.getD i [])

theorem vals_past {l : List (Lc R)} {k : ℕ} (h : l.length ≤ k) : vals φ σ l k = 0 := by
  rw [vals, List.getD_eq_default _ _ h, val_nil]

theorem roundSteps_succ {M : Type} (w : ℕ) (parse : (ℕ → E) → M) (n : ℕ) :
    roundSteps X φ w parse (n + 1) =
      msgE X φ w false parse :: drawE X φ 1 first :: roundSteps X φ w parse n := by
  simp [roundSteps, List.range_succ_eq_map, List.flatMap_map]

def upd : List ℕ → List E → (ℕ → E) → ℕ → E
  | k :: ks, x :: xs, p => upd ks xs (Function.update p k x)
  | _, _, p => p

theorem upd_out {ks : List ℕ} {xs : List E} {p : ℕ → E} {k : ℕ} (h : k ∉ ks) : upd ks xs p k = p k := by
  induction ks generalizing xs p with
  | nil => simp [upd]
  | cons a ks ih =>
    cases xs with
    | nil => simp [upd]
    | cons x xs =>
      rw [List.mem_cons, not_or] at h
      rw [upd, ih h.2, Function.update_of_ne h.1]

theorem upd_in {ks : List ℕ} {xs : List E} {p : ℕ → E} (hn : ks.Nodup) (hl : xs.length = ks.length)
    {i : ℕ} (hi : i < ks.length) : upd ks xs p ks[i] = xs.getD i 0 := by
  induction ks generalizing xs p i with
  | nil => simp at hi
  | cons a ks ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [List.nodup_cons] at hn
      cases i with
      | zero => simp [upd, upd_out hn.1]
      | succ i => simpa [upd] using ih hn.2 (by simpa using hl) (by simpa using hi)

theorem getD_map (l : List (Lc R)) (i : ℕ) : (l.map (Walk.val φ σ)).getD i 0 = vals φ σ l i := by
  rw [vals, ← val_nil (φ := φ) (σ := σ), List.getD_map]

theorem upd_up {n : ℕ} {xs : List (Lc R)} (hl : xs.length = n) :
    upd (List.range n) (xs.map (Walk.val φ σ)) 0 = vals φ σ xs := by
  funext k
  by_cases h : k < n
  · have := upd_in (xs := xs.map (Walk.val φ σ)) (p := 0) (List.nodup_range (n := n)) (by simpa using hl)
      (i := k) (by simpa using h)
    rwa [List.getElem_range, getD_map] at this
  · rw [upd_out (by simpa using h), vals_past (by omega)]; rfl

theorem upd_down {n : ℕ} {xs : List (Lc R)} (hl : xs.length = n) (p : ℕ → E) {k : ℕ} (h : k < n) :
    upd (List.range n).reverse (xs.map (Walk.val φ σ)) p k = vals φ σ xs.reverse k := by
  have := upd_in (ks := (List.range n).reverse) (xs := xs.map (Walk.val φ σ)) (p := p)
    (List.nodup_reverse.2 List.nodup_range) (by simpa using hl) (i := n - 1 - k) (by simp; omega)
  rw [List.getElem_reverse, List.getElem_range, getD_map] at this
  simp only [List.length_range] at this
  rw [show n - 1 - (n - 1 - k) = k by omega] at this
  rw [this, vals, vals, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_reverse]
  simp only [hl]

variable [Fintype E]

theorem t_rounds (H : Steps X σ) {α A M : Type} (w : ℕ) (f : ℕ → α → List (Lc R) → Lc R → Fidelity.M R α)
    (v : α → A) (parse : (ℕ → E) → M) (step : ℕ → A → M → E → A) (ks : List ℕ)
    (hf : ∀ k ∈ ks, ∀ a m x, Spec X σ (f k a m x) fun b =>
      v b = step k (v a) (parse (vals φ σ m)) (Walk.val φ σ x)) (a : α) :
    SpecT X σ (rounds X.O w f ks a) fun m r m' => r.2.length = ks.length ∧ ∀ p,
      Runs X (boolRounds step ks (v a, p)) (roundSteps X φ w parse ks.length) m
        (v r.1, upd ks (r.2.map (Walk.val φ σ)) p) m' := by
  induction ks generalizing a with
  | nil =>
    refine monoT (bindT (liftT spec_flush) fun _ => pureT _) ?_
    rintro - m _ _ ⟨_, _, ⟨-, rfl⟩, rfl, rfl⟩
    exact ⟨rfl, fun p => .ret _ _⟩
  | cons k ks ih =>
    refine monoT (bindT (liftT spec_flush) fun _ => bindT (t_readEs H w) fun ms =>
      bindT (t_chal H) fun x => bindT (liftT (hf k List.mem_cons_self a ms x)) fun b =>
      bindT (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) b) fun r => pureT _) ?_
    rintro - m _ _ ⟨_, _, ⟨-, rfl⟩, ms, m₁, ⟨hl, h1⟩, x, m₂, h2, b, _, ⟨hb, rfl⟩, r, m₃, ⟨hr, h3⟩,
      rfl, rfl⟩
    refine ⟨by simp [hr], fun p => ?_⟩
    rw [List.length_cons, roundSteps_succ]
    refine h1.runs hl (h2.runs rfl ?_)
    have := h3 (Function.update p k (Walk.val φ σ x))
    rw [hb] at this
    exact this

omit [Fintype E]

theorem v_interp (c h0 h2 r : Lc R) : Spec X σ (interp X.O c h0 h2 r) fun o =>
    Walk.val φ σ o = Walk.val φ σ h0 + Walk.val φ σ r * (Walk.val φ σ c + Walk.val φ σ h2 + Walk.val φ σ r * Walk.val φ σ h2) :=
  (v_mul (φ := φ) _ _).bind fun t => (v_mul (φ := φ) _ _).bind fun u => .pure fun _ h2 h1 => by
    rw [val_add, h2, val_sum]; simp [h1, add_assoc]

theorem v_gruen (c r d b x : Lc R) : Spec X σ (gruen X.O c r d b x) fun o => Walk.val φ σ o =
    Walk.val φ σ c + Walk.val φ σ r * Walk.val φ σ d + Walk.val φ σ x * (Walk.val φ σ d + Walk.val φ σ b + Walk.val φ σ x * Walk.val φ σ b) :=
  (v_mul (φ := φ) _ _).bind fun t => (v_interp (φ := φ) _ _ _ _).mono fun _ _ h h1 => by
    rw [h, val_add, h1]

theorem v_cubic (c m0 m1 m2 x : Lc R) : Spec X σ (cubic X.O c m0 m1 m2 x) fun o => Walk.val φ σ o =
    Walk.val φ σ m0 + Walk.val φ σ x * (Walk.val φ σ c + Walk.val φ σ m1 + Walk.val φ σ m2 +
      Walk.val φ σ x * (Walk.val φ σ m1 + Walk.val φ σ x * Walk.val φ σ m2)) :=
  (v_mul (φ := φ) _ _).bind fun _ => (v_mul (φ := φ) _ _).bind fun _ =>
    (v_mul (φ := φ) _ _).bind fun _ => .pure fun _ h3 h2 h1 => by
      rw [val_add, h3, val_sum]; simp [h2, val_add, h1, add_assoc]

theorem v_plainStep (c m0 m1 r : Lc R) : Spec X σ (plainStep X.O c m0 m1 r) fun o =>
    Walk.val φ σ o = Walk.val φ σ m0 + Walk.val φ σ r * (Walk.val φ σ c + Walk.val φ σ m1 + Walk.val φ σ r * Walk.val φ σ m1) :=
  (v_mul (φ := φ) _ _).bind fun _ => (v_mul (φ := φ) _ _).bind fun _ => .pure fun _ h2 h1 => by
    rw [val_add, h2, val_add, val_add, h1]; ring

theorem t_plain [Fintype E] (H : Steps X σ) (c : Lc R) (n : ℕ) :
    SpecT X σ (plain X.O c n) fun m r m' => r.2.length = n ∧
      Runs X (boolRounds Inner.plainStep (List.range n) (Walk.val φ σ c, 0)) (roundSteps X φ 2 pair n) m
        (Walk.val φ σ r.1, vals φ σ r.2) m' :=
  monoT (t_rounds (φ := φ) H 2 _ (Walk.val φ σ) pair Inner.plainStep _
    (fun _ _ _ _ _ => v_plainStep _ _ _ _) c) fun _ _ _ _ h => by
      have hl : _ = n := h.1.trans List.length_range
      have := h.2 0
      rw [upd_up hl, List.length_range] at this
      exact ⟨hl, this⟩

theorem v_dot (a b : List (Lc R)) : Spec X σ (dot X.O a b) fun c => a.length = b.length ∧
    Walk.val φ σ c = ∑ i ∈ range a.length, vals φ σ a i * vals φ σ b i :=
  (spec_dot a b).mono fun _ _ h => ⟨h.1, by rw [Walk.val, h.2, map_sum]; simp only [map_mul]; rfl⟩

theorem v_eqEval (a b : List (Lc R)) : Spec X σ (eqEval X.O a b) fun c => a.length = b.length ∧
    Walk.val φ σ c = eqPt a.length (vals φ σ a) (vals φ σ b) :=
  (spec_eqEval a b).mono fun _ _ h => ⟨h.1, by
    rw [Walk.val, h.2, map_prod, eqPt]
    exact prod_congr rfl fun i _ => by simp only [map_add, map_one]; rw [add_comm, ← add_assoc]; rfl⟩

def Skips (X : Model K R) (n : ℕ) (m m' : Mach K) : Prop :=
  ∃ ws : List K, ws.length = n ∧ m' = m.absorbAll X ws

theorem Skips.trans {a b m m₁ m₂} (h : Skips X a m m₁) (h' : Skips X b m₁ m₂) : Skips X (a + b) m m₂ := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl⟩ := h'
  exact ⟨u ++ w, by simp, by simp [Mach.absorbAll]⟩

theorem t_absorb (H : Steps X σ) (w : Lc R) :
    SpecT X σ (absorb X.O w) fun m _ m' => Skips X 1 m m' :=
  monoT (H.absorb w) fun _ _ _ _ h => ⟨[_], rfl, h.2⟩

theorem t_seqSkips {ι : Type} (f : ι → T R Unit) (c : ℕ) (l : List ι)
    (h : ∀ i ∈ l, SpecT X σ (f i) fun m _ m' => Skips X c m m') :
    SpecT X σ (seqT f l) fun m _ m' => Skips X (l.length * c) m m' := by
  induction l with
  | nil => exact monoT (pureT _) fun _ _ _ _ h => ⟨[], by simp, h.2⟩
  | cons i l ih =>
    refine monoT (bindT (h i List.mem_cons_self) fun _ =>
      bindT (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) fun _ => pureT _) ?_
    rintro - m _ _ ⟨_, _, h1, _, _, h2, -, rfl⟩
    rw [List.length_cons, add_mul, one_mul, add_comm]
    exact h1.trans h2

theorem t_absorbE {lb} (L : Laws X lb) (H : Steps X σ) (x : Lc R) :
    SpecT X σ (absorbE X.O lb x) fun m _ m' => Skips X 4 m m' := by
  refine monoT (bindT (liftT (spec_split L x)) fun w =>
    bindT (t_seqSkips _ 1 w fun i _ => t_absorb H i) fun _ => pureT _) ?_
  rintro - m _ _ ⟨w, _, ⟨hw, rfl⟩, _, _, h, -, rfl⟩
  rwa [hw.1] at h

theorem t_absorbLink {lb} (L : Laws X lb) (H : Steps X σ) (l : Link R) :
    SpecT X σ (absorbLink X.O lb l) fun m _ m' => Skips X (6 + 4 * l.tau.length) m m' := by
  refine monoT (bindT (t_absorb H _) fun _ => bindT (t_absorb H _) fun _ =>
    bindT (t_seqSkips _ 4 _ fun i _ => t_absorbE L H i) fun _ => pureT _) ?_
  rintro - m _ _ ⟨_, _, h1, _, _, h2, _, _, h3, -, rfl⟩
  have := h1.trans (h2.trans h3)
  rwa [List.length_cons, show 1 + (1 + (l.tau.length + 1) * 4) = 6 + 4 * l.tau.length by ring] at this

theorem t_links {lb} (L : Laws X lb) (H : Steps X σ) (a b : Link R) :
    SpecT X σ (eachT X.O [a, b] (absorbLink X.O lb)) fun m _ m' =>
      Skips X (6 + 4 * a.tau.length + (6 + 4 * b.tau.length)) m m' := by
  refine monoT (bindT (bindT (bindT (liftT spec_flush) fun _ => t_absorbLink L H a) fun _ =>
    bindT (bindT (bindT (liftT spec_flush) fun _ => t_absorbLink L H b) fun _ =>
      bindT (pureT _) fun _ => pureT _) fun _ => pureT _) fun _ =>
    bindT (liftT spec_flush) fun _ => pureT _) ?_
  rintro - m _ _ ⟨_, _, ⟨_, _, ⟨_, _, ⟨-, rfl⟩, h1⟩, _, _, ⟨_, _, ⟨_, _, ⟨-, rfl⟩, h2⟩, _, _, ⟨-, rfl⟩,
    -, rfl⟩, -, rfl⟩, _, _, ⟨-, rfl⟩, -, rfl⟩
  exact h1.trans h2

theorem Skips.runs {S : Type} {p : Prot S} {n ss m m₁ s m'} (h : Skips X n m m₁)
    (hk : Runs X p ss m₁ s m') : Runs X p (.skip [.k n] :: ss) m s m' := by
  obtain ⟨ws, rfl, rfl⟩ := h
  refine .skip ws (by simp [lens, Op.len]) ?_
  simpa [absorbs, Op.len, Op.run] using hk

theorem t_readList (H : Steps X σ) (n : ℕ) : SpecT X σ (readList X.O n) fun m r m' =>
    r.length = n ∧ ∀ {S : Type} (k : (Fin n → E) → Prot S) ss s m₂,
      Runs X (k fun i => vals φ σ r i) ss m' s m₂ →
      Runs X (.send _ k) (.msg [.list n] (listed X φ n) :: ss) m s m₂ := by
  refine monoT (H.readList n) ?_
  rintro - m r _ ⟨w, hl, hv, rfl⟩
  refine ⟨hl, fun k ss s m₂ hk => .msg (limbMajor n w) ?_ ?_⟩
  · simp [lens, Op.len]
  · have e : listed X φ n (limbMajor n w) = fun i : Fin n => vals φ σ r i := by
      funext i
      rw [listed, vals, Walk.val, hv i i.2]
      congr 2
      exact List.map_congr_left fun l hl => limbMajor_getD w (List.mem_range.1 hl) i.2
    rw [e, absorbs_list]; exact hk

theorem boolRounds_congr [Fintype E] {M A : Type} {f g : ℕ → A → M → E → A} {ks : List ℕ}
    (h : ∀ k ∈ ks, f k = g k) (st : A × (ℕ → E)) : boolRounds f ks st = boolRounds g ks st := by
  induction ks generalizing st with
  | nil => rfl
  | cons k ks ih =>
    simp only [boolRounds, h k List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem runs_chk {S : Type} {b : Prop} {_ : Decidable b} {p : Prot S} {ss m s m'} (hb : b)
    (h : Runs X p ss m s m') : Runs X (check b p) ss m s m' := runs_check hb h

theorem spec_self {α : Type} {p : Fidelity.M R α} (h : Spec X σ p fun _ => True) :
    Spec X σ p fun r => ∀ Ψ, Spec X σ p Ψ → Ψ r :=
  fun s g => ⟨(h s g).1, fun _ hΨ => (hΨ s g).2⟩

theorem vals_left {a b : List (Lc R)} {k : ℕ} (h : k < a.length) : vals φ σ (a ++ b) k = vals φ σ a k := by
  rw [vals, vals, List.getD_append _ _ _ _ h]

theorem vals_right (a b : List (Lc R)) (k : ℕ) : vals φ σ (a ++ b) (a.length + k) = vals φ σ b k := by
  rw [vals, vals, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

end Aggregate.Iop.Fidelity.BoolHalf
