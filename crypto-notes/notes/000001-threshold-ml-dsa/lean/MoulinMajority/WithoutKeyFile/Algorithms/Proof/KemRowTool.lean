import MoulinMajority.WithoutKeyFile.Algorithms.Model.CombinedKemSolver
open Common.Hop.Made
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
open Classical Function Shared.Games Common Quantum
open Common (Layer Sends onBelow)
variable {I Q α I' Q' α' I'' Q'' α'' Z₀ β T : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}

structure Grows (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (Inv : ℕ → L.σ → Prop) (v w : ℕ) (f : ℕ → ℕ) : Prop where
  first : ∀ i, Law.Spends c (L.first i) v fun y _ => Inv 0 y.2
  host : ∀ x s j, ¬ o x → Inv j s → Law.Spends c (L.host x s) w fun y _ => Inv (j + 1) y.2
  last : ∀ a s j, Inv j s → Law.Calls c (L.last a s) (f j)
  up : ∀ j s, Inv j s → Inv (j + 1) s
section
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} {Inv : ℕ → L.σ → Prop} {v w : ℕ} {f : ℕ → ℕ}
theorem Grows.of_steps {J : L.σ → Prop} (h : L.Steps o c J w) : Grows L o c (fun _ => J) w w fun _ => w :=
  ⟨h.first, fun x s _ => h.host x s, fun a s _ => h.last a s, fun _ _ i => i⟩
theorem Grows.later (h : Grows L o c Inv v w f) {j j' : ℕ} {s : L.σ} (i : Inv j s) (l : j ≤ j') : Inv j' s := by
  induction l with
  | refl => exact i
  | step _ ih => exact h.up _ _ ih
end

section
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {c' : ℕ → ℕ}
  {Inv : ℕ → L.σ → Prop} {Inv' : ℕ → L'.σ → Prop} {v w u m v' w' : ℕ} {f g f' : ℕ → ℕ}
theorem spends_grown (pr : L'.Profile o' o'' c') (st : Grows L' o' (Sum.elim o'' fun _ => true) Inv' v' w' f')
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P : β → Prop} {a b N d j : ℕ} {s : L'.σ}
    (h : Law.Spends (Sum.elim o' fun _ => true) p a fun y _ => P y) (h' : Law.Calls (onBelow (!o' ·)) p b) (hs : Inv' j s)
    (l : a * max 1 (c' 1) + b * w' + d ≤ N) :
    Law.Spends (Sum.elim o'' fun _ => true) (p.serve (L'.inner V₀) s) N fun r m => P r.1 ∧ Inv' (j + b) r.2 ∧ d ≤ m := by
  have one := le_max_left 1 (c' 1); have two := le_max_right 1 (c' 1)
  generalize max 1 (c' 1) = K at one two l
  induction p generalizing a b N s j with
  | ret y => exact ⟨h, st.later hs (Nat.le_add_right _ _), by omega⟩
  | draw q g ih => exact fun y hy => ih y (h y hy) (h' y hy) hs l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine spends_right ?_
      have u1 := h.1; have u2 := h.2; have v1 := h'.1; have v2 := h'.2
      cases hx : o' x
      · simp only [Sum.elim_inl, hx, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' v1
        rw [Nat.add_mul] at l
        refine Hop.Made.spends_up (st.host x s j (by simp [hx]) hs) (by omega) fun r m hr lm => ?_
        rw [show j + (b + 1) = j + 1 + (b + 1 - 1) by omega]
        exact ih r.1 (u2 r.1) (v2 r.1) hr (by rw [Nat.add_sub_cancel]; omega)
      · simp only [Sum.elim_inl, hx, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
        obtain ⟨f, e, wf⟩ := pr x s hx
        rw [Nat.add_mul] at l
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (weigh_plain (wf 1)).calls (by omega) fun r m lm => ih r (u2 r) (v2 r) hs
          (by rw [Nat.add_sub_cancel]; omega)
    · have u1 : 1 ≤ a := h.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [Nat.add_mul] at l
      exact ⟨show 1 ≤ N by omega, fun r => ih r (h.2 r) (h'.2 r) hs (show a * K + b * w' + d ≤ N - 1 by omega)⟩
variable (pr : L'.Profile o' o'' c') (marks : Grows L o (Sum.elim o' fun _ => true) Inv v w f)
  (sent : Grows L o (onBelow (!o' ·)) Inv u m g) (low : Grows L' o' (Sum.elim o'' fun _ => true) Inv' v' w' f')
include pr marks sent low
theorem Grows.comp_of {F : ℕ → ℕ} (last : ∀ a (s : (L.comp L').σ) j, Inv j s.1 → Inv' (u + m * j) s.2 →
      Law.Calls (Sum.elim o'' fun _ => true) ((L.comp L').last a s) (F j)) :
    Grows (L.comp L') o (Sum.elim o'' fun _ => true) (fun j s => Inv j s.1 ∧ Inv' (u + m * j) s.2)
      (v' + (v * max 1 (c' 1) + u * w')) (w * max 1 (c' 1) + m * w') F := by
  refine ⟨fun i => Law.spends_bind.2 (spends_right (Hop.Made.spends_up (low.first i) (Nat.le_add_right _ _) fun y n hy l => ?_)),
    fun x s j hx hs => ?_, fun a s j hs => last a s j hs.1 hs.2,
    fun j s hs => ⟨marks.up _ _ hs.1, low.later hs.2 (by rw [Nat.mul_succ]; omega)⟩⟩
  · exact Law.spends_map.2 ((spends_grown (d := 0) pr low (marks.first y.1) (calls_of_spends (sent.first y.1)) hy
      (by omega)).imp fun r _ h => ⟨h.1, low.later h.2.1 (by omega)⟩)
  · exact Law.spends_map.2 ((spends_grown (d := 0) pr low (marks.host x s.1 j hx hs.1) (calls_of_spends (sent.host x s.1 j hx hs.1))
      hs.2 le_rfl).imp fun r _ h => ⟨h.1, low.later h.2.1 (by rw [Nat.mul_succ]; omega)⟩)
theorem Grows.comp : Grows (L.comp L') o (Sum.elim o'' fun _ => true) (fun j s => Inv j s.1 ∧ Inv' (u + m * j) s.2)
    (v' + (v * max 1 (c' 1) + u * w')) (w * max 1 (c' 1) + m * w')
    fun j => f j * max 1 (c' 1) + g j * w' + f' (u + m * j + g j) :=
  Grows.comp_of pr marks sent low fun a s j h h' => Law.calls_bind.2
    ((spends_grown (d := f' (u + m * j + g j)) pr low (Law.calls_iff.1 (marks.last a s.1 j h)) (sent.last a s.1 j h) h' le_rfl).imp
      fun r _ e => calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (low.last r.1 r.2 _ e.2.1) e.2.2))))
end

section
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {data : L.σ → T} {fits : T → Prop}
  {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {c f : ℕ → ℕ} {Inv : ℕ → L.σ → Prop} {v w : ℕ}
  (st : Grows L o (Sum.elim o' fun _ => true) Inv v w f) (hf : ∀ j s, Inv j s → fits (data s))
include st hf
theorem Grows.served (i : I') {p : Prog Q R α} {n j B : ℕ} {s : L.σ} (h : Law.Calls (!o ·) p n) (hs : Inv j s)
    (l : w * n + f (j + n) ≤ B) : (L.wrap fits ans data i).Own o (Sum.elim o' fun _ => true) p s B := by
  induction p generalizing n j B s with
  | ret a => exact ⟨hf _ _ hs, Law.calls_mono (st.last a s _ (st.later hs (Nat.le_add_right j n))) (by omega)⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) hs l
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    show if o x then fits (data s) ∧ ∀ r, (L.wrap fits ans data i).Own o _ (k r) s B
      else Law.Spends _ (L.host x s) B fun r m => (L.wrap fits ans data i).Own o _ (k r.1) r.2 m
    split_ifs with hx
    · exact ⟨hf _ _ hs, fun r => ih r (by simpa [hx] using h2 r) hs l⟩
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Nat.mul_succ, show j + (n + 1) = j + 1 + n by omega] at l
      exact Hop.Made.spends_up (st.host x s j hx hs) (by omega) fun r m hr lm => ih r.1 (h2 r.1) hr (by rw [Nat.add_sub_cancel]; omega)
theorem Grows.solver {F k} {own : ℕ → ℕ} (r : L.Reads o o' data ans c) (hF : ∀ A, F A = L.run A) (hc : c 1 = k)
    (l : ∀ N, v + w * N + f N ≤ own N) : Solver L o o' F data fits k own := by
  subst hc
  refine ⟨hF, ans, c, rfl, r, fun i A q d h N hA hN => ?_⟩
  have b := builds _ _ _ _ _ _ _ _ (L.wrap fits ans data i) A A.shadow _ _ 1 _ q d h (ok_wrap r fits i) hA fun _ => .refl _
  rw [Nat.one_mul] at b
  have n : (L.wrap fits ans data i).Counted o o' A.shadow (own N) := by
    have := l N
    exact Hop.Made.spends_up (st.first i) (by omega) fun y m hy lm => st.served hf i (hN y.1) hy (by rw [Nat.zero_add]; omega)
  rw [hF]
  exact ⟨b.1, b.2.1, n, b.2.2.2 _ n⟩
end

theorem copied : Copied := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun ⟨a, ans, c, e, r, _, h⟩ => ⟨a, ans, c, e, r, fun i A q d n => (h i A q d n).1⟩,
    fun ⟨a, ans, c, e, r, h⟩ => ⟨a, ans, c, e, r, False.elim, fun i A q d n => ⟨h i A q d n, False.elim⟩⟩⟩
theorem small : Small := fun N h => by
  have a : N + 2 ≤ 2 ^ 73 + 2 := by omega
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2))).trans (by norm_num)
end MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
