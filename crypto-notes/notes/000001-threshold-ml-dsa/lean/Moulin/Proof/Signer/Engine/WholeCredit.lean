import Common.Hops.Proof.Eval
import Common.Hops.Proof.SolverShape
import Common.Hops.Proof.Tools
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Top
open Classical Function Common
open Common.Hop.Made (spends_up ok_wrap)
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {data : L.σ → T} {fits : T → Prop} {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {w e : ℕ}

structure Credit (L : Layer I R α I' R' α') (o : Q → Bool) (m : Q' ⊕ L.Z → Bool) (Inv : L.σ → Prop) (φ : L.σ → ℕ)
    (w e : ℕ) : Prop where
  first : ∀ i, Law.Spends m (L.first i) w fun y _ => Inv y.2 ∧ φ y.2 ≤ e
  host : ∀ x s, ¬ o x → Inv s → Law.Spends m (L.host x s) w fun y _ => Inv y.2 ∧ φ y.2 ≤ φ s + e
  last : ∀ a s, Inv s → Law.Calls m (L.last a s) (w + φ s)
theorem mine_of_own {i m} {p : Prog Q R α} {s n} (h : (L.wrap fits ans data i).Own o m p s n) : L.Mine o m p s n := by
  induction p generalizing s n with
  | ret a => exact h.2
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (((if_pos hx).mp h).2 r)
    · exact (if_neg hx).mpr (((if_neg hx).mp h).imp fun r _ => ih r.1)
theorem Credit.own {m Inv φ} (u : Credit L o m Inv φ w e) (f : ∀ s, Inv s → fits (data s)) (i) {p : Prog Q R α} {s N n}
    (hs : Inv s) (hp : Law.Calls (!o ·) p N) (l : (w + e) * N + w + φ s ≤ n) : (L.wrap fits ans data i).Own o m p s n := by
  induction p generalizing s N n with
  | ret a => exact ⟨f s hs, Law.calls_mono (u.last a s hs) (by omega)⟩
  | draw q k ih => exact fun b hb => ih b hs (hp b hb) l
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := hp
    by_cases hx : o x
    · exact (if_pos hx).mpr ⟨f s hs, fun r => ih r hs (by simpa [hx] using h2 r) l⟩
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Nat.mul_add] at l
      exact (if_neg hx).mpr (spends_up (u.host x s hx hs) (by omega) fun y j hy lj => ih y.1 (N := N) hy.1 (h2 y.1)
        (by have := hy.2; omega))

def Owed (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) (c : ℕ → ℕ)
    (w e : ℕ) : Prop :=
  ∃ ans Inv φ, L.Reads o o' data ans c ∧ Credit L o (Sum.elim o' fun _ => true) Inv φ w e ∧ ∀ s, Inv s → fits (data s)
theorem _root_.Common.Hop.Shaped.owed {c j adds} (h : Shaped L o o' data fits c w j adds) : Owed L o o' data fits c w 0 :=
  let ⟨ans, Inv, r, s, f, _⟩ := h
  ⟨ans, Inv, fun _ => 0, r, ⟨fun i => (s.first i).imp fun _ _ h => ⟨h, le_rfl⟩,
    fun x t hx ht => (s.host x t hx ht).imp fun _ _ h => ⟨h, le_rfl⟩, s.last⟩, f⟩
theorem Owed.mono {c c' w' e'} {fits' : T → Prop} (h : Owed L o o' data fits c w e) (lc : ∀ k, c k ≤ c' k) (lw : w ≤ w')
    (le : e ≤ e') (f : ∀ d, fits d → fits' d) : Owed L o o' data fits' c' w' e' :=
  let ⟨ans, Inv, φ, r, u, g⟩ := h
  ⟨ans, Inv, φ, ⟨r.host, fun t x k hx => weigh_mono (r.weigh t x k hx) (lc k)⟩,
    ⟨fun i => spends_mono ((u.first i).imp fun _ _ h => ⟨h.1, h.2.trans le⟩) lw,
      fun x t hx ht => spends_mono ((u.host x t hx ht).imp fun _ _ h => ⟨h.1, by have := h.2; omega⟩) lw,
      fun a t ht => Law.calls_mono (u.last a t ht) (by omega)⟩, fun s hs => f _ (g s hs)⟩
theorem ends_plain {S β : Type} [AddCommGroup S] {enc : (x : Q) → R x → S} (f : β → S) {p : Prog Q R β} {n j : ℕ}
    (h : Law.Plain o p n) (l : n < j) : Ends o enc (f <$> p) j := by
  induction p generalizing n j with
  | ret a => trivial
  | draw q k ih => exact h
  | ask x k ih =>
    have := h.2.1
    exact ⟨h.1, by rw [if_neg (by omega)]; exact ⟨by omega, fun r => ih r (h.2.2 r) (by omega)⟩⟩
variable {I'' Q'' α'' T' Z₀ β : Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {L' : Layer I' R' α' I'' R'' α''} {o'' : Q'' → Bool}
theorem Credit.inner {c' Inv φ w' e'} (pr : L'.Profile o' o'' c') (st : Credit L' o' (Sum.elim o'' fun _ => true) Inv φ w' e')
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P : β → Prop} {a b N d : ℕ} {s : L'.σ}
    (u : Law.Spends (Sum.elim o' fun _ => true) p a fun y _ => P y) (v : Law.Calls (onBelow (!o' ·)) p b) (hs : Inv s)
    (l : a * max 1 (c' 1) + b * w' + d ≤ N) : Law.Spends (Sum.elim o'' fun _ => true) (p.serve (L'.inner V₀) s) N
      fun r m => P r.1 ∧ Inv r.2 ∧ φ r.2 ≤ φ s + b * e' ∧ d ≤ m := by
  have one := le_max_left 1 (c' 1); have two := le_max_right 1 (c' 1)
  generalize max 1 (c' 1) = K at one two l
  induction p generalizing a b N s with
  | ret y => exact ⟨u, hs, Nat.le_add_right _ _, by omega⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) hs l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine Made.spends_right ?_
      have u1 := u.1; have u2 := u.2; have v1 := v.1; have v2 := v.2
      cases hx : o' x
      · simp only [Sum.elim_inl, hx, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' v1
        rw [Nat.add_mul] at l
        exact spends_up (st.host x s (by simp [hx]) hs) (by omega) fun r m hr lm => (ih r.1 (u2 r.1) (v2 r.1) hr.1
          (by rw [Nat.add_sub_cancel]; omega)).imp fun _ _ h => ⟨h.1, h.2.1, by
            have := h.2.2.1; have := hr.2; rw [Nat.add_sub_cancel] at *; rw [Nat.add_mul]; omega, h.2.2.2⟩
      · simp only [Sum.elim_inl, hx, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
        obtain ⟨f, e, wf⟩ := pr x s hx
        rw [Nat.add_mul] at l
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (Pass.weigh_plain (wf 1)).calls (by omega) fun r m lm => ih r (u2 r) (v2 r) hs
          (by rw [Nat.add_sub_cancel]; omega)
    · have u1 : 1 ≤ a := u.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [Nat.add_mul] at l
      exact ⟨show 1 ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) hs (show a * K + b * w' + d ≤ N - 1 by omega)⟩
open Common.Hop.Made (spends_right calls_of_spends) in
theorem Owed.comp (tl : Tools) {data' : L'.σ → T'} {fits' c c' m w' e' j adds} (h : ShapedAbove L o o' data fits c w m j adds)
    (h' : Owed L' o' o'' data' fits' c' w' e') : Owed (L.comp L') o o'' (fun s => (data s.1, data' s.2))
      (fun d => fits d.1 ∧ fits' d.2) (fun k => c (c' k)) (w * max 1 (c' 1) + (m + 1) * w' + m * e') ((m + 1) * e') := by
  obtain ⟨ans, Inv, r, u, v, f, -⟩ := h
  obtain ⟨ans', Inv', φ, r', st, f'⟩ := h'
  have pr := (tl.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c' r').1
  refine ⟨_, fun s => Inv s.1 ∧ Inv' s.2, fun s => φ s.2, (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.1 _ _ _ _ _ L' o''
    data' ans' c' r', ⟨fun i => Law.spends_bind.2 (spends_right (spends_up (st.first i) (by rw [Nat.add_mul]; omega)
      fun y n hy l => ?_)), fun x s hx hs => ?_, fun a s hs => Law.calls_bind.2 ?_⟩, fun s hs => ⟨f _ hs.1, f' _ hs.2⟩⟩
  · exact Law.spends_map.2 ((st.inner (d := 0) pr (u.first y.1) (calls_of_spends (v.first y.1)) hy.1
      (by rw [Nat.add_mul] at l; omega)).imp fun r _ h => ⟨⟨h.1, h.2.1⟩, by
        have := h.2.2.1; have := hy.2; rw [Nat.add_mul]; dsimp only; omega⟩)
  · exact Law.spends_map.2 ((st.inner (d := 0) pr (u.host x s.1 hx hs.1) (calls_of_spends (v.host x s.1 hx hs.1)) hs.2
      (by rw [Nat.add_mul]; omega)).imp fun r _ h => ⟨⟨h.1, h.2.1⟩, by have := h.2.2.1; rw [Nat.add_mul]; dsimp only; omega⟩)
  · exact (st.inner (d := w' + φ s.2 + m * e') pr (Law.calls_iff.1 (u.last a s.1 hs.1)) (v.last a s.1 hs.1) hs.2
      (by rw [Nat.add_mul]; omega)).imp fun r _ h => calls_of_spends (spends_right (Law.calls_iff.1
        (Law.calls_mono (st.last r.1 r.2 h.2.1) (by have := h.2.2.1; have := h.2.2.2; omega))))
end Shared.Gauss.Top
