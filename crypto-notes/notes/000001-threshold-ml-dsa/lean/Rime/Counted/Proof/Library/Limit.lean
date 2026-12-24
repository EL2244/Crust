import Cost.Proof.Term
import Rime.Counted.Proof.Library.Comp
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library}

theorem aside_alike {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p p' : Prog (Q ⊕ Z) (Two R V) β} (h : Alike p p') :
    Alike (aside ν p) (aside ν p') := (h.serve_left _ _).fmap _
theorem run_alike (L : Layer I R α I' R' α') {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) (i : I') :
    Alike (L.run A i) (L.run A' i) := aside_alike _ (Alike.bind_right _ fun y => ((h y.1).serve_left _ _).bind_left _)
theorem alike_const (l : PMF β) {k : β → Prog Q R α} {p : Prog Q R α} (h : ∀ b ∈ l.support, Alike (k b) p) :
    Alike (.draw l k) p := by
  have := Alike.map l (Function.const β ()) (k := k) (k' := fun _ => p) h
  rw [PMF.map_const] at this
  exact this.trans (.sure () _)
@[reducible] def limited (L : Layer I R α I' R' α') (o : Q → Bool) (N : ℕ) (d : (x : Q) → R x) :
    Layer I R α I' R' α' where
  σ := ℕ × L.σ
  Z := L.Z
  V := L.V
  ν := L.ν
  first i := (fun y => (y.1, 0, y.2)) <$> L.first i
  host x s := if o x then (fun y => (y.1, s.1, y.2)) <$> L.host x s.2
    else if s.1 < N then (fun y => (y.1, s.1 + 1, y.2)) <$> L.host x s.2 else pure (d x, s)
  last a s := L.last a s.2
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {N : ℕ} {d : (x : Q) → R x}
theorem limited_served (p : Prog Q R α) : ∀ j s, Law.Calls (!o ·) p (N - j) →
    Alike ((p.serve (limited L o N d).host (j, s)).bind fun r => L.last r.1 r.2.2)
      ((p.serve L.host s).bind fun r => L.last r.1 r.2) := by
  induction p with
  | ret a => exact fun _ _ _ => .refl _
  | draw l k ih => exact fun j s h => Alike.draw l fun b hb => ih b j s (h b hb)
  | ask x k ih =>
    rintro j s ⟨h1, h2⟩
    simp only [Prog.serve, bind_bind]
    by_cases hx : o x
    · simp only [hx, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at h2
      rw [if_pos hx]
      exact (congrArg₂ Alike (bind_bind _ _ _) rfl).mpr (Alike.bind_right _ fun r => ih r.1 j r.2 (h2 r.1))
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      rw [if_neg hx, if_pos (by omega)]
      exact (congrArg₂ Alike (bind_bind _ _ _) rfl).mpr (Alike.bind_right _ fun r => ih r.1 (j + 1) r.2 (h2 r.1))
theorem limited_alike {A : I → Prog Q R α} (h : Sends o A N) (i : I') : Alike ((limited L o N d).run A i) (L.run A i) :=
  aside_alike _ ((congrArg₂ Alike (bind_bind _ _ _) rfl).mpr (Alike.bind_right _ fun y => limited_served _ 0 y.2 (h y.1)))

structure CertTo (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (N : ℕ) (L : Layer I R α I' R' α')
    (U : Port Q R) (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → ℕ → Rep L.σ) (rI : Rep I) (rα : Rep α) (rI' : Rep I')
    (rα' : Rep α') (start : ℕ) (out : α → ℕ) (next : α' → ℕ) : Prop where
  first : ∀ i w, rI' i w → Sim δ J (fun y (z : Val × ℕ) g => rI y.1 z.1.fst ∧ ∃ k, S 0 k y.2 z.1.snd ∧ z.2 + g + k ≤ start)
    (L.first i) (run E M.first w)
  ans : ∀ j ≤ N, ∀ x v s t k, o x → U.call x (.inl v) → S j k s t → Sim 0 J
    (fun y (z : Val × ℕ) g => U.reply x y.1 z.1 ∧ y.2 = s ∧ z.2 + g ≤ U.fee x) (L.host x s) (run E M.ans (pair v t))
  host : ∀ j < N, ∀ x v s t k, ¬ o x → U.call x (.inl v) → S j k s t → Sim δ J (fun y (z : Val × ℕ) g =>
    U.reply x y.1 z.1.fst ∧ ∃ k', S (j + 1) k' y.2 z.1.snd ∧ z.2 + g + k' ≤ U.fee x + k) (L.host x s) (run E M.host (pair v t))
  last : ∀ j ≤ N, ∀ a w s t k, rα a w → S j k s t → Sim δ J
    (fun b (z : Val × ℕ) g => rα' b z.1 ∧ z.2 + g + next b ≤ out a + k) (L.last a s) (run E M.last (pair w t))
abbrev uncount : Code := .pair .fst (.comp .snd .snd)
def Reduction.limited (M : Reduction) (N : ℕ) (c : Code) : Reduction where
  first := .comp (.pair .fst (.pair (.num N) .snd)) M.first
  ans := .comp M.ans uncount
  host := .ite (.comp .fst .snd) (.comp (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst)))
    (.pair (.comp M.host uncount) (ap .sub (.comp .fst .snd) (.num 1)))) (.pair (.comp c .fst) .snd)
  last := .comp M.last uncount
theorem Reduction.size_limited (M : Reduction) (N : ℕ) (c : Code) : (M.limited N c).size = M.size + c.size + N.size + 51 := by
  simp only [limited, size, Code.size, Nat.size_one]; omega
def counting {σ : Type} (N : ℕ) (S : ℕ → ℕ → Rep σ) (k : ℕ) : Rep (ℕ × σ) :=
  fun s w => s.1 ≤ N ∧ w.fst = num (N - s.1) ∧ S s.1 k s.2 w.snd
theorem CertTo.limited {M : Reduction} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → ℕ → Rep L.σ} {rI : Rep I}
    {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {start : ℕ} {out : α → ℕ} {next : α' → ℕ} {c : Code}
    (C : CertTo E δ M o N L U J S rI rα rI' rα' start out next)
    (hd : ∀ x v, ¬ o x → U.call x (.inl v) → Ev E v (d x) (U.reply x) c (U.fee x)) :
    Cert E δ (M.limited N c) o (Cost.limited L o N d) { U with fee := fun x => U.fee x + N.size + 32 } J (counting N S) rI rα rI' rα'
      (start + N.size + 6) (fun a => out a + 6) next where
  first i w hw := by
    refine (C.first i w hw).map _ _ ?_
    rintro y z g ⟨h1, k, h2, h3⟩
    exact ⟨h1, k, ⟨Nat.zero_le _, rfl, h2⟩, by simp only; omega⟩
  ans x v s t k hx hc hS := by
    dsimp only [Cost.limited]
    rw [if_pos hx]
    refine (C.ans _ hS.1 x v _ _ k hx hc hS.2.2).map _ _ ?_
    rintro y z g ⟨h1, h2, h3⟩
    exact ⟨h1, Prod.ext rfl h2, by simp only; omega⟩
  host x v s t k hx hc := by
    rintro ⟨h1, h2, h3⟩
    dsimp only [Cost.limited]
    rw [if_neg hx, Reduction.limited, run]
    change Sim _ _ _ _ (Prog.bind (if t.fst = num 0 then _ else _) _)
    by_cases hj : s.1 < N
    · rw [if_pos hj, if_neg (by rw [h2]; simp; omega)]
      refine ((((C.host _ hj x v _ _ k hx hc h3).maps (fun y => (y.1, s.1 + 1, y.2)) _).right' _).right' _).right _ ?_
      rintro _ _ g ⟨_, ⟨_, ⟨y, z, ⟨h4, k', h5, h6⟩, rfl, rfl⟩, rfl⟩, rfl⟩
      have := Nat.size_le_size (Nat.sub_le N s.1)
      refine ⟨h4, k', ⟨hj, ?_, h5⟩, ?_⟩
      · change num (t.fst.nat - 1) = _
        rw [h2]; rfl
      · have e1 : (pair t.fst (num 1)).fst.nat = N - s.1 := by change t.fst.nat = _; rw [h2]; rfl
        have e2 : (pair t.fst (num 1)).snd.nat.size = 1 := Nat.size_one
        have e3 : (pair v t).snd = t := rfl
        simp only [e3, e1, e2, Nat.size_one]; omega
    · obtain ⟨w, m, e, h4, h5⟩ := (hd x v hx hc).out
      rw [if_neg hj, if_pos (by rw [h2, Nat.sub_eq_zero_of_le (by omega)])]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _)
      rw [e]
      exact .ret ⟨h4, k, ⟨h1, h2, h3⟩, by simp only; omega⟩
  last a w s t k hw hS := (C.last _ hS.1 a w _ _ k hw hS.2.2).right _ fun b z g ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩
end Cost
