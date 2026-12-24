import NistP.OverScript.Check
import NistP.Arith.SlpEquivSound
import NistP.Formulas.Over
import NistP.Formulas.Basic
import Mathlib.Algebra.CharP.Basic
/-! # Soundness of scripts of chords and tangents -/
namespace NistP.OverScript
open FPoly Sched

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F] {a b : ℤ}

def Fact.Holds (ρ : ℕ → F) (P : List (Pt (a : F) (b : F))) : Fact → Prop
  | .over l f x n => Over (l.eval P) (ev ρ f) (ev ρ x) (ev ρ n)
  | .nz e => ev ρ e ≠ 0
  | .zero e => ev ρ e = 0
  | .pnz l => l.eval P ≠ 0

section
variable {A B : Type*} [Add A] [Sub A] [Neg A] [Mul A] [IntCast A] [Add B] [Sub B] [Neg B] [Mul B] [IntCast B]
theorem ev_hom {φ : A → B} (h : SlpHom φ) (g : ℕ → A) (e : Expr) : φ (ev g e) = ev (fun i => φ (g i)) e := by
  induction e <;> simp only [ev, h.add, h.sub, h.neg, h.mul, h.int, *]

theorem ev_rename (ρ : ℕ → A) (g : ℕ → Expr) (e : Expr) : ev ρ (rename g e) = ev (fun i => ev ρ (g i)) e := by
  induction e <;> simp only [ev, rename, *]

theorem eval_eq_ev (env : List A) (e : Expr) : e.eval env = ev (fun i => env.getD i ((0 : ℤ) : A)) e := by
  induction e <;> simp only [ev, Expr.eval, *]
end

theorem Fact.holds_rename (ρ : ℕ → F) (P : List (Pt (a : F) (b : F))) (g : ℕ → Expr) (f : Fact) :
    (f.rename g).Holds ρ P ↔ f.Holds (fun i => ev ρ (g i)) P := by
  cases f <;> simp only [Fact.rename, Fact.Holds, ev_rename]

section Lin
variable {A : Type*} [AddCommGroup A] (P : List A)

theorem eval_linIns (c : ℤ) (i : ℕ) (l : Lin) : (linIns c i l).eval P = c • P.getD i 0 + l.eval P := by
  induction l with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨d, j⟩ := t
    unfold linIns
    cases h : Nat.beq i j
    · simp only [cond, Lin.eval, ih]; abel
    · obtain rfl := Nat.eq_of_beq_eq_true h
      simp only [cond, Lin.eval, add_smul]; abel

theorem eval_linAdd (c : ℤ) (l acc : Lin) : (linAdd c l acc).eval P = acc.eval P + c • l.eval P := by
  induction l generalizing acc with
  | nil => simp [linAdd, Lin.eval]
  | cons t r ih =>
    obtain ⟨d, j⟩ := t
    simp only [linAdd, ih, eval_linIns, Lin.eval, smul_add, mul_smul]; abel

theorem eval_linZero {n : ℕ} (hn : ∀ Q : A, (n : ℤ) • Q = 0) {l : Lin} (h : linZero n l = true) : l.eval P = 0 := by
  induction l with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨d, j⟩ := t
    simp only [linZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h.1
    rw [Lin.eval, ih h.2, mul_smul, hn, add_zero]

theorem eval_linSame {n : ℕ} (hn : ∀ Q : A, (n : ℤ) • Q = 0) {c d : ℤ} {l l' : Lin}
    (h : linSame n c l d l' = true) : c • l.eval P = d • l'.eval P := by
  have := eval_linZero P hn h
  rw [eval_linAdd, eval_linAdd, Lin.eval, zero_add, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this
  exact this
end Lin

/-- Every point other than zero has the order `n`. -/
def Orders (A : Type*) [AddCommGroup A] (n : ℕ) : Prop := ∀ (Q : A) (c : ℤ), Q ≠ 0 → (c • Q = 0 ↔ (n : ℤ) ∣ c)

theorem Orders.kill {A : Type*} [AddCommGroup A] {n : ℕ} (h : Orders A n) (Q : A) : (n : ℤ) • Q = 0 := by
  by_cases e : Q = 0
  · simp [e]
  · exact (h Q n e).2 dvd_rfl

variable {m : ℕ} {ρ : ℕ → F} {P : List (Pt (a : F) (b : F))}

def All (ρ : ℕ → F) (P : List (Pt (a : F) (b : F))) (fs : List Fact) : Prop := ∀ f ∈ fs, f.Holds ρ P

theorem All.get {fs len i f} (h : All ρ P fs) (e : get fs len i = some f) : f.Holds ρ P := by
  unfold OverScript.get at e
  cases hb : Nat.blt i len <;> rw [hb] at e
  · cases e
  · exact h f (List.mem_of_getElem? e)

theorem val_poly (hm : (m : F) = 0) (h0 : 0 < m) (e : Expr) : val ρ (poly e : FPoly m).t = ev ρ e := by
  have := ev_hom (hom ρ hm h0) var e
  simp only [val_var] at this
  exact this

theorem subZeros_sound {fs len} (h : All ρ P fs) : ∀ {l e e'}, subZeros fs len l e = some e' → ev ρ e' = ev ρ e
  | [], e, e', k => by cases k; rfl
  | (c, i) :: r, e, e', k => by
    unfold subZeros at k
    split at k
    · rename_i z hz
      have : ev ρ z = 0 := h.get hz
      rw [subZeros_sound h k]; simp [ev, this]
    · cases k

theorem prodNz_sound {fs len} (h : All ρ P fs) : ∀ {l e e'}, prodNz fs len l e = some e' → ev ρ e ≠ 0 → ev ρ e' ≠ 0
  | [], e, e', k, z => by cases k; exact z
  | i :: r, e, e', k, z => by
    unfold prodNz at k
    split at k
    · rename_i y hy
      exact prodNz_sound h k (mul_ne_zero z (h.get hy))
    · cases k

structure Good (cx : Ctx m) (ρ : ℕ → F) (a b : ℤ) : Prop where
  char : CharP F m
  pos : 0 < m
  two : (2 : F) ≠ 0
  defs : DefsOk ρ cx.defs
  ha : cx.a = a
  hb : cx.b = b
  ord : Orders (Pt (a : F) (b : F)) cx.n

variable {cx : Ctx m}

theorem isZero_sound (G : Good cx ρ a b) {fs len e k} (h : All ρ P fs) (z : isZero cx fs len e k = true) :
    ev ρ e = 0 := by
  have hm : (m : F) = 0 := have := G.char; CharP.cast_eq_zero F m
  unfold isZero at z
  split at z
  · rename_i e' he
    have := val_substs ρ hm G.defs k.ex (poly e' : FPoly m).t
    rw [List.isEmpty_iff.1 z, val_poly hm G.pos, subZeros_sound h he] at this
    exact this.symm
  · cases z

theorem allSame_sound (G : Good cx ρ a b) {fs len} (h : All ρ P fs) :
    ∀ {l hs}, allSame cx fs len l hs = true → ∀ t ∈ l, ev ρ t.1 = ev ρ t.2
  | [], _, _ => by simp
  | (x, y) :: r, hs, z => by
    simp only [allSame, Bool.and_eq_true] at z
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact sub_eq_zero.1 (isZero_sound G h z.1)
    · exact allSame_sound G h z.2 t ht

theorem pointNz_sound (G : Good cx ρ a b) {fs len l p} (h : All ρ P fs) (z : pointNz cx.n fs len l p = true) :
    l.eval P ≠ 0 := by
  unfold pointNz at z
  split at z
  · rename_i l' hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at z
    intro e
    have := eval_linSame P G.ord.kill z.2
    rw [e, smul_zero] at this
    exact z.1 (Int.emod_eq_zero_of_dvd ((G.ord _ _ (h.get hl)).1 this.symm))
  · cases z

theorem const_ne (G : Good cx ρ a b) {c : ℤ} (h : (!(c % m == 0)) = true) : ev ρ (.const c) ≠ 0 := by
  have := G.char
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact fun e => h (Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff F m c).1 e))

theorem cond_some {α} {c : Bool} {x y : α} (h : (bif c then some x else none) = some y) : c = true ∧ x = y := by
  cases c <;> simp_all

theorem step_sound (G : Good cx ρ a b) {fs len c new} (h : All ρ P fs) (z : step cx fs len c = some new) :
    All ρ P new := by
  cases c with
  | chord i j k d t M x n hs =>
    simp only [step] at z
    split at z
    · rename_i l₁ f x₁ n₁ l₂ f₂ x₂ n₂ f' δ h1 h2 h3 h4
      obtain ⟨s, rfl⟩ := cond_some z
      have s := allSame_sound G h s
      simp only [List.forall_mem_cons, ev, cube] at s
      obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := s
      have o1 : Over _ _ _ _ := h.get h1
      have o2 : Over _ _ _ _ := h.get h2
      rw [s1] at o2
      obtain ⟨u, hu⟩ := exists_inv' (show ev ρ δ ≠ 0 from h.get h4)
      have := Over.chord G.two o1 o2 (ev ρ t * u) (ev ρ t) (ev ρ M) (X := ev ρ x) (N := ev ρ n) (h.get h3) s2
        (by rw [← s3]; linear_combination (-ev ρ t) * hu) (by linear_combination u * s4 - ev ρ M * hu)
        (by push_cast at s5; linear_combination s5) (by linear_combination s6)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [Fact.Holds, ev, numer, G.ha]; push_cast; linear_combination this.2
      · simpa only [Fact.Holds, eval_linAdd, one_smul] using this.1
    · cases z
  | tangent i k d t M x n hs =>
    simp only [step] at z
    split at z
    · rename_i l₁ f x₁ n₁ f' δ h1 h3 h4
      obtain ⟨s, rfl⟩ := cond_some z
      have s := allSame_sound G h s
      simp only [List.forall_mem_cons, ev, cube, numer, G.ha] at s
      obtain ⟨s2, s3, s4, s5, s6, -⟩ := s
      have o1 : Over _ _ _ _ := h.get h1
      obtain ⟨u, hu⟩ := exists_inv' (show ev ρ δ ≠ 0 from h.get h4)
      rw [s3] at hu
      have := Over.tangent G.two o1 rfl
        (ev ρ t * u) (ev ρ t) (ev ρ M) (X := ev ρ x) (N := ev ρ n) (h.get h3) s2
        (by linear_combination (-ev ρ t) * hu) (by push_cast at s4; linear_combination u * s4 - ev ρ M * hu)
        (by push_cast at s5; linear_combination s5) (by linear_combination s6)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [Fact.Holds, ev, numer, G.ha]; push_cast; linear_combination this.2
      · simpa only [Fact.Holds, eval_linAdd, one_smul] using this.1
    · cases z
  | lower i k f x n hs =>
    simp only [step] at z
    split at z
    · rename_i l f₁ x₁ n₁ t h1 h3
      obtain ⟨s, rfl⟩ := cond_some z
      have s := allSame_sound G h s
      simp only [List.forall_mem_cons, ev, cube] at s
      obtain ⟨s1, s2, s3, -⟩ := s
      have o1 : Over _ _ _ _ := h.get h1
      obtain ⟨u, hu⟩ := exists_inv' (show ev ρ t ≠ 0 from h.get h3)
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      refine o1.lift u ?_ ?_ ?_
      · rw [s1]; linear_combination (-ev ρ f) * hu
      · rw [s2]; linear_combination (-ev ρ x) * (ev ρ t * u + 1) * hu
      · rw [s3]; linear_combination (-ev ρ n) * ((ev ρ t * u) ^ 2 + ev ρ t * u + 1) * hu
    · cases z
  | lift i neg l t f x n hs =>
    simp only [step] at z
    split at z
    · rename_i l₁ f₁ x₁ n₁ h1
      obtain ⟨s, rfl⟩ := cond_some z
      rw [Bool.and_eq_true] at s
      have e := eval_linSame P G.ord.kill s.1
      have s := allSame_sound G h s.2
      have o1 : Over _ _ _ _ := h.get h1
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      simp only [List.forall_mem_cons, ev, cube] at s
      obtain ⟨s1, s2, s3, -⟩ := s
      cases neg
      · simp only [cond, one_smul] at e s3
        simp only [Fact.Holds, e]
        exact o1.lift _ s1 (by linear_combination s2) (by linear_combination s3)
      · simp only [cond, one_smul, neg_smul, ev] at e s3
        simp only [Fact.Holds, e]
        exact o1.neg.lift _ s1 (by linear_combination s2) (by linear_combination s3)
    · cases z
  | nzDiff i j k p q hs =>
    simp only [step] at z
    split at z
    · rename_i l₁ f x₁ n₁ l₂ f₂ x₂ n₂ f' h1 h2 h3
      obtain ⟨s, rfl⟩ := cond_some z
      simp only [Bool.and_eq_true] at s
      have p1 := pointNz_sound G h s.1.2
      have p2 := pointNz_sound G h s.2
      have s := allSame_sound G h s.1.1
      simp only [List.forall_mem_cons] at s
      have o1 : Over _ _ _ _ := h.get h1
      have o2 : Over _ _ _ _ := h.get h2
      have o3 : ev ρ f' ≠ 0 := h.get h3
      rw [s.1] at o2
      rw [s.2.1] at o3
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      rw [eval_linAdd] at p1 p2
      exact (Over.sub_ne_zero_iff o3 o1 o2).2 ⟨by simpa [sub_eq_add_neg] using p1, by simpa using p2⟩
    · cases z
  | nzOrd i k p hh =>
    simp only [step] at z
    split at z
    · rename_i l f x n f' h1 h3
      obtain ⟨s, rfl⟩ := cond_some z
      simp only [Bool.and_eq_true] at s
      have p1 := pointNz_sound G h s.2
      have s := allSame_sound G h s.1
      simp only [List.forall_mem_cons] at s
      have o1 : Over _ _ _ _ := h.get h1
      have o3 : ev ρ f' ≠ 0 := h.get h3
      rw [s.1] at o3
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      rw [eval_linAdd] at p1
      exact (Over.n_ne_zero_iff o3 o1).2 (by simpa using p1)
    · cases z
  | nz e cof c is hh =>
    simp only [step] at z
    split at z
    · rename_i y hy
      obtain ⟨s, rfl⟩ := cond_some z
      rw [Bool.and_eq_true] at s
      have p := prodNz_sound h hy (const_ne G s.1)
      have e1 : ev ρ e * ev ρ cof - ev ρ y = 0 := isZero_sound G h s.2
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      intro e0
      rw [e0] at e1
      exact p (by simpa using e1)
    · cases z
  | zero e c is hh =>
    simp only [step] at z
    split at z
    · rename_i y hy
      obtain ⟨s, rfl⟩ := cond_some z
      rw [Bool.and_eq_true] at s
      have p := prodNz_sound h hy (const_ne G s.1)
      have e1 : ev ρ e * ev ρ y = 0 := isZero_sound G h s.2
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      exact (mul_eq_zero.1 e1).resolve_right p
    · cases z
  | eqn i =>
    simp only [step] at z
    split at z
    · rename_i l f x n h1
      cases z
      have o1 : Over _ _ _ _ := h.get h1
      intro q hq
      obtain rfl := List.mem_singleton.1 hq
      simp only [Fact.Holds, ev, cube, G.ha, G.hb]; push_cast; linear_combination o1.eqn
    · cases z
  | pnz l p =>
    simp only [step] at z
    obtain ⟨s, rfl⟩ := cond_some z
    intro q hq
    obtain rfl := List.mem_singleton.1 hq
    exact pointNz_sound G h s

theorem run_sound (G : Good cx ρ a b) : ∀ {cs fs len r}, All ρ P fs → run cx cs fs len = some r → All ρ P r
  | [], _, _, _, h, z => by cases z; exact h
  | c :: cs, fs, len, r, h, z => by
    unfold run at z
    split at z
    · rename_i new hn
      exact run_sound G (fun f hf => (List.mem_append.1 hf).elim (step_sound G h hn f) (h f)) z
    · cases z

section Programs
variable {R : Type*} [CommRing R]

theorem runLines_append (env : List R) (l l' : List Expr) :
    Slp.runLines env (l ++ l') = Slp.runLines (Slp.runLines env l) l' := by
  induction l generalizing env with
  | nil => rfl
  | cons e l ih => exact ih _

theorem runLines_eq (env : List R) (l : List Expr) : ∃ t, Slp.runLines env l = env ++ t ∧ t.length = l.length := by
  induction l generalizing env with
  | nil => exact ⟨[], by simp [Slp.runLines], rfl⟩
  | cons e l ih =>
    obtain ⟨t, h1, h2⟩ := ih (env ++ [e.eval env])
    exact ⟨e.eval env :: t, by simp [Slp.runLines, h1], by simp [h2]⟩

theorem getD_prefix (env t : List R) {i : ℕ} (h : i < env.length) (d : R) : (env ++ t).getD i d = env.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem lines_val {m : ℕ} (hm : (m : R) = 0) (h0 : 0 < m) (l : List Expr) (env : List R)
    (ht : triangular env.length (l.map poly : List (FPoly m)) = true) (j : ℕ) (hj : j < l.length) :
    val (fun i => (Slp.runLines env l).getD i 0) (poly l[j] : FPoly m).t = (Slp.runLines env l).getD (env.length + j) 0 := by
  induction l generalizing env j with
  | nil => cases hj
  | cons e l ih =>
    simp only [List.map_cons, triangular, Bool.and_eq_true] at ht
    cases j with
    | zero =>
      obtain ⟨t, h1, -⟩ := runLines_eq (env ++ [e.eval env]) l
      simp only [Slp.runLines, h1, List.getElem_cons_zero]
      rw [val_congr (ρ' := fun i => env.getD i 0) (k := env.length)
        (fun i hi => by rw [List.append_assoc, getD_prefix _ _ hi]) ht.1, getD_prefix _ _ (by simp)]
      have := ev_hom (hom (fun i => env.getD i 0) hm h0) var e
      simp only [val_var] at this
      simpa [eval_eq_ev, poly] using this
    | succ j =>
      have := ih (env ++ [e.eval env]) (by simpa using ht.2) j (by simpa using hj)
      simpa [Slp.runLines, add_assoc, add_comm 1 j] using this

theorem shift_lines (pre env : List R) (l : List Expr) :
    Slp.runLines (pre ++ env) (l.map (rename fun i => .var (pre.length + i))) = pre ++ Slp.runLines env l := by
  induction l generalizing env with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, Slp.runLines]
    rw [← ih, List.append_assoc]
    congr 3
    simp [eval_eq_ev, ev_rename, ev, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Lines that read the first variables only. -/
theorem run_args (env vals : List R) (vs : List Expr) (t : List R)
    (hv : ∀ u : List R, vs.map (·.eval (env ++ u)) = vals) (l : List Expr) :
    Slp.runLines (env ++ t) (l.map (rename fun i => vs.getD i (.const 0))) = env ++ t ++ l.map (·.eval vals) := by
  induction l generalizing t with
  | nil => simp [Slp.runLines]
  | cons e l ih =>
    simp only [List.map_cons, Slp.runLines]
    rw [List.append_assoc, ih]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    congr 3
    rw [eval_eq_ev, ev_rename, eval_eq_ev, ← hv t]
    congr 1; funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases vs[i]? <;> simp [ev, eval_eq_ev]

theorem flatApps_sound (x : List R) : ∀ (as : List (Slp × List Expr)) (vs : List Expr) (len : ℕ) (ls : List Expr)
    (vals : List R) {r}, flatApps as vs len ls = some r → (Slp.runLines x ls).length = len →
    (∀ u, vs.map (·.eval (Slp.runLines x ls ++ u)) = vals) →
    (Slp.runLines x r.2.2).length = r.2.1 ∧ ∀ u, r.1.map (·.eval (Slp.runLines x r.2.2 ++ u)) = Chain.run vals as
  | [], _, _, _, _, _, h, h1, h2 => by cases h; exact ⟨h1, h2⟩
  | (f, as) :: rest, vs, len, ls, vals, r, h, h1, h2 => by
    unfold flatApps at h
    cases ho : f.outs.all (fun o => Nat.blt o (as.length + f.lines.length)) <;> simp only [ho, cond] at h
    · cases h
    have e : Slp.runLines x (ls ++ (as.map (rename fun i => vs.getD i (.const 0)) ++
        f.lines.map (rename fun i => .var (len + i)))) =
        Slp.runLines x ls ++ Slp.runLines (as.map (·.eval vals)) f.lines := by
      have := run_args _ vals vs [] h2 as
      simp only [List.append_nil] at this
      rw [runLines_append, runLines_append, this, ← h1, shift_lines]
    obtain ⟨t, ht, hl⟩ := runLines_eq (as.map (·.eval vals)) f.lines
    have hlen : (Slp.runLines (as.map (·.eval vals)) f.lines).length = as.length + f.lines.length := by
      simp [ht, hl]
    refine flatApps_sound x rest _ _ _ _ h (by rw [e, List.length_append, h1, hlen]) fun u => ?_
    rw [e, List.map_append, List.append_assoc, h2, Slp.eval, List.map_map]
    congr 1
    refine List.map_congr_left fun o hoo => ?_
    have : o < as.length + f.lines.length := by simpa [Nat.blt_eq] using List.all_eq_true.1 ho o hoo
    simp only [Function.comp, Expr.eval, ← h1, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by omega)]

theorem flat_eval {t : Chain} {s : Slp} (h : flat t = some s) (x : List R) (hx : x.length = t.nIn) :
    s.nIn = t.nIn ∧ s.eval x = t.eval x := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := flatApps_sound x _ _ _ _ x hr hx fun u => by
    apply List.ext_getElem <;> simp [hx, Expr.eval, Slp.runLines]
    intro i hi; simp [List.getElem?_append_left (hx ▸ hi), hx ▸ hi]
  refine ⟨rfl, ?_⟩
  have := run_args _ _ r.1 [] h2 t.outs
  simp only [List.append_nil] at this
  simp only [Slp.eval, Chain.eval, runLines_append, this, ← h1]
  apply List.ext_getElem <;> simp
  intro i hi; simp [hi]
end Programs

theorem Fact.follows_sound {n : ℕ} (ho : Orders (Pt (a : F) (b : F)) n) {c f : Fact} (h : c.follows n f = true)
    (hf : f.Holds ρ P) : c.Holds ρ P := by
  unfold Fact.follows at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
    have := eval_linSame P ho.kill h
    simp only [one_smul] at this
    simpa only [Fact.Holds, this] using hf
  · exact (beq_iff_eq.1 h) ▸ hf

/-- STATUS: if a script of chords and tangents passes the check, the facts that it claims of the results of the
program follow from the facts given of its inputs. -/
theorem check_sound {m n : ℕ} [CharP F m] (h2 : (2 : F) ≠ 0) (ho : Orders (Pt (a : F) (b : F)) n)
    {s ghost more given claims script} (h : check m n a b s ghost more given claims script = true)
    (x : List F) (hx : x.length = s.nIn) (P : List (Pt (a : F) (b : F)))
    (hg : All (fun i => x.getD i 0) P given) :
    ∃ g : List F, All (fun i => (s.eval x ++ g).getD i 0) P claims := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, ht⟩, hout⟩, h⟩ := h
  have hm : (m : F) = 0 := CharP.cast_eq_zero F m
  set env := Slp.runLines x (s.lines ++ ghost) with henv
  set ρ : ℕ → F := fun i => env.getD i 0 with hρ
  have G : Good ⟨n, a, b, vars m 0 s.nIn ++ (s.lines ++ ghost).map poly⟩ ρ a b := by
    refine ⟨inferInstance, h0, h2, fun v => ?_, rfl, rfl, ho⟩
    simp only [List.getD_eq_getElem?_getD]
    by_cases h1 : v < s.nIn
    · rw [List.getElem?_append_left (by rwa [length_vars]), List.getElem?_eq_getElem (by rwa [length_vars]),
        getElem_vars, zero_add, Option.getD_some, val_var]
    · rw [List.getElem?_append_right (by rw [length_vars]; omega), length_vars]
      by_cases h3 : v - s.nIn < (s.lines ++ ghost).length
      · have := lines_val hm h0 _ x (hx ▸ ht) _ h3
        rw [List.getElem?_eq_getElem (by simpa using h3), Option.getD_some, List.getElem_map, this, hx]
        simp only [hρ]; congr 1; omega
      · rw [List.getElem?_eq_none (by simpa using h3), Option.getD_none, val_var]
  split at h
  · rename_i fs hr
    have A := run_sound (P := P) G (fun f hf => by
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hf
      rw [Fact.holds_rename]
      convert hg f (List.mem_reverse.1 hf') using 2 with i
      obtain ⟨t, e, -⟩ := runLines_eq x (s.lines ++ ghost)
      cases hb : Nat.blt i s.nIn
      · have : ¬ i < s.nIn := by simpa [← Nat.blt_eq] using hb
        simp [ev, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show x.length ≤ i by omega)]
      · simp only [cond, ev, hρ, henv, e]
        exact getD_prefix _ _ (by simpa [hx, Nat.blt_eq] using hb) _) hr
    refine ⟨more.map ρ, fun c hc => ?_⟩
    obtain ⟨f, hf, hcf⟩ := List.any_eq_true.1 (List.all_eq_true.1 h c hc)
    have := Fact.follows_sound ho hcf (A f hf)
    rw [Fact.holds_rename] at this
    convert this using 2 with i
    have e : s.eval x = s.outs.map ρ := by
      refine List.map_congr_left fun o hoo => ?_
      obtain ⟨t, e, -⟩ := runLines_eq (Slp.runLines x s.lines) ghost
      obtain ⟨t', e', l'⟩ := runLines_eq x s.lines
      simp only [hρ, henv, runLines_append, e, Int.cast_zero]
      exact (getD_prefix _ _ (by rw [e']; simpa [hx, l'] using hout o hoo) _).symm
    rw [e, ← List.map_append, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (s.outs ++ more)[i]? <;> simp [ev]
  · cases h

theorem checkChain_sound {m n : ℕ} [CharP F m] (h2 : (2 : F) ≠ 0) (ho : Orders (Pt (a : F) (b : F)) n)
    {t ghost more given claims script} (h : checkChain m n a b t ghost more given claims script = true)
    (x : List F) (hx : x.length = t.nIn) (P : List (Pt (a : F) (b : F)))
    (hg : All (fun i => x.getD i 0) P given) :
    ∃ g : List F, All (fun i => (t.eval x ++ g).getD i 0) P claims := by
  unfold checkChain at h
  split at h
  · rename_i s hs
    obtain ⟨e1, e2⟩ := flat_eval hs x hx
    exact e2 ▸ check_sound h2 ho h x (hx.trans e1.symm) P hg
  · cases h

section Schedules
variable {A : Type*} [AddCommGroup A]

theorem eval_linExpand (P env : List A) (regs : List Lin) (h : regs.map (·.eval P) = env) (l acc : Lin) :
    (linExpand regs l acc).eval P = acc.eval P + l.eval env := by
  induction l generalizing acc with
  | nil => simp [linExpand, Lin.eval]
  | cons t r ih =>
    obtain ⟨c, i⟩ := t
    have : (regs.getD i []).eval P = env.getD i 0 := by
      rw [← h]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases regs[i]? <;> rfl
    simp only [linExpand, ih, eval_linAdd, Lin.eval, this, add_assoc]

theorem run_prefix (T : ℕ → ℕ → A) (x : ℕ) (ss : List Step) (env : List A) : ∃ l, Sched.run T x env ss = env ++ l := by
  induction ss generalizing env with
  | nil => exact ⟨[], by simp [Sched.run]⟩
  | cons s ss ih =>
    obtain ⟨l, h⟩ := ih (env ++ [s.eval T x env])
    exact ⟨s.eval T x env :: l, by simp [Sched.run, h]⟩

theorem schedLins_sound (T : ℕ → ℕ → A) (x : ℕ) (P : List A) : ∀ (ss : List Step) (env : List A) (regs nz : List Lin),
    P = Sched.run T x env ss → regs.map (·.eval P) = env →
    (schedLins ss regs nz).1.map (·.eval P) = P ∧
      (Sched.Safe T x env ss → (∀ l ∈ nz, l.eval P ≠ 0) → ∀ l ∈ (schedLins ss regs nz).2, l.eval P ≠ 0)
  | [], env, regs, nz, h1, h2 => ⟨h2.trans h1.symm, fun _ h => h⟩
  | s :: ss, env, regs, nz, h1, h2 => by
    unfold schedLins
    generalize hv : stepLin regs s = v
    have e : Lin.eval P v = s.eval T x env := by
      obtain ⟨l, hl⟩ := run_prefix T x ss (env ++ [s.eval T x env])
      have hlen : regs.length = env.length := by rw [← h2, List.length_map]
      subst hv
      cases s with
      | look tab top low => simp [stepLin, Lin.eval, h1, Sched.run, hl, hlen]
      | _ => simp only [stepLin, eval_linExpand P env regs h2, Lin.eval, zero_add, Step.eval]
    obtain ⟨r1, r2⟩ := schedLins_sound T x P ss (env ++ [s.eval T x env]) (regs ++ [v])
      ((bif s.mayVanish then [] else [v]) ++ s.forbid.map (linExpand regs · []) ++ nz) h1 (by simp [h2, e])
    refine ⟨r1, fun hs hn => r2 hs.2 fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · rcases List.mem_append.1 hl with hl | hl
      · cases hb : s.mayVanish <;> rw [hb] at hl
        · rw [List.mem_singleton.1 hl, e]; exact hs.1.2 hb
        · cases hl
      · obtain ⟨l', h', rfl⟩ := List.mem_map.1 hl
        rw [eval_linExpand P env regs h2, Lin.eval, zero_add]
        exact hs.1.1 l' h'
    · exact hn l hl

theorem schedReg_eval (S : Schedule) (T : ℕ → ℕ → A) (x i : ℕ) :
    (schedReg S i).eval (Sched.run T x [] S.steps) = (Sched.run T x [] S.steps).getD i 0 := by
  have := (schedLins_sound T x _ S.steps [] [] [] rfl rfl).1
  conv_rhs => rw [← this]
  simp only [schedReg, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (schedLins S.steps [] []).1[i]? <;> rfl
end Schedules

theorem schedNz_holds {S : Schedule} {T : ℕ → ℕ → Pt (a : F) (b : F)} {x : ℕ} (h : S.Safe T x) (ρ : ℕ → F) :
    All ρ (Sched.run T x [] S.steps) (schedNz S) := fun f hf => by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
  exact (schedLins_sound T x _ S.steps [] [] [] rfl rfl).2 h (by simp) l hl

theorem index_lt (x : ℕ) (s : Bool) (l : List Sel) : index x s l < 2 ^ l.length := by
  induction l with
  | nil => simp [index]
  | cons b l ih => simp only [index, List.length_cons, pow_succ]; split <;> omega

theorem lookFacts_aux {T : ℕ → ℕ → Pt (a : F) (b : F)} {Tx Ty : ℕ → ℕ → F} {x : ℕ} {f : Expr} (rest : List F) :
    ∀ (ss : List Step) (env : List _) (pre : List F), P = Sched.run T x env ss →
      ρ = (fun i => (pre ++ picks Tx Ty x ss ++ rest).getD i 0) →
      (∀ tab top low, Step.look tab top low ∈ ss → ∀ i < 2 ^ low.length,
        Over (T tab i) (ev ρ f) (Tx tab i) (2 * Ty tab i)) →
      All ρ P (lookFacts f ss env.length pre.length)
  | [], _, _, _, _, _ => fun _ h => nomatch h
  | s :: ss, env, pre, h1, h2, h3 => by
    have ih := lookFacts_aux (T := T) (Tx := Tx) (Ty := Ty) (x := x) (f := f) rest ss (env ++ [s.eval T x env])
    simp only [List.length_append, List.length_singleton] at ih
    cases s with
    | look tab top low =>
      obtain ⟨l, hl⟩ := run_prefix T x ss (env ++ [(Step.look tab top low).eval T x env])
      have o := h3 tab top low List.mem_cons_self _ (index_lt x (top.eval x) low)
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · have e1 : P.getD env.length 0 = (Step.look tab top low).eval T x env := by simp [h1, Sched.run, hl]
        have e2 : ρ pre.length = Tx tab (index x (top.eval x) low) := by simp [h2, picks]
        have e3 : ρ (pre.length + 1) = if top.eval x then Ty tab (index x (top.eval x) low)
            else -Ty tab (index x (top.eval x) low) := by simp [h2, picks]
        simp only [Fact.Holds, Lin.eval, ev, e1, e2, e3, one_smul, add_zero, Step.eval]
        revert o; cases top.eval x <;> intro o
        rotate_left
        · exact o.congr (by simp) rfl rfl (by simp)
        · exact o.neg.congr (by simp) rfl rfl (by simp)
      · have := ih (pre ++ [_, _]) h1 (by rw [h2]; simp only [picks, List.append_assoc]; rfl)
          fun t u v hm => h3 t u v (List.mem_cons_of_mem _ hm)
        rw [List.length_append] at this
        exact this g hg
    | _ => exact ih pre h1 h2 fun t u v hm => h3 t u v (List.mem_cons_of_mem _ hm)

/-- The facts about the picked coordinates hold if the tables of coordinates stand for the tables of points. -/
theorem lookFacts_hold {S : Schedule} {T : ℕ → ℕ → Pt (a : F) (b : F)} {Tx Ty : ℕ → ℕ → F} {x : ℕ} {f : Expr}
    (rest : List F)
    (h : ∀ tab top low, Step.look tab top low ∈ S.steps → ∀ i < 2 ^ low.length,
      Over (T tab i) (ev (fun i => (picks Tx Ty x S.steps ++ rest).getD i 0) f) (Tx tab i) (2 * Ty tab i)) :
    All (fun i => (picks Tx Ty x S.steps ++ rest).getD i 0) (Sched.run T x [] S.steps) (lookFacts f S.steps 0 0) :=
  lookFacts_aux rest S.steps [] [] rfl rfl h

theorem All.append {l l' : List Fact} (h : All ρ P l) (h' : All ρ P l') : All ρ P (l ++ l') :=
  fun f hf => (List.mem_append.1 hf).elim (h f) (h' f)

end NistP.OverScript
