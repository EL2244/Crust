import MoulinTracked.Proof.Lines35.LibNamesTrC
import MoulinTracked.Proof.Lines35.SignPoly

open Finset Polynomial
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

def Step (G : PLines ι Pt XS) : Bool → ι × Fin XS → ι × Fin XS → Prop
  | true, e, e' => e'.1 = e.1 ∧ e'.2 ≠ e.2
  | false, e, e' => e'.1 ≠ e.1 ∧ e'.2 = e.2 ∧ G.pt e'.1 e'.2 = G.pt e.1 e.2

noncomputable def St (G : PLines ι Pt XS) (b : Bool) (e e' : ι × Fin XS) : ℝ := if Step G b e e' then 1 else 0

def fl : Bool → ℕ → Bool
  | b, 0 => b
  | b, n + 1 => fl (!b) n

noncomputable def Wm (G : PLines ι Pt XS) (c : ι × Fin XS → ℕ) :
    List (ι × Fin XS → ℝ) → Bool → ι × Fin XS → (ι × Fin XS → ℕ → ℝ) → ℝ
  | [], _, e, Φ => Φ e 0
  | w :: ws, b, e, Φ => ∑ e', St G b e e' * (w e' * Wm G c ws (!b) e' fun e'' u => Φ e'' (u + c e'))

noncomputable def Cl (G : PLines ι Pt XS) (c : ι × Fin XS → ℕ) (ws : List (ι × Fin XS → ℝ)) (b : Bool)
    (e r : ι × Fin XS) (g : ℕ → ℝ) : ℝ := Wm G c ws b e fun e' u => St G (fl b ws.length) e' r * g u

variable {G : PLines ι Pt XS} {c : ι × Fin XS → ℕ} {D : ℕ}

def Pos (ws : List (ι × Fin XS → ℝ)) : Prop := ∀ w ∈ ws, ∀ e, 0 ≤ w e

lemma Pos.tail {w : ι × Fin XS → ℝ} {ws} (h : Pos (w :: ws)) : Pos ws := fun v hv => h v (List.mem_cons_of_mem _ hv)
lemma Pos.head {w : ι × Fin XS → ℝ} {ws} (h : Pos (w :: ws)) (e) : 0 ≤ w e := h w List.mem_cons_self e
lemma pos_rep {w : ι × Fin XS → ℝ} (h : ∀ e, 0 ≤ w e) (n : ℕ) : Pos (List.replicate n w) :=
  fun _ hv => List.eq_of_mem_replicate hv ▸ h
lemma Pos.append {ws ws' : List (ι × Fin XS → ℝ)} (h : Pos ws) (h' : Pos ws') : Pos (ws ++ ws') :=
  fun v hv => (List.mem_append.1 hv).elim (h v) (h' v)

lemma St_nn (b e e') : 0 ≤ St G b e e' := by unfold St; split_ifs <;> norm_num
lemma St_le (b e e') : St G b e e' ≤ 1 := by unfold St; split_ifs <;> norm_num

lemma fl_add (b : Bool) (n k : ℕ) : fl b (n + k) = fl (fl b n) k := by
  induction n generalizing b with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.add_right_comm]; exact ih _

lemma Wm_mono : ∀ {ws} (_ : Pos ws) (b e) {Φ Ψ : ι × Fin XS → ℕ → ℝ}, (∀ e u, Φ e u ≤ Ψ e u) →
    Wm G c ws b e Φ ≤ Wm G c ws b e Ψ
  | [], _, _, e, _, _, h => h e 0
  | _ :: _, hp, b, e, _, _, h => sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Wm_mono hp.tail _ e' fun _ _ => h _ _) (hp.head e')) (St_nn b e e')

lemma Wm_sum {κ : Type} (s : Finset κ) (a : κ → ℝ) : ∀ (ws b e) (Φ : κ → ι × Fin XS → ℕ → ℝ),
    Wm G c ws b e (fun e u => ∑ k ∈ s, a k * Φ k e u) = ∑ k ∈ s, a k * Wm G c ws b e (Φ k)
  | [], _, _, _ => rfl
  | w :: ws, b, e, Φ => by
    simp only [Wm, Wm_sum s a ws, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun e' _ => by ring

lemma Wm_nn {ws} (hp : Pos ws) (b e) {Φ : ι × Fin XS → ℕ → ℝ} (h : ∀ e u, 0 ≤ Φ e u) : 0 ≤ Wm G c ws b e Φ := by
  have := Wm_sum (G := G) (c := c) (∅ : Finset Unit) (fun _ => 0) ws b e fun _ => Φ
  exact (this.symm.le.trans' (by simp)).trans (Wm_mono hp b e fun e u => by simpa using h e u)

lemma Wm_append (ws' : List (ι × Fin XS → ℝ)) : ∀ (ws b e) (Φ : ι × Fin XS → ℕ → ℝ), Wm G c (ws ++ ws') b e Φ =
    Wm G c ws b e fun e' u => Wm G c ws' (fl b ws.length) e' fun e'' v => Φ e'' (v + u)
  | [], _, _, _ => rfl
  | w :: ws, b, e, Φ => by
    simp only [List.cons_append, Wm, Wm_append ws' ws, add_assoc, List.length_cons, fl]

lemma Cl_nn {ws} (hp : Pos ws) (b e r) {g : ℕ → ℝ} (h : ∀ u, 0 ≤ g u) : 0 ≤ Cl G c ws b e r g :=
  Wm_nn hp b e fun _ u => mul_nonneg (St_nn _ _ _) (h u)

lemma Cl_cons (w ws b e r g) : Cl G c (w :: ws) b e r g =
    ∑ e', St G b e e' * (w e' * Cl G c ws (!b) e' r fun u => g (u + c e')) := rfl

lemma Cl_append (ws ws' b e r g) : Cl G c (ws ++ ws') b e r g =
    Wm G c ws b e fun e' u => Cl G c ws' (fl b ws.length) e' r fun v => g (v + u) := by
  rw [Cl, Wm_append, List.length_append, fl_add]; rfl

lemma Cl_cut (ws w ws' b e r g) : Cl G c (ws ++ w :: ws') b e r g = ∑ a, w a *
    Cl G c ws b e a fun u => Cl G c ws' (fl b (ws.length + 1)) a r fun v => g (v + c a + u) := by
  rw [Cl_append]
  simp only [Cl_cons]
  unfold Cl
  rw [← Wm_sum, fl_add]
  congr 1
  funext e' u
  exact sum_congr rfl fun a _ => by simp only [fl]; ring

lemma Cl_split (ws w w' ws' b e r g) : Cl G c (ws ++ (w + w') :: ws') b e r g =
    Cl G c (ws ++ w :: ws') b e r g + Cl G c (ws ++ w' :: ws') b e r g := by
  simp only [Cl_cut, Pi.add_apply, add_mul, sum_add_distrib]

def Reach (G : PLines ι Pt XS) : ℕ → Bool → ι × Fin XS → ι × Fin XS → Prop
  | 0, b, e, r => Step G b e r
  | n + 1, b, e, r => ∃ e', Step G b e e' ∧ Reach G n (!b) e' r

lemma reach_of_ne : ∀ {ws b e r g}, Cl G c ws b e r g ≠ 0 → Reach G ws.length b e r
  | [], b, e, r, g, h => by_contra fun h' => h (by show St G b e r * _ = 0; rw [St, if_neg (show ¬ Step G b e r from h'), zero_mul])
  | w :: ws, b, e, r, g, h => by
    obtain ⟨e', -, h'⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨e', by_contra fun h0 => h' (by rw [St, if_neg h0, zero_mul]),
      reach_of_ne (right_ne_zero_of_mul (right_ne_zero_of_mul h'))⟩

lemma uniq (hG : Geo8 G D) {n : ℕ} (hn : n ≤ 2) {b e r e1 e2} (h1 : Step G b e e1) (r1 : Reach G n (!b) e1 r)
    (h2 : Step G b e e2) (r2 : Reach G n (!b) e2 r) : e1 = e2 := by
  obtain ⟨a, x⟩ := e; obtain ⟨a1, x1⟩ := e1; obtain ⟨a2, x2⟩ := e2; obtain ⟨s, z⟩ := r
  interval_cases n <;> cases b <;> simp only [Reach, Step, Bool.not_true, Bool.not_false, Prod.exists] at h1 h2 r1 r2
  · exact Prod.ext (r1.1.symm.trans r2.1) (h1.2.1.trans h2.2.1.symm)
  · exact Prod.ext (h1.1.trans h2.1.symm) (r1.2.1.symm.trans r2.2.1)
  · obtain ⟨_, _, ⟨rfl, n1⟩, -, rfl, p1⟩ := r1; obtain ⟨_, _, ⟨rfl, -⟩, -, rfl, p2⟩ := r2
    obtain ⟨-, rfl, q1⟩ := h1; obtain ⟨-, rfl, q2⟩ := h2
    exact Prod.ext (hG.once _ _ _ _ n1 (p1.symm.trans p2) (q1.trans q2.symm)) rfl
  · obtain ⟨_, _, ⟨n1, rfl, p1⟩, rfl, -⟩ := r1; obtain ⟨_, _, ⟨-, rfl, p2⟩, rfl, -⟩ := r2
    obtain ⟨rfl, -⟩ := h1; obtain ⟨rfl, -⟩ := h2
    exact Prod.ext rfl (by_contra fun h => n1 (hG.once _ _ _ _ h p1 p2))
  · obtain ⟨_, y1, ⟨rfl, n1⟩, _, _, ⟨m1, rfl, p1⟩, rfl, -⟩ := r1
    obtain ⟨_, y2, ⟨rfl, n2⟩, _, _, ⟨m2, rfl, p2⟩, rfl, -⟩ := r2
    obtain ⟨-, rfl, q1⟩ := h1; obtain ⟨-, rfl, q2⟩ := h2
    exact Prod.ext (by_contra fun h => n2 (hG.tri _ _ _ _ _ _ h (Ne.symm m2) (Ne.symm m1) (q1.trans q2.symm) p2.symm p1).symm) rfl
  · obtain ⟨_, _, ⟨m1, rfl, p1⟩, b1, _, ⟨rfl, n1⟩, -, rfl, q1⟩ := r1
    obtain ⟨_, _, ⟨m2, rfl, p2⟩, b2, _, ⟨rfl, -⟩, -, rfl, q2⟩ := r2
    obtain ⟨rfl, -⟩ := h1; obtain ⟨rfl, -⟩ := h2
    refine Prod.ext rfl (by_contra fun h => ?_)
    by_cases e : b1 = b2
    · subst e; exact m1 (hG.once _ _ _ _ h p1 p2)
    · exact n1 (hG.tri _ _ _ _ _ _ (Ne.symm m1) e (Ne.symm m2) p1.symm (q1.symm.trans q2) p2).symm

lemma not_reach3 (hG : Geo8 G D) (e) : ¬ Reach G 3 true e e := by
  obtain ⟨a, x⟩ := e
  simp only [Reach, Step, Bool.not_true, Bool.not_false, Prod.exists]
  rintro ⟨_, y, ⟨rfl, n1⟩, b, _, ⟨m1, rfl, p1⟩, _, _, ⟨rfl, -⟩, -, rfl, p2⟩
  exact m1 (hG.once _ _ _ _ n1 p1 p2.symm)

lemma not_reach5 (hG : Geo8 G D) (e) : ¬ Reach G 5 true e e := by
  obtain ⟨a, x⟩ := e
  simp only [Reach, Step, Bool.not_true, Bool.not_false, Prod.exists]
  rintro ⟨_, y, ⟨rfl, -⟩, b, _, ⟨m1, rfl, p1⟩, _, z, ⟨rfl, n2⟩, d, _, ⟨m2, rfl, p2⟩, _, _, ⟨rfl, -⟩, m3, rfl, p3⟩
  exact n2 (hG.tri _ _ _ _ _ _ (Ne.symm m1) (Ne.symm m2) m3 p1.symm p2.symm p3.symm).symm

def LB (c : ι × Fin XS → ℕ) (w : ι × Fin XS → ℝ) (P : ℕ[X]) : Prop := ∀ e, 0 ≤ w e ∧ w e ≤ P.coeff (c e)

theorem short_le (hG : Geo8 G D) {ws ps} (h : List.Forall₂ (LB c) ws ps) (hn : ws.length ≤ 3) :
    ∀ (b e r) {g : ℕ → ℝ}, (∀ u, 0 ≤ g u) → Cl G c ws b e r g ≤ pr ps.prod g := by
  induction h with
  | nil => intro b e r g hg; rw [List.prod_nil, pr_one]; exact mul_le_of_le_one_left (hg 0) (St_le _ _ _)
  | @cons w P ws ps hw _ ih =>
    intro b e r g hg
    have hn' : ws.length ≤ 2 := by rw [List.length_cons] at hn; omega
    have h0 : ∀ u, 0 ≤ pr ps.prod fun v => g (v + u) := fun u => pr_nonneg _ fun _ => hg _
    rw [Cl_cons, List.prod_cons, pr_mul]
    refine sum_le_of_uniq _ _ (pr_nonneg _ h0) (fun e' _ => ?_) fun e1 _ e2 _ n1 n2 => ?_
    · refine le_trans ?_ (coeff_le_pr P h0 (c e'))
      have h1 := mul_le_mul (hw e').2 (ih (by omega) (!b) e' r fun u => hg (u + c e'))
      by_cases h2 : 0 ≤ Cl G c ws (!b) e' r fun u => g (u + c e')
      · exact (mul_le_of_le_one_left (mul_nonneg (hw e').1 h2) (St_le _ _ _)).trans (h1 h2 (Nat.cast_nonneg _))
      · exact (mul_nonpos_of_nonneg_of_nonpos (St_nn _ _ _) (mul_nonpos_of_nonneg_of_nonpos (hw e').1
          (not_le.1 h2).le)).trans (mul_nonneg (Nat.cast_nonneg _) (h0 _))
    · have s : ∀ {e' x}, St G b e e' * x ≠ 0 → Step G b e e' := fun h => by_contra fun h0 => h (by rw [St, if_neg h0, zero_mul])
      exact uniq hG hn' (s n1) (reach_of_ne (right_ne_zero_of_mul (right_ne_zero_of_mul n1))) (s n2)
        (reach_of_ne (right_ne_zero_of_mul (right_ne_zero_of_mul n2)))

end MoulinTracked.Proof.Lines35.Sign
