import Ml87.Glaze.Moulin.Proof.Engine.FactsCell
import Ml87.Glaze.Moulin.Proof.Engine.FactsMapsQuad
import Ml87.Glaze.Moulin.Proof.Engine.FormAlgRing
-- A copy of `Moulin.Proof.Engine.FormAlgMid`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {D : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O}
attribute [local irreducible] cen pos upload co poly onCo strand uncell cell near

theorem nth_sub {α : Type} [AddGroup α] {n : ℕ} (v w : Fin n → α) (i : ℕ) : nth (v - w) i = nth v i - nth w i := by
  unfold nth; split_ifs <;> simp
theorem nth_mul {n : ℕ} (u : O) (v : Fin n → O) (i : ℕ) : nth (u • v) i = u * nth v i := by
  unfold nth; split_ifs <;> simp
theorem own_low (x : FirstDraws G) (r : Fin 1) : nth (own x) r = x.w .sk * x.w .sk := by
  obtain rfl : r = 0 := Subsingleton.elim _ _
  rw [nth_lt _ (by norm_num : (0 : Fin 1).val < 2), own, if_pos (by norm_num)]
theorem own_high (x : FirstDraws G) (r : Fin 1) : nth (own x) (1 + r) = x.e1 r * x.w .sk + x.e0 r * x.w .uk := by
  obtain rfl : r = 0 := Subsingleton.elim _ _
  rw [nth_lt _ (by norm_num : 1 + (0 : Fin 1).val < 2), own, if_neg (by norm_num)]
theorem cross_low (R : Slot G → O) (b : Fin 4 → O) (r : Fin 1) : nth (cross R b) r = b 0 * R .sk + R .sk * b 0 := by
  obtain rfl : r = 0 := Subsingleton.elim _ _
  rw [nth_lt _ (by norm_num : (0 : Fin 1).val < 2), cross, if_pos (by norm_num)]
theorem cross_high (R : Slot G → O) (b : Fin 4 → O) (r : Fin 1) : nth (cross R b) (1 + r) =
    nth b (3 + r) * R .sk + R (.e1 r) * b 0 + nth b (2 + r) * R .uk + R (.e0 r) * b 1 := by
  obtain rfl : r = 0 := Subsingleton.elim _ _
  rw [nth_lt _ (by norm_num : 1 + (0 : Fin 1).val < 2), cross, if_neg (by norm_num)]
theorem ko_cong (h : Read D j a m R) (g : Fin 2 → O) (r : Fin 1) :
    Cong QK (koOwn D (a.sec j) g r) (ko D R (cross R a.b + g) r) := by
  have e : koOwn D (a.sec j) g r = D.V (.kb r) * a.b 0 + D.V (.ka r) * a.b 1 + Γ • (nth g r - a.b 0 * (a.b 0)) +
      (nth g (1 + r) - (nth a.b (3 + r) * a.b 0 + nth a.b (2 + r) * a.b 1)) := by
    simp only [koOwn, Scene.plain, keyed, withLk, nth_sub, own_low, own_high]; rfl
  have ha := h.ka r; have hb := h.kb r
  rw [cong_iff_red, e]
  simp only [ko, yr, nth_add, cross_low, cross_high, map_add, map_sub, map_mul, red_smul] at ha hb ⊢
  linear_combination (red QK (a.b 0) + red QK (R .sk)) * hb + (red QK (a.b 1) + red QK (R .uk)) * ha

theorem pair_cts (hL : D.L.Fits D.t) {p : Fin 192} (hp : p ∈ D.pairs) : (D.pair p).1 ∈ D.cts ∧ (D.pair p).2 ∈ D.cts := by
  have hp' : p.val < D.L.pairs.length := (mem_filter.1 hp).2
  have hm : D.pair p ∈ D.L.pairs := by
    rw [Scene.pair, List.getD_eq_getElem _ _ hp']; exact List.getElem_mem _
  obtain ⟨h1, h2⟩ := hL.pairs.2.2 _ hm
  exact ⟨mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt h1 h2⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
def total (D : Scene G) (x : FirstDraws G) (R : Slot G → O) : Fin 176 → O := D.phase x + ph R
theorem cr_phase (D : Scene G) (R : Slot G → O) (a : Draws G) :
    cr D R a.n - cr D R (res D (a.sec j)) = cr D R (D.phase (a.sec j)) := funext fun p => by
  have e (k : Fin 176) : D.phase (a.sec j) k = a.n k - res D (a.sec j) k := rfl
  simp only [cr, Pi.sub_apply, Scene.dot, e]
  split_ifs <;> ring
theorem dot_total (D : Scene G) (x : FirstDraws G) (R : Slot G → O) {p : Fin 192} (hp : p ∈ D.pairs) :
    D.dot p (total D x R) (total D x R) = ow D x p + wp D R p + cr D R (D.phase x) p := by
  simp only [total, ow, wp, cr, if_pos hp, Scene.dot, Pi.add_apply]; ring
theorem J_own (h : Read D j a m R) (g : Fin 2 → O) {p : Fin 192} (hp : p ∈ D.pairs) :
    red Q (D.J ((a.sec j).w .sk) (fun r => keyed (a.sec j) g (.lk r)) p) =
      red Q (ow D (a.sec j) p + wp D R p + cr D R (D.phase (a.sec j)) p + big D R (cross R a.b + g) p) := by
  have h1 := J_ph D p (a.b 0 + R .sk) (ph := total D (a.sec j) R) fun k hk => cong_iff_red.2 (h.ph (by
    rcases hk with rfl | rfl
    exacts [(pair_cts h.fits hp).1, (pair_cts h.fits hp).2]))
  have h2 := J_add D p (a.b 0 + R .sk) (-R .sk) (fun _ => -((a.b 0 + R .sk) * (a.b 0 + R .sk)))
    (yr R (cross R a.b + g))
  have h3 : ((fun _ : Fin 1 => -((a.b 0 + R .sk) * (a.b 0 + R .sk))) + yr R (cross R a.b + g)) =
      fun r => keyed (a.sec j) g (.lk r) := funext fun r => by
    have e : (a.sec j).w .sk = a.b 0 := rfl
    simp only [Pi.add_apply, yr, keyed, withLk, nth_add, nth_sub, own_low, cross_low, e]; ring
  rw [h3, add_neg_cancel_right] at h2
  rw [cong_iff_red, dot_total D _ R hp] at h1
  rw [show (a.sec j).w .sk = a.b 0 from rfl, h2]
  simp only [big, map_add, map_sub] at h1 ⊢
  linear_combination -h1
theorem values_pair (D : Scene G) (x : FirstDraws G) (R : Slot G → O) (p : Fin 192) (c : Cell) :
    D.values (shares D x) R (.inr (p, c)) = cell (D.dot p (total D x R) (total D x R)) c := by
  have h (k : Fin 176) : cell (total D x R k) c = shares D x (.inl (k, c)) + cell (R (.ph k)) c := by
    rw [total, Pi.add_apply, cell_add, shares, Sum.elim_inl, ph]
  rw [Scene.dot, cell_mul, h, h, Scene.values, Sum.elim_inr]
theorem cell_mixed (D : Scene G) (val : Var → Fq) (u : Fin 192 → Cell → Fq) (p : Fin 192) (c : Cell) :
    cell (mixed D val (fun p c => u p c + val (.inr (p, c))) p) c = val (.inr (p, c)) + cell (hm D u p) c := by
  simp only [mixed, hm, cell_uncell]
  split_ifs <;> ring
theorem third_congr {y y' : Fin 192 → O} (h : ∀ p ∈ D.pairs, Cong Q (y p) (y' p)) : D.third j y = D.third j y' := by
  have key (f : ℤ → ℤ) {z z' : O} (hz : Cong Q z z') :
      onCo (fun c => f (c * invQ q % Q)) z = onCo (fun c => f (c * invQ q % Q)) z' := ext_co fun i hi => by
    rw [co_onCo, co_onCo, if_pos hi, if_pos hi]
    exact congrArg f (((cong_iff _ _ _).1 hz i).mul_right (invQ q))
  funext p
  unfold Scene.third
  by_cases hp : p ∈ D.pairs
  · rw [if_pos hp, if_pos hp]
    exact key (fun c => rnd (_ * c) Q % _) ((h p hp).add (Cong.refl Q _))
  · rw [if_neg hp, if_neg hp]
theorem third_form (h : Read D j a m R) (g : Fin 2 → O) (u : Fin 192 → Cell → Fq) (pm : Fin 192 → O) :
    let x := a.sec j; let val := D.values (shares D x) R
    D.third j (fun p => D.J (x.w .sk) (fun r => keyed x g (.lk r)) p - ow D x p + near (pm p) (ow D x p + hm D u p)) =
      D.third j fun p => big D R (cross R a.b + g) p + wp D R p + near ((cr D R a.n + pm - cr D R (res D x)) p)
        (mixed D val (fun p c => u p c + val (.inr (p, c))) p - wp D R p) := by
  intro x val
  refine third_congr fun p hp => ?_
  have h1 : (cr D R a.n + pm - cr D R (res D x)) p = pm p + cr D R (D.phase x) p := by
    rw [← cr_phase D R a]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h2 : Cong q (mixed D val (fun p c => u p c + val (.inr (p, c))) p - wp D R p)
      (ow D x p + hm D u p + cr D R (D.phase x) p) := cell_inj.1 fun c => by
    rw [cell_sub, cell_mixed, show val (.inr (p, c)) = _ from values_pair D x R p c, dot_total D x R hp]
    simp only [cell_add]; ring
  rw [h1, near_congr _ h2, near_add, cong_iff_red]
  have h3 := J_own h g hp
  simp only [map_add, map_sub] at h3 ⊢
  linear_combination h3
theorem held_form (D : Scene G) (val : Var → Fq) (u : Fin 192 → Cell → Fq) (z : Fin 192 × Cell) :
    val (.inr z) - cell (mixed D val (fun p c => u p c + val (.inr (p, c))) z.1) z.2 = -cell (hm D u z.1) z.2 := by
  rw [cell_mixed]; ring

theorem proj_congr (D : Scene G) {v v' : Slot G → O} (i : Fin 3) (h : ∀ s, D.Has i s → v s = v' s) :
    D.proj v i = D.proj v' i := funext fun _ => sum_congr rfl fun s hs => by rw [h s (mem_filter.1 hs).2]
theorem proj_sub (D : Scene G) (v v' : Slot G → O) (i : Fin 3) : D.proj (v - v') i = D.proj v i - D.proj v' i :=
  funext fun _ => by simp only [Scene.proj, Pi.sub_apply, co_sub, mul_sub, sum_sub_distrib]
theorem proj_form (D : Scene G) (a : Draws G) (ym : Fin 3 → Fin 256 → ℤ) : ym + D.proj (view D (a.sec j)) =
    ![D.proj (slot j a.n 0 0) 0 + ym 0 - D.proj (slot j (res D (a.sec j)) 0 0) 0, D.proj (slot j 0 a.b 0) 1 + ym 1,
      D.proj (slot j 0 0 a.c) 2 + ym 2] := by
  have h0 : D.proj (view D (a.sec j)) 0 = D.proj (slot j a.n 0 0) 0 - D.proj (slot j (res D (a.sec j)) 0 0) 0 := by
    rw [← proj_sub]
    exact proj_congr D 0 fun s hs => by cases s <;> first | rfl | exact absurd hs (by simp [Scene.Has])
  have h1 : D.proj (view D (a.sec j)) 1 = D.proj (slot j 0 a.b 0) 1 :=
    proj_congr D 1 fun s hs => by cases s <;> first | (exfalso; simp [Scene.Has] at hs; done) | rfl
  have h2 : D.proj (view D (a.sec j)) 2 = D.proj (slot j 0 0 a.c) 2 :=
    proj_congr D 2 fun s hs => by cases s <;> first | (exfalso; simp [Scene.Has] at hs; done) | rfl
  funext i
  match i with
  | 0 => show ym 0 + _ = _ + ym 0 - _; rw [h0]; abel
  | 1 => show ym 1 + _ = _ + ym 1; rw [h1]; abel
  | 2 => show ym 2 + _ = _ + ym 2; rw [h2]; abel
end Moulin.Engine.Hiding
