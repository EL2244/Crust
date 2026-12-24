import Model.PB.Inv
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

def vadd (a b : Vec) : Vec := ⟨List.zipWith (· + ·) a.p b.p, List.zipWith (· + ·) a.q b.q⟩

namespace Alg
theorem tab_len {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem tab_getD {α : Type} (n : Nat) (g : Nat → α) (z : α) (i : Nat) : (tab n g).getD i z = if i < n then g i else z := by
  by_cases h : i < n <;> simp [tab, h]
theorem tab_congr {α : Type} {n : Nat} {g g' : Nat → α} (h : ∀ i, i < n → g i = g' i) : tab n g = tab n g' :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem map_zip {α β : Type} (l : List α) {c : β → β → β} {f g h : α → β} (e : ∀ x ∈ l, h x = c (f x) (g x)) :
    l.map h = List.zipWith c (l.map f) (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [e a List.mem_cons_self, ih fun x hx => e x (List.mem_cons_of_mem _ hx)]
theorem tab_zip {β : Type} (n : Nat) {c : β → β → β} {f g h : Nat → β} (e : ∀ i, i < n → h i = c (f i) (g i)) :
    tab n h = List.zipWith c (tab n f) (tab n g) := map_zip _ fun i hi => e i (List.mem_range.1 hi)
theorem flat_zip {α β : Type} (l : List α) (n : Nat) {c : β → β → β} {f g h : α → Nat → β}
    (e : ∀ x ∈ l, ∀ i, i < n → h x i = c (f x i) (g x i)) :
    (l.flatMap fun x => tab n (h x)) = List.zipWith c (l.flatMap fun x => tab n (f x)) (l.flatMap fun x => tab n (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [List.zipWith_append (by rw [tab_len, tab_len]), ← tab_zip n (e a List.mem_cons_self),
      ih fun x hx => e x (List.mem_cons_of_mem _ hx)]
theorem flat_congr {α β : Type} {l : List α} {f g : α → List β} (e : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [e a List.mem_cons_self, ih fun x hx => e x (List.mem_cons_of_mem _ hx)]
theorem flat_len {α β : Type} (l : List α) (n : Nat) (f : α → Nat → β) : (l.flatMap fun x => tab n (f x)).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, tab_len, ih, List.length_cons, Nat.mul_succ]; omega
theorem getD_zip {β : Type} (c : β → β → β) (z : β) (hz : c z z = z) {a b : List β} (h : a.length = b.length) (t : Nat) :
    (List.zipWith c a b).getD t z = c (a.getD t z) (b.getD t z) := by
  induction a generalizing b t with
  | nil => cases b with
    | nil => simp [hz]
    | cons _ _ => simp at h
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b => cases t with
      | zero => rfl
      | succ t => simpa using ih (by simpa using h) t

theorem form_len' (E : Env) (o key : Sec) (w : What) (hw : ∀ I j x, w ≠ .key I j x) : (form E o key w).Len w.len := by
  cases w with
  | key I j x => exact absurd rfl (hw I j x)
  | _ => simp only [form, Vec.Len, What.len, tab_len, List.length_append, List.length_map, flat_len, List.length_nil,
      List.length_range, and_self]
theorem lin_ne {w : What} (hw : w.lin) : ∀ I j x, w ≠ .key I j x := fun _ _ _ e => by subst e; cases hw

theorem vec_ext {a b : List FP} {c d : List Fq} (h : a = b) (h' : c = d) : Vec.mk a c = Vec.mk b d := by rw [h, h']
attribute [local irreducible] tab

section Ring
variable {R : Type} [CommRing R]
open Sig Sig.NP
theorem cf_add (a b : NP R) (k : Nat) : (a + b).coeff k = a.coeff k + b.coeff k := rfl
theorem cf_sub (a b : NP R) (k : Nat) : (a - b).coeff k = a.coeff k - b.coeff k := rfl
theorem cf_C (r : R) (a : NP R) (k : Nat) : (C r * a).coeff k = r * a.coeff k := C_mul_f r a k
theorem cf_lc (a b : NP R) (α : R) (k : Nat) : (a + C α * b).coeff k = a.coeff k + b.coeff k * α := by
  rw [cf_add, cf_C]; grind
theorem ofCoeffs_lc (u v : Nat → R) (α : R) : ofCoeffs (fun j => u j + v j * α) = ofCoeffs u + C α * ofCoeffs v :=
  ext_coeff fun j hj => by rw [cf_lc, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj]
theorem ofCoeffs_congr {u v : Nat → R} (h : ∀ j, j < 256 → u j = v j) : ofCoeffs u = ofCoeffs v :=
  ext_coeff fun j hj => by rw [coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj, h j hj]
theorem sumTo_lc (n : Nat) (f g : Nat → R) (α : R) : sumTo n (fun i => f i + g i * α) = sumTo n f + sumTo n g * α := by
  rw [sumTo_add, sumTo_mul_right]
theorem mat_lc (n : Nat) (A x y : Nat → NP R) (c : NP R) :
    sumTo n (fun l => A l * (x l + c * y l)) = sumTo n (fun l => A l * x l) + c * sumTo n (fun l => A l * y l) := by
  rw [← sumTo_mul_left, ← sumTo_add]; exact sumTo_congr fun l _ => by grind
theorem conv_lc (n : Nat) (x y st : Nat → NP R) (c : NP R) :
    sumTo n (fun i => (x i + c * y i) * st i) = sumTo n (fun i => x i * st i) + c * sumTo n (fun i => y i * st i) := by
  rw [← sumTo_mul_left, ← sumTo_add]; exact sumTo_congr fun l _ => by grind
theorem ip_lc (c u u' : NP R) (α : R) : ip c (u + C α * u') = ip c u + ip c u' * α := by rw [ip_add, ip_C_mul]; grind
theorem sum127_lc (cc Γ Γ' : NP R) (α : R) : sum127 cc (Γ + C α * Γ') = sum127 cc Γ + sum127 cc Γ' * α := by
  unfold sum127; rw [← sumTo_lc]; exact sumTo_congr fun j _ => by rw [cf_lc]; grind
theorem sum127_congr (cc : NP R) {Γ Γ' : NP R} (h : ∀ j, j < 128 → Γ.coeff j = Γ'.coeff j) : sum127 cc Γ = sum127 cc Γ' :=
  sumTo_congr fun j hj => by rw [h (j + 1) (by omega)]
end Ring
theorem laurent_lc (u v : Nat → FP) (α : FP) (m : Nat) : laurent (fun k => u k + v k * α) m = laurent u m + laurent v m * α := by
  have e : Sig.sumTo 648 (fun k => om ^ (k * (648 - m)) * (u k + v k * α)) =
      Sig.sumTo 648 (fun k => om ^ (k * (648 - m)) * u k) + Sig.sumTo 648 (fun k => om ^ (k * (648 - m)) * v k) * α := by
    rw [← sumTo_lc]; exact Sig.sumTo_congr fun k _ => by generalize om ^ (k * (648 - m)) = z; grind
  unfold laurent
  rw [e]
  generalize (648 : FP)⁻¹ = z; grind
theorem unslot_lc (u v : Nat → FP) (α : FP) : unslot (fun k => u k + v k * α) = unslot u + Sig.NP.C α * unslot v := by
  unfold unslot
  rw [← ofCoeffs_lc]
  exact ofCoeffs_congr fun j _ => by rw [laurent_lc, laurent_lc]; grind
theorem unslot_congr {u v : Nat → FP} (h : ∀ k, k < 648 → u k = v k) : unslot u = unslot v := by
  have e : ∀ m, laurent u m = laurent v m := fun m => congrArg ((648 : FP)⁻¹ * ·) (Sig.sumTo_congr fun k hk => by rw [h k hk])
  unfold unslot; simp only [e]
theorem rowV_lc {F : Type} [Field F] (V : List (List Int)) (x y : Nat → F) (α : F) (l : Nat) :
    rowV V (fun n => x n + y n * α) l = rowV V x l + rowV V y l * α := by
  unfold rowV; rw [← MM.lsum_mul_right, ← MM.lsum_add]; exact MM.lsum_congr fun n _ => by grind

/-- o + α o' in both moduli. -/
def lc (o o' : Sec) (α : FP) (β : Fq) : Sec := ⟨fun n => o.p n + o'.p n * α, fun n => o.q n + o'.q n * β⟩
def vlc (a b : Vec) (α : FP) (β : Fq) : Vec :=
  ⟨List.zipWith (fun x y => x + y * α) a.p b.p, List.zipWith (fun x y => x + y * β) a.q b.q⟩
theorem polyP_lc (u v : Nat → FP) (α : FP) (o : Nat) :
    polyP (fun n => u n + v n * α) o = fun i => polyP u o i + Sig.NP.C α * polyP v o i := funext fun _ => ofCoeffs_lc _ _ _
theorem polyQ_lc (u v : Nat → Fq) (α : Fq) (o : Nat) :
    polyQ (fun n => u n + v n * α) o = fun i => polyQ u o i + Sig.NP.C α * polyQ v o i := funext fun _ => ofCoeffs_lc _ _ _
theorem abar_lc (A : Mat) (x y : Nat → Sig.Assemble.Rq) (c : Sig.Assemble.Rq) (r : Nat) :
    abar A (fun i => x i + c * y i) r = abar A x r + c * abar A y r := by
  unfold abar Sig.Assemble.matVec; rw [mat_lc]; grind
theorem uShare_lc (o o' : Sec) (st : Nat → FP) (α : FP) (β : Fq) (a : Nat) :
    uShare (lc o o' α β) st a = uShare o st a + Sig.NP.C α * uShare o' st a := by
  unfold uShare
  simp only [lc]
  rw [polyP_lc, unslot_lc]
  simp only []
  rw [conv_lc]
  grind
theorem vShare_lc (o o' : Sec) (k k' st : Nat → FP) (α : FP) (β : Fq) (a t : Nat) (c : Sig.NP Int) :
    vShare (lc o o' α β) (fun n => k n + k' n * α) st a t c = vShare o k st a t c + vShare o' k' st a t c * α := by
  simp only [vShare]
  rw [uShare_lc, ip_lc, polyP_lc]
  simp only [lc]
  rw [sum127_lc]
  grind
theorem vShare_congr {o o' : Sec} (key st : Nat → FP) (a t : Nat) (c : Sig.NP Int) (h1 : o.p (side t) = o'.p (side t))
    (h2 : ∀ m, m < 3464 → o.p (base a + m) = o'.p (base a + m)) : vShare o key st a t c = vShare o' key st a t c := by
  have e : uShare o st a = uShare o' st a := by
    unfold uShare
    refine congr (congrArg HAdd.hAdd (unslot_congr fun k hk => ?_)) (Sig.sumTo_congr fun i hi => ?_)
    · rw [Nat.add_assoc]; exact h2 _ (by omega)
    · rw [show polyP o.p (base a) i = polyP o'.p (base a) i from
        ofCoeffs_congr fun j hj => by rw [Nat.add_assoc]; exact h2 _ (by omega)]
  simp only [vShare, e, h1]

theorem form_lc (E : Env) (o o' k k' : Sec) (α : FP) (β : Fq) (w : What) (hw : w.lin) :
    form E (lc o o' α β) (lc k k' α β) w = vlc (form E o k w) (form E o' k' w) α β := by
  cases w with
  | seed => simp only [form, vlc]; exact vec_ext (tab_zip _ fun _ _ => rfl) rfl
  | tz ρ d =>
    simp only [form, vlc]
    refine vec_ext rfl (tab_zip _ fun n _ => ?_)
    simp only [lc]; rw [polyQ_lc, abar_lc, cf_lc]
  | tee V =>
    simp only [form, vlc]
    rw [List.zipWith_append (by rw [tab_len, tab_len])]
    refine vec_ext (congr (congrArg _ (tab_zip _ fun _ _ => rfl)) (tab_zip _ fun l _ => ?_)) (tab_zip _ fun l _ => ?_)
    · simp only [lc]; rw [rowV_lc]; grind
    · simp only [lc]; rw [rowV_lc]; grind
  | load ρ K =>
    simp only [form, vlc]
    refine vec_ext (tab_zip _ fun n _ => by simp only [lc]; grind) (flat_zip _ _ fun a _ n _ => ?_)
    simp only [lc]; rw [polyQ_lc, abar_lc, cf_lc]
  | psi I M => simp only [form, vlc]; exact vec_ext (tab_zip _ fun _ _ => rfl) rfl
  | v st I L => simp only [form, vlc]; exact vec_ext (map_zip _ fun x _ => vShare_lc _ _ _ _ _ _ _ _ _ _) rfl
  | gate => cases hw
  | key => cases hw

theorem sec_ext {a b : Sec} (hp : ∀ n, a.p n = b.p n) (hq : ∀ n, a.q n = b.q n) : a = b := by
  cases a; cases b; congr <;> funext n
  · exact hp n
  · exact hq n
theorem form_add' (E : Env) (a a' b b' : Sec) (w : What) (hw : w.lin) :
    form E (a.add a') (b.add b') w = vadd (form E a b w) (form E a' b' w) := by
  have e : ∀ x y : Sec, x.add y = lc x y 1 1 := fun x y =>
    sec_ext (fun n => by simp only [Sec.add, lc]; grind) fun n => by simp only [Sec.add, lc]; grind
  rw [e, e, form_lc _ _ _ _ _ _ _ _ hw]
  unfold vlc vadd
  congr 2 <;> funext x y <;> grind
theorem form_plus' (E : Env) (o key a b : Sec) (C : List Id) (i : Id) (w : What) (hw : w.lin) :
    form E (o.add (a.at C i)) (key.add (b.at C i)) w = (form E o key w).plus (form E a b w) C i :=
  form_lc E o a key b _ _ w hw

def horner (c : Nat → Sec) (x : FP) (y : Fq) : Nat → Sec
  | 0 => .zero
  | m + 1 => lc (horner c x y m) (c m) (x ^ m) (y ^ m)
theorem horner_p (c : Nat → Sec) (x y m n) : (horner c x y m).p n = MM.lsum (List.range m) fun r => (c r).p n * x ^ r := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lsum_range_succ, ← ih]; rfl
theorem horner_q (c : Nat → Sec) (x y m n) : (horner c x y m).q n = MM.lsum (List.range m) fun r => (c r).q n * y ^ r := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lsum_range_succ, ← ih]; rfl
theorem form_lc_getD (E : Env) (o o' k k' : Sec) (α β) (w : What) (hw : w.lin) (t) :
    (form E (lc o o' α β) (lc k k' α β) w).p.getD t 0 = (form E o k w).p.getD t 0 + (form E o' k' w).p.getD t 0 * α ∧
    (form E (lc o o' α β) (lc k k' α β) w).q.getD t 0 = (form E o k w).q.getD t 0 + (form E o' k' w).q.getD t 0 * β := by
  have h := form_len' E o k w (lin_ne hw); have h' := form_len' E o' k' w (lin_ne hw)
  rw [form_lc _ _ _ _ _ _ _ _ hw]
  exact ⟨getD_zip _ _ (by grind) (h.1.trans h'.1.symm) t, getD_zip _ _ (by grind) (h.2.trans h'.2.symm) t⟩
theorem form_horner (E : Env) (c d : Nat → Sec) (x y) (w : What) (hw : w.lin) (t m) :
    (form E (horner c x y m) (horner d x y m) w).p.getD t 0
      = (MM.lsum (List.range m) fun r => (form E (c r) (d r) w).p.getD t 0 * x ^ r) ∧
    (form E (horner c x y m) (horner d x y m) w).q.getD t 0
      = MM.lsum (List.range m) fun r => (form E (c r) (d r) w).q.getD t 0 * y ^ r := by
  induction m with
  | zero =>
    have e : lc .zero .zero 1 1 = .zero := sec_ext (fun n => by simp only [Sec.zero, lc]; grind) fun n => by simp only [Sec.zero, lc]; grind
    have := form_lc_getD E .zero .zero .zero .zero 1 1 w hw t
    rw [e] at this
    show (form E .zero .zero w).p.getD t 0 = 0 ∧ (form E .zero .zero w).q.getD t 0 = 0
    grind
  | succ m ih =>
    have := form_lc_getD E (horner c x y m) (c m) (horner d x y m) (d m) (x ^ m) (y ^ m) w hw t
    rw [lsum_range_succ, lsum_range_succ, ← ih.1, ← ih.2]; exact this
theorem FitS.coeffs {f : Nat} {H : List Id} {o : Id → Sec} {a : Sec} (h : FitS f H o a) :
    ∃ c : Nat → Sec, (∀ j ∈ H, o j = horner c (ptP j) (ptQ j) (f + 1)) ∧ a = horner c 0 0 (f + 1) := by
  have hp : ∀ n, ∃ c : Nat → FP, (∀ j ∈ H, (o j).p n = MM.lsum (List.range (f + 1)) fun r => c r * ptP j ^ r) ∧
      a.p n = MM.lsum (List.range (f + 1)) fun r => c r * (0 : FP) ^ r := fun n => by
    obtain ⟨g, h1, h2, h3⟩ := h.1 n
    obtain ⟨c, hc⟩ := h1.exists_coeffs
    exact ⟨c, fun j hj => (h2 j hj).trans (hc _), h3.symm.trans (hc _)⟩
  have hq : ∀ n, ∃ c : Nat → Fq, (∀ j ∈ H, (o j).q n = MM.lsum (List.range (f + 1)) fun r => c r * ptQ j ^ r) ∧
      a.q n = MM.lsum (List.range (f + 1)) fun r => c r * (0 : Fq) ^ r := fun n => by
    obtain ⟨g, h1, h2, h3⟩ := h.2 n
    obtain ⟨c, hc⟩ := h1.exists_coeffs
    exact ⟨c, fun j hj => (h2 j hj).trans (hc _), h3.symm.trans (hc _)⟩
  obtain ⟨cp, hp⟩ := axiomOfChoice hp
  obtain ⟨cq, hq⟩ := axiomOfChoice hq
  refine ⟨fun r => ⟨fun n => cp n r, fun n => cq n r⟩, fun j hj => sec_ext (fun n => ?_) fun n => ?_, sec_ext (fun n => ?_) fun n => ?_⟩
  · rw [horner_p]; exact (hp n).1 j hj
  · rw [horner_q]; exact (hq n).1 j hj
  · rw [horner_p]; exact (hp n).2
  · rw [horner_q]; exact (hq n).2
theorem form_fit' (E : Env) {f : Nat} {H : List Id} {o key : Id → Sec} {a b : Sec} (ho : FitS f H o a) (hk : FitS f H key b)
    (w : What) (hw : w.lin) (t : Nat) :
    Fit ptP f H (fun j => (form E (o j) (key j) w).p.getD t 0) ((form E a b w).p.getD t 0) ∧
    Fit ptQ f H (fun j => (form E (o j) (key j) w).q.getD t 0) ((form E a b w).q.getD t 0) := by
  obtain ⟨c, c1, c2⟩ := FitS.coeffs ho
  obtain ⟨d, d1, d2⟩ := FitS.coeffs hk
  refine ⟨⟨_, IsPoly.of_coeffs (f + 1) fun r => (form E (c r) (d r) w).p.getD t 0, fun j hj => ?_, ?_⟩,
    ⟨_, IsPoly.of_coeffs (f + 1) fun r => (form E (c r) (d r) w).q.getD t 0, fun j hj => ?_, ?_⟩⟩
  · simp only []; rw [c1 j hj, d1 j hj]; exact (form_horner E c d _ _ w hw t _).1
  · rw [c2, d2]; exact (form_horner E c d 0 0 w hw t _).1.symm
  · simp only []; rw [c1 j hj, d1 j hj]; exact (form_horner E c d _ _ w hw t _).2
  · rw [c2, d2]; exact (form_horner E c d 0 0 w hw t _).2.symm

theorem gate_sum' {R : Par} (hR : R.Ok) {a b : Id → FP} (ha : Fit ptP R.f (R.hon R.S) a 0) (hb : Fit ptP R.f (R.hon R.S) b 1)
    (A N : FP) : MM.lsum (R.hon R.S) (fun i => lag ptP R.S i 0 *
      ((a i + A * ell ptP R.cOld (ptP i)) * (b i + N * ell ptP R.cOld (ptP i)) - a i * b i)) = A * (1 + N) := by
  obtain ⟨ga, a1, a2, a3⟩ := ha
  obtain ⟨gb, b1, b2, b3⟩ := hb
  have hp := (lt_P_q (Nat.le_refl 256)).1
  have nd : R.S.Nodup := hR.S_sorted.imp fun h => Fin.ne_of_lt h
  have ds : Distinct ptP R.S := placePt_distinct hp nd (.inl hR.S_old)
  have le : IsPoly (R.f + 1) (ell ptP R.cOld) := (ell_isPoly ptP R.cOld).mono (by have := hR.S_cor; omega)
  have hG : IsPoly (R.f + R.f + 1) fun x => (ga x + A * ell ptP R.cOld x) * (gb x + N * ell ptP R.cOld x) - ga x * gb x :=
    ((a1.add (le.smul A)).mul (b1.add (le.smul N))).sub (a1.mul b1)
  have e := interp_poly ds hG (by have := hR.S_len; omega) 0
  rw [ell_zero fun c _ => placePt_ne hp c, a3, b3] at e
  unfold interp at e
  simp only [] at e
  rw [MM.lsum_subset nd (m := R.hon R.S) (nd.sublist List.filter_sublist) List.filter_sublist.subset fun i hi hn => by
    have hc : i ∈ R.cOld := by
      simp only [Par.hon, List.mem_filter, hi, true_and, Bool.not_eq_true', Bool.not_eq_false] at hn
      simp only [Par.cOld, Par.cor, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hR.S_old i hi, hn⟩
    rw [ell_pt ptP hc]; grind] at e
  rw [MM.lsum_congr (g := fun i => lag ptP R.S i 0 * ((ga (ptP i) + A * ell ptP R.cOld (ptP i)) *
    (gb (ptP i) + N * ell ptP R.cOld (ptP i)) - ga (ptP i) * gb (ptP i))) fun i hi => by rw [a2 i hi, b2 i hi], e]
  grind
theorem bShare_lc' (o o' a : Sec) (α : FP) (h : ∀ n, n < pv → o'.p n = o.p n + a.p n * α) (x : Nat × FP) (hx : x.1 < 200) :
    bShare o' x = bShare o x + bShare a x * α := by
  unfold bShare
  rw [← sumTo_lc]
  refine Sig.sumTo_congr fun j hj => ?_
  split
  · exact h _ (by unfold side base pv; omega)
  · grind
theorem getD_map_lc {β : Type} (L : List β) (u v : β → FP) (α : FP) (j : Nat) :
    (L.map fun x => u x + v x * α).getD j 0 = (L.map u).getD j 0 + (L.map v).getD j 0 * α := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? with
  | none => show (0 : FP) = 0 + 0 * α; grind
  | some x => rfl
theorem nuOf_lc' {β : Type} (L : List β) (u v : β → FP) (α : FP) (j : Nat) :
    nuOf (L.map fun x => u x + v x * α) j = nuOf (L.map u) j + nuOf (L.map v) j * α := by
  have b : ∀ r, bOf (L.map fun x => u x + v x * α) r = bOf (L.map u) r + bOf (L.map v) r * α := fun r => by
    unfold bOf; rw [getD_map_lc, getD_map_lc]; grind
  have e : MM.lsum (List.range (j / 2)) (fun r => (3 : FP) ^ (r + 1) * bOf (L.map fun x => u x + v x * α) r) =
      MM.lsum (List.range (j / 2)) (fun r => (3 : FP) ^ (r + 1) * bOf (L.map u) r) +
      MM.lsum (List.range (j / 2)) (fun r => (3 : FP) ^ (r + 1) * bOf (L.map v) r) * α := by
    rw [← MM.lsum_mul_right, ← MM.lsum_add]
    exact MM.lsum_congr fun r _ => by rw [b]; generalize (3 : FP) ^ (r + 1) = z; grind
  unfold nuOf
  rw [e, b]
  split <;> grind
theorem fit_sumTo {f : Nat} {H : List Id} (n : Nat) {s : Nat → Id → FP} {v : Nat → FP} (h : ∀ j, Fit ptP f H (s j) (v j)) :
    Fit ptP f H (fun i => Sig.sumTo n fun j => s j i) (Sig.sumTo n v) := by
  induction n with
  | zero => simp only [Sig.sumTo_zero]; exact Fit.const _ _ _ _
  | succ n ih => simp only [Sig.sumTo_succ]; exact ih.add (h n)
theorem bShare_fit {f : Nat} {H : List Id} {fam : Id → Sec} {a : Sec} (h : FitS f H fam a) (x : Nat × FP) :
    Fit ptP f H (fun i => bShare (fam i) x) (bShare a x) := by
  unfold bShare
  refine fit_sumTo 122 (s := fun j i => if rowL.Admits x.2.val (2 ^ 27 * j : Nat) then (fam i).p (side x.1 + 1 + j) else 0)
    fun j => ?_
  by_cases c : rowL.Admits x.2.val (2 ^ 27 * j : Nat)
  · simp only [if_pos c]; exact h.1 _
  · simp only [if_neg c]; exact Fit.const _ _ _ _
theorem nuOf_fit' {f : Nat} {H : List Id} {fam : Id → Sec} {a : Sec} (h : FitS f H fam a) (L : List (Nat × FP)) (j : Nat) :
    Fit ptP f H (fun i => 1 + nuOf (L.map (bShare (fam i))) j) (1 + nuOf (L.map (bShare a)) j) := by
  have one : ∀ r, Fit ptP f H (fun i => (L.map (bShare (fam i))).getD r 0) ((L.map (bShare a)).getD r 0) := fun r => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[r]? with
    | none => exact Fit.const _ _ _ _
    | some x => exact bShare_fit h x
  have two : ∀ r, Fit ptP f H (fun i => bOf (L.map (bShare (fam i))) r) (bOf (L.map (bShare a)) r) := fun r => (one _).sub (one _)
  have ng : ∀ x : FP, -x = 0 - x := fun x => by grind
  unfold nuOf
  refine (Fit.const _ _ _ _).add ((Fit.lsum (sh := fun r i => (3 : FP) ^ (r + 1) * bOf (L.map (bShare (fam i))) r)
    fun r _ => (two r).smul _).add ?_)
  by_cases c : j % 2 = 0
  · simp only [if_pos c, ng]; exact (Fit.const _ _ _ _).sub (two _)
  · simp only [if_neg c]; exact two _
theorem zShare_lc' (o o' a key key' b : Sec) (β : Fq) (h : ∀ n, o'.q n = o.q n + a.q n * β) (h' : ∀ n, key'.q n = key.q n + b.q n * β)
    (x : Nat) (c : Sig.NP Int) :
    zShare o' key' x c = tab 1280 fun m => (zShare o key x c).getD m 0 + (zShare a b x c).getD m 0 * β := by
  unfold zShare
  refine tab_congr fun m hm => ?_
  rw [tab_getD, tab_getD, if_pos hm, if_pos hm, h, show key'.q = fun n => key.q n + b.q n * β from funext h', polyQ_lc]
  simp only []
  rw [show ∀ t a b e : Sig.Assemble.Rq, t * (a + e * b) = t * a + e * (t * b) from fun _ _ _ _ => by grind, cf_lc]
  grind
theorem priv_low' (R : Par) (v : View) (i : Id) : (∀ n, n < pv → (R.priv v i).p n = 0) ∧ ∀ n, (R.priv v i).q n = 0 :=
  ⟨fun n hn => by simp only [Par.priv]; rw [if_neg (by omega)], fun _ => rfl⟩
theorem getD_lt {l : List Nat} {n : Nat} (h : ∀ y ∈ l, y < n) (h0 : 0 < n) (i : Nat) : l.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact h0
  | some y => exact h y (List.mem_of_getElem? e)
theorem low_of_legal' {E : Env} {h : VH} {R : Par} (hR : R.Ok) {n i cs w} (c : LegalForm E h R n i cs w) : w.low := by
  cases w with
  | psi I M => exact c.2.1.2.2.2.2.1
  | v st I L =>
    obtain ⟨kb, -, m, k, d, M, e₀, e, wh, ψ, tr, μ, o, -, -, -, -, -, -, -, -, rfl⟩ := c
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    have h1 := getD_lt (l := nonces I) (n := 32) (fun z hz => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact Nat.mod_lt _ (by decide)) (by decide) (y.2 / 2)
    have h2 := getD_lt (l := R.kits cs I) (n := 80) (fun z hz =>
      List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_drop (List.mem_of_mem_take hz))).1) (by decide) (y.2 / 2)
    exact ⟨by show (nonces I).getD (y.2 / 2) 0 < 100; omega, by show 2 * (R.kits cs I).getD (y.2 / 2) 0 + y.2 % 2 < 200; omega⟩
  | _ => trivial

end Alg
end E2E.PB
