import ShortChild.HiddenChildVerifier
import LedgerRules.SignatureRowOps
import TowerProofs.ChildCommitBuiltField
/-! Values of the arithmetic of the child's circuit in the field FF. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.ShortChildVerifier
open TowerField SignatureRow TowerProofs Finset
open TowerProofs.HiddenFolds (ek ek_xor ek_mul ek_0 ek_1 φ σ)
variable (ρ : Env)
noncomputable def ev (x : F) : FF := iF (x.v ρ)
/-- x is a word -/
def InK (x : F) : Prop := ev ρ x = ek (x.a.v ρ)
variable {ρ}
theorem iF_ek (t : T) : iF t = ek t.c0 + ek t.c1 * yF + ek t.c2 * yF ^ 2 := rfl
theorem ev_def (x : F) : ev ρ x = ek (x.a.v ρ) + ek (x.b.v ρ) * yF + ek (x.c.v ρ) * yF ^ 2 := rfl
theorem ev_zero {x : F} (h : ∀ t ∈ x.l, t.v ρ = 0) : ev ρ x = 0 := by simp [F.l] at h; simp [ev_def, h, ek_0]
@[simp] theorem ev_add (x y : F) : ev ρ (x + y) = ev ρ x + ev ρ y := (congrArg iF (T.ext (v_x2 ..) (v_x2 ..) (v_x2 ..))).trans (iF_add ..)
@[simp] theorem ev_kF (x) : ev ρ (kF x) = ek (x.v ρ) := RowChecker.iF_kT _
theorem InK.kF (x) : InK ρ (kF x) := ev_kF x
@[simp] theorem ev_0 : ev ρ 0 = 0 := iF_zero
@[simp] theorem ev_1 : ev ρ 1 = 1 := RowChecker.iF_one
@[simp] theorem ev_dflt : ev ρ default = 0 := iF_zero
@[simp] theorem ev_cF (c) : ev ρ (cF c) = iF c := rfl
@[simp] theorem ev_sk (c x) : ev ρ (sk c x) = ek c * ev ρ x := by simp only [ev_def, sk, v_sc, ek_mul]; ring
@[simp] theorem ev_y (x : F) : ev ρ x.y = yF * ev ρ x := by simp only [ev_def, F.y, v_x2, ek_xor]; linear_combination ek (x.c.v ρ) * yF3 - ek (x.c.v ρ) * yF ^ 3 * f2
@[simp] theorem ev_sF (c x) : ev ρ (sF c x) = iF c * ev ρ x := by simp only [sF, ev_add, ev_sk, ev_y, iF_ek]; ring
theorem cst_ev {x k} (h : cst? x = some k) : ev ρ x = iF k := by unfold cst? at h; split at h <;> cases h; rfl
theorem ev_dt (a b c k) : ev ρ (dt a b c k) = ev ρ c + ((a.zip b).map fun x => ev ρ x.1 * ev ρ x.2).sum := by
  have f : ∀ (p : List (F × F)) s, p.foldl (fun s x => s + ev ρ x.1 * ev ρ x.2) s = s + (p.map fun x => ev ρ x.1 * ev ρ x.2).sum := fun p => by induction p <;> simp [*, add_assoc]
  rw [dt, fold_cut (φ := ev ρ) (g := fun s x => s + ev ρ x.1 * ev ρ x.2), f]; swap
  · intro c g; rw [f]; show iF (dotF (Tm.ev ρ (tup (g.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l ++ [cs (.ofNat 64 k)])))) = _
    induction g with
    | nil => exact (add_zero _).symm
    | cons x g ih => rw [List.map_cons, List.sum_cons, add_left_comm, ← ih, ev, ev, ← iF_mul, ← iF_add]; rfl
  generalize a.zip b = p
  induction p generalizing c with
  | nil => rfl
  | cons x p ih =>
    have := fun c => eq_sub_of_add_eq (ih c)
    rw [List.foldl_cons, this, List.filter_cons]
    cases u : cst? x.1 <;> cases v : cst? x.2 <;> simp <;> first | ring1 | (rw [cst_ev u]; ring1) | (rw [cst_ev v]; ring1)
theorem ev_big {l : List F} {i} (h : l.length ≤ i) : ev ρ l[i]! = 0 := by rw [getElem!_neg _ _ (by omega), ev_dflt]
theorem ev_dtn (a b : List F) (c) (n) (h : min a.length b.length ≤ n) {k} : ev ρ (dt a b c k) = ev ρ c + ∑ i ∈ range n, ev ρ a[i]! * ev ρ b[i]! := by
  rw [ev_dt]; congr 1
  induction n generalizing a b with
  | zero => rw [List.eq_nil_of_length_eq_zero (l := a.zip b) (by simpa using h)]; rfl
  | succ n ih => rcases a with _ | ⟨x, a⟩; simp; rcases b with _ | ⟨y, b⟩; simp; rw [sum_range_succ', List.zip_cons_cons, List.map_cons, List.sum_cons, ih a b (by simpa using h), add_comm]; rfl
@[simp] theorem ev_dt1 (a b c k) : ev ρ (dt [a] [b] c k) = ev ρ a * ev ρ b + ev ρ c := by simp [ev_dt, add_comm]
@[simp] theorem ev_ml (a b c) : ev ρ (ml a b c) = ev ρ a * ev ρ b + ev ρ c := ev_dt1 ..
@[simp] theorem ev_mul (a b : F) : ev ρ (a * b) = ev ρ a * ev ρ b := (ev_ml a b 0).trans (by simp)
theorem v_mat (x : F) : (mat x).v ρ = x.v ρ := by
  have : ∀ t : Tm, (match t with | .app (.cst a) .nil => cs a | a => ap .dot [a]).v ρ = t.v ρ := fun t => by split <;> rfl
  exact T.ext (this _) (this _) (this _)
@[simp] theorem ev_mat (x) : ev ρ (mat x) = ev ρ x := congrArg iF (v_mat x)
@[simp] theorem ev_mats (l) : (mats l).map (ev ρ) = l.map (ev ρ) := by rw [mats, List.map_map]; exact List.map_congr_left fun x _ => by dsimp only [Function.comp]; split <;> simp only [ev_mat]
theorem ev_get (l : List F) (i) : ev ρ l[i]! = (l.map (ev ρ)).getD i 0 := by by_cases h : i < l.length <;> simp [h]
@[simp] theorem ev_sumF (l) : ev ρ (sumF l) = (l.map (ev ρ)).sum := by
  rw [sumF, List.sum_eq_foldl, List.foldl_map, ← ev_0 (ρ := ρ)]; exact (List.foldl_hom _ fun _ _ => (ev_add ..).symm).symm
theorem sum_R {M} [AddCommMonoid M] (n) (f : ℕ → M) : (R n f).sum = ∑ i ∈ range n, f i := rfl
theorem map_R {α β} (g : α → β) (n f) : (R n f).map g = R n fun i => g (f i) := List.map_map
theorem get_R {α} [Inhabited α] {n i} (f : ℕ → α) (h : i < n) : (R n f)[i]! = f i := by simp [R, h]
@[simp] theorem len_R {α} (n) (f : ℕ → α) : (R n f).length = n := by simp [R]
theorem InK.iff {x : F} : InK ρ x ↔ ∃ k, ev ρ x = ek k := ⟨fun h => ⟨_, h⟩, fun ⟨k, e⟩ => by rw [InK, e, show x.a.v ρ = k from congrArg T.c0 (iF_inj (a₁ := x.v ρ) (e.trans (RowChecker.iF_kT k).symm))]⟩
theorem ev_mk {a b c} (x : InK ρ a) (y : InK ρ b) (z : InK ρ c) : ev ρ (mk a b c) = ev ρ a * ev ρ b + ev ρ c ∧ InK ρ (mk a b c) := by
  have : ev ρ (mk a b c) = ev ρ a * ev ρ b + ev ρ c := by unfold mk; split; simp; rw [ev_kF, x, y, z, ← ek_mul, ← ek_xor]; rfl
  exact ⟨this, InK.iff.2 ⟨_, by rw [this, x, y, z, ← ek_mul, ← ek_xor]⟩⟩
theorem it_eq {α} (f : α → α) (n) (a) : it (n + 1) f a = R (n + 1) (f^[·] a) := by
  have : ∀ (l : List ℕ) a, l.scanl (fun a _ => f a) a = R (l.length + 1) (f^[·] a) := fun l => by
    induction l with | nil => exact fun _ => rfl | cons _ l ih => intro a; rw [List.scanl_cons, ih, List.length_cons, R, R, List.range_succ_eq_map (n := _ + 1), List.map_cons, List.map_map]; rfl
  simpa [it] using this (List.range n) a
theorem ev_iter {f : F → F} {g : FF → FF} (h : ∀ x, ev ρ (f x) = g (ev ρ x)) (n x) : ev ρ (f^[n] x) = g^[n] (ev ρ x) := Function.Semiconj.iterate_right h n x
theorem ev_sub {x} (h : InK ρ x) : ∀ b, ev ρ ((fun x => mk x x x)^[b] x) = σ^[b] (ev ρ x) ∧ InK ρ ((fun x => mk x x x)^[b] x)
  | 0 => ⟨rfl, h⟩
  | b + 1 => by have i := ev_sub h b; have := ev_mk i.2 i.2 i.2; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i.1]; exact this
theorem get_app {a b : List F} {n} (h : a.length = n) (i) : (a ++ b)[i]! = if i < n then a[i]! else b[i - n]! := by subst h; split <;> simp [List.getElem?_append, *]
theorem ev_map {f : F → F} (h : ev ρ (f default) = 0) (l : List F) (i : ℕ) : ev ρ (l.map f)[i]! = ev ρ (f l[i]!) := by by_cases c : i < l.length <;> simp [c, h]
theorem ev_eqf (r k) : (eqf r k).length = 2 ^ r.length ∧ ∀ i < 2 ^ r.length, ev ρ (eqf r k)[i]! = eqT (r.map (ev ρ)) i := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨rfl, fun i h => by rw [Nat.lt_one_iff.1 h]; exact ev_1⟩
  | append_singleton r x ih =>
    simp only [eqf, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, pow_succ, List.map_append] at ih ⊢
    refine ⟨by simp [ih.1]; omega, fun i h => ?_⟩
    have e := fun i j u => eqT_add (r.map (ev ρ)) [ev ρ x] (List.length_map _) (i := i) u j
    rw [get_app (n := 2 ^ r.length) (by simp [ih.1])]; split
    · next u => have := e i 0 u; rw [mul_zero, add_zero, ← ih.2 i u] at this; simp [this, ih.1, u, eqT, CharTwo.sub_eq_add, mul_add]
    · have := e (i - 2 ^ r.length) 1 (by omega); rw [mul_one, Nat.sub_add_cancel (by omega), ← ih.2 _ (by omega)] at this; rw [ev_map (by simp)]; simp [this, eqT]
theorem ev_ten (r n) (h : 0 < n) : (ten ml r n).length = min n (2 ^ r.length) ∧ ∀ i < min n (2 ^ r.length), ev ρ (ten ml r n)[i]! = TowerProofs.ten (mon (r.map (ev ρ))) i := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨by simp [ten]; omega, fun i h => by rw [show i = 0 by simp at h; omega]; exact ev_1⟩
  | append_singleton r x ih =>
    simp only [ten, mon, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, pow_succ, List.map_append] at ih ⊢
    refine ⟨by simp only [List.length_take, List.length_append, List.length_map, ih.1]; omega, fun i u => ?_⟩
    have e := fun i j => HiddenFolds.ten_app ((r.map (ev ρ)).map fun x => (1, x)) [(1, ev ρ x)] i j
    simp only [List.length_map] at e
    rw [show ∀ l : List F, (l.take n)[i]! = l[i]! from fun l => by simp [List.getElem?_take, show i < n by omega], get_app ih.1]; split
    · next v => have := e i 0 (by omega); rw [mul_zero, add_zero, ← ih.2 i v] at this; simpa [TowerProofs.ten] using this.symm
    · have := e (i - 2 ^ r.length) 1 (by omega); rw [mul_one, Nat.sub_add_cancel (by omega), ← ih.2 _ (by omega)] at this
      rw [ev_map (by simp), show min n _ = 2 ^ r.length by omega]; simpa [TowerProofs.ten] using this.symm
theorem ev_tens (h l : List F) {n} (e : l.length = n) {i} (u : i < n) : ∀ j, ev ρ (tens h l)[i + n * j]! = ev ρ h[j]! * ev ρ l[i]! := by
  induction h with
  | nil => simp [tens]
  | cons a h ih =>
    intro j; rw [tens, List.flatMap_cons, get_app (n := n) (by simpa), ← tens]
    cases j; simp only [mul_zero, add_zero, u, if_true]; rw [ev_map (by simp)]; simp
    rw [mul_add, if_neg (by omega), mul_one, ← add_assoc, Nat.add_sub_cancel, ih]; simp
theorem ev_cut {n} (p : 0 < n) (f t : List F) (j) : ev ρ ((cut n f).map (dt · t))[j]! = ∑ i ∈ range n, ev ρ f[i + n * j]! * ev ρ t[i]! := by
  rw [cut, map_R]
  by_cases c : j < (f.length + n - 1) / n
  · rw [get_R _ c, ev_dtn _ _ _ n (by simp), ev_0, zero_add]; exact sum_congr rfl fun i m => by simp [List.getElem?_take, mem_range.1 m, add_comm]
  · rw [ev_big (by simpa using c), Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le p, add_mul, mul_comm j] at *; exact (sum_eq_zero fun i _ => by rw [ev_big (by omega), zero_mul]).symm
theorem ev_evt : ∀ (G : List (List F)) (f : List F), (∀ g ∈ G, g.length ≤ 9) → f.length ≤ 2 ^ G.flatten.length →
    ev ρ (evt f (G.map (ten ml ·))) = ∑ i ∈ range (2 ^ G.flatten.length), TowerProofs.ten (mon (G.flatten.map (ev ρ))) i * ev ρ f[i]!
  | [], _, _, _ => by simp [evt, mon, TowerProofs.ten]
  | g :: G, f, h, l => by
    rw [List.map_cons, evt]; split
    · rw [sum_eq_single 0 (fun i _ n => by rw [ev_big (by omega), mul_zero]) (by simp), HiddenFolds.ten_mon]; simp
    have t := ev_ten (ρ := ρ) g 512 (by omega); have p := Nat.two_pow_pos g.length
    rw [min_eq_right (show _ ≤ 512 from Nat.pow_le_pow_right two_pos (h g (.head _)))] at t
    rw [List.flatten_cons, List.length_append, pow_add] at *
    rw [t.1, ev_evt G _ (fun x m => h x (.tail _ m)) (by rw [List.length_map, cut, len_R, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul p, Nat.succ_mul, mul_comm]; omega), sum_split]
    refine sum_congr rfl fun j _ => ?_
    rw [ev_cut p, mul_sum]; refine sum_congr rfl fun i m => ?_
    have := HiddenFolds.ten_app (mon (g.map (ev ρ))) (mon (G.flatten.map (ev ρ))) i j (by simpa [mon] using m)
    simp only [mon, List.length_map, List.map_append] at this ⊢; rw [this, t.2 i (mem_range.1 m), mon]; ring
theorem ev_sumd (a b : List F) : ev ρ (sumd a b) = ∑ i ∈ range a.length, ev ρ a[i]! * ev ρ b[i]! := by
  rw [sumd, ev_dtn _ _ _ (a.length % 4) (by simp; omega), ev_sumF, map_R, sum_R]; conv_rhs => rw [← Nat.div_add_mod a.length 4, sum_range_add, sum_split, sum_comm]
  refine congrArg₂ _ (sum_congr rfl fun c _ => ?_) (by simp)
  rw [ev_dtn _ _ _ (a.length / 4) (by simp), ev_0, zero_add]; exact sum_congr rfl fun i m => by rw [get_R _ (mem_range.1 m), get_R _ (mem_range.1 m), add_comm]
theorem ev_prod (p x r) : ev ρ (prod p x r) = ev ρ p * ∏ b ∈ range (min x.length r.length), (ev ρ x[b]! + ev ρ r[b]!) := by
  induction x generalizing p r with
  | nil => simp [prod]
  | cons a x ih => cases r; simp [prod]; rw [List.length_cons, List.length_cons, Nat.succ_min_succ, prod_range_succ']; refine (ih _ _).trans (by simp; ring)
theorem ev_pows (n g) : (pows n g).length = n ∧ ∀ j < n, ev ρ (pows n g)[j]! = ev ρ g ^ (j + 2) := by
  have k : ∀ (e : F) m (a : List F), a.length = 4 → (R m ((·.map (· * e))^[·] a)).flatten.length = 4 * m ∧ ∀ j < 4 * m, ev ρ (R m ((·.map (· * e))^[·] a)).flatten[j]! = ev ρ a[j % 4]! * ev ρ e ^ (j / 4) := fun e m => by
    induction m with
    | zero => simp [R]
    | succ m ih =>
      intro a l; have i := ih (a.map (· * e)) (by simpa)
      rw [show R (m + 1) _ = a :: R m ((·.map (· * e))^[·] (a.map (· * e))) by rw [R, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl, List.flatten_cons]
      refine ⟨by rw [List.length_append]; omega, fun j u => ?_⟩
      rw [get_app l]; split; rw [Nat.mod_eq_of_lt ‹_›, Nat.div_eq_of_lt ‹_›, pow_zero, mul_one]
      rw [i.2 _ (by omega), ev_map (by simp), ev_mul, show j / 4 = (j - 4) / 4 + 1 by omega, show (j - 4) % 4 = j % 4 by omega]; ring
  cases n; simp [pows]
  next n =>
  have := k (mat (g * g * g * g)) (n / 4 + 1) [g * g, g * g * g, g * g * g * g, g * g * g * g * g] rfl
  rw [pows, show (n + 1 + 3) / 4 = n / 4 + 1 by omega, it_eq _ (n / 4)]
  refine ⟨List.length_take_of_le (le_trans (by omega) this.1.ge), fun j u => Eq.trans (by congr 1; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, u, if_true]; rfl) ((this.2 j (by omega)).trans ?_)⟩
  conv_rhs => rw [← Nat.div_add_mod j 4]
  have : j % 4 < 4 := by omega
  generalize j % 4 = c at this; interval_cases c <;> simp <;> ring
/-- x^(2^32) on k, fixing Y -/
noncomputable def barF : FF →+* FF := AdjoinRoot.lift (oF.comp (iterateFrobenius KK 2 32)) yF (by simpa [fF] using yF3)
theorem bar_ek (a) : barF (ek a) = φ (ek a) := (AdjoinRoot.lift_of _).trans (map_pow oF _ _)
theorem bar_y : barF yF = yF := AdjoinRoot.lift_root _
theorem bar_bar (x) : barF (barF x) = x := by
  obtain ⟨t, rfl⟩ := HiddenFolds.iF_sur x
  have : ∀ a, barF (barF (ek a)) = ek a := fun a => by rw [bar_ek]; exact (map_pow barF _ _).trans (by rw [bar_ek]; exact HiddenFolds.ek_64 a)
  simp only [iF_ek, map_add, map_mul, map_pow, this, bar_y]
@[simp] theorem ev_bar (x) : ev ρ (bar x) = barF (ev ρ x) := by
  have : ∀ n, (Nat.repeat (fun y : F => let o := dt [y] [y] 0 1; (⟨o.a, x2 o.b o.c, o.b⟩ : F)) n x).v ρ = ⟨sq n (x.a.v ρ), sq n (x.b.v ρ), sq n (x.c.v ρ)⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.repeat]; generalize Nat.repeat _ n x = y at ih ⊢
      have o : (dt [y] [y] 0 1).v ρ = fmul (y.v ρ) (y.v ρ) := iF_inj ((ev_dt1 y y 0 1).trans (by rw [ev_0, add_zero, iF_mul]; rfl))
      rw [ih] at o; simp only [F.v, fmul, T.mk.injEq, v_x2] at o ⊢; simp only [o, SignatureRow.sq, Nat.repeat]; refine ⟨?_, ?_, ?_⟩ <;> kr
  have s : ∀ n a, ek (sq n a) = ek a ^ 2 ^ n := fun n a => by induction n with | zero => simp [SignatureRow.sq, Nat.repeat] | succ n ih => rw [pow_succ, pow_mul, ← ih, _root_.sq, ← ek_mul]; rfl
  rw [bar, ev_mat, ev, this, ev_def]; simp only [iF_ek, s, map_add, map_mul, map_pow, bar_ek, bar_y]; rfl
#print axioms ev_bar
end CompiledCircuits.ShortChildVerifier
