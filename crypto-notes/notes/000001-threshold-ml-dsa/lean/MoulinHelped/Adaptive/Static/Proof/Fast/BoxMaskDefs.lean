-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxMaskDefs`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxBase
import MoulinHelped.Proof.MacField
open Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

abbrev Two' := K × MacField.Kq
abbrev Keys := K × (ℕ → MacField.Kq)
def keys (u : Vals) : Keys := ((MacField.wide u).1, fun e => if e < 192 then (MacField.element u e).2 else 0)
def off (n τ : ℕ) : ℕ × ℕ := (4 + 1284 * τ, 1536 + (8 + 8 * n) * τ)
def elt (n τ e : ℕ) (u : Vals) : Two' := MacField.element (skip (off n τ) u) e
def put (n τ : ℕ) (y : ℕ → Two') : Vals := cat (off n τ) 0 (cut (1284, 8 + 8 * n)
  fun g => (nth (MacField.coords (y (g / 4)).1) (g % 4), nth (MacField.coordsq (y (g / 8)).2) (g % 8)))
def dot (χ : ℕ → MacField.Kq) (x : Vals) : MacField.Kq := ∑ e ∈ range 192, χ e * (MacField.element x e).2
variable {n τ τ' e : ℕ} {y y' : ℕ → Two'} {u u' : Vals}
theorem element_fst (v : Vals) (k : ℕ) : (MacField.element v k).1 = ofCoords fun c => (v (4 * k + c)).1 := rfl
theorem element_snd (v : Vals) (k : ℕ) : (MacField.element v k).2 = MacField.coordsq.symm fun c => (v (8 * k + c)).2 := rfl
theorem element_sum (v v' : Vals) (k : ℕ) : MacField.element (v + v') k = MacField.element v k + MacField.element v' k :=
  MacField.wide_add (skip (4 * k, 8 * k) v) (skip (4 * k, 8 * k) v')
theorem put_fst (k : ℕ) : (put n τ y k).1 = if (off n τ).1 ≤ k ∧ k < (off n τ).1 + 1284 then
    nth (MacField.coords (y ((k - (off n τ).1) / 4)).1) ((k - (off n τ).1) % 4) else 0 := by
  simp only [put, cat, cut]; split_ifs <;> first | rfl | omega
theorem put_snd (k : ℕ) : (put n τ y k).2 = if (off n τ).2 ≤ k ∧ k < (off n τ).2 + (8 + 8 * n) then
    nth (MacField.coordsq (y ((k - (off n τ).2) / 8)).2) ((k - (off n τ).2) % 8) else 0 := by
  simp only [put, cat, cut]; split_ifs <;> first | rfl | omega
theorem nth_plus {V : Type} [AddMonoid V] {m : ℕ} (f g : Fin m → V) (i : ℕ) : nth (f + g) i = nth f i + nth g i := by
  unfold nth; split_ifs <;> simp
theorem nth_nil {V : Type} [Zero V] {m : ℕ} (i : ℕ) : nth (0 : Fin m → V) i = 0 := by unfold nth; split_ifs <;> rfl
theorem keys_add : keys (u + u') = keys u + keys u' := Prod.ext (show (MacField.wide (u + u')).1 = _ by rw [MacField.wide_add]; rfl) (funext fun e => by
  simp only [keys, Prod.snd_add, Pi.add_apply, element_sum]; split_ifs <;> simp)
theorem elt_add : elt n τ e (u + u') = elt n τ e u + elt n τ e u' := element_sum (skip (off n τ) u) (skip (off n τ) u') e
theorem put_add : put n τ (y + y') = put n τ y + put n τ y' := funext fun k => Prod.ext
  (by simp only [Pi.add_apply, Prod.fst_add, put_fst, map_add, nth_plus]; split_ifs <;> simp)
  (by simp only [Pi.add_apply, Prod.snd_add, put_snd, map_add, nth_plus]; split_ifs <;> simp)
theorem put_congr (h1 : ∀ e ≤ 320, (y e).1 = (y' e).1) (h2 : ∀ e ≤ n, (y e).2 = (y' e).2) : put n τ y = put n τ y' := funext fun k => Prod.ext
  (by rw [put_fst, put_fst]; split_ifs with h; exacts [by rw [h1 _ (by omega)], rfl])
  (by rw [put_snd, put_snd]; split_ifs with h; exacts [by rw [h2 _ (by omega)], rfl])
theorem put_zero : put n τ 0 = 0 := funext fun k => Prod.ext (by simp [put_fst, nth_nil]) (by simp [put_snd, nth_nil])
theorem keys_put : keys (put n τ y) = 0 := by
  refine Prod.ext ?_ (funext fun e => ?_)
  · show ofCoords (fun c : Fin 4 => (put n τ y c).1) = 0
    rw [show (fun c : Fin 4 => (put n τ y c).1) = 0 from funext fun c => by
      rw [put_fst, if_neg (by have := c.2; simp only [off]; omega)]; rfl, map_zero]
  · show (if e < 192 then _ else 0) = (0 : MacField.Kq)
    split_ifs with h
    · rw [element_snd, show (fun c : Fin 8 => (put n τ y (8 * e + c)).2) = 0 from funext fun c => by
        rw [put_snd, if_neg (by have := c.2; simp only [off]; omega)]; rfl, map_zero]
    · rfl
theorem elt_put1 (h : e ≤ 320) : (elt n τ' e (put n τ y)).1 = if τ' = τ then (y e).1 else 0 := by
  show ofCoords (fun c : Fin 4 => (put n τ y ((off n τ').1 + (4 * e + c))).1) = _
  split_ifs with hτ
  · subst hτ
    rw [show (fun c : Fin 4 => (put n τ' y ((off n τ').1 + (4 * e + c))).1) = MacField.coords (y e).1 from funext fun c => by
      have := c.2
      rw [put_fst, if_pos (by omega), Nat.add_sub_cancel_left, show (4 * e + c) / 4 = e by omega,
        show (4 * e + c) % 4 = c by omega, nth_fin]]
    exact MacField.coords.symm_apply_apply _
  · rw [show (fun c : Fin 4 => (put n τ y ((off n τ').1 + (4 * e + c))).1) = 0 from funext fun c => by
      rw [put_fst, if_neg (by have := c.2; simp only [off]; omega)]; rfl, map_zero]
theorem elt_put2 (h : e ≤ n) : (elt n τ' e (put n τ y)).2 = if τ' = τ then (y e).2 else 0 := by
  show MacField.coordsq.symm (fun c : Fin 8 => (put n τ y ((off n τ').2 + (8 * e + c))).2) = _
  split_ifs with hτ
  · subst hτ
    rw [show (fun c : Fin 8 => (put n τ' y ((off n τ').2 + (8 * e + c))).2) = MacField.coordsq (y e).2 from funext fun c => by
      have := c.2
      rw [put_snd, if_pos (by omega), Nat.add_sub_cancel_left, show (8 * e + c) / 8 = e by omega,
        show (8 * e + c) % 8 = c by omega, nth_fin]]
    exact MacField.coordsq.symm_apply_apply _
  · rw [show (fun c : Fin 8 => (put n τ y ((off n τ').2 + (8 * e + c))).2) = 0 from funext fun c => by
      refine (put_snd _).trans (if_neg ?_)
      have := c.2
      simp only [off]
      rcases Nat.lt_or_gt_of_ne hτ with h' | h'
      · have := Nat.mul_le_mul_left (8 + 8 * n) (Nat.succ_le_of_lt h'); rw [Nat.mul_succ] at this; omega
      · have := Nat.mul_le_mul_left (8 + 8 * n) (Nat.succ_le_of_lt h'); rw [Nat.mul_succ] at this; omega, map_zero]
theorem cut_put (h : τ < 32) (hn : n ≤ 128) : cut (2 ^ 16, 2 ^ 16) (put n τ y) = put n τ y := funext fun k => by
  have h1 : (8 + 8 * n) * (τ + 1) ≤ (8 + 8 * 128) * 32 := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_succ] at h1
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with hk
  · rfl
  · rw [put_fst, if_neg (by simp only [off]; omega)]
  · rfl
  · rw [put_snd, if_neg (by simp only [off]; omega)]
abbrev Noise (G : Setup) := Fin G.maxRuns → Guards
instance : Fintype (Noise G) := have : Finite Guards := inferInstance; .ofFinite _
def base (ν : Noise G) (no : ℕ) : Vals := nth (nth ν no)
def lone (no : ℕ) (x : Vals) : Noise G := fun i k => if i.val = no then x k else 0
theorem base_add (ν ν' : Noise G) (no : ℕ) : base (ν + ν') no = base ν no + base ν' no := funext fun k => by simp only [base, nth_plus, Pi.add_apply]
theorem base_lone {no : ℕ} (h : no < G.maxRuns) (no' : ℕ) (x : Vals) :
    base (lone no x : Noise G) no' = if no' = no then cut (2 ^ 16, 2 ^ 16) x else 0 := funext fun k => by
  by_cases e : no' = no
  · subst e
    rw [if_pos rfl, base, nth_eq _ no', dif_pos h, nth_eq]
    simp only [cut, lone]
    split_ifs <;> rfl
  · rw [if_neg e, base, nth_eq _ no']
    split_ifs
    · rw [nth_eq]; simp only [lone, if_neg e]; split_ifs <;> rfl
    · exact nth_nil _
theorem mean_open {no : ℕ} (h : no < G.maxRuns) (g : (ℕ → Vals) → ℝ≥0∞) : avg (unif (Noise G)) (fun ν => avg (unif Guards) fun u =>
    g (update (base ν) no (nth u))) = avg (unif (Noise G)) fun ν => g (base ν) := by
  let i : Fin G.maxRuns := ⟨no, h⟩
  let e : Noise G × Guards ≃ Noise G × Guards :=
    Involutive.toPerm (fun x => (update x.1 i x.2, x.1 i)) fun x => by simp
  have up (ν : Noise G) (u : Guards) : update (base ν) no (nth u) = base (update ν i u) := funext fun k => by
    by_cases e : k = no
    · subst e; rw [update_self, base, nth_eq _ k, dif_pos h, update_self]
    · rw [update_of_ne e, base, base, nth_eq _ k, nth_eq _ k]
      split_ifs
      exacts [by rw [update_of_ne fun x => e (congrArg Fin.val x)], rfl]
  have := Up.mean_unif_equiv e fun x => g (base x.1)
  rw [Up.mean_unif_prod, Up.mean_unif_prod] at this
  simp only [up, Up.mean_const] at this ⊢
  exact this
theorem element_zero1 (v : Vals) (b : ℕ) : (MacField.element v b).1 = 0 ↔ ∀ g < 4, (v (4 * b + g)).1 = 0 := by
  rw [element_fst, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h g hg => congrFun h ⟨g, hg⟩, fun h => funext fun c => h c c.2⟩
theorem element_zero2 (v : Vals) (b : ℕ) : (MacField.element v b).2 = 0 ↔ ∀ g < 8, (v (8 * b + g)).2 = 0 := by
  rw [element_snd, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h g hg => congrFun h ⟨g, hg⟩, fun h => funext fun c => h c c.2⟩
theorem hit {S : Type} [Fintype S] [AddCommGroup S] (φ : Noise G → S) (T : S → Noise G) (h : ∀ δ ν, φ (ν + T δ) = φ ν + δ) :
    avg (unif (Noise G)) (fun ν => if φ ν = 0 then 1 else 0) ≤ (Fintype.card S : ℝ≥0∞)⁻¹ := by
  rw [mean_resample φ (fun δ _ => T δ) (fun _ _ _ => rfl) (fun u _ => if u = 0 then 1 else 0) fun δ ν => by rw [h]]
  simp only [Up.mean_const]
  exact (Up.mean_unif_point 0).le
theorem hit_alpha {no : ℕ} (h : no < G.maxRuns) {D : K} (hD : D ≠ 0) (x : K) :
    avg (unif (Noise G)) (fun ν => if (keys (base ν no)).1 * D + x = 0 then 1 else 0) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  convert hit (fun ν => (keys (base ν no)).1 * D + x) (fun δ => lone no (MacField.narrow (δ / D, 0))) fun δ ν => ?_
  rw [base_add, keys_add, base_lone h, if_pos rfl, MacField.cut_narrow (by norm_num) (by norm_num), Prod.fst_add,
    show (keys (MacField.narrow (δ / D, 0))).1 = δ / D from congrArg Prod.fst (MacField.wide_narrow (δ / D, 0)), add_mul, div_mul_cancel₀ _ hD]
  ring
theorem hit_chi {no : ℕ} (h : no < G.maxRuns) {Δ : Vals} (hΔ : ¬ ∀ g < 1536, (Δ g).2 = 0) (x : MacField.Kq) :
    avg (unif (Noise G)) (fun ν => if dot (keys (base ν no)).2 Δ + x = 0 then 1 else 0) ≤ (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ := by
  obtain ⟨g, hg, hne⟩ : ∃ g < 1536, (Δ g).2 ≠ 0 := by simpa using hΔ
  have he : (MacField.element Δ (g / 8)).2 ≠ 0 := fun e => hne (by
    have := (element_zero2 Δ (g / 8)).1 e (g % 8) (by omega); rwa [Nat.div_add_mod] at this)
  let X (y : MacField.Kq) : Vals := cut (2 ^ 16, 2 ^ 16) (cat (0, 8 * (g / 8)) 0 (MacField.narrow (0, y)))
  have hX (y : MacField.Kq) (e : ℕ) (h : e < 192) : (MacField.element (X y) e).2 = if e = g / 8 then y else 0 := by
    rw [element_snd]
    split_ifs with h'
    · rw [show (fun c : Fin 8 => (X y (8 * e + c)).2) = MacField.coordsq y from funext fun c => by
        have := c.2
        simp only [X, cut, cat, MacField.narrow]
        rw [if_pos (by omega), if_neg (by omega), show 8 * e + c - 8 * (g / 8) = c by omega, nth_fin]]
      exact MacField.coordsq.symm_apply_apply _
    · rw [show (fun c : Fin 8 => (X y (8 * e + c)).2) = 0 from funext fun c => by
        have := c.2
        simp only [X, cut, cat, MacField.narrow, nth_eq]
        split_ifs <;> first | rfl | omega, map_zero]
  convert hit (fun ν => dot (keys (base ν no)).2 Δ + x)
    (fun δ => lone no (cat (0, 8 * (g / 8)) 0 (MacField.narrow (0, δ / (MacField.element Δ (g / 8)).2)))) fun δ ν => ?_
  rw [base_add, keys_add, base_lone h, if_pos rfl, Prod.snd_add, dot, dot]
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  rw [sum_eq_single (g / 8) (f := fun e => (keys (X _)).2 e * _) (fun e he' hn => by
      simp only [keys, if_pos (mem_range.1 he'), hX _ _ (mem_range.1 he'), if_neg hn, zero_mul])
    (fun hn => absurd (mem_range.2 (by omega)) hn)]
  simp only [keys, if_pos (show g / 8 < 192 by omega), hX _ _ (show g / 8 < 192 by omega), if_true, div_mul_cancel₀ _ he]
  ring
theorem dot_zero (χ : ℕ → MacField.Kq) {Δ : Vals} (h : ∀ g < 1536, (Δ g).2 = 0) : dot χ Δ = 0 := sum_eq_zero fun e he => by
  rw [(element_zero2 Δ e).2 fun g hg => h _ (by have := mem_range.1 he; omega), mul_zero]

def field (l : List ℕ) (s : ℕ × ℕ) (x : ℕ → ℕ → Two') : Vals := rows l (4 * s.1, 8 * s.2) fun τ => MacField.byCoef s (x τ)
def pick (s : ℕ × ℕ) (v : Vals) (b j : ℕ) : Two' := MacField.wide fun c => ((v (4 * s.1 * b + s.1 * c + j)).1, (v (8 * s.2 * b + s.2 * c + j)).2)
variable {l : List ℕ} {s : ℕ × ℕ} {x x' : ℕ → ℕ → Two'} {j : ℕ}
theorem byTry_in {V : Type} [Zero V] {m k : ℕ} (h : k < m * l.length) (f : ℕ → ℕ → V) :
    byAttempt l m f k = f (l.getD (k / m) 0) (k % m) ∧ l.getD (k / m) 0 ∈ l ∧ 0 < m := by
  have h0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have hl : k / m < l.length := (Nat.div_lt_iff_lt_mul h0).2 (by rwa [mul_comm])
  rw [byAttempt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  exact ⟨rfl, List.getElem_mem hl, h0⟩
theorem rows_fst (n : ℕ × ℕ) (y : ℕ → Vals) (k : ℕ) :
    (rows l n y k).1 = if k < n.1 * l.length then (y (l.getD (k / n.1) 0) (k % n.1)).1 else 0 := by
  simp only [rows, cut]; split_ifs with h
  exacts [(byTry_in h _).1, rfl]
theorem rows_snd (n : ℕ × ℕ) (y : ℕ → Vals) (k : ℕ) :
    (rows l n y k).2 = if k < n.2 * l.length then (y (l.getD (k / n.2) 0) (k % n.2)).2 else 0 := by
  simp only [rows, cut]; split_ifs with h
  exacts [(byTry_in h _).1, rfl]
theorem byCoef_fst (y : ℕ → Two') {k : ℕ} (h : k < 4 * s.1) : (MacField.byCoef s y k).1 = nth (MacField.coords (y (k % s.1)).1) (k / s.1) := if_pos h
theorem byCoef_snd (y : ℕ → Two') {k : ℕ} (h : k < 8 * s.2) : (MacField.byCoef s y k).2 = nth (MacField.coordsq (y (k % s.2)).2) (k / s.2) := if_pos h
theorem field_fst (k : ℕ) : (field l s x k).1 = if k < 4 * s.1 * l.length then
    nth (MacField.coords (x (l.getD (k / (4 * s.1)) 0) (k % (4 * s.1) % s.1)).1) (k % (4 * s.1) / s.1) else 0 := by
  rw [field, rows_fst]; split_ifs with h
  exacts [byCoef_fst _ (Nat.mod_lt _ (byTry_in (V := ℕ) h 0).2.2), rfl]
theorem field_snd (k : ℕ) : (field l s x k).2 = if k < 8 * s.2 * l.length then
    nth (MacField.coordsq (x (l.getD (k / (8 * s.2)) 0) (k % (8 * s.2) % s.2)).2) (k % (8 * s.2) / s.2) else 0 := by
  rw [field, rows_snd]; split_ifs with h
  exacts [byCoef_snd _ (Nat.mod_lt _ (byTry_in (V := ℕ) h 0).2.2), rfl]
theorem place {d m b c j L : ℕ} (hc : c < d) (hj : j < m) (hb : b < L) : let k := d * m * b + m * c + j
    k < d * m * L ∧ k / (d * m) = b ∧ k % (d * m) % m = j ∧ k % (d * m) / m = c := by
  intro k
  have h1 : m * c + j < d * m := by
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hc); rw [Nat.mul_succ, mul_comm m d] at this; omega
  have h2 : k % (d * m) = m * c + j := by rw [show k = d * m * b + (m * c + j) from add_assoc .., Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  refine ⟨?_, ?_, by rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj], by rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]⟩
  · have := Nat.mul_le_mul_left (d * m) (Nat.succ_le_of_lt hb); rw [Nat.mul_succ] at this; omega
  · rw [show k = d * m * b + (m * c + j) from add_assoc .., Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
theorem getD_idxOf (h : τ ∈ l) : l.getD (l.idxOf τ) 0 = τ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]; rfl
theorem idxOf_getD (nd : l.Nodup) {b : ℕ} (h : b < l.length) : l.idxOf (l.getD b 0) = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact nd.idxOf_getElem b h
theorem field_congr (h1 : ∀ τ ∈ l, ∀ j < s.1, (x τ j).1 = (x' τ j).1) (h2 : ∀ τ ∈ l, ∀ j < s.2, (x τ j).2 = (x' τ j).2) :
    field l s x = field l s x' := funext fun k => by
  refine Prod.ext ?_ ?_
  · rw [field_fst, field_fst]; split_ifs with h
    · have := (byTry_in (V := ℕ) h 0).2
      rw [h1 _ this.1 _ (Nat.mod_lt _ (by omega))]
    · rfl
  · rw [field_snd, field_snd]; split_ifs with h
    · have := (byTry_in (V := ℕ) h 0).2
      rw [h2 _ this.1 _ (Nat.mod_lt _ (by omega))]
    · rfl
theorem field_add : field l s (x + x') = field l s x + field l s x' := funext fun k => Prod.ext
  (by simp only [Pi.add_apply, Prod.fst_add, field_fst, map_add, nth_plus]; split_ifs <;> simp)
  (by simp only [Pi.add_apply, Prod.snd_add, field_snd, map_add, nth_plus]; split_ifs <;> simp)
theorem pick_field1 (_ : l.Nodup) (h : τ ∈ l) (hj : j < s.1) : (pick s (field l s x) (l.idxOf τ) j).1 = (x τ j).1 := by
  show ofCoords (fun c : Fin 4 => (field l s x (4 * s.1 * l.idxOf τ + s.1 * c + j)).1) = _
  rw [show (fun c : Fin 4 => (field l s x (4 * s.1 * l.idxOf τ + s.1 * c + j)).1) = MacField.coords (x τ j).1 from funext fun c => by
    obtain ⟨a, b, d, e⟩ := place c.2 hj (List.idxOf_lt_length_of_mem h)
    rw [field_fst, if_pos a, b, d, e, getD_idxOf h, nth_fin]]
  exact MacField.coords.symm_apply_apply _
theorem pick_field2 (_ : l.Nodup) (h : τ ∈ l) (hj : j < s.2) : (pick s (field l s x) (l.idxOf τ) j).2 = (x τ j).2 := by
  show MacField.coordsq.symm (fun c : Fin 8 => (field l s x (8 * s.2 * l.idxOf τ + s.2 * c + j)).2) = _
  rw [show (fun c : Fin 8 => (field l s x (8 * s.2 * l.idxOf τ + s.2 * c + j)).2) = MacField.coordsq (x τ j).2 from funext fun c => by
    obtain ⟨a, b, d, e⟩ := place c.2 hj (List.idxOf_lt_length_of_mem h)
    rw [field_snd, if_pos a, b, d, e, getD_idxOf h, nth_fin]]
  exact MacField.coordsq.symm_apply_apply _
theorem pick_add (v v' : Vals) (b : ℕ) : pick s (v + v') b j = pick s v b j + pick s v' b j := by
  rw [pick, pick, pick, ← MacField.wide_add]; rfl
theorem pick_one1 (h : s.1 = 1) (v : Vals) (b : ℕ) : (pick s v b 0).1 = (MacField.element v b).1 := by
  rw [element_fst]; simp only [pick, MacField.wide, h, mul_one, one_mul, add_zero]
theorem pick_one2 (h : s.2 = 1) (v : Vals) (b : ℕ) : (pick s v b 0).2 = (MacField.element v b).2 := by
  rw [element_snd]; simp only [pick, MacField.wide, h, mul_one, one_mul, add_zero]
theorem cut_field (hl : l.length ≤ 32) (h1 : s.1 ≤ 320) (h2 : s.2 ≤ 128) : cut (2 ^ 21, 2 ^ 21) (field l s x) = field l s x := funext fun k => by
  have a : 4 * s.1 * l.length ≤ 4 * 320 * 32 := Nat.mul_le_mul (by omega) hl
  have b : 8 * s.2 * l.length ≤ 8 * 128 * 32 := Nat.mul_le_mul (by omega) hl
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with hk
  · rfl
  · rw [field_fst, if_neg (by omega)]
  · rfl
  · rw [field_snd, if_neg (by omega)]
theorem gap_zero (c : Call G) (gv : ℕ → Option Fp) (e : Fp) (τ : ℕ) : c.gap gv e τ = 0 ↔ e = 0 ∧ c.acc gv τ = 1 := by
  have b0 : (basisK 0 : K) = 1 := by simp [basisK]; exact pow_zero _
  have b1 : (basisK 1 : K) = AdjoinRoot.root _ := by simp [basisK]; exact pow_one _
  have e1 : c.gap gv e τ = (-e) • basisK 0 + (c.acc gv τ - 1) • basisK 1 := by
    rw [b0, b1, Call.gap, Algebra.smul_def, Algebra.smul_def, map_sub, map_one, mul_one, mul_comm]
  refine ⟨fun h => ?_, fun h => by rw [e1, h.1, h.2, neg_zero, sub_self, zero_smul, zero_smul, add_zero]⟩
  rw [e1] at h
  have h0 := congrArg (basisK.repr · 0) h
  have h1 := congrArg (basisK.repr · 1) h
  simp at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (c : Call G) (b : Box G)
def Call.size : ℕ × ℕ := match stage c.step with | 1 => (0, 1) | 2 => (1, #c.dg.task.signers) | 3 => (320, 0) | _ => (0, 0)
def Call.start : ℕ × ℕ := match stage c.step with | 1 => (0, 0) | 2 => (0, 1) | _ => (1, 0)
def Step.gvs : Step → ℕ → Option Fp | .accept gv | .release gv => gv | _ => fun _ => none
def Box.delta (τ : ℕ) : Vals := skip (0, 1536 * c.ts.idxOf τ) (-b.err c (stage c.step - 1))
def Call.got (τ : ℕ) : Two' := MacField.element (c.dg.past.headD {}).sum (c.live.idxOf τ)
def mult (u : Vals) (τ : ℕ) : Two' := let x := elt #c.dg.task.signers τ 0 u + c.got τ
  match stage c.step with | 1 => (0, -1) | 2 => (-1, x.2) | _ => (x.1, 0)
def plus (κ : Keys) (τ : ℕ) : Two' := match stage c.step with
  | 1 => (0, dot κ.2 (b.delta c τ)) | 2 => (κ.1 * c.gap (Step.gvs c.step) (b.err c 0 (c.live.idxOf τ)).1 τ, 0) | _ => 0
def Bare (τ : ℕ) : Prop × Prop := let i := c.live.idxOf τ
  match stage c.step with
  | 1 => (True, False) | 2 => (False, b.True c τ ∧ (MacField.element (b.err c 0) i).2 = 0)
  | _ => (b.True c τ ∧ (b.err c 1 i).1 = 0 ∧ (MacField.element (b.err c 0) i).1 = 0 ∧ c.acc (Step.gvs c.step) τ = 1, True)
def masked (τ : ℕ) (x : Two') : Two' := (if (Bare c b τ).1 then 0 else x.1, if (Bare c b τ).2 then 0 else x.2)
variable {c}
theorem rows_congr {n : ℕ × ℕ} {y y' : ℕ → Vals} (h1 : ∀ τ, ∀ g < n.1, (y τ g).1 = (y' τ g).1)
    (h2 : ∀ τ, ∀ g < n.2, (y τ g).2 = (y' τ g).2) : rows l n y = rows l n y' := funext fun k => by
  refine Prod.ext ?_ ?_
  · rw [rows_fst, rows_fst]; split_ifs with h
    exacts [h1 _ _ (Nat.mod_lt _ (byTry_in (V := ℕ) h 0).2.2), rfl]
  · rw [rows_snd, rows_snd]; split_ifs with h
    exacts [h2 _ _ (Nat.mod_lt _ (byTry_in (V := ℕ) h 0).2.2), rfl]
theorem field_none : field l (0, 0) x = 0 := funext fun k => Prod.ext (by simp [field_fst]) (by simp [field_snd])
theorem elt_zero : elt n τ 0 u = MacField.wide (skip (off n τ) u) := congrArg MacField.wide (funext fun k => by simp [skip])
theorem nth_minus {V : Type} [AddGroup V] {m : ℕ} (f g : Fin m → V) (i : ℕ) : nth (f - g) i = nth f i - nth g i := by
  unfold nth; split_ifs <;> simp
theorem unplace (d m k : ℕ) : d * m * (k / (d * m)) + m * (k % (d * m) / m) + k % (d * m) % m = k := by
  rw [add_assoc, Nat.div_add_mod, Nat.div_add_mod]
theorem masked_fst (nd : l.Nodup) (v : Vals) (k : ℕ) : (field l s (fun τ j => masked c b τ (pick s v (l.idxOf τ) j)) k).1 =
    if k < 4 * s.1 * l.length then (if (Bare c b (l.getD (k / (4 * s.1)) 0)).1 then 0 else (v k).1) else 0 := by
  rw [field_fst]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  have h0 := (byTry_in (V := ℕ) h 0).2.2
  have hc : k % (4 * s.1) / s.1 < 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.mod_lt _ h0)
  rw [idxOf_getD nd ((Nat.div_lt_iff_lt_mul h0).2 (by rwa [mul_comm]))]
  simp only [masked]
  split_ifs
  · rw [map_zero, nth_nil]
  · rw [nth_eq, dif_pos hc]
    simp only [pick, MacField.wide, LinearEquiv.apply_symm_apply, unplace]
theorem masked_snd (nd : l.Nodup) (v : Vals) (k : ℕ) : (field l s (fun τ j => masked c b τ (pick s v (l.idxOf τ) j)) k).2 =
    if k < 8 * s.2 * l.length then (if (Bare c b (l.getD (k / (8 * s.2)) 0)).2 then 0 else (v k).2) else 0 := by
  rw [field_snd]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  have h0 := (byTry_in (V := ℕ) h 0).2.2
  have hc : k % (8 * s.2) / s.2 < 8 := (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.mod_lt _ h0)
  rw [idxOf_getD nd ((Nat.div_lt_iff_lt_mul h0).2 (by rwa [mul_comm]))]
  simp only [masked]
  split_ifs
  · rw [map_zero, nth_nil]
  · rw [nth_eq, dif_pos hc]
    simp only [pick, MacField.wide, LinearEquiv.apply_symm_apply, unplace]
theorem wide_guard (t : Task G) : MacField.wide (macOf t τ fun _ => u) = elt #t.signers τ 0 u := elt_zero.symm
theorem guarded_fst (t : Task G) (X : Two') {g : ℕ} (h : g < 4 * 320) :
    (macTimes t τ (fun _ => u) X g).1 = nth (MacField.coords (X.1 * (elt #t.signers τ (g % 320 + 1) u).1)) (g / 320) :=
  (byCoef_fst (s := (320, #t.signers)) _ h).trans (congrArg (fun z => nth (MacField.coords z) (g / 320)) (mul_comm _ _))
theorem guarded_snd (t : Task G) (X : Two') {g : ℕ} (h : g < 8 * #t.signers) :
    (macTimes t τ (fun _ => u) X g).2 = nth (MacField.coordsq (X.2 * (elt #t.signers τ (g % #t.signers + 1) u).2)) (g / #t.signers) :=
  (byCoef_snd (s := (320, #t.signers)) _ h).trans (congrArg (fun z => nth (MacField.coordsq z) (g / #t.signers)) (mul_comm _ _))
theorem narrow_ofQ (z : K) (f : ℕ → Fq) (g : ℕ) : (MacField.narrow (z, 0) + ofQ f) g = (nth (MacField.coords z) g, f g) :=
  Prod.ext (add_zero _) (by simp [MacField.narrow, ofQ, nth_nil])
theorem ite_iff {V : Type} {p p' : Prop} {_ : Decidable p} {_ : Decidable p'} (h : p ↔ p') (x y : V) :
    (if p then x else y) = if p' then x else y := if_congr h rfl rfl
theorem Call.Formed.steps (F : c.Formed) :
    (∃ A i, c.step = .w A i) ∨ (∃ x, c.step = .testValue x) ∨ (∃ gv, c.step = .accept gv) ∨ ∃ gv, c.step = .release gv := by
  have st := F.stage.1
  rcases e : c.step with _ | _ | _ | x | gv | gv | _ <;> rw [e] at st
  exacts [(Nat.not_succ_le_self 3 st).elim, (Nat.not_succ_le_self 3 st).elim, .inl ⟨_, _, rfl⟩, .inr (.inl ⟨_, rfl⟩),
    .inr (.inr (.inl ⟨_, rfl⟩)), .inr (.inr (.inr ⟨_, rfl⟩)), (Nat.not_succ_le_self 3 st).elim]
theorem real_eq (F : c.Formed) (v : Vals) : real c b v = let u := b.guards c.no; let n := #c.dg.task.signers
    field c.live c.size fun τ j => mult c u τ * ((elt n τ (j + c.start.1) u).1, (elt n τ (j + c.start.2) u).2) + plus c b (keys u) τ := by
  dsimp only
  rcases F.steps with ⟨A, i, e⟩ | ⟨x, e⟩ | ⟨gv, e⟩ | ⟨gv, e⟩
  · simp only [real, Call.size, e, stage]; exact field_none.symm
  · simp only [real, Call.size, Call.start, mult, plus, Box.delta, e, stage, field]
    refine rows_congr (fun _ _ h => absurd h (by omega)) fun τ g hg => ?_
    have hg : g < 8 := hg
    rw [byCoef_snd _ hg, Nat.mod_one, Nat.div_one, Prod.snd_add, Prod.snd_mul, neg_one_mul, neg_add_eq_sub, map_sub, nth_minus,
      dot, sum_congr rfl fun e he => by simp only [keys, if_pos (mem_range.1 he)]; rfl]
    refine congrArg₂ (· - ·) (by simp only [inner, MacField.narrow, Nat.sub_self]) ?_
    rw [elt_zero, nth_eq, dif_pos hg]
    simp only [MacField.wide, LinearEquiv.apply_symm_apply]; rfl
  · simp only [real, Call.size, Call.start, mult, plus, Call.got, Step.gvs, e, stage, field]
    refine rows_congr (fun τ g hg => ?_) fun τ g hg => ?_
    · rw [byCoef_fst _ hg, Nat.mod_one, Nat.div_one, narrow_ofQ, wide_guard, Prod.fst_add, Prod.fst_mul, neg_one_mul, neg_add_eq_sub]
      rfl
    · rw [byCoef_snd _ hg, narrow_ofQ, guarded_snd _ _ hg, wide_guard, Prod.snd_add (_ * _), Prod.snd_mul, add_zero]
  · simp only [real, Call.size, Call.start, mult, plus, Call.got, e, stage, field]
    refine rows_congr (fun τ g hg => ?_) fun _ _ h => absurd h (by omega)
    rw [byCoef_fst _ hg, guarded_fst _ _ hg, wide_guard, add_zero, Prod.fst_mul]
theorem ideal_eq (F : c.Formed) (v : Vals) :
    ideal c b v = field c.live c.size fun τ j => masked c b τ (pick c.size v (c.live.idxOf τ) j) := by
  have nd := live_nodup F
  have at' {m k : ℕ} (h : k < m * c.live.length) : c.live.idxOf (c.live.getD (k / m) 0) = k / m :=
    idxOf_getD nd ((Nat.div_lt_iff_lt_mul (byTry_in (V := ℕ) h 0).2.2).2 (by rwa [mul_comm]))
  funext k
  refine Prod.ext (Eq.trans ?_ (masked_fst b nd v k).symm) (Eq.trans ?_ (masked_snd b nd v k).symm)
  all_goals
    rcases F.steps with ⟨A, i, e⟩ | ⟨x, e⟩ | ⟨gv, e⟩ | ⟨gv, e⟩
    all_goals simp only [ideal, Call.size, Bare, Step.gvs, e, stage, cut]
  · simp
  · simp
  · simp
  · refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    rw [at' h, apply_ite Prod.fst]
    exact ite_iff (by rw [element_zero1]) _ _
  · simp
  · simp
  · refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    rw [at' h]
    exact ite_iff (by rw [element_zero2]) _ _
  · simp
end MoulinHelped.Adaptive.Brief
