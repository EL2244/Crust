import Graupel.Keygen.Program.Proof.Reads
/-! # What a consistent account says -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp)
open Moulin.Engine (Setup Account Results Var Form Rounds)
open MoulinUnaided.Engine (Consistent)
variable {G : Setup}

/-! ## Formulas on true values -/
/-- The cells of the 95 ciphertexts and the 108 pairs, and their places. -/
def Used : Var → Prop := Sum.elim (·.1.val < 95) (·.1.val < 108)
def placeOf : Var → ℕ := Sum.elim (fun x => 16384 * x.1.val + x.2.val) fun x => 16384 * (95 + x.1.val) + x.2.val
theorem form_at (f : Val) (v : Var) : (form f).1 v = if Used v then f (Pi.single (placeOf v) 1) else 0 := by
  rcases v with x | x <;> exact ite_congr rfl (fun _ => rfl) fun _ => rfl
theorem placeOf_lt {v : Var} (h : Used v) : placeOf v < one := by
  rcases v with x | x <;> simp only [Used, placeOf, one, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> omega
theorem placeOf_inj {v w : Var} (hv : Used v) (hw : Used w) (e : placeOf v = placeOf w) : v = w := by
  rcases v with x | x <;> rcases w with y | y <;>
    simp only [Used, placeOf, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.ext_iff, Fin.ext_iff] at hv hw e ⊢ <;> omega
theorem placeOf_onto {a : ℕ} (h : a < one) : ∃ v, Used v ∧ placeOf v = a := by
  unfold one at h
  by_cases c : a < 16384 * 95
  · exact ⟨.inl (⟨a / 16384, by omega⟩, ⟨a % 16384, by omega⟩), show a / 16384 < 95 by omega, Nat.div_add_mod a 16384⟩
  · exact ⟨.inr (⟨a / 16384 - 95, by omega⟩, ⟨a % 16384, by omega⟩), show a / 16384 - 95 < 108 by omega,
      show 16384 * (95 + (a / 16384 - 95)) + a % 16384 = a by omega⟩
theorem spot_at (k : ℕ) (c : Fin 16384) : spot (16384 * k + c) = (.ofNat 176 k, c) := by
  simp only [spot, Prod.ext_iff, Fin.ext_iff, Fin.val_ofNat]
  omega
theorem exact_at (t : Moulin.Engine.Task G) (x : Cells) {v : Var} (h : Used v) : (layout t).exact x v = places x (placeOf v) := by
  rcases v with ⟨k, c⟩ | ⟨k, c⟩ <;> simp only [Used, placeOf, Sum.elim_inl, Sum.elim_inr] at h ⊢
  · rw [places_low x (by omega), spot_at, Fin.ofNat_val_eq_self]; rfl
  · rw [places, if_neg (by omega), if_pos (by unfold one; omega), show (16384 * (95 + k.val) + c.val) / 16384 - 95 = k by omega,
      show (16384 * (95 + k.val) + c.val) % 16384 = c by omega]
    have lt : k.val < pairs.length := pairs_len ▸ h
    simp only [spot_at, Moulin.Engine.Layout.exact, layout, Sum.elim_inr, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
theorem known_le {a : ℕ} (h : a ∈ known order) : a ≤ one := by
  rcases h with rfl | h | ⟨b, c, -, -, m, rfl⟩
  exacts [le_rfl, h.1.le.trans (by decide), m.lt.le]

theorem form_on (t : Moulin.Engine.Task G) {f : Val} (hf : f ∈ On order) (x : Cells) :
    (form f).on ((layout t).exact x) + (form f).2 = f (places x) := by
  simp only [Form.on, form_at, show ∀ f : Val, (form f).2 = f (Pi.single one 1) from fun _ => rfl]
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    simp only [cell, Pi.single_apply]
    rcases (known_le ha).lt_or_eq with lt | rfl
    · obtain ⟨v, hv, rfl⟩ := placeOf_onto lt
      rw [sum_eq_single v, if_pos hv, if_pos rfl, if_neg lt.ne, exact_at t x hv, one_mul, add_zero]
      · intro w _ ne
        split_ifs with hw e
        exacts [absurd (placeOf_inj hw hv e.symm) ne, zero_mul _, zero_mul _]
      · exact fun n => absurd (mem_univ v) n
    · rw [sum_eq_zero, if_pos rfl, places_one, zero_add]
      intro w _
      split_ifs with hw e
      exacts [absurd e (placeOf_lt hw).ne', zero_mul _, zero_mul _]
  | zero => simp
  | add f g _ _ hf hg =>
    rw [Pi.add_apply f g (places x), ← hf, ← hg]
    simp only [Pi.add_apply, ite_add_zero, add_mul, sum_add_distrib]
    ring
  | smul c f _ hf =>
    rw [Pi.smul_apply c f (places x), ← hf]
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_ite, ite_mul, mul_assoc, mul_zero, zero_mul]

/-! ## All openings are true -/
theorem line_of {ls : List Line} (hp : ls <+: order) {k : ℕ} (hk : k < total ls) :
    ∃ l ∈ order, ∃ i < l.len, shown.length + k = l.start + i := by
  induction ls using List.reverseRecOn with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | append_singleton ls l ih =>
    by_cases c : k < total ls
    · exact ih ((List.prefix_append _ _).trans hp) c
    · rw [total, List.map_append, List.sum_append, ← total, List.map_singleton, List.sum_singleton] at hk
      exact ⟨l, hp.subset (by simp), k - total ls, by omega, by rw [start_eq hp]; omega⟩
theorem cube_eq {τ V : ℕ → Fp} (p : ∀ {a b}, Meets a b → τ (prod a b) = τ a * τ b) {i : ℕ} (hi : i < 5632)
    (t : told V .trits i = value V .trits i τ - τ (twin (153728 + i) 0)) : cube V i τ = τ (twin (153728 + i) 1) ^ 3 := by
  simp only [cube, value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell, t, p (meets_twin (t := 153728 + i) (by omega)),
    p (meets_trit (t := 153728 + i) (by omega) (by omega))]
  ring
theorem places_meets (x : Cells) {a b : ℕ} (m : Meets a b) : places x (prod a b) = places x a * places x b := by
  obtain ⟨j, hj, j1, -, e⟩ := m
  have : pairs.idxOf (a / 16384, b / 16384) = j := by unfold prod at e; omega
  exact places_prod x a b (List.idxOf_lt_length_iff.1 (by rw [this, pairs_len]; exact hj)) j1.1
theorem openings_iff (x : Cells) (V : ℕ → Fp) : Openings (places x) V ↔ Truly (places x) V := by
  have src {a : ℕ} (s : Source a) : (shown.map cell ++ forms V order)[shown.idxOf (prod a a)]? = some (cell (prod a a)) := by
    have e := source_shown s
    rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 e).1), List.getElem?_map, e]; rfl
  constructor
  · intro h
    have line {l i} (hl : l ∈ order) (hi : i < l.len) := h _ _ (forms_at V hl hi)
    have masked {l i a} (hl : l ∈ order) (hi : i < l.len) (m : l.mask i = some a) : told V l i = value V l i (places x) - places x a := by
      have := line hl hi
      rwa [m] at this
    have bare {l i} (hl : l ∈ order) (hi : i < l.len) (m : l.mask i = none) : told V l i = value V l i (places x) := by
      have := line hl hi
      rwa [m, Option.elim_none, sub_zero] at this
    exact ⟨⟨places_one x, places_prod x, fun a s => (h _ _ (src s)).trans (places_meets x (meets_source s).1), masked, fun i hi =>
      (bare (l := .cubes) (by decide) hi rfl).trans (cube_eq (places_meets x) hi (masked (l := .trits) (by decide) hi rfl))⟩,
      fun c hc => bare (l := .good) (by decide) hc rfl, fun c hc => bare (l := .masked) (by decide) hc rfl⟩
  · intro h i f e
    by_cases c : i < shown.length
    · rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, List.getElem?_eq_getElem c] at e
      obtain ⟨a, s, ha⟩ := mem_shown'.1 (List.getElem_mem c)
      have nd : shown.Nodup := by unfold shown; exact (List.nodup_range' ..).filter _
      have := h.sq a s
      rw [sq, ← ha, nd.idxOf_getElem, ← places_meets x (meets_source s).1, ← ha] at this
      exact Option.some.inj e ▸ this
    · have lt := (List.getElem?_eq_some_iff.1 e).1
      rw [List.length_append, List.length_map, forms_length] at lt
      obtain ⟨l, hl, j, hj, k⟩ := line_of List.prefix_rfl (show i - shown.length < total order by omega)
      obtain rfl : i = l.start + j := by omega
      obtain rfl := Option.some.inj ((forms_at V hl hj).symm.trans e)
      rcases m : l.mask j with _ | a
      · rw [Option.elim_none, sub_zero]
        cases l <;> simp only [Line.mask, reduceCtorEq] at m
        exacts [(h.cubes j hj).trans (cube_eq (places_meets x) hj (h.masked (l := .trits) (by decide) hj rfl)).symm, h.good j hj, h.sums j hj]
      · exact h.masked hl hj m

/-! ## The run -/
theorem same_of_prefix {ls : List Line} {y : List Fp} (hp : ls <+: order) (len : y.length = shown.length + total ls) (z : List Fp) :
    Same ls (y.getD · 0) ((y ++ z).getD · 0) := by
  have e (i) (hi : i < shown.length + total ls) : y.getD i 0 = (y ++ z).getD i 0 := (List.getD_append _ _ _ _ (by rwa [len])).symm
  refine ⟨fun a s => e _ ?_, fun l hl i hi => e _ ?_⟩
  · have := (List.getElem?_eq_some_iff.1 (source_shown s)).1; omega
  · have := start_le hp hl; omega
theorem Same.round {n : ℕ} {V W : ℕ → Fp} (h : Same (before n) V W) (hn : n < 18) : forms V (rounds n) = forms W (rounds n) :=
  List.flatMap_congr fun l hl => List.map_congr_left fun i hi => by rw [h.value (reads _ hn l hl) (List.mem_range.1 hi)]
theorem Same.test {n : ℕ} {V W : ℕ → Fp} (h : Same (before (n + 1)) V W) (p : Passes V n) : Passes W n := by
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · exact fun i hi => h.told .cubes (by decide) i hi ▸ p.1 rfl i hi
  · have g (c) (hc : c < 6) := h.told .good (by decide) c hc
    have := p.2 rfl
    rw [goods, List.filter_congr fun c hc => by rw [g c (List.mem_range.1 hc)]] at this
    exact ⟨fun c hc => g c hc ▸ this.1 c hc, this.2⟩
theorem zip_true {α : Type} (ev : α → Fp) : ∀ (v : List α) (w : List Fp), v.length ≤ w.length →
    ((∀ s ∈ v.zip w, s.2 = ev s.1) ↔ w.take v.length = v.map ev)
  | [], _, _ => by simp
  | a :: v, b :: w, h => by
    simp only [List.zip_cons_cons, List.forall_mem_cons, zip_true ev v w (by simpa using h), List.length_cons, List.take_succ_cons,
      List.map_cons, List.cons.injEq]
theorem ran_ite {p : Prop} [Decidable p] {r : Rounds G (Option Results)} {h₀ seen out last}
    (h : (if p then r else .done none).Ran h₀ seen (some out) last) : p ∧ r.Ran h₀ seen (some out) last := by
  split_ifs at h with c
  exacts [⟨c, h⟩, nomatch h.2.1]
/-- A run from round n on adds the values z. The outputs, the tests and the forms that it opened read all values. -/
theorem ran {out last} : ∀ f n say (y : List Fp) h₀ seen, 4 ≤ n → n + f = 18 → y.length = shown.length + total (before n) →
    (steps (G := G) f n say y).Ran h₀ seen (some out) last → ∃ z, let V := ((y ++ z).getD · 0)
      z.length = total ((List.range' n f).flatMap rounds) ∧ out = ⟨[], listed (form ∘ kept V)⟩ ∧ (∀ m, n ≤ m → Passes V m) ∧
      ∀ ev : Form → Fp, (∀ s ∈ seen, s.2 = ev s.1) ↔ z = (forms V ((List.range' n f).flatMap rounds)).map (ev ∘ form)
  | 0, n, _, y, _, _, _, hn, _, ⟨e, o, _⟩ =>
    ⟨[], rfl, by rw [List.append_nil]; exact Option.some.inj o, fun m hm => ⟨by omega, by omega⟩, fun ev => by simp [e, forms]⟩
  | f + 1, n, say, y, _, _, h4, hn, len, h => by
    rw [steps] at h
    obtain ⟨_, _, vals, rest, le, rfl, h⟩ := h
    obtain ⟨pass, h⟩ := ran_ite h
    rw [List.length_map] at le
    dsimp only at h pass
    generalize ew : vals.take _ = w at h pass
    have lw : w.length = total (rounds n) := by rw [← ew, List.length_take_of_le le, forms_length]
    have len' : (y ++ w).length = shown.length + total (before (n + 1)) := by
      rw [List.length_append, len, lw, before_succ h4]; simp only [total, List.map_append, List.sum_append, Nat.add_assoc]
    obtain ⟨z, lz, o, p, e⟩ := ran f (n + 1) false _ _ _ (by omega) (by omega) len' h
    have s := (same_of_prefix (before_prefix (by omega)) len (w ++ z)).round (by omega)
    refine ⟨w ++ z, ?_, ?_, fun m hm => ?_, fun ev => ?_⟩
    · rw [List.length_append, lw, lz, List.range'_succ, List.flatMap_cons]; simp only [total, List.map_append, List.sum_append]
    · rwa [← List.append_assoc]
    · rw [← List.append_assoc]
      rcases hm.eq_or_lt with rfl | lt
      exacts [(same_of_prefix (before_prefix (by omega)) len' z).test pass, p m lt]
    · rw [List.forall_mem_append, zip_true ev _ _ (by rwa [List.length_map]), List.length_map, ew, e ev, List.range'_succ, List.flatMap_cons,
        forms_append, List.map_append, ← s, List.map_map, ← List.append_assoc]
      exact ⟨fun a => by rw [← a.1, ← a.2], fun a => List.append_inj a (by rw [lw, List.length_map, forms_length])⟩

/-! ## The account -/
theorem values_iff {Y : List Fp} {τ : ℕ → Fp} (len : Y.length = shown.length + total order) :
    Y = (shown.map cell ++ forms (Y.getD · 0) order).map (· τ) ↔ Openings τ (Y.getD · 0) := by
  refine ⟨fun e i f hf => ?_, fun h => List.ext_getElem? fun i => ?_⟩
  · have := congrArg (·[i]?) e
    simp only [List.getElem?_map, hf, Option.map_some] at this
    simp only [List.getD_eq_getElem?_getD, this, Option.getD_some]
  · rw [List.getElem?_map]
    rcases e : (shown.map cell ++ forms (Y.getD · 0) order)[i]? with _ | f
    · rw [List.getElem?_eq_none_iff, List.length_append, List.length_map, forms_length, ← len] at e
      exact List.getElem?_eq_none e
    · have lt := (List.getElem?_eq_some_iff.1 e).1
      rw [List.length_append, List.length_map, forms_length, ← len] at lt
      simp only [Option.map_some, ← h i f e, List.getD_eq_getElem _ _ lt, List.getElem?_eq_getElem lt]
theorem cells_iff (t : Moulin.Engine.Task G) (cells : Fin 192 → Fin 16384 → Fp) (x : Cells) :
    (∀ p c, (layout t).Shown t p c → cells p c = (layout t).exact x (.inr (p, c))) ↔
      (shown.map fun a => cells (.ofNat 192 (a / 16384 - 95)) (.ofNat 16384 a)) = shown.map (places x) := by
  have at' {p : Fin 192} {c : Fin 16384} (m : 16384 * (95 + p.val) + c.val ∈ shown) :
      (layout t).exact x (.inr (p, c)) = places x (16384 * (95 + p.val) + c.val) :=
    exact_at t x (v := .inr (p, c)) (show p.val < 108 by have := shown_iff.1 m; omega)
  rw [List.map_inj_left]
  refine ⟨fun h a m => ?_, fun h p c m => ?_⟩
  · have e : 16384 * (95 + (Fin.ofNat 192 (a / 16384 - 95)).val) + (Fin.ofNat 16384 a).val = a := by
      have := shown_iff.1 m
      simp only [Fin.val_ofNat]; omega
    rw [h _ _ (e.symm ▸ m :), at' (e.symm ▸ m :), e]
  · rw [at' m, ← h _ m]
    congr 1 <;> simp only [Fin.ext_iff, Fin.val_ofNat] <;> omega
theorem dealt_idle {a : Account G} (hL : a.L = layout a.t) {x y : Cells} (e : ∀ n, Idle n → x (spot n) = y (spot n)) (w) :
    a.dealt (x, w) = a.dealt (y, w) := by
  have e' (p o) : (a.name (x, w) (Moulin.Engine.base a.L a.t p)).1 o = (a.name (y, w) (Moulin.Engine.base a.L a.t p)).1 o := by
    have : x (a.L.base p) = y (a.L.base p) := by
      rw [hL]
      exact e _ ⟨_, Nat.le_add_right _ _, by rcases p with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega, rfl⟩
    simp only [Account.name, Moulin.Engine.base, Form.on, Moulin.Engine.one, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    split_ifs
    exacts [congrArg (· - _) this, rfl]
  funext o i
  simp only [Account.dealt, e', Account.loose]

theorem account {coins} {a : Account G} {u out} (h : Consistent layout coins a u out) :
    ∃ V : ℕ → Fp, Tests V ∧ out = ⟨[], listed (form ∘ kept V)⟩ ∧ ∃ J : Moulin.Engine.Secrets → Prop,
      (∀ x y w, (∀ n, Idle n → x (spot n) = y (spot n)) → J (x, w) → J (y, w)) ∧
      ∀ u', a.Agrees u u' ↔ Truly (places u'.1) V ∧ J u' := by
  have hL := h.1
  have run := h.2.1.2.2.2.2.2
  rw [hL] at run
  obtain ⟨S, run⟩ := ran_ite run
  generalize ey : shown.map (fun n => a.cells (.ofNat 192 (n / 16384 - 95)) (.ofNat 16384 n)) = y at S run
  have ly : y.length = shown.length := by rw [← ey, List.length_map]
  obtain ⟨z, lz, o, p, e⟩ := ran 14 4 _ y _ _ le_rfl rfl ly run
  refine ⟨((y ++ z).getD · 0), ⟨fun b s => (same_of_prefix List.nil_prefix ly z).sq b s ▸ S b s, fun n => ?_⟩, o,
    fun u' => ∀ ρ ∈ a.t.to, Moulin.Engine.Says ρ a.last.g (a.holds u') a.last.y ∧
      ∀ c ∈ G.on ρ ∩ G.C, a.dealt u' (some a.h) (some c) = a.dealt u (some a.h) (some c), fun x x' w i => ?_, fun u' => ?_⟩
  · by_cases c : 4 ≤ n
    exacts [p n c, ⟨by omega, by omega⟩]
  · unfold Account.holds
    simp only [dealt_idle hL i w, imp_self]
  · have t := List.map_congr_left (l := forms ((y ++ z).getD · 0) order) fun f hf => form_on a.t (forms_mem (List.mem_append_right _ hf)) u'.1
    rw [Account.Agrees, ← and_assoc, ← openings_iff, ← values_iff (by rw [List.length_append, ly, lz]; rfl), hL, cells_iff, ey,
      e fun f => f.on ((layout a.t).exact u'.1) + f.2, List.map_append, List.map_map, ← t]
    exact and_congr_left' ⟨fun b => congrArg₂ (· ++ ·) b.1 b.2, fun b => List.append_inj b (by rw [ly, List.length_map])⟩
end Graupel.Keygen.Program
