import Moulin.ValDef
/-! Values of requests, and their places in the log of a run. -/
namespace Threshold.Moulin.Val.G
open E2E hiding Vec Head
open Lean.Grind Fields MM MM.Pg Threshold.JPf
variable {α β : Type} {σ : Pl → FP}

abbrev RV := List (FP × FP) × FP × Option Pg.Kind
def pv (σ : Pl → FP) (l : List (A FP × A FP)) : List (FP × FP) := l.map fun p => (p.1.eval σ, p.2.eval σ)
def rval (σ : Pl → FP) (r : Req FP) : RV := (pv σ r.gate.prods, r.gate.lin.eval σ, r.kind)
/-- The n requests l have the values v 0, ..., v (n - 1). -/
def LVal (σ : Pl → FP) (l : List (Req FP)) (n : Nat) (v : Nat → RV) : Prop :=
  l.length = n ∧ ∀ j, j < n → (l[j]?.map (rval σ)) = some (v j)
theorem LVal.append {a b : List (Req FP)} {n m v u} (h : LVal σ a n v) (h' : LVal σ b m u) :
    LVal σ (a ++ b) (n + m) fun j => if j < n then v j else u (j - n) := by
  refine ⟨by simp [h.1, h'.1], fun j hj => ?_⟩
  dsimp only
  split
  · next c => rw [List.getElem?_append_left (h.1 ▸ c)]; exact h.2 j c
  · next c => rw [List.getElem?_append_right (by rw [h.1]; omega), h.1]; exact h'.2 _ (by omega)
theorem LVal.congr {b : List (Req FP)} {n n' v v'} (h : LVal σ b n v) (e : n = n') (e' : ∀ j, j < n' → v j = v' j) :
    LVal σ b n' v' := by subst e; exact ⟨h.1, fun j hj => e' j hj ▸ h.2 j hj⟩
theorem LVal.forN [Inhabited α] {f : Nat → Rnd FP α} {n m : Nat} {v : Nat → Nat → RV} (hm : 0 < m)
    (h : ∀ i, i < n → LVal σ (f i).reqs m (v i)) : LVal σ (forN n f).reqs (n * m) fun j => v (j / m) (j % m) := by
  induction n with
  | zero => exact ⟨by simp [Pg.forN, Rnd.pure], fun j hj => by omega⟩
  | succ n ih =>
    refine ((ih fun i hi => h i (by omega)).append (h n (by omega))).congr (Nat.succ_mul ..).symm fun j hj => ?_
    split
    · rfl
    · next c =>
      rw [Nat.succ_mul] at hj
      have e : j = m * n + (j - n * m) := by rw [Nat.mul_comm]; omega
      have l : j - n * m < m := by omega
      rw [show j / m = n by rw [e, Nat.mul_add_div hm, Nat.div_eq_of_lt l]; rfl,
        show j % m = j - n * m by conv => lhs; rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt l]]
theorem LVal.one (r : Req FP) : LVal σ [r] 1 fun _ => rval σ r := ⟨rfl, fun j hj => by
  have : j = 0 := by omega
  subst this; rfl⟩
/-- One request for each i. -/
theorem LVal.each [Inhabited α] {f : Nat → Rnd FP α} {r : Nat → Req FP} (n : Nat) (h : ∀ i, (f i).reqs = [r i]) :
    LVal σ (Pg.forN n f).reqs n fun j => rval σ (r j) :=
  (LVal.forN (m := 1) (v := fun i _ => rval σ (r i)) (by decide) fun i _ => h i ▸ LVal.one (r i)).congr (Nat.mul_one n) fun j _ => by
    rw [Nat.div_one]
theorem each_k [Inhabited α] {f : Nat → Rnd FP α} {n i : Nat} (h : ∀ i, (f i).reqs.length = 1) (w : Nat → A FP) (hi : i < n) :
    (Pg.forN n f).k w i = (f i).k fun j => w (i + j) := by rw [forN_k h w hi, Nat.mul_one]

/-- Products, linear parts less masks, and values of relations, by number. -/
structure Tab where
  X : Nat → FP × FP
  lin : Nat → FP
  rel : Nat → FP
def Fit (σ : Pl → FP) (E : Tab) : List (Ent FP) → Nat → Nat → Prop
  | [], _, _ => True
  | e :: l, t, p => (∀ k, k < e.gate.prods.length → E.X (p + k) = (pv σ e.gate.prods).getD k (0, 0)) ∧ E.lin t = e.rel.lin.eval σ ∧
      E.rel t = lsum (pv σ e.gate.prods) (fun x => x.1 * x.2) + E.lin t ∧ Fit σ E l (t + 1) (p + e.gate.prods.length)
def np (l : List (Ent FP)) : Nat := (l.map (·.gate.prods.length)).sum
/-- The table of a log. -/
noncomputable def tabOf (φ : Pl → Val) (L : List (Ent FP)) (z : Nat → FP) (s : Val → FP) : Tab :=
  ⟨fun n => (prodsOf (toLog φ L z) s).getD n (0, 0), fun t => ((toLog φ L z).rel t).lin.eval s, fun t => ((toLog φ L z).rel t).eval s⟩
theorem prods_toLog (φ : Pl → Val) (L : List (Ent FP)) (z : Nat → FP) (s : Val → FP) :
    prodsOf (toLog φ L z) s = L.flatMap fun e => pv (fun p => s (φ p)) e.gate.prods := by
  have : ∀ (g : Ent FP → List (FP × FP)), (List.range L.length).flatMap (fun t => (L[t]?.map g).getD []) = L.flatMap g := fun g => by
    rw [List.flatMap_def, List.flatMap_def]; congr 1
    apply List.ext_getElem <;> simp
    intro i hi _; simp [hi]
  rw [← this, prodsOf, Layout.rows, List.map_flatMap]
  refine Basics.flatMap_congr fun t ht => ?_
  have ht : t < L.length := List.mem_range.1 ht
  rw [toLog_rel φ z (List.getElem?_eq_getElem ht), List.getElem?_eq_getElem ht]
  simp only [mapR, List.map_map, Ent.rel_prods, Option.map_some, Option.getD_some, pv]
  exact List.map_congr_left fun x _ => by simp only [Function.comp, mapA_eval]
theorem fit_tab (φ : Pl → Val) (z : Nat → FP) (s : Val → FP) (a b : List (Ent FP)) :
    Fit (fun p => s (φ p)) (tabOf φ (a ++ b) z s) b a.length (np a) := by
  induction b generalizing a with
  | nil => trivial
  | cons e b ih =>
    have g : (a ++ e :: b)[a.length]? = some e := by simp
    have ln : (a.flatMap fun e => pv (fun p => s (φ p)) e.gate.prods).length = np a := by simp [np, pv, List.length_flatMap]
    refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩
    · simp only [tabOf, prods_toLog, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), ln, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [pv] using hk)]
    · simp only [tabOf, toLog_rel φ z g, mapR, mapA_eval]
    · simp only [tabOf, toLog_rel φ z g, mapR, mapA_eval, Rel.eval, Ent.rel_prods, pv, lsum_map]
    · have := ih (a ++ [e])
      simpa [np] using this

/-- The value of the mask number n of a kind. -/
def mv (σ : Pl → FP) : Option Pg.Kind → (Pg.Kind → Nat) → FP
  | none, _ => 0
  | some k, c => σ (.msk k (c k))
def wire (kind : Option Pg.Kind) (c : Pg.Kind → Nat) (y : FP) : A FP :=
  match kind with | none => cst y | some k => add (var (.msk k (c k))) (cst y)
theorem wire_val (kind : Option Pg.Kind) (c : Pg.Kind → Nat) (y : FP) : (wire kind c y).eval σ = mv σ kind c + y := by
  cases kind <;> simp only [wire, mv, eval_add, eval_var, eval_cst] <;> grind
def plus (c : Cnt) (kind : Option Pg.Kind) (n : Nat) : Cnt := fun k => c k + if kind = some k then n else 0
theorem lsum_getD (l : List (FP × FP)) (g : Nat → FP × FP) (h : ∀ k, k < l.length → g k = l.getD k (0, 0)) :
    lsum l (fun x => x.1 * x.2) = lsum (List.range l.length) fun k => (g k).1 * (g k).2 := by
  have : l = (List.range l.length).map g := by
    apply List.ext_getElem <;> simp
    intro i hi; rw [h i hi]; simp [List.getD_eq_getElem?_getD, hi]
  conv => lhs; rw [this, lsum_map]
/-- What the log holds for n relations of one shape from t and p on. -/
def Part (σ : Pl → FP) (E : Tab) (v : Nat → RV) (kind : Option Pg.Kind) (c : Cnt) (t p n m : Nat) : Prop := ∀ j, j < n →
  (∀ k, k < m → E.X (p + m * j + k) = (v j).1.getD k (0, 0)) ∧ E.lin (t + j) = (v j).2.1 - mv σ kind (fun k => c k + j) ∧
  E.rel (t + j) = lsum (List.range m) (fun k => (E.X (p + m * j + k)).1 * (E.X (p + m * j + k)).2) + E.lin (t + j)
/-- The first n requests of a round have one shape. -/
theorem part {E : Tab} {a : List (Req FP)} {n m : Nat} {v : Nat → RV} {kind : Option Pg.Kind} (z : Nat → FP) (h : LVal σ a n v)
    (hu : ∀ j, j < n → (v j).1.length = m ∧ (v j).2.2 = kind) (b : List (Req FP)) (L : List (Ent FP)) (c : Cnt) (t p : Nat) :
    (Fit σ E (alloc c (a ++ b) ++ L) t p → Part σ E v kind c t p n m ∧ Fit σ E (alloc (plus c kind n) b ++ L) (t + n) (p + m * n)) ∧
    (∀ j, j < n → wires (alloc c (a ++ b)) z t j = wire kind (fun k => c k + j) (z (t + j))) ∧
    (∀ j, wires (alloc c (a ++ b)) z t (n + j) = wires (alloc (plus c kind n) b) z (t + n) j) ∧
    after c ((a ++ b).map Req.sh) = after (plus c kind n) (b.map Req.sh) := by
  induction a generalizing n v c t p with
  | nil =>
    obtain rfl : n = 0 := h.1.symm
    have : plus c kind 0 = c := by funext k; simp [plus]
    rw [this]
    exact ⟨fun f => ⟨fun j hj => by omega, f⟩, fun j hj => by omega, fun j => by simp, rfl⟩
  | cons r a ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨a.length, h.1.symm⟩
    have e0 : rval σ r = v 0 := Option.some.inj (h.2 0 (by omega))
    obtain ⟨u1, u2⟩ := hu 0 (by omega)
    rw [← e0] at u1 u2
    have u1 : r.gate.prods.length = m := by simpa [rval, pv] using u1
    have u2 : r.kind = kind := u2
    obtain ⟨c', e, q1, q2, q3, q4, q5⟩ : ∃ c' e, alloc c (r :: a ++ b) = e :: alloc c' (a ++ b) ∧ e.gate = r.gate ∧ c' = plus c kind 1 ∧
        e.rel.lin.eval σ = r.gate.lin.eval σ - mv σ kind c ∧ ∀ y, e.wire y = wire kind c y := by
      cases kind with
      | none => exact ⟨c, ⟨r.gate, none⟩, by simp only [List.cons_append, alloc, u2], rfl, by funext k; simp [plus],
          by simp only [Ent.rel, mv]; grind, fun _ => rfl⟩
      | some k => exact ⟨bump c k, ⟨r.gate, some (k, c k)⟩, by simp only [List.cons_append, alloc, u2], rfl,
          by funext k'; simp only [plus, bump, Option.some.injEq, eq_comm (a := k)]; split <;> rfl,
          by simp only [Ent.rel, mv, eval_add, eval_smul, eval_var]; grind, fun _ => rfl⟩
    have i := ih (n := n) (v := fun j => v (j + 1)) ⟨by simpa using h.1, fun j hj => h.2 (j + 1) (by omega)⟩
      (fun j hj => hu (j + 1) (by omega)) c' (t + 1) (p + m)
    have pp : plus c' kind n = plus c kind (n + 1) := by
      funext k; simp only [q3, plus]; split <;> omega
    have mm : ∀ j, mv σ kind (fun k => c' k + j) = mv σ kind (fun k => c k + (j + 1)) ∧
        ∀ y, wire kind (fun k => c' k + j) y = wire kind (fun k => c k + (j + 1)) y := fun j => by
      cases kind with
      | none => exact ⟨rfl, fun _ => rfl⟩
      | some k =>
        have : c' k + j = c k + (j + 1) := by simp only [q3, plus, if_true]; omega
        exact ⟨by simp only [mv, this], fun _ => by simp only [wire, this]⟩
    rw [pp] at i
    rw [q1]
    refine ⟨fun ⟨f1, f2, f3, f4⟩ => ?_, fun j hj => ?_, fun j => ?_, ?_⟩
    · rw [q2, u1] at f1 f4
      obtain ⟨g1, g2⟩ := i.1 f4
      refine ⟨fun j hj => ?_, by rwa [show t + (n + 1) = t + 1 + n by omega, show p + m * (n + 1) = p + m + m * n by rw [Nat.mul_succ]; omega]⟩
      cases j with
      | zero =>
        refine ⟨fun k hk => by rw [← e0]; exact f1 k hk, by rw [← e0]; exact f2.trans q4, ?_⟩
        rw [Nat.add_zero, f3, q2, lsum_getD _ (fun k => E.X (p + k)) (by simpa [pv, u1] using f1)]
        simp [pv, u1]
      | succ j =>
        have := g1 j (by omega)
        rwa [(mm j).1, show t + 1 + j = t + (j + 1) by omega, show p + m + m * j = p + m * (j + 1) by rw [Nat.mul_succ]; omega] at this
    · cases j with
      | zero => exact q5 _
      | succ j => rw [← (mm j).2, show t + (j + 1) = t + 1 + j by omega, ← i.2.1 j (by omega)]; simp only [wires, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 j]
    · rw [show t + (n + 1) = t + 1 + n by omega, ← i.2.2.1 j, show n + 1 + j = n + j + 1 by omega]
      simp only [wires, List.getElem?_cons_succ, show t + (n + j + 1) = t + 1 + (n + j) by omega]
    · rw [← i.2.2.2, q3]
      funext k
      simp only [after, List.cons_append, List.map_cons, List.countP_cons, Req.sh, u2, plus, decide_eq_true_eq]
      omega

/-- A comparison as values. -/
def ev (σ : Pl → FP) (s : Sg FP) : SV := (fun k => (s.lt k).eval σ, fun k => (s.eq k).eval σ)
theorem seg_ev (β π : Nat → A FP) (bd n : Nat) :
    ev σ (segInit β π bd n) = segV (fun t => (β t).eval σ) (fun d => (π d).eval σ) bd n := by
  simp only [ev, segInit, segV, digitFn, digV, eval_add, eval_smul, eval_cst]
theorem step_part (n : Nat) (s : Sg FP) (m : Nat) (hm : 2 * m ≤ n) :
    let f := fun j => (times (s.eq (2 * j)) (s.lt (2 * j + 1))).both
      (if 2 * j + 2 = n then .pure (cst 0) else times (s.eq (2 * j)) (s.eq (2 * j + 1)))
    LVal σ (forN m f).reqs (if 2 * m = n then 2 * m - 1 else 2 * m) (fun u => ([stepP (ev σ s) u], 0, some .W)) ∧
      ∀ w j, j < m → (forN m f).k w j = (w (2 * j), if 2 * j + 2 = n then cst 0 else w (2 * j + 1)) := by
  intro f
  induction m with
  | zero => exact ⟨⟨by simp [forN, Rnd.pure], fun j hj => by simp at hj⟩, fun _ _ h => by omega⟩
  | succ m ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    rw [if_neg (by omega)] at a
    have t1 : ∀ x y : A FP, rval σ ⟨⟨[(x, y)], cst 0⟩, some .W⟩ = ([(x.eval σ, y.eval σ)], 0, some .W) := fun x y => by
      simp only [rval, pv, List.map_cons, List.map_nil, eval_cst]
    refine ⟨?_, fun w j hj => ?_⟩
    · show LVal σ ((forN m f).reqs ++ (f m).reqs) _ _
      by_cases c : 2 * m + 2 = n
      · have : (f m).reqs = [⟨⟨[(s.eq (2 * m), s.lt (2 * m + 1))], cst 0⟩, some .W⟩] := by simp only [f, if_pos c]; rfl
        rw [this]
        refine (a.append (LVal.one _)).congr (by rw [if_pos (by omega)]; omega) fun j hj => ?_
        rw [if_pos (by omega)] at hj
        split
        · rfl
        · obtain rfl : j = 2 * m := by omega
          rw [t1, stepP, if_pos (by omega), show 2 * m / 2 = m by omega]; rfl
      · have : (f m).reqs = [⟨⟨[(s.eq (2 * m), s.lt (2 * m + 1))], cst 0⟩, some .W⟩] ++
            [⟨⟨[(s.eq (2 * m), s.eq (2 * m + 1))], cst 0⟩, some .W⟩] := by simp only [f, if_neg c]; rfl
        rw [this]
        refine (a.append ((LVal.one _).append (LVal.one _))).congr (by rw [if_neg (by omega)]; omega) fun j hj => ?_
        rw [if_neg (by omega)] at hj
        split
        · rfl
        · split
          · obtain rfl : j = 2 * m := by omega
            rw [t1, stepP, if_pos (by omega), show 2 * m / 2 = m by omega]; rfl
          · obtain rfl : j = 2 * m + 1 := by omega
            rw [t1, stepP, if_neg (by omega), show (2 * m + 1) / 2 = m by omega]; rfl
    · show (if j = m then (f m).k fun j => w ((forN m f).reqs.length + j) else (forN m f).k w j) = _
      split
      · next e =>
        subst e; rw [a.1]
        simp only [f]
        split <;> rfl
      · exact b w j (by omega)
theorem step_val {n : Nat} (s : Sg FP) : LVal σ (lessStep n s).reqs (n - 1) (fun u => ([stepP (ev σ s) u], 0, some .W)) ∧
    ∀ w, ev σ ((lessStep n s).k w) = stepV n (ev σ s) fun u => (w u).eval σ := by
  obtain ⟨a, b⟩ := step_part (σ := σ) n s (n / 2) (by omega)
  refine ⟨a.congr (by split <;> omega) fun _ _ => rfl, fun w => ?_⟩
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp only [ev, stepV, lessStep, Rnd.map] <;> split
  · next c => rw [b w j c, eval_add]
  · rfl
  · next c => rw [b w j c]; dsimp only; split <;> simp only [eval_cst]
  · rfl
/-- One step on m comparisons of 17 digits. -/
theorem all_val (m t : Nat) (ht : 0 < segs 17 t - 1) (s : Nat → Sg FP) :
    LVal σ (lessAll m (fun _ => 17) t s).reqs (m * (segs 17 t - 1))
      (fun j => ([stepP (ev σ (s (j / (segs 17 t - 1)))) (j % (segs 17 t - 1))], 0, some .W)) ∧
    ∀ w i, i < m → ev σ ((lessAll m (fun _ => 17) t s).k w i) =
      stepV (segs 17 t) (ev σ (s i)) fun u => (w (i * (segs 17 t - 1) + u)).eval σ :=
  ⟨LVal.forN (v := fun i u => ([stepP (ev σ (s i)) u], 0, some .W)) ht fun i _ => (step_val (s i)).1, fun w i hi => by
    rw [lessAll, forN_k (fun i => (step_val (σ := σ) (s i)).1.1) w hi, (step_val (s i)).2]⟩
theorem stepV_congr {n : Nat} {s : SV} {w w' : Nat → FP} (h : ∀ u, u < n - 1 → w u = w' u) : stepV n s w = stepV n s w' := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp only [stepV] <;> split
  · rw [h _ (by omega)]
  · rfl
  · split
    · rfl
    · rw [h _ (by omega)]
  · rfl

/-- The run of P from relation t, product p and counters c fits the table and gives out. -/
def Go (σ : Pl → FP) (E : Tab) (z : Nat → FP) (P : Pg.Circ FP α) (out : α) (t p : Nat) (c : Cnt) : Prop :=
  Fit σ E (P.run z t c).1.flatten t p ∧ out = (P.run z t c).2
/-- In a round with the results w: the requests l from number o on are still to be placed, and Q follows. -/
def Mid (σ : Pl → FP) (E : Tab) (z : Nat → FP) (l : List (Req FP)) (w : Nat → A FP) (o : Nat) (Q : Nat → Nat → Cnt → Prop)
    (t p : Nat) (c : Cnt) : Prop :=
  ∃ L, Fit σ E (alloc c l ++ L) t p ∧ (∀ j, w (o + j) = wires (alloc c l) z t j) ∧
    ∀ p', Fit σ E L (t + l.length) p' → Q (t + l.length) p' (after c (l.map Req.sh))
variable {E : Tab} {z : Nat → FP}
theorem Go.round {b : Rnd FP β} {f : β → Pg.Circ FP α} {out : α} {t p : Nat} {c : Cnt} (h : Go σ E z (b.then f) out t p c) :
    ∃ w, Mid σ E z b.reqs w 0 (Go σ E z (f (b.k w)) out) t p c :=
  ⟨wires (alloc c b.reqs) z t, _, h.1, fun j => by rw [Nat.zero_add], fun _ g => ⟨g, h.2⟩⟩
theorem Mid.step {a b : List (Req FP)} {w o Q t p c} (h : Mid σ E z (a ++ b) w o Q t p c) {n : Nat} {v : Nat → RV} (hv : LVal σ a n v)
    (m : Nat) (kind : Option Pg.Kind) (hu : ∀ j, j < n → (v j).1.length = m ∧ (v j).2.2 = kind) (o' t' p' : Nat) (c' : Cnt)
    (e0 : o + n = o' := by decide) (e1 : t + n = t' := by decide) (e2 : p + m * n = p' := by decide)
    (e3 : plus c kind n = c' := by funext k; cases k <;> rfl) :
    Part σ E v kind c t p n m ∧ (∀ j, j < n → w (o + j) = wire kind (fun k => c k + j) (z (t + j))) ∧ Mid σ E z b w o' Q t' p' c' := by
  obtain ⟨L, f, hw, q⟩ := h
  obtain ⟨x1, x2, x3, x4⟩ := part (E := E) z hv hu b L c t p
  subst e0 e1 e2 e3
  refine ⟨(x1 f).1, fun j hj => (hw j).trans (x2 j hj), L, (x1 f).2, fun j => by rw [Nat.add_assoc, hw, x3], fun p' g => ?_⟩
  have e : t + (a ++ b).length = t + n + b.length := by rw [List.length_append, hv.1, Nat.add_assoc]
  rw [← x4, ← e]; exact q p' (e ▸ g)
theorem Mid.last {a : List (Req FP)} {w o Q t p c} (h : Mid σ E z a w o Q t p c) {n : Nat} {v : Nat → RV} (hv : LVal σ a n v)
    (m : Nat) (kind : Option Pg.Kind) (hu : ∀ j, j < n → (v j).1.length = m ∧ (v j).2.2 = kind) (t' p' : Nat) (c' : Cnt)
    (e1 : t + n = t' := by decide) (e2 : p + m * n = p' := by decide) (e3 : plus c kind n = c' := by funext k; cases k <;> rfl) :
    Part σ E v kind c t p n m ∧ (∀ j, j < n → w (o + j) = wire kind (fun k => c k + j) (z (t + j))) ∧ Q t' p' c' := by
  obtain ⟨x1, x2, L, f, -, q⟩ := Mid.step (b := []) (by rwa [List.append_nil]) hv m kind hu _ t' p' c' rfl e1 e2 e3
  exact ⟨x1, x2, by simpa [after_nil] using q p' f⟩
/-- A step of Less that ends its round. -/
theorem Mid.less {m t0 : Nat} {S : Nat → Sg FP} {w o Q t p a b} (h : Mid σ E z (lessAll m (fun _ => 17) t0 S).reqs w o Q t p (cnt3 a b 0))
    {T : Nat → SV} (hs : ∀ i, i < m → ev σ (S i) = T i) (g t' p' a' : Nat) (eg : segs 17 t0 - 1 = g := by decide) (g0 : 0 < g := by decide)
    (e1 : t + m * g = t' := by decide) (e2 : p + 1 * (m * g) = p' := by decide) (e3 : a + m * g = a' := by decide) :
    Part σ E (fun j => ([stepP (T (j / g)) (j % g)], 0, some .W)) (some .W) (cnt3 a b 0) t p (m * g) 1 ∧
    (∀ w' : Nat → A FP, (∀ j, w' j = w (o + j)) → ∀ i, i < m → ev σ ((lessAll m (fun _ => 17) t0 S).k w' i) =
      stepV (segs 17 t0) (T i) fun u => σ (.msk .W (a + i * (segs 17 t0 - 1) + u)) + z (t + i * (segs 17 t0 - 1) + u)) ∧
    Q t' p' (cnt3 a' b 0) := by
  subst eg
  obtain ⟨v, k⟩ := all_val (σ := σ) m t0 g0 S
  obtain ⟨x1, x2, x3⟩ := h.last (v.congr rfl (v' := fun j => ([stepP (T (j / (segs 17 t0 - 1))) (j % (segs 17 t0 - 1))], 0, some .W))
    fun j hj => by rw [hs _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]) 1 (some .W) (fun _ _ => ⟨rfl, rfl⟩) t' p' (cnt3 a' b 0) e1 e2
    (by funext k; cases k <;> simp [plus, cnt3, e3])
  refine ⟨x1, fun w' hw i hi => ?_, x3⟩
  rw [k w' i hi, hs i hi]
  refine stepV_congr fun u hu => ?_
  have : i * (segs 17 t0 - 1) + u < m * (segs 17 t0 - 1) :=
    Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi))
  rw [hw, x2 _ this, wire_val]
  simp only [mv, cnt3, Nat.add_assoc]
theorem pair_flat {γ : Type} (n : Nat) (g : Nat → γ) : (List.range n).flatMap (fun j => [g (2 * j), g (2 * j + 1)]) = (List.range (2 * n)).map g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_succ, List.range_succ]; simp
/-- Product k of round 16. -/
def bitK (S : Nat → SV) (k : Nat) : FP × FP := (if k % 2 = 0 then (S k).2 0 else - (S k).2 0, (S k).1 1)
theorem bitP_val {t : Nat → Sg FP} {S : Nat → SV} (hs : ∀ c, c < 146 → ev σ (t c) = S c) {h : Nat} (hh : h < 2) :
    pv σ (bitP t h) = (List.range (2 * (37 - h))).map fun k => bitK S (74 * h + k) := by
  have m : ∀ x : FP, -1 * x = -x := fun x => by grind
  rw [← pair_flat, pv, bitP, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun j hj => ?_)
  have := List.mem_range.1 hj
  simp only [List.map_cons, List.map_nil, eval_smul, m, bitK]
  rw [show 74 * h + 2 * j = 2 * (37 * h + j) by omega, show 74 * h + (2 * j + 1) = 2 * (37 * h + j) + 1 by omega, if_pos (by omega),
    if_neg (by omega), ← hs (2 * (37 * h + j)) (by omega), ← hs (2 * (37 * h + j) + 1) (by omega)]
  rfl
theorem lsum_plus (l : List Nat) (f g : Nat → FP) : lsum l (fun j => f j + g j) = lsum l f + lsum l g := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind
theorem bitL_val {t : Nat → Sg FP} {S : Nat → SV} {o : Nat → FP} (hs : ∀ c, c < 146 → ev σ (t c) = S c)
    (ho : ∀ n, n < 73 → o n = z (24599 + n)) {h : Nat} (hh : h < 2) : (bitL realC t o h).eval σ = ltK S h + indK z h := by
  have a : ∀ x y : FP, x + -1 * y = x - y := fun x y => by grind
  have b : ∀ x y c : FP, x + y + -c = x + (y - c) := fun x y c => by grind
  rw [bitL, eval_add, eval_sum, eval_cst, ltK, indK, ← b, ← lsum_plus]
  refine congrArg (· + _) (lsum_congr fun j hj => ?_)
  have := List.mem_range.1 hj
  rw [eval_add, eval_add, eval_smul, eval_cst, a, ← hs (2 * (37 * h + j)) (by omega), ← hs (2 * (37 * h + j) + 1) (by omega),
    ← ho _ (by omega)]
  rfl
end Threshold.Moulin.Val.G
