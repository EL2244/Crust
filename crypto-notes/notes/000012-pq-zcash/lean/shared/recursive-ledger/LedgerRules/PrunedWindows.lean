import LedgerRules.HistoryLaw
/-! The one-word window (two = false) and the two-word window (two = true): the pruned sets are the sets of the views. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (two : Bool)

/-- the word that action g of block t files in set w -/
def pick (t w : Nat) (g : Nat × W × W) : Option W := if !two ∧ t / P.E ≠ w then none else
  if g.1 = w then some g.2.1 else if g.1 + 1 = w then some g.2.2 else none
def fil (t w : Nat) (l : List (Nat × W × W)) : List W := (l.filterMap (pick P two t w)).reverse
/-- actions with their heights, from height k -/
def hfrom (k : Nat) (vs : List (View W)) : List (Nat × Nat × W × W) :=
  (vs.zipIdx k).flatMap fun y => y.1.pairs.map (y.2, ·)
def setFrom (k : Nat) (vs : List (View W)) (w : Nat) : List W := ((hfrom k vs).filterMap fun a => pick P two a.1 w a.2).reverse
def Par.cut : Nat := if two then P.L else 0
/-- sets closed before block t -/
def nshut (t : Nat) : Nat := (t + P.cut two) / P.E - two.toNat
def Win.at (s : Win W) (T w : Nat) : List W :=
  if w + 1 = T then s.s0 else if w = T then s.s1 else if w = T + 1 then s.s2 else []
def Win.add (t : Nat) (s : Win W) (l : List (Nat × W × W)) : Win W :=
  ⟨(if t / P.E = 0 then [] else fil P two t (t / P.E - 1) l) ++ s.s0, fil P two t (t / P.E) l ++ s.s1,
   fil P two t (t / P.E + 1) l ++ s.s2, s.shut, s.cur⟩

/-- what Fits says of one action -/
def Par.fit (P : Par) (two : Bool) (t : Nat) (g : Nat × W × W) : Prop := g.1 ≤ P.x t ∧ t ≤ P.exp two g.1
namespace PrunedWindows
theorem setOf_eq (vs : List (View W)) (w) : setOf P two vs w = setFrom P two 0 vs w := by
  simp only [setOf, setFrom, hfrom, List.filterMap_flatMap, List.filterMap_map]; rfl
theorem hfrom_append (k) (a b : List (View W)) : hfrom k (a ++ b) = hfrom k a ++ hfrom (k + a.length) b := by
  simp [hfrom, List.zipIdx_append]
theorem hfrom_one (k) (v : View W) : hfrom k [v] = v.pairs.map (k, ·) := by simp [hfrom]
theorem hfrom_acts (k) (vs : List (View W)) : (hfrom k vs).map (·.2) = acts vs := by
  induction vs generalizing k with
  | nil => rfl
  | cons v r ih =>
    have := hfrom_append k [v] r
    simp only [List.singleton_append] at this
    rw [this, List.map_append, ih, hfrom_one]; simp [acts, Function.comp_def]
theorem hfrom_lt {k} {vs : List (View W)} {a} (h : a ∈ hfrom k vs) : k ≤ a.1 ∧ a.1 < k + vs.length := by
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
  have := List.mem_zipIdx (x := y.1) (i := y.2) hy
  exact ⟨this.1, this.2.1⟩
theorem setOf_snoc (vs : List (View W)) (v w) :
    setOf P two (vs ++ [v]) w = fil P two vs.length w v.pairs ++ setOf P two vs w := by
  simp [setOf_eq, setFrom, hfrom_append, hfrom_one, fil, List.filterMap_map, Function.comp_def]
theorem mem_setOf {vs : List (View W)} {w y} : y ∈ setOf P two vs w ↔ ∃ a ∈ hfrom 0 vs, pick P two a.1 w a.2 = some y := by
  simp only [setOf_eq, setFrom, List.mem_reverse, List.mem_filterMap]
theorem pick_dated {t w} {g : Nat × W × W} {y} (h : pick P two t w g = some y) : (w, y) ∈ dated g := by
  unfold pick at h; unfold dated
  split at h; · cases h
  split at h; · simp_all
  split at h <;> simp_all
theorem setOf_shown {vs : List (View W)} {w y} (h : y ∈ setOf P two vs w) : (w, y) ∈ shown (acts vs) := by
  obtain ⟨a, ha, h⟩ := (mem_setOf P two).1 h
  exact List.mem_flatMap.2 ⟨a.2, hfrom_acts 0 vs ▸ List.mem_map_of_mem ha, pick_dated P two h⟩
theorem fil_cons (t w g) (l : List (Nat × W × W)) : fil P two t w (g :: l) = fil P two t w l ++ fil P two t w [g] := by
  simp only [fil, List.filterMap_cons]; split <;> simp
theorem fil_none {t w} {l : List (Nat × W × W)} (h : ∀ g ∈ l, pick P two t w g = none) : fil P two t w l = [] := by
  simpa [fil, -Prod.forall] using h
theorem add_cons (t) (s : Win W) (g l) : (s.add P two t [g]).add P two t l = s.add P two t (g :: l) := by
  simp only [Win.add, fil_cons P two _ _ g l, List.append_assoc]; split <;> simp
theorem at_add (t) (s : Win W) (l w) (h : w + 1 = t / P.E ∨ w = t / P.E ∨ w = t / P.E + 1) :
    (s.add P two t l).at (t / P.E) w = fil P two t w l ++ s.at (t / P.E) w := by
  unfold Win.at Win.add
  rcases h with h | h | h
  · simp [← h]
  · simp [h]
  · simp [h, show t / P.E + 1 + 1 ≠ t / P.E by omega]

variable {P} (hP : P.Ok)
include hP
theorem need_ok {c b} : need P c b = if b then .ok () else .error c := by simp [need, hP.on]
theorem file_ok {t} {s s' : Win W} {g} (h : g.1 = t / P.E ∨ g.1 + 1 = t / P.E) :
    Win.file P two t s g = .ok s' ↔ s' = s.add P two t [g] ∧ ∀ d ∈ dated g, d.2 ∉ s.at (t / P.E) d.1 := by
  obtain ⟨x, g0, g1⟩ := g
  unfold Win.file
  simp only [need_ok hP, dated, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  generalize hT : t / P.E = T at *
  rcases h with h | h <;> simp only at h <;> subst h
  · have e1 : x + 1 + 1 ≠ x := by omega
    have e2 : x ≠ 0 → x ≠ x - 1 ∧ x + 1 ≠ x - 1 := by omega
    by_cases a : g0 ∈ s.s1 <;> by_cases b : g1 ∈ s.s2 <;> by_cases z : x = 0 <;> cases two <;>
      simp [Win.at, Win.add, fil, pick, hT, a, b, e1, z, e2, bind, Except.bind, pure, Except.pure, eq_comm]
  · have e1 : x ≠ x + 1 + 1 := by omega
    by_cases a : g0 ∈ s.s0 <;> by_cases b : g1 ∈ s.s1 <;> cases two <;>
      simp [Win.at, Win.add, fil, pick, hT, a, b, e1, bind, Except.bind, pure, Except.pure, eq_comm]
theorem fold_ok {t} {s s' : Win W} {l} (h : ∀ g ∈ l, g.1 = t / P.E ∨ g.1 + 1 = t / P.E) :
    l.foldlM (Win.file P two t) s = .ok s' ↔ s' = s.add P two t l ∧ (∀ g ∈ l, ∀ d ∈ dated g, d.2 ∉ s.at (t / P.E) d.1) ∧
      l.Pairwise fun a b => ∀ d ∈ dated b, pick P two t d.1 a ≠ some d.2 := by
  induction l generalizing s with
  | nil => simp [Win.add, fil, pure, Except.pure, eq_comm]
  | cons g l ih =>
    have hg := h g (.head _); have hl := fun b m => h b (List.mem_cons_of_mem _ m)
    have key : ∀ b ∈ l, ∀ d ∈ dated b, (d.2 ∉ (s.add P two t [g]).at (t / P.E) d.1 ↔
        pick P two t d.1 g ≠ some d.2 ∧ d.2 ∉ s.at (t / P.E) d.1) := by
      intro b m d md
      have := hl b m
      rw [at_add _ _ _ _ _ _ (by simp [dated] at md; rcases md with rfl | rfl <;> simp only <;> omega)]
      simp [fil, -Prod.exists]
    rw [List.foldlM_cons, List.forall_mem_cons, List.pairwise_cons]
    cases e : Win.file P two t s g with
    | error c =>
      refine ⟨fun q => (by cases q), fun q => ?_⟩
      have := (file_ok two hP hg).2 ⟨rfl, q.2.1.1⟩; rw [e] at this; cases this
    | ok s1 =>
      obtain ⟨rfl, a⟩ := (file_ok two hP hg).1 e
      show l.foldlM _ _ = _ ↔ _
      rw [ih hl, add_cons]
      exact ⟨fun ⟨p, q, r⟩ => ⟨p, ⟨a, fun b m d md => ((key b m d md).1 (q b m d md)).2⟩,
        fun b m d md => ((key b m d md).1 (q b m d md)).1, r⟩,
        fun ⟨p, q, r, u⟩ => ⟨p, fun b m d md => (key b m d md).2 ⟨r b m d md, q.2 b m d md⟩, u⟩⟩

/-! Clock. -/
omit hP in
theorem E_pos : 0 < P.E := Nat.two_pow_pos _
theorem cut_lt : P.cut two < P.E := by have := hP.L; have := E_pos (P := P); unfold Par.cut; split <;> omega
theorem exp_eq (x) : P.exp two x + P.cut two + 1 = x * P.E + P.E + P.E := by
  have := cut_lt two hP
  show (x + 2) * P.E - 1 - P.cut two + _ + 1 = _
  rw [Nat.add_mul]; omega
omit hP in
theorem ep_bounds (t) : t / P.E * P.E ≤ t ∧ t < t / P.E * P.E + P.E :=
  ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add E_pos⟩
omit hP in
theorem ep_eq {t T} (a : T * P.E ≤ t) (b : t < T * P.E + P.E) : t / P.E = T :=
  Nat.div_eq_of_lt_le a (by rw [Nat.add_mul]; omega)
omit hP in
theorem mul_E {a b} (h : a ≤ b) : a * P.E ≤ b * P.E := Nat.mul_le_mul_right _ h
omit hP in
theorem lt_E {a b} (h : a * P.E < b * P.E) : a < b := Nat.lt_of_mul_lt_mul_right h
omit hP in
theorem ep_add (t k) (h : k ≤ P.E) : (t + k) / P.E = if t + k < t / P.E * P.E + P.E then t / P.E else t / P.E + 1 := by
  have := ep_bounds (P := P) t
  split
  · exact ep_eq (by omega) (by omega)
  · exact ep_eq (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
omit hP in
theorem mod_zero (t) : t % P.E = 0 ↔ t = t / P.E * P.E := by
  have := Nat.div_add_mod t P.E; rw [Nat.mul_comm] at this; omega
omit hP in
theorem seam_iff (t) : (t + 1) % P.E = 0 ↔ t + 1 = t / P.E * P.E + P.E := by
  have := ep_bounds (P := P) t
  rw [mod_zero, ep_add t 1 E_pos]; split
  · omega
  · rw [Nat.add_mul]; omega
theorem exp_prev {T} (h : T ≠ 0) : P.exp two (T - 1) + P.cut two + 1 = T * P.E + P.E := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel, exp_eq two hP, Nat.add_mul]; omega
theorem drops_iff (t) : drops P two t = true ↔ t / P.E ≠ 0 ∧ t + P.cut two + 1 = t / P.E * P.E + P.E := by
  have := ep_bounds (P := P) t
  simp only [drops, decide_eq_true_eq]
  by_cases h : t / P.E = 0
  · rw [h] at this; simp only [h]; omega
  · have := exp_prev two hP h; have := mul_E (P := P) (Nat.one_le_iff_ne_zero.2 h); omega
omit hP in
theorem x_le (t) : P.x t ≤ t / P.E := Nat.div_le_div_right (by omega)
omit hP in
theorem x_succ (t) : P.x (t + 1) = (t - P.lag) / P.E := rfl
omit hP in
theorem turn_iff (t) : P.turn t = true ↔ P.lag < t ∧ t = P.x (t + 1) * P.E + P.lag := by
  simp only [Par.turn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, mod_zero, x_succ]
  exact and_congr_right fun _ => by omega
omit hP in
theorem x_eq (t) (h : ¬ P.turn t = true) : P.x t = P.x (t + 1) := by
  have := ep_bounds (P := P) (t - P.lag); have := E_pos (P := P)
  rw [turn_iff, x_succ] at h
  exact ep_eq (T := (t - P.lag) / P.E) (by omega) (by omega)
/-- one word with any lag, two words with none -/
theorem cut_lag (hl : two = true → P.lag = 0) : P.cut two + P.lag < P.E := by
  have := hP.lag; have := cut_lt two hP
  cases two
  · simp only [Par.cut, Bool.false_eq_true, ite_false]; omega
  · have := hl rfl; omega
theorem fit_idx {t} {g : Nat × W × W} (h : P.fit two t g) : g.1 = t / P.E ∨ g.1 + 1 = t / P.E := by
  have a := Nat.le_trans h.1 (x_le t); have b := h.2
  have := exp_eq two hP g.1; have := ep_bounds (P := P) t
  have : t / P.E < g.1 + 2 := lt_E (P := P) (by rw [Nat.add_mul]; omega)
  omega
/-- when block t can add to set w -/
theorem pick_time {t w} {g : Nat × W × W} {y} (h : P.fit two t g) (p : pick P two t w g = some y) :
    (w - two.toNat) * P.E ≤ t ∧ t + P.cut two < w * P.E + P.E + two.toNat * P.E ∧ w ≤ t / P.E + 1 ∧ t / P.E ≤ w + 1 := by
  have i := fit_idx two hP h
  have := exp_eq two hP g.1; have := ep_bounds (P := P) t; have b := h.2
  have d := pick_dated P two p
  cases two
  · have : t / P.E = w := by unfold pick at p; split at p; · cases p
                             simp_all
    subst this; simp [Par.cut]; omega
  · have : g.1 = w ∨ g.1 + 1 = w := by simp [dated] at d; omega
    have := mul_E (P := P) (show w - 1 ≤ t / P.E by omega)
    have := mul_E (P := P) (show g.1 ≤ w by omega)
    simp only [Bool.toNat_true, Nat.one_mul]; omega
theorem pick_shut {t w} {g : Nat × W × W} (h : P.fit two t g) (c : w < nshut P two t) : pick P two t w g = none := by
  cases p : pick P two t w g with
  | none => rfl
  | some y =>
    have := (pick_time two hP h p).2.1
    have b := ep_bounds (P := P) (t + P.cut two)
    have := mul_E (P := P) (show w + 1 + two.toNat ≤ (t + P.cut two) / P.E by unfold nshut at c; omega)
    simp only [Nat.add_mul] at this; omega
omit hP in
theorem nshut_mono {a b} (h : a ≤ b) : nshut P two a ≤ nshut P two b :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) _
omit hP in
theorem x_shut (t) : P.x t - two.toNat ≤ nshut P two t :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) _

/-- roots of the first k files -/
def roots (P : Par) (two : Bool) (vs : List (View W)) (k : Nat) : List W := ((List.range k).map (setOf P two vs)).map (fileRoot o P)
/-- the state of the window is this function of the views -/
def winOf (P : Par) (two : Bool) (vs : List (View W)) : Win W := let t := vs.length; let T := t / P.E
  ⟨if T ≠ 0 ∧ t ≤ P.exp two (T - 1) then setOf P two vs (T - 1) else [], setOf P two vs T, setOf P two vs (T + 1),
   frOf o ChainCircuits.DomainTagNumber.hn (P.dH - P.lgE) (roots o P two vs (nshut P two t)),
   frOf o ChainCircuits.DomainTagNumber.hn (P.dH - P.lgE) (roots o P two vs (P.x t - two.toNat))⟩
def AllFit (P : Par) (two : Bool) (vs : List (View W)) : Prop := ∀ a ∈ hfrom 0 vs, P.fit two a.1 a.2
theorem set_future {vs : List (View W)} (f : AllFit P two vs) {w} (h : P.x vs.length + 1 < w) : setOf P two vs w = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun y m => ?_
  obtain ⟨a, ha, p⟩ := (mem_setOf P two).1 m
  have d := pick_dated P two p; have := (f a ha).1
  have : P.x a.1 ≤ P.x vs.length := Nat.div_le_div_right (by have := hfrom_lt ha; omega)
  simp only [dated, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at d; omega
theorem roots_snoc {vs : List (View W)} {v : View W} (f : ∀ g ∈ v.pairs, P.fit two vs.length g) {k} (h : k ≤ nshut P two vs.length) :
    roots o P two (vs ++ [v]) k = roots o P two vs k := by
  unfold roots; congr 1
  refine List.map_congr_left fun w m => ?_
  rw [setOf_snoc, fil_none P two fun g mg => pick_shut two hP (f g mg) (by have := List.mem_range.1 m; omega)]; rfl
omit hP in
theorem roots_succ (vs : List (View W)) (k) : roots o P two vs (k + 1) = roots o P two vs k ++ [fileRoot o P (setOf P two vs k)] := by
  simp [roots, List.range_succ]
theorem at_winOf {vs : List (View W)} {g : Nat × W × W} (f : P.fit two vs.length g) {d} (h : d ∈ dated g) :
    (winOf o P two vs).at (vs.length / P.E) d.1 = setOf P two vs d.1 := by
  have i := fit_idx two hP f; have b := f.2
  simp only [dated, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Win.at, winOf]
  generalize vs.length / P.E = T at *
  rcases h with rfl | rfl <;> rcases i with i | i <;> subst i <;> simp [b]
  intro; omega
/-- the filed sets before the roll -/
theorem add_winOf {vs : List (View W)} {v : View W} (f : ∀ g ∈ v.pairs, P.fit two vs.length g) :
    (winOf o P two vs).add P two vs.length v.pairs = { winOf o P two vs with
      s0 := if vs.length / P.E ≠ 0 ∧ vs.length ≤ P.exp two (vs.length / P.E - 1) then setOf P two (vs ++ [v]) (vs.length / P.E - 1) else []
      s1 := setOf P two (vs ++ [v]) (vs.length / P.E), s2 := setOf P two (vs ++ [v]) (vs.length / P.E + 1) } := by
  simp only [Win.add, winOf, setOf_snoc]; congr 1
  by_cases z : vs.length / P.E = 0
  · simp [z]
  · by_cases e : vs.length ≤ P.exp two (vs.length / P.E - 1)
    · simp [z, e]
    · simp only [z, e, ite_false, and_false, List.append_nil]
      refine fil_none P two fun g m => pick_shut two hP (f g m) ?_
      have := exp_prev two hP z; have := cut_lt two hP
      unfold nshut; rw [ep_add _ _ (by omega), if_neg (by omega)]
      have := Nat.one_le_iff_ne_zero.2 z; cases two <;> simp <;> omega
theorem step_winOf {vs : List (View W)} {v : View W} (fa : AllFit P two (vs ++ [v])) (f : ∀ g ∈ v.pairs, P.fit two vs.length g) {s'}
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) :
    Win.step o P two (winOf o P two vs) vs.length v = .ok s' ↔ s' = winOf o P two (vs ++ [v]) ∧
      (∀ g ∈ v.pairs, ∀ d ∈ dated g, d.2 ∉ setOf P two vs d.1) ∧
      v.pairs.Pairwise fun a b => ∀ d ∈ dated b, pick P two vs.length d.1 a ≠ some d.2 := by
  have fo := fun s' => fold_ok (s := winOf o P two vs) (s' := s') two hP fun g m => fit_idx two hP (f g m)
  have key : (∀ g ∈ v.pairs, ∀ d ∈ dated g, d.2 ∉ (winOf o P two vs).at (vs.length / P.E) d.1) ↔
      ∀ g ∈ v.pairs, ∀ d ∈ dated g, d.2 ∉ setOf P two vs d.1 :=
    forall_congr' fun g => forall_congr' fun m => forall_congr' fun d => forall_congr' fun md => by
      rw [at_winOf o two hP (f g m) md]
  simp only [key] at fo
  unfold Win.step
  cases e : v.pairs.foldlM (Win.file P two vs.length) (winOf o P two vs) with
  | error c => exact ⟨fun q => (by cases q), fun q => by have := (fo _).2 ⟨rfl, q.2⟩; rw [e] at this; cases this⟩
  | ok s1 =>
    obtain ⟨rfl, a⟩ := (fo _).1 e
    simp only [a, and_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq, add_winOf o two hP f]
    rw [and_iff_left a.1, eq_comm]
    refine iff_of_eq (congrArg _ ?_)
    have fut := set_future two hP fa (w := vs.length / P.E + 1 + 1) (by
      have : (vs.length - P.lag) / P.E ≤ vs.length / P.E := Nat.div_le_div_right (by omega)
      rw [List.length_append, List.length_singleton, x_succ]; omega)
    have c := cut_lt two hP; have b := ep_bounds (P := P) vs.length
    have r1 := roots_snoc o two hP f (Nat.le_refl _); have r2 := roots_snoc o two hP f (x_shut two _)
    have hc : (if P.turn vs.length = true then (winOf o P two vs).shut else (winOf o P two vs).cur) = (winOf o P two (vs ++ [v])).cur := by
      simp only [winOf, List.length_append, List.length_singleton, ← r1, ← r2]
      split
      · next q =>
        have := cut_lag two hP hl; rw [turn_iff] at q
        rw [nshut, ep_eq (T := P.x (vs.length + 1)) (by omega) (by omega)]
      · next q => rw [x_eq _ q]
    have n0 := ep_add (P := P) vs.length (P.cut two) (by omega)
    have n1 := ep_add (P := P) vs.length (1 + P.cut two) (by omega)
    have n2 := ep_add (P := P) vs.length 1 E_pos
    have xp := fun h => exp_prev (T := vs.length / P.E) two hP h
    have xq := exp_eq two hP (vs.length / P.E)
    simp only [nshut, n0] at r1
    have c0 : two = false → P.cut two = 0 := fun e => by simp [Par.cut, e]
    simp only [hc, seam_iff, drops_iff two hP]
    simp only [winOf, List.length_append, List.length_singleton, ← frOf_snoc, nshut, Nat.add_assoc vs.length, n0, n1, n2]
    rw [← r1]
    clear r1 r2 hc key e fo a n0 n1 n2 f fa
    generalize vs.length / P.E = T at *
    generalize vs.length = t at *
    generalize vs ++ [v] = ws at *
    generalize hsh : (if two = true then _ else _ : Fr W) = sh
    have hs : sh = frOf o ChainCircuits.DomainTagNumber.hn (P.dH - P.lgE)
        (roots o P two ws ((if t + (1 + P.cut two) < T * P.E + P.E then T else T + 1) - two.toNat)) := by
      subst hsh
      cases two
      · have := c0 rfl
        simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.sub_zero]
        rw [if_pos (show t + P.cut false < _ by omega)]
        split
        · rw [if_neg (by omega), roots_succ]
        · rw [if_pos (by omega)]
      · simp only [ite_true, Bool.toNat_true]
        split
        · next q =>
          have := xp q.1
          rw [if_pos (by omega), if_pos ⟨q.1, by omega⟩, if_neg (by omega), ← roots_succ]
          congr 2; omega
        · next q => congr 2; split <;> split <;> omega
    rw [hs]
    split
    · simp only [if_neg (show ¬ t + 1 < T * P.E + P.E by omega), fut, Nat.add_sub_cancel]
      rw [if_pos (show T + 1 ≠ 0 ∧ t + 1 ≤ P.exp two T from ⟨by omega, by omega⟩)]
    · simp only [if_pos (show t + 1 < T * P.E + P.E by omega)]
      congr 1
      by_cases z : T = 0
      · simp [z]
      · have := xp z
        split
        · rw [if_neg (by omega)]
        · split
          · rw [if_pos ⟨z, by omega⟩]
          · rw [if_neg (by omega)]

variable {Q : Nat}
omit hP in
theorem fits_fit {t} {v : View W} (f : Fits P (hGap P two Q) t v) : ∀ g ∈ v.pairs, P.fit two t g := f.2.2
omit hP in
theorem allFit_snoc {vs : List (View W)} {v} (a : AllFit P two vs) (f : ∀ g ∈ v.pairs, P.fit two vs.length g) :
    AllFit P two (vs ++ [v]) := by
  intro y m
  rw [hfrom_append, hfrom_one] at m
  rcases List.mem_append.1 m with m | m
  · exact a y m
  · obtain ⟨g, mg, rfl⟩ := List.mem_map.1 m; simpa using f g mg
/-- later actions show no word that an earlier one filed -/
def Apart (P : Par) (two : Bool) (vs : List (View W)) : Prop :=
  (hfrom 0 vs).Pairwise fun a b => a.1 ≤ b.1 ∧ ∀ d ∈ dated b.2, pick P two a.1 d.1 a.2 ≠ some d.2
structure Inv (P : Par) (two : Bool) (vs : List (View W)) (s : Win W) : Prop where
  st : s = winOf o P two vs
  fit : AllFit P two vs
  apart : Apart P two vs
  len : vs.length < 2 ^ P.dH
  cap : ∀ v ∈ vs, v.pairs.length < 2 ^ P.dI
/-- state = spec -/
theorem run_inv {vs s} (r : Run o P (hGap P two Q) vs s)
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) : Inv o P two vs s := by
  induction r with
  | nil =>
    refine ⟨?_, fun _ m => (by cases m), .nil, Nat.two_pow_pos _, fun _ m => (by cases m)⟩
    have : P.cut two / P.E = 0 := Nat.div_eq_of_lt (cut_lt two hP)
    simp [winOf, setOf, roots, nshut, this, Par.x, frOf, hGap]
  | @snoc vs s v s' _ f e ih =>
    have ff := fits_fit two f
    have fa := allFit_snoc two ih.fit ff
    obtain ⟨a, b, c⟩ := (step_winOf o two hP fa ff).1 (ih.st ▸ e)
    refine ⟨a, fa, ?_, by simpa using f.1, fun y m => ?_⟩
    · unfold Apart; rw [hfrom_append, hfrom_one]
      refine List.pairwise_append.2 ⟨ih.apart, ?_, fun x mx y my => ?_⟩
      · rw [List.pairwise_map]; simpa using c
      · obtain ⟨g, mg, rfl⟩ := List.mem_map.1 my
        exact ⟨Nat.le_of_lt (hfrom_lt mx).2, fun d md p => b g mg d md ((mem_setOf P two).2 ⟨x, mx, p⟩)⟩
    · rcases List.mem_append.1 m with m | m
      · exact ih.cap y m
      · cases List.mem_singleton.1 m; exact f.2.1
theorem x_lt {n} (h : n < 2 ^ P.dH) : P.x n < 2 ^ (P.dH - P.lgE) := by
  refine Nat.lt_of_le_of_lt (x_le n) ((Nat.div_lt_iff_lt_mul E_pos).2 ?_)
  rwa [Par.E, ← Nat.pow_add, Nat.sub_add_cancel hP.d.1]
/-- the history root in force -/
theorem run_root {vs s} (r : Run o P (hGap P two Q) vs s)
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) :
    (hGap P two Q).root o s = root o DomainTagNumber.hn (P.dH - P.lgE) (roots o P two vs (P.x vs.length - two.toNat)) := by
  have i := run_inv o two hP r
  rw [i.st]; refine frOf_root o _ _ _ ?_
  have := x_lt hP i.len; simp [roots]; omega
omit hP in
theorem set_split (vs : List (View W)) (k w) (h : k ≤ vs.length) :
    setOf P two vs w = setFrom P two k (vs.drop k) w ++ setOf P two (vs.take k) w := by
  conv => lhs; rw [← List.take_append_drop k vs]
  simp [setOf_eq, setFrom, hfrom_append, Nat.min_eq_left h, -List.take_append_drop]
omit hP in
theorem mem_split (vs : List (View W)) (k) (h : k ≤ vs.length) {a} :
    a ∈ hfrom 0 vs ↔ a ∈ hfrom 0 (vs.take k) ∨ a ∈ hfrom k (vs.drop k) := by
  conv => lhs; rw [← List.take_append_drop k vs]
  simp [hfrom_append, Nat.min_eq_left h, -List.take_append_drop]
/-- closed sets do not change -/
theorem set_stable {vs : List (View W)} (f : AllFit P two vs) {n w} (h : n ≤ vs.length) (c : w < nshut P two n) :
    setOf P two (vs.take n) w = setOf P two vs w := by
  rw [set_split two vs n w h]
  suffices setFrom P two n (vs.drop n) w = [] by rw [this]; rfl
  simp only [setFrom, List.reverse_eq_nil_iff, List.filterMap_eq_nil_iff]
  exact fun a m => pick_shut two hP (f a ((mem_split vs n h).2 (.inr m)))
    (Nat.lt_of_lt_of_le c (nshut_mono two (hfrom_lt m).1))
/-- set w reads no block below (w - two) E -/
theorem set_local {vs : List (View W)} (f : AllFit P two vs) {k w} (h : k ≤ vs.length) (c : k ≤ (w - two.toNat) * P.E) :
    setOf P two vs w = setFrom P two k (vs.drop k) w := by
  rw [set_split two vs k w h]
  suffices setOf P two (vs.take k) w = [] by rw [this]; simp
  refine List.eq_nil_iff_forall_not_mem.2 fun y m => ?_
  obtain ⟨a, ha, p⟩ := (mem_setOf P two).1 m
  have := (pick_time two hP (f a ((mem_split vs k h).2 (.inl ha))) p).1
  have := (hfrom_lt ha).2
  simp only [List.length_take] at this; omega
/-- first height that the held sets read -/
def base (P : Par) (two : Bool) (t : Nat) : Nat := (t / P.E - (1 + two.toNat)) * P.E
omit hP in
theorem base_le (t) : base P two t ≤ t := Nat.le_trans (mul_E (Nat.sub_le _ _)) (ep_bounds t).1
theorem held_local {vs : List (View W)} (f : AllFit P two vs) {w} (h : vs.length / P.E - 1 ≤ w) :
    setOf P two vs w = setFrom P two (base P two vs.length) (vs.drop (base P two vs.length)) w :=
  set_local two hP f (base_le two _) (mul_E (by generalize vs.length / P.E = T at *; omega))
/-- locality: the sets are a function of the views of the current epoch and the back = 1 + two before it -/
theorem win_local {vs vs' s s'} (r : Run o P (hGap P two Q) vs s) (r' : Run o P (hGap P two Q) vs' s') (l : vs.length = vs'.length)
    (e : vs.drop (base P two vs.length) = vs'.drop (base P two vs.length))
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) : s.s0 = s'.s0 ∧ s.s1 = s'.s1 ∧ s.s2 = s'.s2 := by
  have i := run_inv o two hP r; have i' := run_inv o two hP r'
  have q : ∀ w, vs.length / P.E - 1 ≤ w → setOf P two vs w = setOf P two vs' w := fun w h => by
    rw [held_local two hP i.fit h, held_local two hP i'.fit (l ▸ h), ← l, e]
  rw [i.st, i'.st]
  simp only [winOf, ← l]
  rw [q _ (Nat.le_refl _), q _ (Nat.sub_le _ _), q _ (Nat.le_succ_of_le (Nat.sub_le _ _))]; simp

theorem win_live {vs s v} (r : Run o P (hGap P two Q) vs s) (f : Fits P (hGap P two Q) vs.length v) (n : (shown v.pairs).Nodup)
    (h : ∀ d ∈ shown v.pairs, d ∉ shown (acts vs))
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) : ∃ s', (hGap P two Q).step o s vs.length v = .ok s' := by
  have i := run_inv o two hP r; have ff := fits_fit two f
  refine ⟨_, i.st ▸ (step_winOf o two hP (allFit_snoc two i.fit ff) ff).2 ⟨rfl, fun g m d md q => ?_, ?_⟩⟩
  · exact h d (List.mem_flatMap.2 ⟨g, m, md⟩) (setOf_shown P two q)
  · exact (List.pairwise_flatMap.1 n).2.imp fun q d md p => q _ (pick_dated P two p) d md rfl
omit hP in
theorem lastN_app (a b : List W) : lastN b.length (a ++ b) = b := by simp [lastN]
theorem win_undo {vs s v s'} (r : Run o P (hGap P two Q) vs s) (f : Fits P (hGap P two Q) vs.length v)
    (e : (hGap P two Q).step o s vs.length v = .ok s') (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) :
    (hGap P two Q).undo vs.length s' ((hGap P two Q).mark vs.length s) = s := by
  have i := run_inv o two hP r
  have z : (vs.length + 1) % P.E = 0 → drops P two vs.length = false → s.s0 = [] := by
    intro a b
    rw [seam_iff] at a; rw [← Bool.not_eq_true, drops_iff two hP] at b
    rw [i.st]; refine if_neg fun q => ?_
    have := exp_prev two hP q.1; have := q.1; have := q.2; omega
  change Win.step o P two s vs.length v = _ at e
  unfold Win.step at e
  cases e1 : v.pairs.foldlM (Win.file P two vs.length) s with
  | error c => rw [e1] at e; cases e
  | ok s1 =>
    rw [e1] at e
    obtain ⟨rfl, _⟩ := (fold_ok two hP fun g m => fit_idx two hP (fits_fit two f g m)).1 e1
    cases e
    obtain ⟨s0, s1, s2, sh, cu⟩ := s
    by_cases a : (vs.length + 1) % P.E = 0 <;> cases b : drops P two vs.length <;>
      simp [hGap, Win.undo, Win.add, a, b, lastN_app]
    · exact z a b
    all_goals simp [lastN]

/-! Sizes. a = cap on actions a block. -/
omit hP in
theorem acts_le {vs : List (View W)} {a} (h : ∀ v ∈ vs, v.pairs.length ≤ a) : (acts vs).length ≤ vs.length * a := by
  induction vs with
  | nil => simp [acts]
  | cons v r ih =>
    have := ih fun y m => h y (.tail _ m); have := h v (.head _)
    simp only [acts, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul] at *; omega
omit hP in
theorem hfrom_length (k) (vs : List (View W)) : (hfrom k vs).length = (acts vs).length := by
  rw [← hfrom_acts k, List.length_map]
omit hP in
theorem setFrom_le (k) (vs : List (View W)) (w) : (setFrom P two k vs w).length ≤ (acts vs).length := by
  rw [setFrom, List.length_reverse, ← hfrom_length k]; exact List.length_filterMap_le _ _
/-- a set holds at most E a words (one-word window), (3E - L) a words (two-word window) -/
theorem set_cap {vs : List (View W)} (f : AllFit P two vs) {a} (h : ∀ v ∈ vs, v.pairs.length ≤ a) (w) :
    (setOf P two vs w).length ≤ (P.E + two.toNat * (P.E + P.E) - P.cut two) * a := by
  have c := cut_lt two hP
  obtain ⟨n, hn, e, b⟩ : ∃ n, n ≤ vs.length ∧ setOf P two (vs.take n) w = setOf P two vs w ∧
      n + P.cut two ≤ w * P.E + P.E + two.toNat * P.E := by
    by_cases q : vs.length + P.cut two ≤ w * P.E + P.E + two.toNat * P.E
    · exact ⟨_, Nat.le_refl _, by simp, q⟩
    · refine ⟨w * P.E + P.E + two.toNat * P.E - P.cut two, by omega, set_stable two hP f (by omega) ?_, by omega⟩
      unfold nshut
      rw [ep_eq (T := w + 1 + two.toNat) (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)]; omega
  have f' : AllFit P two (vs.take n) := fun y m => f y ((mem_split vs n hn).2 (.inl m))
  have l : (vs.take n).length = n := by simp [hn]
  rw [← e, set_local two hP f' (k := min n ((w - two.toNat) * P.E)) (by omega) (by omega)]
  refine Nat.le_trans (setFrom_le ..) (Nat.le_trans (acts_le fun y m => h y (List.mem_of_mem_take (List.mem_of_mem_drop m)))
    (Nat.mul_le_mul_right _ ?_))
  have := mul_E (P := P) (show w ≤ w - two.toNat + two.toNat by omega)
  simp only [List.length_drop, l, Nat.add_mul, Nat.mul_add] at *; omega
theorem set_lt {vs s} (i : Inv o P two vs s) (w) : (setOf P two vs w).length < 2 ^ P.dF := by
  have := set_cap two hP i.fit (fun v m => Nat.le_of_lt (i.cap v m)) w
  refine Nat.lt_of_le_of_lt this ?_
  rw [show 2 ^ P.dF = (4 * P.E) * 2 ^ P.dI by rw [Par.dF, Par.E, Nat.pow_add, Nat.pow_add, Nat.mul_assoc 4]; omega]
  refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos _)
  have := E_pos (P := P); cases two <;> simp <;> omega
omit hP in
theorem three_le {α β} (f g h : α → Option β) (k) (l : List α)
    (b : ∀ a ∈ l, (f a).toList.length + (g a).toList.length + (h a).toList.length ≤ k) :
    (l.filterMap f).length + (l.filterMap g).length + (l.filterMap h).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have := ih fun y m => b y (.tail _ m); have := b a (.head _)
    simp only [List.filterMap_cons, List.length_cons, Nat.mul_add]
    cases ha : f a <;> cases hb : g a <;> cases hc : h a <;> simp [ha, hb, hc] at this ⊢ <;> omega
def words (s : Win W) : Nat := s.s0.length + s.s1.length + s.s2.length
/-- the three sets, from height k on; c: the oldest set is held -/
def held (P : Par) (two : Bool) (c : Prop) [Decidable c] (T k : Nat) (vs : List (View W)) : Nat :=
  (if c then setFrom P two k vs (T - 1) else []).length + (setFrom P two k vs T).length + (setFrom P two k vs (T + 1)).length
omit hP in
theorem held_le {c : Prop} [Decidable c] {T k} {vs : List (View W)} (m)
    (b : ∀ a ∈ hfrom k vs, (if c then pick P two a.1 (T - 1) a.2 else none).toList.length + (pick P two a.1 T a.2).toList.length +
      (pick P two a.1 (T + 1) a.2).toList.length ≤ m) : held P two c T k vs ≤ m * (acts vs).length := by
  have := three_le _ _ _ m _ b
  rw [hfrom_length] at this
  by_cases q : c <;> simp [held, setFrom, q] at this ⊢ <;> omega
omit hP in
theorem pick_three {c : Prop} [Decidable c] {T} (z : c → T ≠ 0) (t) (g : Nat × W × W) :
    (if c then pick P two t (T - 1) g else none).toList.length + (pick P two t T g).toList.length +
      (pick P two t (T + 1) g).toList.length ≤ 1 + two.toNat := by
  unfold pick; generalize t / P.E = u
  cases two <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, false_and, true_and, ite_false] <;>
    (repeat' split) <;> simp <;> grind
theorem words_eq {vs s} (i : Inv o P two vs s) : words s =
    held P two (vs.length / P.E ≠ 0 ∧ vs.length ≤ P.exp two (vs.length / P.E - 1)) (vs.length / P.E)
      (base P two vs.length) (vs.drop (base P two vs.length)) := by
  rw [i.st]
  simp only [words, winOf, held]
  rw [held_local two hP i.fit (Nat.le_refl _), held_local two hP i.fit (Nat.sub_le _ _),
    held_local two hP i.fit (Nat.le_succ_of_le (Nat.sub_le _ _))]
theorem words_le {vs s} (i : Inv o P two vs s) : words s ≤ (1 + two.toNat) * (acts (vs.drop (base P two vs.length))).length := by
  rw [words_eq o two hP i]; exact held_le two _ fun a _ => pick_three two (·.1) _ _
omit hP in
theorem held_split {c : Prop} [Decidable c] (T k) (a b : List (View W)) :
    held P two c T k (a ++ b) = held P two c T k a + held P two c T (k + a.length) b := by
  by_cases q : c <;> simp [held, setFrom, hfrom_append, q] <;> omega
/-- one-word window: at most (2E - 1) a words in the state -/
theorem words_state_bound {vs s a} (i : Inv o P false vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ a) : words s ≤ (2 * P.E - 1) * a := by
  have := words_le o false hP i
  simp only [Bool.toNat_false, Nat.add_zero, Nat.one_mul] at this
  refine Nat.le_trans this (Nat.le_trans (acts_le fun y m => h y (List.mem_of_mem_drop m)) (Nat.mul_le_mul_right _ ?_))
  have := ep_bounds (P := P) vs.length
  have := mul_E (P := P) (show vs.length / P.E ≤ vs.length / P.E - 1 + 1 by omega)
  simp only [base, List.length_drop, Nat.add_mul, Bool.toNat_false, Nat.add_zero] at *; omega
/-- two-word window: at most (5E - 2L - 2) a words in the state -/
theorem words_twoWord {vs s a} (i : Inv o P true vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ a) :
    words s ≤ (5 * P.E - 2 * P.L - 2) * a ∨ words s ≤ (3 * P.E - 2) * a := by
  have e := words_eq o true hP i
  have b := ep_bounds (P := P) vs.length
  have xp := fun z => exp_prev (T := vs.length / P.E) true hP z
  have bl := base_le (P := P) true vs.length
  have f := i.fit
  simp only [base, Par.cut, ite_true, Bool.toNat_true] at e xp bl
  generalize vs.length / P.E = T at *
  -- blocks below epoch j give m words an action, the others at most 2
  have cut : ∀ {c : Prop} [Decidable c] (k j m : Nat), (c → T ≠ 0) → k ≤ j → j ≤ vs.length →
      (∀ y ∈ hfrom 0 vs, y.1 < j → (if c then pick P true y.1 (T - 1) y.2 else none).toList.length +
        (pick P true y.1 T y.2).toList.length + (pick P true y.1 (T + 1) y.2).toList.length ≤ m) →
      held P true c T k (vs.drop k) ≤ m * ((j - k) * a) + held P true c T j (vs.drop j) := by
    intro c _ k j m z kj jl q
    have l : ((vs.drop k).take (j - k)).length = j - k := by simp; omega
    rw [← List.take_append_drop (j - k) (vs.drop k), held_split, l, List.drop_drop, show k + (j - k) = j by omega]
    refine Nat.add_le_add_right (Nat.le_trans (held_le true m fun y my => q y ?_ ?_) (Nat.mul_le_mul_left _ ?_)) _
    · refine (mem_split vs k (by omega)).2 (.inr ?_)
      rw [← List.take_append_drop (j - k) (vs.drop k), hfrom_append]; exact List.mem_append_left _ my
    · have := (hfrom_lt my).2; omega
    · have := acts_le (vs := (vs.drop k).take (j - k)) fun y m => h y (List.mem_of_mem_drop (List.mem_of_mem_take m))
      rwa [l] at this
  have top : ∀ {c : Prop} [Decidable c] (j : Nat), (c → T ≠ 0) → held P true c T j (vs.drop j) ≤ 2 * ((vs.length - j) * a) := by
    intro c _ j z
    refine Nat.le_trans (held_le true 2 fun y _ => pick_three true z _ _) (Nat.mul_le_mul_left _ ?_)
    simpa using acts_le (vs := vs.drop j) fun y m => h y (List.mem_of_mem_drop m)
  have none : ∀ y ∈ hfrom 0 vs, ∀ w, y.1 < (w - 1) * P.E → pick P true y.1 w y.2 = none := fun y my w l => by
    cases p : pick P true y.1 w y.2 with
    | none => rfl
    | some _ => have := (pick_time true hP (f y my) p).1; simp at this; omega
  have m1 := mul_E (P := P) (show T - (1 + 1) ≤ T - 1 by omega)
  have m2 := mul_E (P := P) (show T - 1 ≤ T by omega)
  have m3 := mul_E (P := P) (show T - 1 ≤ T - (1 + 1) + 1 by omega)
  have m4 := mul_E (P := P) (show T ≤ T - 1 + 1 by omega)
  simp only [Nat.add_mul] at m3 m4
  rw [e]
  by_cases c : T ≠ 0 ∧ vs.length ≤ P.exp true (T - 1)
  · have := xp c.1; have := c.2
    refine .inl (Nat.le_trans (cut _ ((T - 1) * P.E) 1 (·.1) m1 (by omega) fun y my l => ?_)
      (Nat.le_trans (Nat.add_le_add_left (top _ (·.1)) _) ?_))
    · rw [none y my T l, none y my (T + 1) (by simp; omega)]; simp
    · rw [Nat.one_mul, ← Nat.mul_assoc, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · refine .inr (Nat.le_trans (cut _ ((T - 1) * P.E) 0 (·.1) m1 (by omega) fun y my l => ?_) ?_)
    · rw [none y my T l, none y my (T + 1) (by simp; omega), if_neg c]; simp
    · rw [Nat.zero_mul, Nat.zero_add]
      refine Nat.le_trans (cut _ (T * P.E) 1 (·.1) m2 (by omega) fun y my l => ?_)
        (Nat.le_trans (Nat.add_le_add_left (top _ (·.1)) _) ?_)
      · rw [none y my (T + 1) (by simpa using l), if_neg c]; simp
      · rw [Nat.one_mul, ← Nat.mul_assoc, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
theorem words_twoWord' {vs s a} (i : Inv o P true vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ a) : words s ≤ (5 * P.E - 2 * P.L - 2) * a :=
  (words_twoWord o hP i h).elim id fun q => Nat.le_trans q (Nat.mul_le_mul_right _ (by have := hP.L; omega))
omit hP in
theorem filled_pow (t d) (xs : List W) : 2 ^ ((frOf o t d xs).filterMap id).length ≤ xs.length + 1 := by
  induction d generalizing xs with
  | zero => have : frOf o t 0 xs = [] := List.eq_nil_of_length_eq_zero (frOf_length ..)
            simp [this]
  | succ d ih =>
    have := ih (AppendTrees.upF (ChainCircuits.nd o t) xs)
    rw [AppendTrees.upF_length] at this
    rw [frOf_succ, List.filterMap_cons]
    cases e : AppendTrees.odd xs with
    | none => simp only [id]; omega
    | some y =>
      have : xs.length % 2 = 1 := Classical.byContradiction fun q => by rw [AppendTrees.odd_eq, if_neg q] at e; cases e
      simp only [id, List.length_cons]; omega
omit hP in
/-- filled slots of a frontier -/
theorem filled_le (t d) (xs : List W) {n} (h : xs.length ≤ n) : ((frOf o t d xs).filterMap id).length ≤ 1 + n.log2 := by
  have := filled_pow o t d xs; have := Nat.lt_log2_self (n := n)
  have := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (show 2 ^ ((frOf o t d xs).filterMap id).length ≤ 2 ^ (n.log2 + 1) by omega)
  omega
omit hP in
theorem size_ws (l : List W) : (Doc.list (l.map Doc.w)).size = l.length := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, Doc.list, Doc.size, ih, List.length_cons]; omega
omit hP in
theorem size_fr (f : Fr W) : f.doc.size = f.length := by
  induction f with
  | nil => rfl
  | cons a r ih =>
    have : (Fr.doc (a :: r)).size = max 1 (Doc.ws a.toList).size + (Fr.doc r).size := rfl
    rw [this, ih]; cases a <;> simp [Doc.ws, Doc.list, Doc.size] <;> omega
theorem nshut_le (t) : nshut P two t ≤ t := by
  have c := cut_lt two hP
  have := Nat.div_le_self t P.E
  unfold nshut; cases two
  · simpa [Par.cut] using this
  · rw [ep_add _ _ (by omega)]; split <;> simp <;> omega
theorem win_small {vs s} (r : Run o P (hGap P two Q) vs s)
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) : ((hGap P two Q).doc s).size ≤
    (2 * (P.dH - P.lgE) + 5) + (1 + two.toNat) * (acts (vs.drop (base P two vs.length))).length := by
  have i := run_inv o two hP r
  have w := words_le o two hP i
  have a : s.shut.length = P.dH - P.lgE := by rw [i.st]; exact frOf_length ..
  have b : s.cur.length = P.dH - P.lgE := by rw [i.st]; exact frOf_length ..
  simp only [hGap, Doc.list, Doc.ws, Doc.size, size_ws, size_fr, words] at *
  omega

/-! Join: the window from the frontier in force and the recent views. -/
def rebuild (P : Par) (two : Bool) (t k : Nat) (cur : Fr W) (rec : List (View W)) : Win W :=
  let T := t / P.E; let S := setFrom P two k rec; let j := P.x t - two.toNat
  ⟨if T ≠ 0 ∧ t ≤ P.exp two (T - 1) then S (T - 1) else [], S T, S (T + 1),
   if j < nshut P two t then cur.push o ChainCircuits.DomainTagNumber.hn (fileRoot o P (S j)) else cur, cur⟩
/-- k is at most 1 (one-word window) or 2 (two-word window) epochs before the epoch of the last block, whatever the lag -/
theorem win_rebuild {vs s} (r : Run o P (hGap P two Q) vs s) {k} (h : k ≤ ((vs.length - 1) / P.E - (1 + two.toNat)) * P.E)
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) : s = rebuild o P two vs.length k s.cur (vs.drop k) := by
  have i := run_inv o two hP r
  have c := cut_lag two hP hl
  have x : (vs.length - 1) / P.E ≤ vs.length / P.E := Nat.div_le_div_right (by omega)
  have kl : k ≤ vs.length := Nat.le_trans h (Nat.le_trans (mul_E (Nat.le_trans (Nat.sub_le _ _) x)) (ep_bounds (P := P) vs.length).1)
  have q : ∀ w, (vs.length - 1) / P.E - 1 ≤ w → setFrom P two k (vs.drop k) w = setOf P two vs w := fun w a =>
    (set_local two hP i.fit kl (Nat.le_trans h (mul_E (by omega)))).symm
  have up : ∀ t, t ≤ vs.length + P.cut two → t / P.E ≤ P.x vs.length + 1 := fun t l => by
    have : t / P.E ≤ (vs.length - 1 - P.lag + P.E) / P.E := Nat.div_le_div_right (by omega)
    rwa [Nat.add_div_right _ E_pos] at this
  have n : nshut P two vs.length ≤ P.x vs.length - two.toNat + 1 := by
    have := up _ (Nat.le_refl _); unfold nshut; omega
  have j : (vs.length - 1) / P.E - 1 ≤ P.x vs.length - two.toNat := by
    have := up (vs.length - 1) (by omega)
    cases two
    · simp only [Bool.toNat_false]; omega
    · simp [Par.x, hl rfl]
  have m := x_shut (P := P) two vs.length
  rw [i.st]
  simp only [rebuild, winOf]
  have y := Nat.le_trans (Nat.sub_le _ 1) x
  rw [q _ (Nat.sub_le_sub_right x 1), q _ y, q _ (Nat.le_succ_of_le y), q _ j]
  congr 1
  split
  · rw [← frOf_snoc, ← roots_succ]; congr 2; omega
  · congr 2; omega
/-- two-word window: no dated word is shown twice -/
theorem shown_nodup {vs s} (r : Run o P (hGap P true Q) vs s) (hl : P.lag = 0) : (shown (acts vs)).Nodup := by
  have i := run_inv o true hP r fun _ => hl
  refine List.pairwise_flatMap.2 ⟨fun g _ => by simp [dated], ?_⟩
  rw [← hfrom_acts 0, List.pairwise_map]
  refine i.apart.imp fun {a b} q d md e me de => q.2 e me ?_
  subst de
  simp only [dated, List.mem_cons, List.not_mem_nil, or_false] at md
  rcases md with rfl | rfl <;> simp [pick]
/-- second words filed in set w -/
def fwd (vs : List (View W)) (w : Nat) : List W := (acts vs).filterMap fun g => if g.1 + 1 = w then some g.2.2 else none
omit hP in
/-- two-word window: if an equal first word of the same index brings an equal second word, first words need no probe by g0 -/
theorem hot_probe {vs : List (View W)} {g : Nat × W × W} (h : ∀ a ∈ acts vs, a.1 = g.1 → a.2.1 = g.2.1 → a.2.2 = g.2.2) :
    (∀ d ∈ dated g, d.2 ∉ setOf P true vs d.1) ↔ g.2.1 ∉ fwd vs g.1 ∧ g.2.2 ∉ setOf P true vs (g.1 + 1) := by
  simp only [dated, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine and_congr_left fun n => not_congr ?_
  rw [mem_setOf, fwd, ← hfrom_acts 0, List.filterMap_map, List.mem_filterMap]
  refine exists_congr fun a => and_congr_right fun m => ?_
  by_cases e : a.2.1 = g.1
  · have := h a.2 (hfrom_acts 0 vs ▸ List.mem_map_of_mem m) e
    have : a.2.2.1 ≠ g.2.1 := fun q => n ((mem_setOf P true).2 ⟨a, m, by simp [pick, e, this q]⟩)
    simp [pick, e, this]
  · simp [pick, e]
omit hP in
theorem cnt_le {vs : List (View W)} {a} (h : ∀ v ∈ vs, v.pairs.length ≤ a) (k) :
    ((hfrom 0 vs).filter fun y => decide (k ≤ y.1)).length ≤ (vs.length - k) * a := by
  have e : (hfrom 0 (vs.take k)).filter (fun y => decide (k ≤ y.1)) = [] :=
    List.filter_eq_nil_iff.2 fun y m => by have := (hfrom_lt m).2; simp at this ⊢; omega
  conv => lhs; rw [← List.take_append_drop k vs, hfrom_append, List.filter_append, e, List.nil_append]
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [hfrom_length]
  simpa using acts_le (vs := vs.drop k) fun y m => h y (List.mem_of_mem_drop m)
omit hP in
theorem three_wt {α β} (f g h : α → Option β) (p q : α → Bool) (l : List α)
    (b : ∀ a ∈ l, (f a).toList.length + (g a).toList.length + (h a).toList.length ≤ (p a).toNat + (q a).toNat) :
    (l.filterMap f).length + (l.filterMap g).length + (l.filterMap h).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have := ih fun y m => b y (.tail _ m); have := b a (.head _)
    simp only [List.filterMap_cons, List.filter_cons]
    cases ha : f a <;> cases hb : g a <;> cases hc : h a <;> cases hp : p a <;> cases hq : q a <;>
      simp [ha, hb, hc, hp, hq] at this ⊢ <;> omega
/-- two-word window, words that are probed while index T is accepted: at most (4E - 2L - 2) a -/
theorem hot_le {vs : List (View W)} {a T} (f : AllFit P true vs) (h : ∀ v ∈ vs, v.pairs.length ≤ a)
    (e : vs.length / P.E = T + 1) (c : vs.length ≤ P.exp true T) :
    (fwd vs T).length + (setOf P true vs (T + 1)).length + (setOf P true vs (T + 2)).length ≤ (4 * P.E - 2 * P.L - 2) * a := by
  rw [fwd, ← hfrom_acts 0, List.filterMap_map, setOf_eq, setOf_eq, setFrom, setFrom, List.length_reverse, List.length_reverse]
  refine Nat.le_trans (three_wt _ _ _ (fun y => decide ((T - 1) * P.E ≤ y.1)) (fun y => decide ((T + 1) * P.E ≤ y.1)) _
    fun y m => ?_) (Nat.le_trans (Nat.add_le_add (cnt_le h _) (cnt_le h _)) ?_)
  · have lo : ∀ j, j ≤ y.2.1 → j * P.E ≤ y.1 := fun j q =>
      Nat.le_trans (mul_E (Nat.le_trans q (Nat.le_trans (f y m).1 (x_le _)))) (ep_bounds _).1
    have l1 := lo (T - 1); have l2 := lo (T + 1)
    simp only [Function.comp, pick, Bool.not_true, Bool.false_eq_true, false_and, ite_false]
    by_cases p : (T - 1) * P.E ≤ y.1 <;> by_cases q : (T + 1) * P.E ≤ y.1 <;> (repeat' split) <;> simp [p, q] <;> omega
  · have := exp_eq true hP T; have := ep_bounds (P := P) vs.length
    have := mul_E (P := P) (show T ≤ T - 1 + 1 by omega)
    simp only [e, Par.cut, ite_true, Nat.add_mul] at *
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
/-- the history root of index x reads only the blocks below x E - cut: a shallower reorg keeps every row -/
theorem root_final {vs vs' s s'} (r : Run o P (hGap P two Q) vs s) (r' : Run o P (hGap P two Q) vs' s')
    (x : P.x vs.length = P.x vs'.length)
    (e : vs.take (P.x vs.length * P.E - P.cut two) = vs'.take (P.x vs.length * P.E - P.cut two))
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) :
    (hGap P two Q).root o s = (hGap P two Q).root o s' := by
  rw [run_root o two hP r, run_root o two hP r', ← x, roots, roots]; congr 2
  refine List.map_congr_left fun w m => ?_
  have m := List.mem_range.1 m
  have c := cut_lt two hP
  have b : ∀ n, P.x n * P.E - P.cut two ≤ n := fun n =>
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (mul_E (x_le n)) (ep_bounds n).1)
  have := mul_E (P := P) (show 1 ≤ P.x vs.length by omega)
  have n : w < nshut P two (P.x vs.length * P.E - P.cut two) := by
    unfold nshut; rw [ep_eq (T := P.x vs.length) (by omega) (by omega)]; exact m
  rw [← set_stable two hP (run_inv o two hP r).fit (b _) n, ← set_stable two hP (run_inv o two hP r').fit (x ▸ b _) n, e]
/-- after n blocks the root in force reads no block from n - 1 - lag - cut on: a reorg of lag + cut + 1 blocks that ends at
    the same index keeps it -/
theorem root_reorg {vs vs' s s'} (r : Run o P (hGap P two Q) vs s) (r' : Run o P (hGap P two Q) vs' s')
    (x : P.x vs.length = P.x vs'.length) {m} (l : vs.length ≤ m + P.lag + P.cut two + 1) (e : vs.take m = vs'.take m)
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) : (hGap P two Q).root o s = (hGap P two Q).root o s' := by
  refine root_final o two hP r r' x ?_
  have : P.x vs.length * P.E ≤ vs.length - 1 - P.lag := Nat.div_mul_le_self _ _
  have q := congrArg (List.take (P.x vs.length * P.E - P.cut two)) e
  rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at q
end PrunedWindows
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.PrunedWindows.words_twoWord'
#print axioms LedgerRules.ChainCircuits.PrunedWindows.win_rebuild
#print axioms LedgerRules.ChainCircuits.PrunedWindows.hot_le
#print axioms LedgerRules.ChainCircuits.PrunedWindows.root_final
