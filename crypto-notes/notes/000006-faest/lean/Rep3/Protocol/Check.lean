import Rep3.Protocol.CheckDefect
/-! Part (b) of `lem:check`, toss by toss, and the whole of `CheckStep`. -/
namespace Faest.Rep3.Three
namespace Chk
open List (range range')
open Thr.Shamir (Deg)
variable {p : Plan} {ps : List Product} {T : Tosses} {E : Memory}

/-- `E` vanishes on `D²`. -/
def Vanishes (p : Plan) (w : Nat → K) (E : Memory) : Prop := ∀ a b, a < 8 → b < 8 → pointSum p w E a b + singleSum p w E = 0

theorem rare_weights (hp : p.Valid ps) (hf : InFields ps fun t => E (.z t)) {t} (ht : E (.z t) ≠ 0) :
    Rare p.vars 130 fun w => Vanishes p w E := by
  let l (a b) := (p.grids.map fun h => (h.weight, (h.relation a b).lhs E)) ++ p.singles.map fun s => (s.1, E (.z s.2))
  obtain ⟨a, b, ha, hb, h⟩ : ∃ a b, a < 8 ∧ b < 8 ∧ ∃ s ∈ l a b, s.2 ≠ 0 := by
    rcases hp.covers t (Nat.lt_of_not_le fun h => ht ((hf t).trans (by rw [List.getElem?_eq_none h]; rfl))) with ⟨ρ, m, i⟩ | m
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 i
      have ne : ρ.lhs E ≠ 0 := fun e => ht ((hp.relations ρ m).independent _ hf ((lhs_eq ρ).symm.trans e) u hu)
      obtain ⟨g, hg, m⟩ := List.mem_flatMap.1 m
      obtain ⟨⟨a, b⟩, m', rfl⟩ := List.mem_map.1 m
      exact ⟨a, b, List.mem_range.1 (mem_square.1 m').1, List.mem_range.1 (mem_square.1 m').2, _,
        List.mem_append_left _ (List.mem_map_of_mem hg), ne⟩
    · obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
      exact ⟨0, 0, by decide, by decide, _, List.mem_append_right _ (List.mem_map_of_mem m'), ht⟩
  have e : p.weights = (l a b).map (·.1) := by simp only [l, List.map_append, List.map_map]; rfl
  have dis := hp.distinct
  rw [e, List.pairwise_map] at dis
  refine (schwartzZippel (·.2) (·.1) p.vars (l a b) 130 (fun s hs => hp.degree _ (e ▸ List.mem_map_of_mem hs)) dis h).mono fun t ht => ?_
  simpa only [l, total_append, total_map, pointSum, singleSum, Plan.weightOf, mono] using ht a b ha hb

theorem rare_grid (hp : p.Valid ps) {w} (h : ¬ Vanishes p w E) : Rare 2 28 fun t => gridSum p w E (t 0) (t 1) = 0 := by
  simp only [Vanishes, Classical.not_forall] at h
  obtain ⟨a, b, ha, hb, ne⟩ := h
  have cst := (Deg.const (singleSum p w E)).mono (show 1 ≤ 15 by decide)
  refine rare_two (f := gridSum p w E) (x := p.point a) (y := p.point b) ?_ ?_
  · unfold gridSum; exact ⟨fun y => ((deg_interp 15 _).1 y).add cst, fun y => ((deg_interp 15 _).2 y).add cst⟩
  · rwa [gridSum, interp_point hp (Nat.le_refl _) (by omega) (by omega), ite_eq_left ⟨ha, hb⟩]

/-- The monomial `α_i`, if `α_first = 1`. -/
def var (first i : Nat) : Monomial := fun v => if i = first + v + 1 then 1 else 0

theorem degree_var (f a b n) : ((range n).map fun v => var f a v + var f b v).sum ≤ (if a ≤ f + n then 1 else 0) + if b ≤ f + n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    generalize ((range n).map fun v => var f a v + var f b v).sum = s at *
    simp only [var]; grind

theorem mono_add (n t) (e e' : Monomial) : mono n t (fun v => e v + e' v) = mono n t e * mono n t e' := by
  unfold mono
  induction n with
  | zero => exact (K.mul_one 1).symm
  | succ n ih =>
    simp only [prod_succ]; rw [ih, Thr.Shamir.pow_add]
    exact (by clear ih; grind : ∀ a b c d : K, a * b * (c * d) = a * c * (b * d)) _ _ _ _

theorem mono_var (n t f i) : mono n t (var f i) = if f < i ∧ i ≤ f + n then t (i - f - 1) else 1 := by
  unfold mono
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [prod_succ, ih, var]
    by_cases e : i = f + n + 1
    · rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_left (by omega), GF.pow_succ, GF.pow_zero, K.one_mul, K.mul_one, show i - f - 1 = n by omega]
    · simp only [ite_eq_right e, GF.pow_zero, K.one_mul, show i ≤ f + (n + 1) ↔ i ≤ f + n by omega]

theorem var_ne {f k a b a' b'} (h : f ≤ a ∧ a ≤ b ∧ b ≤ k) (h' : f ≤ a' ∧ a' ≤ b' ∧ b' ≤ k) (ne : (a, b) ≠ (a', b')) :
    ∃ v, v < k - f ∧ var f a v + var f b v ≠ var f a' v + var f b' v := by
  simp only [ne_eq, Prod.mk.injEq] at ne
  by_cases e : b = b'
  · exact ⟨max a a' - f - 1, by omega, by simp only [var]; (repeat' split) <;> omega⟩
  · exact ⟨max b b' - f - 1, by omega, by simp only [var]; (repeat' split) <;> omega⟩

def put (T : Tosses) (s : Nat) (t : Nat → K) : Tosses := fun s' => if s' = s then t else T s'

theorem rare_fold {j} (hk : 1 ≤ (p.fold j).k) (h : (p.claim T j).c E ≠ 0) :
    Rare ((p.fold j).k - p.first j) 2 fun t => (p.claim (put T (j + 2) t) (j + 1)).c E = 0 := by
  have fl := first_le p j
  let l := ((p.fold j).k, (p.fold j).k) :: p.slots (j + 1)
  let c (ab : Nat × Nat) := if ab ∈ p.slots (j + 1) then E (.reshared (j + 1) ab) else omitted p j ((p.claim T j).c E) E
  have out : ((p.fold j).k, (p.fold j).k) ∉ p.slots (j + 1) := fun m => Nat.lt_irrefl _ (mem_slots.1 m).2.2.2
  have mem {a b} (m : (a, b) ∈ l) : p.first j ≤ a ∧ a ≤ b ∧ b ≤ (p.fold j).k := by
    simp only [l, List.mem_cons, Prod.mk.injEq, mem_slots] at m; omega
  have nd : l.Nodup := List.nodup_cons.2 ⟨out, (nodup_square (List.nodup_range' ..)).filter _⟩
  refine (schwartzZippel c (fun ab v => var (p.first j) ab.1 v + var (p.first j) ab.2 v) _ l 2
    (fun ab _ => Nat.le_trans (degree_var ..) (by split <;> split <;> omega))
    (nd.imp_of_mem fun x y ne => var_ne (mem x) (mem y) ne) ?_).mono fun t ht => Eq.trans ?_ ht
  · refine Classical.byContradiction fun no => h ?_
    have z (ab) (m : ab ∈ l) : c ab = 0 := Classical.byContradiction fun c => no ⟨ab, m, c⟩
    have : omitted p j _ E = 0 := (ite_eq_right out).symm.trans (z _ List.mem_cons_self)
    rwa [omitted, total_eq_zero fun i m => (ite_eq_left (diagonal m)).symm.trans (z _ (List.mem_cons_of_mem _ (diagonal m))), K.add_zero] at this
  · have al {i} (lo : p.first j ≤ i) (hi : i ≤ (p.fold j).k) :
        mono ((p.fold j).k - p.first j) t (var (p.first j) i) = p.alpha (put T (j + 2) t) j i := by
      rw [mono_var, Plan.alpha, put, ite_eq_left rfl]
      split <;> split <;> first | omega | rfl
    rw [claim_succ, claim_congr (T := put T (j + 2) t) (T' := T) (j := j) fun s _ => ite_eq_right (by omega), total_cons]
    refine add_congr ?_ (total_congr fun ⟨a, b⟩ m => ?_)
    · simp only [mono_add, al (Nat.le_trans fl hk) (Nat.le_refl _), c, ite_eq_right out]
    · have := mem_slots.1 m
      simp only [mono_add, al (i := a) (by omega) (by omega), al (i := b) (by omega) (by omega), c, ite_eq_left m]

/-- An error is still there after `s` tosses. -/
def Wrong (p : Plan) (ps : List Product) (T : Tosses) (E : Memory) : Nat → Prop
  | 0 => InFields ps (fun t => E (.z t)) ∧ ∃ t, E (.z t) ≠ 0
  | 1 => ¬ Vanishes p (T 0) E
  | j + 2 => (p.claim T j).c E ≠ 0

theorem wrong_congr {T' : Tosses} {E' : Memory} {s} (hT : ∀ t, t < s → T t = T' t) (hz : ∀ t, E (.z t) = E' (.z t))
    (hr : ∀ t slot, t + 1 < s → E (.reshared t slot) = E' (.reshared t slot)) : Wrong p ps T E s = Wrong p ps T' E' s := by
  match s with
  | 0 => simp only [Wrong, hz]
  | 1 => simp only [Wrong, Vanishes, pointSum, singleSum, lhs_eq, hz, hT 0 (by omega)]
  | j + 2 =>
    simp only [Wrong]
    rw [claim_congr (T := T) (T' := T') fun t _ => hT t (by omega),
      (on_c (p := p) (S := fun c => E c = E' c) hz T' (j := j) fun t slot _ => hr t slot (by omega)).reads E E' fun _ => id]

def Lucky (p : Plan) (ps : List Product) (s : Nat) (T : Tosses) (E : Memory) (t : Nat → K) : Prop :=
  ((∃ T : Tosses, p.stops (T 0) = false) ∧ Wrong p ps T E s) ∧ ¬ Wrong p ps (put T s t) E (s + 1)

theorem lucky_rare (hp : p.Valid ps) (s T E) (hs : s ≤ p.folds.length + 1) :
    Rare (p.tossed s) (if s = 0 then 130 else if s = 1 then 28 else 2) (Lucky p ps s T E) := by
  refine Classical.byCases (p := (∃ T : Tosses, p.stops (T 0) = false) ∧ Wrong p ps T E s) ?_ fun no => rare_never fun _ h => no h.1
  rintro ⟨⟨_, go⟩, w⟩
  match s with
  | 0 => exact w.2.elim fun _ ne => (rare_weights hp w.1 ne).mono fun t h => Classical.not_not.1 h.2
  | 1 =>
    refine (rare_grid hp w).mono fun t h => ?_
    simpa only [Wrong, claim_zero, put, ite_true, Nat.zero_ne_one, ite_false, ne_eq, Classical.not_not] using h.2
  | j + 2 => exact (rare_fold (fits hp go (by omega)).1 w).mono fun t h => Classical.not_not.1 h.2

theorem exists_lucky (go : p.stops (T 0) = false) (w : Wrong p ps T E 0) {n} (h : ¬ Wrong p ps T E n) :
    ∃ s, s < n ∧ Lucky p ps s T E (T s) := by
  induction n with
  | zero => exact absurd w h
  | succ n ih =>
    by_cases c : Wrong p ps T E n
    · have : put T n (T n) = T := funext fun s => by unfold put; split <;> simp only [*]
      exact ⟨n, by omega, ⟨⟨T, go⟩, c⟩, by rwa [this]⟩
    · exact (ih c).imp fun s k => ⟨by omega, k.2⟩

end Chk
open Chk

theorem checkStep : CheckStep := fun p ps hp =>
  have all : HasOperands fun _ => True := fun _ => ⟨trivial, trivial⟩
  have c (T) := (on_c (p := p) (S := fun _ => True) (fun _ => trivial) T (j := p.folds.length) fun _ _ _ => trivial).add
  { length := length_last hp
    sumAdditive := fun T _ _ q m => (on_sum hp all T (fun _ _ => trivial) q m).imp On.add On.add
    revealedAdditive := fun T =>
      have uv := on_uv hp all T (j := p.folds.length) fun _ _ => trivial
      List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => (uv q m).1.add,
        List.forall_mem_map.2 fun q m => (uv q m).2.add⟩, List.forall_mem_singleton.2 (c T)⟩
    sumTosses := fun _ _ _ => sum_congr
    sumReads := fun T _ _ M N hs hm ho hl q m =>
      (on_sum (S := fun c => M c = N c) hp ho T (fun h => hl (Nat.le_antisymm hs (h.resolve_left (· hm)))) q m).imp
        (·.reads M N fun _ => id) (·.reads M N fun _ => id)
    hides := Chk.hides hp
    oblivious := fun _ _ _ _ go m n => (Chk.defect hp go m).trans (Chk.defect hp go n).symm
    complete := fun T M go m => (Chk.defect hp go m).trans (by simpa only [K.add_self] using c T M M)
    sound := by
      refine ⟨Chk.Lucky p ps, fun s T T' E E' hT hz hr => funext fun t => ?_, lucky_rare hp, fun T M E go m hf ne d => ?_⟩
      · rw [Chk.Lucky, wrong_congr hT hz fun t slot _ => hr t slot (by omega),
          wrong_congr (T := put T s t) (T' := put T' s t) (s := s + 1) (fun k _ => ?_) hz fun t slot _ => hr t slot (by omega), Chk.Lucky]
        unfold put; split
        · rfl
        · exact hT k (by omega)
      · exact (exists_lucky go ⟨hf, ne⟩ (n := p.folds.length + 2) fun w => w ((Chk.defect hp go m).symm.trans d)).imp
          fun s k => ⟨by omega, k.2⟩ }

end Faest.Rep3.Three
