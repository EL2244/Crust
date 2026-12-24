import Ml87.ShortLived.Proof.VeiledKept
-- A copy of `ShortLived.Proof.VeiledWhole` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The late world of the game on openings is the box's late world on whole values, and the cost of noted digests -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W Z : Type} {Pd : St → Type} {V : Z → Type}
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)]

/-- The late host, with `base` for the points that have no written cell. A noted digest loses only if `z` holds. -/
def lateOn (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) (J : Set H) (z : Bool) :
    (c : Call H Sd D W Pd) → Late H Sd D W Pd → Prog Z V (c.Reply × Late H Sd D W Pd)
  | .ask x n, s => (·, s) <$> (s.cells (x, n)).elim (base (x, n)) pure
  | .look x n, s => (fun v => (v, { s with lost := s.lost ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ s.known ∧ pad ≠ v.2 })) <$>
      (s.cells (x, n)).elim (base (x, n)) pure
  | .note x d, s => .ret ((), { s with noted := (x, d) :: s.noted })
  | .commit h x p f, s => if h ∈ s.used then .ret (none, s) else if h ∈ J then .draw (unif (D × Pd x)) fun v =>
      .ret (some v, ⟨h :: s.used, update s.made h (some ⟨x, v.1, v.2, p, f⟩), s.known, s.noted, s.cells,
        s.lost ∨ bif z then (x, v.1) ∈ s.noted else False⟩)
    else .draw p fun w => .draw (unif (D × Pd x)) fun v =>
      .ret (some (v.1, f w + v.2), ⟨h :: s.used, update s.made h (some ⟨x, v.1, f w + v.2, PMF.pure w, f⟩),
        ⟨x, v⟩ :: s.known, s.noted, s.cells, s.lost ∨ bif z then (x, v.1) ∈ s.noted else False⟩)
  | .show h, s => match s.made h with
    | some ⟨x, d, body, p, f⟩ => .draw p fun w => .draw (unif Sd) fun n =>
      .ret (some (n, w), ⟨s.used, update s.made h none, ⟨x, d, body - f w⟩ :: s.known, s.noted,
        update s.cells (x, n) (some (d, body - f w)), s.lost⟩)
    | none => .ret (none, s)
def Late.empty : Late H Sd D W Pd := ⟨[], fun _ => none, [], [], fun _ => none, False⟩
def Late.verdict (b : Bool) (s : Late H Sd D W Pd) : Bool := b && decide (¬ s.lost)
variable (H Sd D W Pd) in
/-- The late world on an oracle with whole uniform values, with all secrets drawn at the commitments. -/
def whole (z : Bool) : Game Unit (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool :=
  .on (V := Shown.Ans Sd (Pair D Pd)) (fun _ => unif _) (pure ((), Late.empty)) (lateOn call ∅ z)
    fun b s => pure (Late.verdict b s)

/-- The late state that the composed game gives. -/
structure Behind (t : Kept H D W Pd × Shown.Box Sd (Pair D Pd)) (u : Late H Sd D W Pd) : Prop where
  next : t.1.next = u.used.length ∧ t.2.next = t.1.next
  nodup : u.used.Nodup
  used : ∀ h, h ∈ u.used ↔ t.1.num h ≠ none
  made_used : ∀ h, u.made h ≠ none → h ∈ u.used
  num : ∀ h k, t.1.num h = some k → k < t.1.next ∧ ((t.1.made k = none ∧ u.made h = none) ∨ ∃ x d pad w f sd,
    t.1.made k = some ⟨x, d, pad, w⟩ ∧ t.2.made k = some ⟨x, sd, d, pad⟩ ∧
    u.made h = some ⟨x, d, f w + pad, PMF.pure w, f⟩ ∧ ⟨x, d, pad⟩ ∈ t.1.known)
  inj : ∀ h h' k, t.1.num h = some k → t.1.num h' = some k → h = h'
  cells : t.2.cells = u.cells
  known : ∀ e ∈ u.known, e ∈ t.1.known
  lost : u.lost → t.1.lost
variable [Fintype H]
theorem kept_le_whole (B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))) :
    (kept H Sd D W Pd (Fintype.card H) true).chance B ≤ (whole H Sd D W Pd false).chance B := by
  unfold kept whole
  refine on_le (V := Shown.Ans Sd (Pair D Pd)) _ (fun _ => Behind)
    (fun g F F' h => ?_) (fun g c t u F F' e h => ?_) (fun g b t u e => ?_) B
  · refine le_pure (h () _ _ ⟨⟨rfl, rfl⟩, List.nodup_nil, fun _ => by simp [Kept.empty, Late.empty], fun _ e => absurd rfl e,
      fun _ _ e => by simp [Kept.empty] at e, fun _ _ _ e => by simp [Kept.empty] at e, rfl,
      fun _ e => by simp [Late.empty] at e, fun e => e.elim⟩)
  · obtain ⟨t, b⟩ := t
    have ec : b.cells = u.cells := e.cells
    rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
    · show avg (fixed g (Prog.bind (Prog.bind ((·, b) <$> (b.cells (x, n)).elim (call (x, n)) pure) _) _)) F ≤ _
      simp only [lateOn, ec]
      cases u.cells (x, n) <;> exact le_pure (h _ _ _ e)
    · show avg (fixed g (Prog.bind (Prog.bind ((·, b) <$> (b.cells (x, n)).elim (call (x, n)) pure) _) _)) F ≤ _
      simp only [lateOn, ec]
      cases u.cells (x, n) <;> exact le_pure (h _ _ _ ⟨e.next, e.nodup, e.used, e.made_used, e.num, e.inj, e.cells, e.known,
        Or.imp e.lost fun ⟨pad, a, c⟩ => ⟨pad, e.known _ a, c⟩⟩)
    · exact le_pure (h _ _ _ ⟨e.next, e.nodup, e.used, e.made_used, e.num, e.inj, e.cells, e.known, e.lost⟩)
    · simp only [lateOn, Law.nest, keptHost]
      by_cases hu : k ∈ u.used
      · rw [if_pos hu, if_neg fun c => (e.used k).1 hu c.1]
        exact le_pure (h _ _ _ e)
      have hn : t.num k = none := by_contra fun c => hu ((e.used k).2 c)
      have lt : t.next < Fintype.card H := by
        have := (List.nodup_cons.2 ⟨hu, e.nodup⟩).length_le_card
        have e1 : t.next = u.used.length := e.next.1
        simp only [List.length_cons] at this; omega
      have e2 : b.next = t.next := e.next.2
      rw [if_neg hu, if_pos ⟨hn, lt⟩, if_neg (Set.notMem_empty k)]
      show avg (fixed g (Prog.bind (Prog.bind (Shown.world _ _ true (.send (.close x t.next)) b) _) _)) F ≤ _
      simp only [Shown.world, if_true]
      rw [if_pos ⟨e2.le, lt⟩]
      show avg ((unif Sd).bind fun n => (unif (D × Pd x)).bind fun v => p.bind fun w => .pure _) F ≤
        avg (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F'
      rw [avg_bind, PMF.bind_comm p]
      have other {h' j} (hj : update t.num k (some t.next) h' = some j) (c : h' ≠ k) : t.num h' = some j ∧ j ≠ t.next := by
        rw [update_of_ne c] at hj
        exact ⟨hj, (e.num h' j hj).1.ne⟩
      refine mean_le _ fun n _ => le_draw _ fun v => le_draw p fun w => le_pure (h _ _ _ ⟨⟨congrArg (· + 1) e.next.1, rfl⟩,
        List.nodup_cons.2 ⟨hu, e.nodup⟩, fun h' => ?_, fun h' c => ?_, fun h' j hj => ?_, fun h₁ h₂ j a₁ a₂ => ?_, e.cells,
        fun y hy => ?_, fun l => e.lost (l.resolve_right id)⟩)
      · by_cases c : h' = k
        · subst c; simp
        · simpa [c, update_of_ne c] using e.used h'
      · by_cases c' : h' = k
        · subst c'; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (e.made_used h' (by simpa [update_of_ne c'] using c))
      · by_cases c : h' = k
        · subst c
          simp only [update_self, Option.some.injEq] at hj
          subst hj
          exact ⟨Nat.lt_succ_self _, .inr ⟨x, v.1, v.2, w, f, n, by simp, by simp, by simp, List.mem_cons_self ..⟩⟩
        · obtain ⟨a, ne⟩ := other hj c
          obtain ⟨l', m'⟩ := e.num h' j a
          refine ⟨Nat.lt_succ_of_lt l', ?_⟩
          simp only [update_of_ne ne, update_of_ne c]
          exact m'.imp id fun ⟨x, d, pad, w, f, sd, a₁, a₂, a₃, a₄⟩ => ⟨x, d, pad, w, f, sd, a₁, a₂, a₃, List.mem_cons_of_mem _ a₄⟩
      · by_cases c₁ : h₁ = k <;> by_cases c₂ : h₂ = k
        · rw [c₁, c₂]
        · subst c₁; simp only [update_self, Option.some.injEq] at a₁; exact absurd a₁.symm (other a₂ c₂).2
        · subst c₂; simp only [update_self, Option.some.injEq] at a₂; exact absurd a₂.symm (other a₁ c₁).2
        · exact e.inj h₁ h₂ j (other a₁ c₁).1 (other a₂ c₂).1
      · exact List.mem_cons.2 ((List.mem_cons.1 hy).imp id (e.known y))
    · simp only [lateOn, Law.nest, keptHost]
      rcases hn : t.num k with _ | j
      · have hs : u.made k = none := by
          by_contra c; exact (e.used k).1 (e.made_used k c) hn
        simp only [hs]
        exact le_pure (h _ _ _ e)
      obtain ⟨lt, ⟨hm, hs⟩ | ⟨x, d, pad, w, f, sd, hm, hb, hs, hk⟩⟩ := e.num k j hn
      · simp only at hm
        simp only [hm, hs]
        exact le_pure (h _ _ _ e)
      simp only at hm hb
      simp only [hm, hs]
      show avg (fixed g (Prog.bind (Prog.bind (Shown.world _ _ true (.send (.reveal j)) b) _) _)) F ≤ _
      simp only [Shown.world, hb, Option.elim_some, if_true]
      show avg ((unif Sd).bind fun n => .pure _) F ≤ avg ((PMF.pure w).bind fun w => (unif Sd).bind fun n => .pure _) F'
      rw [PMF.pure_bind]
      refine le_draw _ fun n => le_pure (h _ _ _ ⟨e.next, e.nodup, e.used, fun h' c => ?_, fun h' j' hj' => ?_, e.inj, ?_,
        fun y hy => ?_, e.lost⟩)
      · by_cases c' : h' = k
        · subst c'; simp at c
        · exact e.made_used h' (by simpa [update_of_ne c'] using c)
      · obtain ⟨l', m'⟩ := e.num h' j' hj'
        by_cases c' : h' = k
        · subst c'
          rw [hn] at hj'; cases hj'
          exact ⟨lt, .inl ⟨by simp, by simp⟩⟩
        · have ne : j' ≠ j := fun x => c' (e.inj h' k j (x ▸ hj') hn)
          refine ⟨l', ?_⟩
          simp only [update_of_ne ne, update_of_ne c']
          exact m'
      · simp only [ec, add_sub_cancel_left]
      · rcases List.mem_cons.1 hy with rfl | c
        · rw [add_sub_cancel_left]; exact hk
        · exact e.known y c
  · show PMF.pure (Kept.verdict b t.1) true ≤ PMF.pure (Late.verdict b u) true
    by_cases l : t.1.lost
    · simp [Kept.verdict, l]
    · simp [Kept.verdict, Late.verdict, l, mt e.lost l]

/-! ## Noted digests -/
omit [Fintype Sd] [Nonempty Sd] [Fintype H] in
theorem hit_le (x : St) (l : List (St × D)) :
    mean (unif (D × Pd x)) (fun v => ind ((x, v.1) ∈ l)) ≤ l.length / Fintype.card D := by
  rw [mean_unif_prod]
  simp only [mean_const]
  refine mean_unif_set {d | (x, d) ∈ l} _ ?_
  have : {d | (x, d) ∈ l} ⊆ ((l.map Prod.snd).toFinset : Set D) := fun d h => by
    simp only [List.coe_toFinset, Set.mem_ofPred_eq]; exact List.mem_map_of_mem (f := Prod.snd) h
  refine (Set.encard_le_encard this).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le
/-- The chance of a win from a state, on the table `g`. -/
def worth (g : (z : Z) → V z) (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) (J : Set H) (z : Bool)
    (B : Prog _ (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool) (s : Late H Sd D W Pd) : ℝ≥0∞ :=
  val (fun c s => fixed g (lateOn base J z c s)) (fun b s => PMF.pure (Late.verdict b s) true) B s
section
omit [Fintype H]
variable (g : (z : Z) → V z) (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) (J : Set H) (z : Bool) (s : Late H Sd D W Pd)
theorem worth_ret (b : Bool) : worth g base J z (.ret b) s = PMF.pure (Late.verdict b s) true := val_ret ..
theorem worth_draw {β : Type} (q : PMF β) (k) : worth g base J z (.draw q k) s = mean q fun b => worth g base J z (k b) s :=
  val_draw ..
theorem worth_ask (c k) : worth g base J z (.ask c k) s =
    mean (fixed g (lateOn base J z c s)) fun r => worth g base J z (k r.1) r.2 := val_ask ..
theorem worth_le_one (B) : worth g base J z B s ≤ 1 := mean_le _ fun _ _ => PMF.coe_le_one _ _
theorem worth_run (B) : fixed g (Prog.serve (lateOn base J z) B s >>= fun r => pure (Late.verdict r.1 r.2)) true =
    worth g base J z B s := fixed_run g _ (fun b s => pure (Late.verdict b s)) B s
end
theorem noted_le (g : (p : St × Sd) → D × Pd p.1) (N : ℕ)
    (B : Prog _ (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool) :
    ∀ (s : Late H Sd D W Pd) k, Law.Calls Call.counts B k → s.noted.length + k ≤ N → s.used.Nodup →
    worth g call ∅ false B s ≤ worth g call ∅ true B s + (Fintype.card H - s.used.length : ℕ) * (N / Fintype.card D : ℝ≥0∞) := by
  induction B with
  | ret b => intro s k _ _ _; simp only [worth_ret]; exact le_self_add
  | draw q f ih =>
    intro s k c l u
    simp only [worth_draw]
    rw [← mean_const q (_ * _), ← mean_add]
    exact mean_mono _ fun b hb => ih b s k (c b hb) l u
  | ask c f ih =>
    intro s k ⟨c1, c2⟩ l u
    simp only [worth_ask]
    have same (p : PMF (c.Reply × Late H Sd D W Pd)) (e : ∀ r ∈ p.support, r.2.used = s.used ∧
        r.2.noted.length ≤ s.noted.length + (Call.counts c).toNat) :
        mean p (fun r => worth g call ∅ false (f r.1) r.2) ≤ mean p (fun r => worth g call ∅ true (f r.1) r.2) +
        (Fintype.card H - s.used.length : ℕ) * (N / Fintype.card D : ℝ≥0∞) := by
      rw [← mean_const p (_ * _), ← mean_add]
      refine mean_mono _ fun r hr => ?_
      rw [← (e r hr).1]
      exact ih r.1 r.2 _ (c2 r.1) (by have := (e r hr).2; omega) ((e r hr).1 ▸ u)
    rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨h, x, p, φ⟩ | h
    · refine same _ fun r hr => ?_
      simp only [lateOn, fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨v, -, rfl⟩ := hr
      exact ⟨rfl, Nat.le_add_right _ _⟩
    · refine same _ fun r hr => ?_
      simp only [lateOn, fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨v, -, rfl⟩ := hr
      exact ⟨rfl, Nat.le_add_right _ _⟩
    · refine same _ fun r hr => ?_
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨rfl, le_rfl⟩
    · simp only [lateOn]
      by_cases hu : h ∈ s.used
      · simp only [if_pos hu]
        refine same _ fun r hr => ?_
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨rfl, Nat.le_add_right _ _⟩
      simp only [if_neg hu, if_neg (Set.notMem_empty h)]
      have nd := List.nodup_cons.2 ⟨hu, u⟩
      have room : Fintype.card H - s.used.length = Fintype.card H - (h :: s.used).length + 1 := by
        have := nd.length_le_card; simp only [List.length_cons] at this ⊢; omega
      show mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) _ ≤
        mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) _ + _
      simp only [mean_bind, mean_pure]
      rw [← mean_const p (_ * _), ← mean_add]
      refine mean_mono _ fun w _ => ?_
      rw [room, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← mean_const (unif (D × Pd x)) (_ * _), ← mean_add]
      refine (mean_le_add_bad _ (B := fun v => (x, v.1) ∈ s.noted) (fun v => ?_) fun v _ miss => ?_).trans
        (add_le_add le_rfl ((hit_le x _).trans (ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _)))
      · exact worth_le_one ..
      · simp only [cond_true, cond_false, eq_false miss]
        refine ih _ ⟨h :: s.used, _, _, s.noted, _, _⟩ _ (c2 _) ?_ nd
        show s.noted.length + (k - 1) ≤ N
        omega
    · refine same _ fun r hr => ?_
      simp only [lateOn] at hr
      rcases hm : s.made h with _ | ⟨x, d, body, p, φ⟩
      · rw [hm] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, le_rfl⟩
      · rw [hm] at hr
        obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain ⟨n, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨rfl, le_rfl⟩
/-- A fresh digest hits a noted one with chance at most `N/M`, and each handle commits once. -/
theorem whole_le_whole {M N : ℕ} {B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))} (pos : 0 < M)
    (le : M ≤ Fintype.card D) (cnt : Law.Calls Call.counts (B ()) N) :
    (whole H Sd D W Pd false).chance B ≤ (whole H Sd D W Pd true).chance B + N * Fintype.card H / M := by
  unfold whole
  rw [chance_on, chance_on]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_
  refine le_trans (lazy_le _ _ (play (pure ((), Late.empty)) (lateOn call ∅ true) (fun b s => pure (Late.verdict b s)) B)
    (pure false) 1 (Fintype.card H * (N / Fintype.card D)) fun g => ?_) ?_
  · have := noted_le g N (B ()) Late.empty N cnt (by simp [Late.empty]) List.nodup_nil
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (this.trans (add_le_add (le_trans (le_of_eq ?_) le_self_add) (le_of_eq (by simp [Late.empty]))))
    · exact worth_run ..
    · exact (worth_run ..).symm
  · simp only [one_mul, lazy_pure, PMF.pure_apply, Bool.true_eq_false, if_false, add_zero]
    refine add_le_add le_rfl ?_
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast pos), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← mul_div_assoc, mul_comm]
    exact ENNReal.div_le_div_left (by exact_mod_cast le) _
end ShortLived.Veiled
