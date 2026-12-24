import ShortLived.Proof.Veiled
import Ml87.ShortLived.Proof.SealedCheck
-- A copy of `ShortLived.Proof.VeiledKept` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From the box of hidden openings to openings that are drawn when shown, and the collision behind a lost look

The layer `Kept` numbers the commitments in the order in which they are made, so that the numbers rise, and sends them to
the game of `Shown`. A look is lost when it finds the digest of a known commitment with another pad; in the early world that
is two points of the oracle with one digest. -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W : Type} {Pd : St → Type}

/-- The next number, the number of each handle, the label, digest, pad and secret of each commitment that is not yet shown,
the commitments whose pads are known, and whether a look was lost. -/
structure Kept (H D W : Type) (Pd : St → Type) where
  (next : ℕ) (num : H → Option ℕ) (made : ℕ → Option ((x : St) × D × Pd x × W)) (known : List ((x : St) × D × Pd x))
  (lost : Prop)
variable [∀ x, AddCommGroup (Pd x)] (m : ℕ)
/-- The box's calls, answered by the game on openings. -/
def keptHost : (c : Call H Sd D W Pd) → Kept H D W Pd → Prog _ (Below Sd D Pd) (c.Reply × Kept H D W Pd)
  | .ask x n, s => (·, s) <$> call (R := Below Sd D Pd) (.ask (x, n))
  | .look x n, s => .ask (.look (x, n)) fun v =>
      .ret (v, { s with lost := s.lost ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ s.known ∧ pad ≠ v.2 })
  | .note .., s => .ret ((), s)
  | .commit h x p f, s => if s.num h = none ∧ s.next < m then .ask (.send (.close x s.next)) fun
      | some v => .draw p fun w => .ret (some (v.1, f w + v.2), ⟨s.next + 1, update s.num h (some s.next),
          update s.made s.next (some ⟨x, v.1, v.2, w⟩), ⟨x, v⟩ :: s.known, s.lost⟩)
      | none => .ret (none, s)
    else .ret (none, s)
  | .show h, s => match s.num h with
    | some k => match s.made k with
      | some ⟨_, _, _, w⟩ => .ask (.send (.reveal k)) fun
        | some n => .ret (some (n, w), { s with made := update s.made k none })
        | none => .ret (none, s)
      | none => .ret (none, s)
    | none => .ret (none, s)
def Kept.empty : Kept H D W Pd := ⟨0, fun _ => none, fun _ => none, [], False⟩
def Kept.verdict (b : Bool) (s : Kept H D W Pd) : Bool := b && decide (¬ s.lost)
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)]
variable (H Sd D W Pd) in
/-- The box's caller over the game on openings, as one game. -/
def kept (late : Bool) : Game Unit (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool :=
  .on (V := Shown.Ans Sd (Pair D Pd)) (fun _ => unif _) (pure ((), Kept.empty, Shown.Box.empty))
    (Law.nest (keptHost m) (Shown.world (fun _ => unif _) m late)) fun b s => pure (Kept.verdict b s.1)

/-! ## The early world with a list of the points of its own calls -/
/-- The early state, the label and seed of each commitment not yet shown, and the points of the game's own calls. -/
structure Noted (H St Sd W : Type) where (used : List H) (made : H → Option (St × Sd × W)) (pts : List (St × Sd))
def notedHost : (c : Call H Sd D W Pd) → Noted H St Sd W → Prog (St × Sd) (Shown.Ans Sd (Pair D Pd)) (c.Reply × Noted H St Sd W)
  | .ask x n, s => (·, s) <$> call (x, n)
  | .look x n, s => .ask (x, n) fun v => .ret (v, { s with pts := (x, n) :: s.pts })
  | .note .., s => .ret ((), s)
  | .commit h x p f, s => if h ∉ s.used then .draw p fun w => .draw (unif Sd) fun n => .ask (x, n) fun v =>
      .ret (some (v.1, f w + v.2), ⟨h :: s.used, update s.made h (some (x, n, w)), (x, n) :: s.pts⟩)
    else .ret (none, s)
  | .show h, s => .ret ((s.made h).map fun e => (e.2.1, e.2.2), { s with made := update s.made h none })
variable (H Sd D W Pd) in
def noted : Game Unit (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool :=
  .on (V := Shown.Ans Sd (Pair D Pd)) (fun _ => unif _) (pure ((), (⟨[], fun _ => none, []⟩ : Noted H St Sd W)))
    notedHost fun b _ => pure b

theorem early_le_noted (B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))) :
    (early H Sd D W Pd).chance B ≤ (noted H Sd D W Pd).chance B := by
  unfold early Hop.box noted
  refine on_le (V := Shown.Ans Sd (Pair D Pd)) _
    (fun _ (s : Early H Sd W) (t : Noted H St Sd W) => s = ⟨t.used, fun h => (t.made h).map (·.2)⟩)
    (fun g F F' h => ?_) (fun g c s t F F' e h => ?_) (fun g b s t _ => ?_) B
  · exact le_pure (h () _ _ rfl)
  swap
  · simp
  subst e
  rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
  · exact le_pure (h _ _ _ rfl)
  · exact le_pure (h _ _ _ rfl)
  · exact le_pure (h _ _ _ rfl)
  · simp only [earlyHost, notedHost]
    split_ifs
    · exact le_pure (h _ _ _ rfl)
    · refine le_draw p fun w => le_draw _ fun n => le_pure (h _ _ _ (congrArg _ (funext fun j => ?_)))
      by_cases c : j = k <;> simp [c, update_of_ne]
  · simp only [earlyHost, notedHost]
    refine le_pure (h _ _ _ ?_)
    simp only [Early.mk.injEq, true_and]
    funext j
    by_cases c : j = k <;> simp [c, update_of_ne]

/-- The state of the composed game that a noted state gives on the table `g`. -/
structure Follows (g : (p : St × Sd) → D × Pd p.1) (s : Noted H St Sd W) (t : Kept H D W Pd × Shown.Box Sd (Pair D Pd)) :
    Prop where
  next : t.1.next = s.used.length ∧ t.2.next = t.1.next
  nodup : s.used.Nodup
  used : ∀ h, h ∈ s.used ↔ t.1.num h ≠ none
  made_used : ∀ h, s.made h ≠ none → h ∈ s.used
  num : ∀ h k, t.1.num h = some k → k < t.1.next ∧
    t.1.made k = (s.made h).map (fun e => ⟨e.1, (g (e.1, e.2.1)).1, (g (e.1, e.2.1)).2, e.2.2⟩) ∧
    t.2.made k = (s.made h).map (fun e => ⟨e.1, e.2.1, g (e.1, e.2.1)⟩)
  inj : ∀ h h' k, t.1.num h = some k → t.1.num h' = some k → h = h'
  cells : ∀ p, t.2.cells p = none
  known : ∀ x d pad, ⟨x, d, pad⟩ ∈ t.1.known → ∃ sd, (x, sd) ∈ s.pts ∧ g (x, sd) = (d, pad)
  lost : t.1.lost → ∃ p ∈ s.pts, ∃ q ∈ s.pts, p ≠ q ∧ (g p).1 = (g q).1

variable [Fintype H]
theorem noted_le_kept (B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))) :
    ((noted H Sd D W Pd).ending (fun _ => true) (fun _ s => s.pts) fun b l => b ∧ Apart digestOf l).chance B ≤
      (kept H Sd D W Pd (Fintype.card H) false).chance B := by
  refine le_of_eq_of_le (congrArg (Game.chance · B) (ending_on _ _ _ _ _ _ _)) ?_
  unfold kept
  refine on_le (V := Shown.Ans Sd (Pair D Pd)) _ Follows
    (fun g F F' h => ?_) (fun g c s t F F' e h => ?_) (fun g b s t e => ?_) B
  · refine le_pure (h () _ _ ⟨⟨rfl, rfl⟩, List.nodup_nil, fun _ => by simp [Kept.empty], fun _ e => absurd rfl e,
      fun _ _ e => by simp [Kept.empty] at e, fun _ _ _ e => by simp [Kept.empty] at e, fun _ => rfl,
      fun _ _ _ e => by simp [Kept.empty] at e, fun e => e.elim⟩)
  · obtain ⟨t, b⟩ := t
    rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
    · show _ ≤ avg (fixed g (Prog.bind (Prog.bind ((·, b) <$> (b.cells (x, n)).elim (call (x, n)) pure) _) _)) F'
      rw [e.cells]
      exact le_pure (h _ _ _ e)
    · show _ ≤ avg (fixed g (Prog.bind (Prog.bind ((·, b) <$> (b.cells (x, n)).elim (call (x, n)) pure) _) _)) F'
      rw [e.cells]
      refine le_pure (h _ _ _ ⟨e.next, e.nodup, e.used, e.made_used, e.num, e.inj, e.cells, fun x' d pad hk => ?_,
        fun l => ?_⟩)
      · obtain ⟨sd, hs, hg⟩ := e.known x' d pad hk
        exact ⟨sd, List.mem_cons_of_mem _ hs, hg⟩
      · rcases l with l | ⟨pad, hk, hp⟩
        · obtain ⟨p, hp, q, hq, ne, eq⟩ := e.lost l
          exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, ne, eq⟩
        · obtain ⟨sd, hs, hg⟩ := e.known x _ pad hk
          refine ⟨(x, sd), List.mem_cons_of_mem _ hs, (x, n), List.mem_cons_self .., fun c => hp ?_, ?_⟩
          · cases c; rw [hg]
          · rw [hg]
    · exact le_pure (h _ _ _ e)
    · simp only [notedHost, Law.nest, keptHost]
      by_cases hu : k ∈ s.used
      · rw [if_neg (not_not.2 hu), if_neg fun c => (e.used k).1 hu c.1]
        exact le_pure (h _ _ _ e)
      have hn : t.num k = none := by_contra fun c => hu ((e.used k).2 c)
      have lt : t.next < Fintype.card H := by
        have := (List.nodup_cons.2 ⟨hu, e.nodup⟩).length_le_card
        have e1 : t.next = s.used.length := e.next.1
        simp only [List.length_cons] at this; omega
      have e2 : b.next = t.next := e.next.2
      rw [if_pos hu, if_pos ⟨hn, lt⟩]
      show _ ≤ avg (fixed g (Prog.bind (Prog.bind (Shown.world _ _ false (.send (.close x t.next)) b) _) _)) F'
      simp only [Shown.world, Bool.false_eq_true, if_false]
      rw [if_pos ⟨e2.le, lt⟩]
      show avg (p.bind fun w => (unif Sd).bind fun n => .pure _) F ≤ avg ((unif Sd).bind fun n => p.bind fun w => .pure _) F'
      rw [PMF.bind_comm]
      have other {h' j} (hj : update t.num k (some t.next) h' = some j) (c : h' ≠ k) : t.num h' = some j ∧ j ≠ t.next := by
        rw [update_of_ne c] at hj
        exact ⟨hj, (e.num h' j hj).1.ne⟩
      refine le_draw _ fun n => le_draw p fun w => le_pure (h _ _ _ ⟨⟨congrArg (· + 1) e.next.1, rfl⟩,
        List.nodup_cons.2 ⟨hu, e.nodup⟩, fun h' => ?_, fun h' c => ?_, fun h' j hj => ?_, fun h₁ h₂ j a₁ a₂ => ?_, e.cells,
        fun x' d pad hk => ?_, fun l => ?_⟩)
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
          exact ⟨Nat.lt_succ_self _, by simp, by simp⟩
        · obtain ⟨a, ne⟩ := other hj c
          obtain ⟨l', m', b'⟩ := e.num h' j a
          exact ⟨Nat.lt_succ_of_lt l', by simpa [update_of_ne ne, update_of_ne c] using m',
            by simpa [update_of_ne ne, update_of_ne c] using b'⟩
      · by_cases c₁ : h₁ = k <;> by_cases c₂ : h₂ = k
        · rw [c₁, c₂]
        · subst c₁; simp only [update_self, Option.some.injEq] at a₁; exact absurd a₁.symm (other a₂ c₂).2
        · subst c₂; simp only [update_self, Option.some.injEq] at a₂; exact absurd a₂.symm (other a₁ c₁).2
        · exact e.inj h₁ h₂ j (other a₁ c₁).1 (other a₂ c₂).1
      · rcases List.mem_cons.1 hk with c | c
        · obtain ⟨rfl, c'⟩ := Sigma.mk.inj_iff.1 c
          exact ⟨n, List.mem_cons_self .., (eq_of_heq c').symm⟩
        · obtain ⟨sd, hs, hg⟩ := e.known x' d pad c
          exact ⟨sd, List.mem_cons_of_mem _ hs, hg⟩
      · obtain ⟨p, hp, q, hq, ne, eq⟩ := e.lost l
        exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, ne, eq⟩
    · simp only [notedHost, Law.nest, keptHost]
      rcases hn : t.num k with _ | j
      · have hs : s.made k = none := by
          by_contra c; exact (e.used k).1 (e.made_used k c) hn
        simp only [hs, Option.map_none]
        refine le_pure (h _ _ _ ?_)
        have : update s.made k none = s.made := by rw [← hs, update_eq_self]
        simpa [this] using e
      · obtain ⟨lt, hm, hb⟩ := e.num k j hn
        rcases hs : s.made k with _ | ⟨x, sd, w⟩
        · rw [hs] at hm
          simp only [Option.map_none] at hm
          simp only [hm]
          refine le_pure (h _ _ _ ?_)
          have : update s.made k none = s.made := by rw [← hs, update_eq_self]
          simpa [this] using e
        · rw [hs] at hm hb
          simp only [Option.map_some] at hm hb
          simp only [hm]
          show _ ≤ avg (fixed g (Prog.bind (Prog.bind (Shown.world _ _ false (.send (.reveal j)) b) _) _)) F'
          simp only [Shown.world, hb, Option.elim_some, Bool.false_eq_true, if_false]
          refine le_pure (h _ _ _ ⟨e.next, e.nodup, e.used, fun h' c => ?_, fun h' j' hj' => ?_, e.inj, e.cells, e.known,
            e.lost⟩)
          · by_cases c' : h' = k
            · subst c'; simp at c
            · exact e.made_used h' (by simpa [update_of_ne c'] using c)
          · obtain ⟨l', m', b'⟩ := e.num h' j' hj'
            by_cases c' : h' = k
            · subst c'
              rw [hn] at hj'; cases hj'
              exact ⟨lt, by simp, by simp⟩
            · have ne : j' ≠ j := fun x => c' (e.inj h' k j (x ▸ hj') hn)
              exact ⟨l', by simpa [update_of_ne ne, update_of_ne c'] using m', by simpa [update_of_ne ne, update_of_ne c'] using b'⟩
  · have nd : NoDraw (reads (s.pts.filter fun _ => true) : Prog _ (Shown.Ans Sd (Pair D Pd)) _) := by
      induction s.pts.filter fun _ => true with
      | nil => trivial
      | cons z l ih => exact fun _ => noDraw_map _ ih
    show fixed g ((fun l => @decide (b = true ∧ Apart digestOf l) (propDecidable _)) <$> reads (s.pts.filter fun _ : St × Sd => true)) true ≤
      PMF.pure (Kept.verdict b t.1) true
    rw [fixed_map, fixed_eval g nd, PMF.pure_map, eval_reads]
    by_cases l : t.1.lost
    · obtain ⟨p, hp, q, hq, e2, e3⟩ := e.lost l
      rw [PMF.pure_apply_of_ne]
      · exact zero_le
      · intro c
        have := (@of_decide_eq_true _ (propDecidable _) c.symm).2
        exact e2 (this ⟨p, g p⟩ (List.mem_map_of_mem (by simpa using hp)) ⟨q, g q⟩ (List.mem_map_of_mem (by simpa using hq)) e3)
    · cases b <;> simp [Kept.verdict, l, PMF.pure_apply]
      split_ifs <;> simp

/-! ## Counts -/
/-- A layer's own calls, if a message makes at most `w` marked calls and raises a size by at most `d` when it is counted, and
neither when it is not, and the last step makes at most as many calls as the size. -/
theorem mine_counted {J Q α J' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer J R α J' R' α'} {o cnt : Q → Bool}
    {c : Q' ⊕ L.Z → Bool} (size : L.σ → ℕ) {w d : ℕ}
    (host : ∀ x s, ¬ o x → Law.Spends c (L.host x s) (w * (cnt x).toNat) fun y _ => size y.2 ≤ size s + d * (cnt x).toNat)
    (last : ∀ a s, Law.Calls c (L.last a s) (size s)) {p : Prog Q R α} {s : L.σ} {N : ℕ} (h : Law.Calls cnt p N) :
    L.Mine o c p s (size s + (w + d) * N) := by
  induction p generalizing s N with
  | ret a => exact Law.calls_mono (last a s) (Nat.le_add_right _ _)
  | draw q k ih => exact fun y hy => ih y (h y hy)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h1
    simp only [Nat.add_sub_cancel_left] at h2
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => Pass.mine_mono (ih r (h2 r)) (by rw [Nat.mul_add]; omega)
    · exact Pass.spends_up (host x s hx) (by rw [Nat.mul_add, Nat.add_mul w d (cnt x).toNat]; omega) fun y j j' e e' =>
        Pass.mine_mono (ih _ (h2 _)) (by rw [Nat.mul_add, Nat.add_mul w d (cnt x).toNat] at e'; omega)
/-- A lost look costs a collision of digests among the game's own calls. -/
theorem early_le_kept {M N n : ℕ} {B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))} {v : Gains}
    (pos : 0 < M) (le : M ≤ Fintype.card D) (cnt : Law.Calls Call.counts (B ()) N) (hn : 2 * N ≤ n)
    (hv : v.Bounds Call.isAsk B) :
    (early H Sd D W Pd).chance B ≤ (kept H Sd D W Pd (Fintype.card H) false).chance B + v.collide 1 n (1 / M) := by
  have pro : (noted H Sd D W Pd).Profile Call.isAsk (fun _ => false) fun _ => 1 := by
    intro c s hc
    cases c with
    | ask x n => exact ⟨call (Sum.inr (x, n)), rfl, fun k => weigh_side (x, n) le_rfl⟩
    | _ => cases hc
  have spread : Spread (noted H Sd D W Pd) (fun _ => true) digestOf (1 / M) := by
    intro p q y _ _ _
    show (unif (D × Pd p.1)).toOuterMeasure {a | a.1 = y.1} ≤ _
    rw [← mean_ind, mean_unif_prod]
    simp only [mean_const]
    rw [mean_ind_eq, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast pos), ENNReal.ofReal_natCast]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast le)
  refine (early_le_noted B).trans (le_trans (((collides _ _ _ _ (noted H Sd D W Pd) Call.isAsk (fun _ => true) B).2 v 1 n pro
    hv).1 D digestOf (1 / M) (by positivity) spread |>.2 (fun _ s => s.pts) ?_).2 (add_le_add (noted_le_kept B) le_rfl))
  intro i
  refine Pass.mine_mono (mine_counted (L := (noted H Sd D W Pd).ending (fun _ => true) (fun _ s => s.pts)
    fun _ l => ¬ Apart digestOf l) (fun s : Noted H St Sd W => s.pts.length) (w := 1) (d := 1) (fun c s hc => ?_) (fun r s => ?_) cnt)
    (by show 0 + 2 * N ≤ n; omega)
  · refine spends_of (calls_lower (p := notedHost c s) ?_) ?_
    · rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
      · exact absurd rfl hc
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
      · simp only [notedHost]; split_ifs
        · trivial
        · exact fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · show Leaves (fun y : _ × Noted H St Sd W => y.2.pts.length ≤ s.pts.length + 1 * (Call.counts c).toNat) (lower (notedHost c s))
      rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
      · exact fun _ => Nat.le_add_right _ _
      · exact fun _ => le_rfl
      · exact Nat.le_add_right _ _
      · simp only [notedHost]; split_ifs
        · exact Nat.le_add_right _ _
        · exact fun _ _ _ => le_rfl
      · exact Nat.le_add_right _ _
  · have all (l : List (St × Sd)) : Law.Calls (fun _ => true) (reads l : Prog _ (Shown.Ans Sd (Pair D Pd)) _) l.length := by
      induction l with
      | nil => trivial
      | cons z l ih => exact ⟨Nat.le_add_left _ _, fun _ => Law.calls_map.2 ih⟩
    exact Law.calls_map.2 (calls_lower (Law.calls_mono (all _) (List.length_filter_le _ _)))
end ShortLived.Veiled
