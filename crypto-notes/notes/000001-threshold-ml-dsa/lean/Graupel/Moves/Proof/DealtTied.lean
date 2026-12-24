import Graupel.Moves.Proof.DealtLoss
/-! # The two boxes of resharing give the same replies -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal.Ends
open Classical Finset Function Common
open Graupel.Tamper (away)
variable {L : Line} {E : Ends L} {l : List (Sums.Box.Call L)} {p : Pub L} {n : Digest} {y : Sums.Box.Call L} {m : Seat L}
  {s s' : Stock L} {T : Table} {r : Record L}

variable (E l p s s') in
/-- The real values s against the simulated values s', with the calls l to come. -/
structure Tied : Prop where
  (ahead : E.Ahead l p) (moved : s.moved = 0) (written : s.written = fun _ => none)
  share : ∀ m, s.share m = s'.share m + scale E.x (away (E.e.fallen m.1) m.2) ∨ ¬ p.2.held m ∧ m.1 ≠ 0 ∧ s.share m = s'.share m
  runs : ∀ n, E.Local l p n (s.sum n) (s'.at n)
theorem Quiet.of_eq {p' : Pub L} (a : p'.1 = p.1) (b : p'.2.runs n = p.2.runs n) : Quiet p p' n :=
  ⟨by rw [weighed, weighed, a, b], fun z u _ v => ⟨z, b ▸ u, v⟩⟩
theorem Quiet.of_put {o} {r' : Record L} {z z' : Run L} (e : r.runs n = some z) (u : r'.runs = update r.runs n (some z'))
    (w : z'.weights = z.weights) (a : z'.added = z.added) (n') : Quiet (o, r) (o, r') n' := by
  by_cases c : n' = n
  · subst c
    exact ⟨by simp [weighed, e, u, w], fun z'' b k v => ⟨z, e, by cases (show z' = z'' by simpa [u] using b); exact a ▸ v⟩⟩
  · exact .of_eq rfl (by simp [u, c])
theorem Tied.calm (h : E.Tied (y :: l) p s s') (f : fell y p = none) (q : ∀ n, Quiet p (next y p) n)
    (held : (next y p).2.held = p.2.held) : E.Tied l (next y p) s s' :=
  ⟨h.ahead.next, h.moved, h.written, held ▸ h.share, fun n => (h.runs n).quiet f (q n)⟩
theorem Tied.same (h : E.Tied (y :: l) p s s') (f : fell y p = none) (e : next y p = p) : E.Tied l (next y p) s s' :=
  h.calm f (fun _ => .of_eq (by rw [e]) (by rw [e])) (by rw [e])
theorem Tied.flow (h : E.Tied l p s s') {j i} {known : Option Point} (u : known.isSome → E.lack l p n j i = 0) :
    s.flow E.P' n j i known = s'.flow E.P n j i known + signed (L.t (E.ρ n).new) i (E.lack l p n j i) := by
  cases known with
  | none => simpa only [Stock.flow, Option.getD_none, h.moved, Pi.zero_apply, add_zero, Stock.at] using (h.runs n).stream j i
  | some v => rw [u rfl, signed_zero, add_zero]; rfl
theorem smul_lift (x u : RQ) (c g : ZQ) : c • (u + scale x g) = c • u + scale x (c * g) :=
  (smul_add (A := RQ) c u _).trans (congrArg _ (map_smul (scale x) c g).symm)
theorem Tied.held (h : E.Tied l p s s') (u : p.2.held m) : s.share m = s'.share m + scale E.x (away (E.e.fallen m.1) m.2) :=
  (h.share m).resolve_right fun v => v.1 u

/-- The replies agree, and the values stay tied. -/
abbrev Keeps (E : Ends L) (l : List (Sums.Box.Call L)) (y : Sums.Box.Call L) (p : Pub L) (s s' : Stock L) : Prop :=
  (act E.P' E.U' E.x none y p s).1 = (act E.P E.U 0 (some (E.x, E.V)) y p s').1 ∧
    E.Tied l (next y p) (act E.P' E.U' E.x none y p s).2 (act E.P E.U 0 (some (E.x, E.V)) y p s').2
theorem Tied.join {q} (h : E.Tied (.deal (.join n q) :: l) (some T, r) s s') : E.Keeps l (.deal (.join n q)) (some T, r) s s' := by
  by_cases c : r.runs n = none ∧ q.Admits
  · refine ⟨rfl, h.calm rfl (fun n' => ?_) (by simp [next, after, c])⟩
    by_cases o : n' = n
    · subst o; exact ⟨by simp [weighed, next, after, c], by simp [next, after, c]⟩
    · exact .of_eq rfl (by simp [next, after, c, o])
  · exact ⟨rfl, h.same rfl (by simp only [next, after, if_neg c])⟩
theorem Tied.deal {j fresh known} (h : E.Tied (.deal (.deal n j fresh known) :: l) (some T, r) s s') :
    E.Keeps l (.deal (.deal n j fresh known)) (some T, r) s s' := by
  cases g : gate r (.deal n j fresh known) with
  | none => exact ⟨by simp only [act, dealing, g, Option.map_none], h.same rfl (by simp only [next, after, g])⟩
  | some z =>
    obtain ⟨e, free, held, -, told⟩ := gate_some.1 g
    have live : r.runs n ≠ none := fun u => by simp [Call.rid, u] at e
    have q := (h.ahead.runs e).1
    have str : string E.e n j = some fresh := by
      have := (h.ahead.next.runs (n := n) (by simp only [next, after, g, update_self]; rfl)).2 j (.inl (by simp))
      simpa using this
    refine ⟨?_, h.calm rfl (by simp only [next, after, g]; exact Quiet.of_put e rfl rfl rfl) (by simp only [next, after, g])⟩
    simp only [act, dealing, g, Option.map_some, Option.isSome_none, Option.isSome_some, if_true, Bool.false_eq_true, if_false]
    simp only [Call.rid] at q
    rw [← q] at free held told ⊢
    refine congrArg some (funext fun i => ?_)
    have fl (i) := h.flow (j := j) fun u => h.ahead.lack_new ((told i).1 u).2
    split_ifs with a b
    · rfl
    · rw [h.held held, smul_lift, fl, signed, if_neg (not_or.1 a).1, show worth (E.U' (((E.ρ n).old, j), n, fresh)) = 0 + E.blind n j by
        by_cases o : j ∈ E.O n <;> simp [U', source, blind, str, o], ← Prod.mk_add_mk,
        (h.ahead.lack_fits live free).through (p := fun i => if i.val < L.n (E.ρ n).new then s'.flow E.P n j i (known i) else 0) fun k u => by
          have := (h.ahead.sized (E.ρ n).new).2.1
          have := (mem_filter.1 u).2
          rw [if_pos (by omega), if_pos (by omega), fl, signed, if_pos u]]
      congr 1; abel
    · exact (a (.inr (not_lt.1 b))).elim
theorem Tied.add {i v known} (h : E.Tied (.deal (.add n i v known) :: l) (some T, r) s s') :
    E.Keeps l (.deal (.add n i v known)) (some T, r) s s' := by
  refine ⟨rfl, ?_⟩
  cases g : gate r (.add n i v known) with
  | none => simpa only [act, dealing, g, Option.elim] using h.same rfl (by simp only [next, after, g])
  | some z =>
    obtain ⟨e, size, free, new, told⟩ := gate_some.1 g
    have live : r.runs n ≠ none := fun u => by simp [Call.rid, u] at e
    have q := (h.ahead.runs e).1
    simp only [Call.rid] at q e
    have wt : z.weights = none := by
      by_contra u
      exact (mem_union.1 (h.ahead.sound.full n z e u i size)).elim new free
    simp only [act, dealing, g, Option.elim]
    refine ⟨h.ahead.next, h.moved, h.written, by simpa only [next, after, g] using h.share, fun n' => ?_⟩
    by_cases o : n' = n
    · subst o
      simp only [Stock.at, update_self]
      refine (h.runs n').still rfl (by simp [weighed, next, after, g, e]) _ (fun z' b k u => ?_) fun u => (u (by simp [weighed, e, wt])).elim
      simp only [next, after, g, update_self, Option.some.injEq] at b
      subst b
      by_cases c : k = i
      · subst c
        rw [update_self, update_self, ← q, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [h.flow fun u => h.ahead.lack_old live (q ▸ (mem_inter.1 ((told j).1 u)).2), signed]
        split_ifs
        exacts [rfl, by abel]
      · rw [update_of_ne c, update_of_ne c]
        exact (h.runs n').sum z e k (by simpa [c] using u)
    · simpa only [Stock.at, update_of_ne o] using (h.runs n').quiet rfl (.of_eq rfl (by simp [next, after, g, o]))
theorem Tied.list {i w} (h : E.Tied (.deal (.list n i w) :: l) (some T, r) s s') : E.Keeps l (.deal (.list n i w)) (some T, r) s s' := by
  cases g : gate r (.list n i w) with
  | none => simpa only [Keeps, act, dealing, g, Option.elim, true_and] using h.same rfl (by simp only [next, after, g])
  | some z =>
    obtain ⟨e, free, -, fits, -⟩ := gate_some.1 g
    have q := (h.ahead.runs e).1
    simp only [Call.rid] at q e
    have wt : weighed (next (.deal (.list n i w)) (some T, r)) n = some (T, w) := by simp [weighed, next, after, g]
    have reply {t' : Stock L} (h' : E.Tied l (next (.deal (.list n i w)) (some T, r)) s t') {f} (u : t'.lists n = some f) :
        listOf T w (s.sum n i) = f i := by
      obtain ⟨-, -, f', a, b⟩ := (h'.runs n).late _ wt
      cases u.symm.trans a
      rw [b, ← h'.ahead.lack_list wt, (h'.runs n).sum { z with weights := some w } (by simp only [next, after, g, update_self]) i
        (by rwa [fell_none rfl, q])]
    cases b : z.weights with
    | some w' =>
      obtain rfl : w' = w := by simpa [b] using fits
      obtain ⟨-, -, f, a, -⟩ := (h.runs n).late (T, w') (by simp [weighed, e, b])
      have h' := h.calm rfl (by simp only [next, after, g]; exact Quiet.of_put e rfl b.symm rfl) (by simp only [next, after, g])
      simpa only [Keeps, act, dealing, g, Option.elim, show s'.lists n = some f from a, Option.some.injEq] using ⟨reply h' a, h'⟩
    | none =>
      have u : weighed (some T, r) n = none := by simp [weighed, e, b]
      obtain ⟨ρ, _, _, _, _⟩ := z
      subst q
      simp only [Keeps, act, dealing, g, Option.elim, show s'.lists n = none from ((h.runs n).early u).1, Option.some.injEq]
      refine (fun h' => ⟨reply h' (update_self ..), h'⟩) ⟨h.ahead.next, h.moved, h.written, by simpa only [next, after, g] using h.share,
        fun n' => ?_⟩
      by_cases o : n' = n
      · subst o
        simpa only [Stock.at, update_self] using (h.runs n').first h.ahead rfl u wt fun z' c => ⟨_, e, by
          simp only [next, after, g, update_self, Option.some.injEq] at c; rw [← c]⟩
      · simpa only [Stock.at, update_of_ne o] using (h.runs n').quiet rfl (.of_eq rfl (by simp [next, after, g, o]))
theorem Tied.keep {i name} (h : E.Tied (.deal (.keep n i name) :: l) (some T, r) s s') :
    E.Keeps l (.deal (.keep n i name)) (some T, r) s s' := by
  cases g : gate r (.keep n i name) with
  | none => simpa only [Keeps, act, dealing, g, Option.elim, true_and] using h.same rfl (by simp only [next, after, g])
  | some z =>
    obtain ⟨e, free, -⟩ := gate_some.1 g
    have q := (h.ahead.runs e).1
    simp only [Call.rid] at q e
    simp only [Keeps, act, dealing, g, Option.elim, true_and]
    refine ⟨h.ahead.next, h.moved, h.written, fun m => ?_, fun n' => (h.runs n').quiet rfl (.of_eq rfl (by simp only [next, after, g]))⟩
    by_cases o : m = (z.q.new, i)
    · subst o
      have := congrArg Prod.fst ((h.runs n).sum z e i (q ▸ free))
      rw [h.ahead.lack_sum (by simp [e]), q] at this
      exact .inl (by simpa only [update_self, Stock.at, Prod.fst_add] using this)
    · simpa only [next, after, g, update_of_ne o] using h.share m
theorem Tied.point {j i} (h : E.Tied (.deal (.point n j i) :: l) (some T, r) s s') : E.Keeps l (.deal (.point n j i)) (some T, r) s s' := by
  refine ⟨?_, h.same rfl rfl⟩
  simp only [act, dealing]
  split_ifs with c
  · obtain ⟨z, e, -, u⟩ := c
    have q := (h.ahead.runs e).1
    rw [h.flow (by simp), u.elim (fun u => h.ahead.lack_old (by simp [show r.runs n = _ from e]) (q ▸ u)) fun u => h.ahead.lack_new (q ▸ u),
      signed_zero, add_zero]
  · rfl
theorem Tied.blinds {fresh} (h : E.Tied (.deal (.blinds m n fresh) :: l) (some T, r) s s') :
    E.Keeps l (.deal (.blinds m n fresh)) (some T, r) s s' := by
  refine ⟨?_, h.same rfl rfl⟩
  simp only [act, dealing, h.written, Option.getD_none]
  split_ifs with c
  exacts [congrArg some ((h.runs n).bytes m fresh c), rfl]
theorem Tied.fall {o} (h : E.Tied (.fall m :: l) (o, r) s s') : E.Keeps l (.fall m) (o, r) s s' := by
  by_cases c : r.Falls m
  swap
  · simpa only [Keeps, act, if_neg c, true_and] using h.same (if_neg c) (by simp only [next, if_neg c])
  have H := h.ahead.next
  simp only [next, if_pos c] at H
  have same : s.share m = s'.share m := (h.share m).elim (fun u => by
    rw [u, away_mem (H.fallen _ (mem_fall.2 (.inl rfl))), map_zero, add_zero]) (·.2.2)
  simp only [Keeps, act, next, if_pos c, same, true_and]
  cases o with
  | none =>
    refine ⟨H, h.moved, h.written, h.share, fun n => ?_⟩
    have u := h.ahead.sound.blank rfl n
    simpa only [Part.fit, show r.runs n = none from u] using (h.runs n).fall h.ahead (if_pos c) (T := Classical.choice ⟨⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩) fun v => (v u).elim
  | some T =>
    refine ⟨H, h.moved, h.written, by rw [fall_share]; exact h.share, fun n => ?_⟩
    rw [fall_at _ _ _ _ _ _ h.ahead.sound.once fun n => (h.ahead.sound.all n).2]
    exact (h.runs n).fall h.ahead (if_pos c) fun _ => rfl
theorem Tied.change {v} (h : E.Tied (.change T v :: l) (none, r) s s') : E.Keeps l (.change T v) (none, r) s s' := by
  refine ⟨rfl, h.ahead.next, h.moved, h.written, fun m => ?_, fun n => (h.runs n).quiet rfl ?_⟩
  · by_cases o : m.1 = 0
    · exact .inl (by simp only [act, Stock.changed, if_pos o, (h.share m).resolve_right fun u => u.2.1 o, add_right_comm])
    · simpa only [act, Stock.changed, next, Record.dealt, o, if_false, decide_false, Bool.false_eq_true, not_false_eq_true, true_and]
        using (h.share m).imp id And.right
  · have u : r.runs n = none := h.ahead.sound.blank rfl n
    exact ⟨by simp [weighed, next, Record.dealt, u], by simp [next, Record.dealt, u]⟩
theorem Tied.gap {o c S} (h : E.Tied (.gap c S :: l) (o, r) s s') : E.Keeps l (.gap c S) (o, r) s s' := by
  refine ⟨?_, h.same rfl (by cases o <;> rfl)⟩
  simp only [act]
  split_ifs with u
  · have one : ∑ j ∈ S \ r.fallen c, lagrange S j * away (E.e.fallen c) j = 1 := (sum_subset sdiff_subset fun j a b => by
      rw [away_mem (h.ahead.fallen c (by simpa [a] using b)), mul_zero]).trans (lagrange_away ((h.ahead.few c).trans_le u.1))
    rw [sum_congr rfl fun j v => by rw [h.held (u.2 j v), smul_lift], sum_add_distrib, ← map_sum, one, scale,
      LinearMap.toSpanSingleton_apply_one, add_sub_cancel_right, sub_zero]
  · rfl
theorem Tied.step (h : E.Tied (y :: l) p s s') : E.Keeps l y p s s' := by
  obtain ⟨_ | T, r⟩ := p <;> rcases y with c | _ | _ | _
  exacts [⟨rfl, h.same rfl rfl⟩, h.fall, h.change, h.gap,
    by cases c; exacts [h.join, h.deal, h.add, h.list, h.keep, h.point, h.blinds], h.fall, ⟨rfl, h.same rfl rfl⟩, h.gap]
end Graupel.Reshare.Moves.Deal.Ends
