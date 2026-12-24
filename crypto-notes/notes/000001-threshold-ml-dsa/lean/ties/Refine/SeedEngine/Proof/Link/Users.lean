import Refine.SeedEngine.Proof.Link.Tally
/-! # The vectors of numbers that share one pass -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {pt : ℕ → Vec} {u : ℕ → List K} {first : ℕ}

abbrev lenAt (P : Plan) (p : ℕ) : ℕ := (dealerAt P p).numbers.val.length
abbrev numOf (P : Plan) (a : ℕ × ℕ) : ℕ := numAt (dealerAt P a.1) a.2
/-- The places before l in the list of dealer p whose vectors are like first, and those of all dealers before p. -/
def usersIn (P : Plan) (first p l : ℕ) : List (ℕ × ℕ) := ((List.range l).filter fun l => Alike P first (numOf P (p, l))).map (p, ·)
def usersTo (P : Plan) (first p : ℕ) : List (ℕ × ℕ) := (List.range p).flatMap fun p => usersIn P first p (lenAt P p)
theorem usersIn_succ (p l : ℕ) : usersIn P first p (l + 1) = usersIn P first p l ++ if Alike P first (numOf P (p, l)) then [(p, l)] else [] := by
  rw [usersIn, List.range_succ, List.filter_append, List.map_append, ← usersIn]
  split_ifs with c <;> simp [c]
theorem usersTo_succ (p : ℕ) : usersTo P first (p + 1) = usersTo P first p ++ usersIn P first p (lenAt P p) := by
  simp [usersTo, List.range_succ]
theorem mem_usersTo {n : ℕ} {a : ℕ × ℕ} : a ∈ usersTo P first n ↔ a.1 < n ∧ a.2 < lenAt P a.1 ∧ Alike P first (numOf P a) := by
  obtain ⟨p, l⟩ := a
  simp only [usersTo, usersIn, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨p, h, l, ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨p, h, l, ⟨h1, h2⟩, rfl, rfl⟩
theorem usersIn_le (p l : ℕ) : (usersIn P first p l).length ≤ l := by
  rw [usersIn, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
theorem usersTo_le {p : ℕ} (hp : p ≤ (dealers P).length) :
    (usersTo P first p).length ≤ (((dealers P).take p).map (·.numbers.val.length)).sum := by
  induction p with
  | zero => simp [usersTo]
  | succ p ih =>
    rw [usersTo_succ, List.length_append, sum_take_succ _ _ hp, ← getElem!_pos (dealers P) p hp]
    exact Nat.add_le_add (ih (by omega)) (usersIn_le _ _)
theorem users_lt (h : LinkOk P) {p l : ℕ} (hp : p < (dealers P).length) (hl : l ≤ lenAt P p) :
    (usersTo P first p ++ usersIn P first p l).length < cap := by
  have h1 := usersTo_le (first := first) hp.le
  have h2 := usersIn_le (P := P) (first := first) p l
  have h3 := sum_take_succ (dealers P) (·.numbers.val.length) hp
  have h4 := sum_take_le (dealers P) (·.numbers.val.length) (p + 1)
  have h5 := h.lengths.2.2.2
  rw [← getElem!_pos (dealers P) p hp] at h3
  rw [List.length_append]
  unfold lenAt dealerAt at hl
  omega
/-- A sum over the users of one dealer. -/
theorem sum_users (f : ℕ × ℕ → K) {n p : ℕ} (hp : p < n) : ((usersTo P first n).map fun a => if p = a.1 then f a else 0).sum =
    ∑ l ∈ range (lenAt P p) with Alike P first (numOf P (p, l)), f (p, l) := by
  have one (p' l : ℕ) : ((usersIn P first p' l).map fun a => if p = a.1 then f a else 0).sum =
      if p = p' then ∑ l ∈ range l with Alike P first (numOf P (p, l)), f (p, l) else 0 := by
    induction l with
    | zero => simp [usersIn]
    | succ l ih =>
      rw [usersIn_succ, List.map_append, List.sum_append, ih, sum_filter, sum_filter, sum_range_succ]
      by_cases c : p = p'
      · subst c
        rw [if_pos rfl, if_pos rfl]
        split_ifs <;> simp
      · split_ifs <;> simp [c]
  have all (m : ℕ) : ((usersTo P first m).map fun a => if p = a.1 then f a else 0).sum =
      if p < m then ∑ l ∈ range (lenAt P p) with Alike P first (numOf P (p, l)), f (p, l) else 0 := by
    induction m with
    | zero => simp [usersTo]
    | succ m ih =>
      rw [usersTo_succ, List.map_append, List.sum_append, ih, one]
      by_cases c : p = m
      · subst c; simp
      · rw [if_neg c, add_zero]; exact if_congr (by omega) rfl rfl
  rw [all, if_pos hp]

/-- What the code lists for a user. -/
def entry (P : Plan) (a : ℕ × ℕ) : ℕ × ℕ × ℕ := (a.1, numOf P a, startAt P (dealerAt P a.1) a.2)
/-- The state of the first pass after the users us. -/
structure Found (P : Plan) (u : ℕ → List K) (first : ℕ) (T : ℕ → ℕ → K) (sums₀ : List (alloc.vec.Vec link.Last)) (done₀ : List Bool)
    (us : List (ℕ × ℕ)) (sums : Slice (alloc.vec.Vec link.Last)) (done : Slice Bool) (users : alloc.vec.Vec (Usize × Usize × Usize))
    (kept : Usize) (rooted : Bool) : Prop where
  users : users.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) = us.map (entry P)
  sums : Active P u (fun p => ∃ a ∈ us, a.1 = p) sums₀ T sums.val
  done : done.val.length = P.numbers.val.length ∧
    ∀ n < P.numbers.val.length, (done.val[n]! = true ↔ done₀[n]! = true ∨ ∃ a ∈ us, numOf P a = n)
  kept : kept.val < P.numbers.val.length ∧ Alike P first kept.val
  rooted : rooted = true → (plainOf (weightsN P first)).isSome ∧ ∀ a ∈ us, 16 ≤ (dealerAt P a.1).depth.val
/-- Each dealer with a vector like first has no sums yet, or sums with the totals T. -/
def Open (P : Plan) (u : ℕ → List K) (first : ℕ) (T : ℕ → ℕ → K) (sums : List (alloc.vec.Vec link.Last)) : Prop :=
  ∀ a ∈ usersTo P first (dealers P).length, ((sums[a.1]!).val = [] ∧ T a.1 = 0) ∨ Tal P u a.1 (sums[a.1]!).val (T a.1)

theorem Found.next {T sums₀ done₀ us sums done users kept rooted} (h : Found P u first T sums₀ done₀ us sums done users kept rooted)
    {a : ℕ × ℕ} (ha : a ∈ usersTo P first (dealers P).length) (hn : numOf P a < P.numbers.val.length)
    {sums' : Slice _} {done' : Slice Bool} {users' : alloc.vec.Vec _} {kept' : Usize} {b : Bool} {z : Usize × Usize × Usize}
    (hs : sums'.val.length = sums.val.length ∧ Tal P u a.1 (sums'.val[a.1]!).val (T a.1) ∧ ∀ p ≠ a.1, sums'.val[p]! = sums.val[p]!)
    (hd : done'.val = done.val.set (numOf P a) true) (hu : users'.val = users.val ++ [z])
    (hz : (z.1.val, z.2.1.val, z.2.2.val) = entry P a) (hk : kept' = kept ∨ kept'.val = numOf P a)
    (hb : b = true → 16 ≤ (dealerAt P a.1).depth.val) :
    Found P u first T sums₀ done₀ (us ++ [a]) sums' done' users' kept' (rooted && b) := by
  refine ⟨by rw [hu, List.map_append, List.map_append, h.users, List.map_singleton, List.map_singleton, hz],
    ⟨hs.1.trans h.sums.1, fun p hp => ?_⟩, ⟨by rw [hd, List.length_set, h.done.1], fun n hn' => ?_⟩, ?_, fun c => ?_⟩
  · by_cases c : p = a.1
    · subst c
      exact ⟨fun _ => hs.2.1, fun c => absurd ⟨a, by simp, rfl⟩ c⟩
    · rw [hs.2.2 p c]
      have : (∃ b ∈ us ++ [a], b.1 = p) ↔ ∃ b ∈ us, b.1 = p := by simp [Ne.symm c]
      beta_reduce
      rw [this]
      exact h.sums.2 p hp
  · rw [hd, Groups.get_set (h.done.1 ▸ hn)]
    split_ifs with c
    · simp [c]
    · rw [h.done.2 n hn']; simp [Ne.symm c]
  · rcases hk with rfl | e
    · exact h.kept
    · rw [e]; exact ⟨hn, (mem_usersTo.1 ha).2.2⟩
  · rw [Bool.and_eq_true] at c
    refine ⟨(h.rooted c.1).1, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact (h.rooted c.1).2 z hz
    · rw [List.mem_singleton.1 hz]; exact hb c.2

theorem words_spec' (n : ℕ) : core.num.Usize.div_ceil (numbersAt P n).count link.powers.LANES ⦃ r => r.val = wordsN P n ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec _ _ (by simp [lanes_val])) fun r h => by rw [h, lanes_val, wordsN]; rfl

theorem users_inner (h : Setting P s x pt u) (w : link.Powers) (hw : w.bases.val.length = P.numbers.val.length)
    (points : Slice (alloc.vec.Vec k.K)) (hl : points.val.length = (dealers P).length)
    (hu : ∀ p < (dealers P).length, elsK (points.val[p]!).val = u p) {v : alloc.vec.Vec Dealer} (hv : v.val = dealers P)
    (e : small.Small) (he : IsSmall e (deg P)) {T sums₀ done₀} (ho : Open P u first T sums₀) (p n : Usize) (hp : p.val < (dealers P).length)
    (hn : n.val = lenAt P p.val) {sums done users kept rooted}
    (h0 : Found P u first T sums₀ done₀ (usersTo P first p.val) sums done users kept rooted) :
    link.State.add_shared_loop0_loop0 ⟨0#usize, n⟩ P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals w points sums done v (numbersAt P first) e users kept rooted p 0#usize
      ⦃ t w' sums done users kept rooted => t = P.terms ∧ w' = w ∧
        Found P u first T sums₀ done₀ (usersTo P first (p.val + 1)) sums done users kept rooted ⦄ := by
  have W := h.linking.words
  have L := h.linking.link
  have D := dealerOk L hp
  have um := umax W
  have cp := cap_eq
  unfold link.State.add_shared_loop0_loop0
  refine index_loop _ (fun l (z : Slice (alloc.vec.Vec link.Last) × Slice Bool × alloc.vec.Vec (Usize × Usize × Usize) × Usize × Bool × Usize) =>
    Found P u first T sums₀ done₀ (usersTo P first p.val ++ usersIn P first p.val l) z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 ∧
      z.2.2.2.2.2.val = startAt P (dealerAt P p.val) l) _ _ _ _ (by simp) ⟨by simpa [usersIn] using h0, by simp [startAt_zero]⟩ ?_ ?_
  · rintro l it it' ⟨sums, done, users, kept, rooted, place⟩ hl e' ⟨f, hplace⟩
    dsimp only at f hplace
    rw [hn] at hl
    have hm := numAt_lt D hl
    have s1 := startAt_succ (P := P) hl
    have s2 : startAt P (dealerAt P p.val) (l.val + 1) ≤ endN P (dealerAt P p.val) := startAt_mono hl
    have s3 := (h.place hp).2.2.2
    simp only [link.State.add_shared_loop0_loop0.body, e', bind_tc_ok]
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with numAt_at (d := dealerAt P p.val) l hl as ⟨a, ha⟩
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with numAt_at (d := dealerAt P p.val) l hl as ⟨a', ha'⟩
    step with numbers_at a' (ha' ▸ hm) as ⟨o, ho'⟩
    rw [ha'] at ho'
    subst ho'
    have tail {β : Type} {post : β → Prop} {f : Usize → Result β} (hf : ∀ r : Usize, r.val = startAt P (dealerAt P p.val) (l.val + 1) → f r ⦃ post ⦄) :
        (do let i ← core.num.Usize.div_ceil (numbersAt P (numAt (dealerAt P p.val) l.val)).count link.powers.LANES
            let j ← i * alloc.vec.Vec.len (numbersAt P (numAt (dealerAt P p.val) l.val)).bits
            let r ← place + j
            f r) ⦃ post ⦄ := by
      step with words_spec' as ⟨i, hi⟩
      have : (alloc.vec.Vec.len (numbersAt P (numAt (dealerAt P p.val) l.val)).bits).val = bitsN P (numAt (dealerAt P p.val) l.val) := by simp
      have b : i.val * (alloc.vec.Vec.len (numbersAt P (numAt (dealerAt P p.val) l.val)).bits).val ≤ Usize.max := by rw [hi, this]; omega
      step as ⟨j, hj⟩
      rw [hi, this] at hj
      step as ⟨r, hr⟩
      exact hf r (by omega)
    step with alike_spec as ⟨b, hb⟩
    split
    · rename_i c
      have al := hb.1 c
      have mem : (p.val, l.val) ∈ usersTo P first (dealers P).length := mem_usersTo.2 ⟨hp, hl, al⟩
      have len : users.val.length < cap := by
        have := congrArg List.length f.users
        rw [List.length_map, List.length_map] at this
        exact this ▸ users_lt L hp hl.le
      have e1 : usersTo P first p.val ++ usersIn P first p.val (l.val + 1) =
          usersTo P first p.val ++ usersIn P first p.val l.val ++ [(p.val, l.val)] := by rw [usersIn_succ, if_pos al, List.append_assoc]
      have ls := f.sums.1
      have ld := f.done.1
      step as ⟨users', hu'⟩
      step as ⟨_, back, _, hback⟩
      step with dealer_at hv p hp as ⟨d, hd⟩
      subst hd
      step with Residue.slice_at_spec sums p (by omega) as ⟨v1, hv1⟩
      step as ⟨b2, hb2⟩
      have fin (sums' : Slice (alloc.vec.Vec link.Last)) (hs : sums'.val.length = sums.val.length ∧ Tal P u p.val (sums'.val[p.val]!).val (T p.val) ∧
          ∀ p' ≠ p.val, sums'.val[p']! = sums.val[p']!) (kept' : Usize) (hk : kept' = kept ∨ kept'.val = numOf P (p.val, l.val)) :
          Found P u first T sums₀ done₀ (usersTo P first p.val ++ usersIn P first p.val (l.val + 1)) sums' (back true) users' kept'
            (rooted && decide ((dealerAt P p.val).depth ≥ link.DEEP)) := by
        rw [e1]
        refine f.next mem hm hs (by rw [hback, Slice.set_val_eq, ha]) hu' (by simp [entry, ha, hplace]) hk fun c => ?_
        have := deep_val
        simp only [decide_eq_true_eq] at c
        scalar_tac
      have old : (sums.val[p.val]!).val = [] ∧ T p.val = 0 ∨ Tal P u p.val (sums.val[p.val]!).val (T p.val) := by
        by_cases c : ∃ a ∈ usersTo P first p.val ++ usersIn P first p.val l.val, a.1 = p.val
        · exact .inr ((f.sums.2 _ hp).1 c)
        · rw [(f.sums.2 _ hp).2 c]; exact ho _ mem
      split
      · rename_i c2
        have emp : (sums.val[p.val]!).val = [] := by rw [← hv1]; simpa [hb2] using c2
        have t0 : T p.val = 0 := (old.resolve_right fun c => c.ne emp).2
        step with Residue.slice_at_spec points p (by omega) as ⟨v2, hv2⟩
        step with dealer_at hv p hp as ⟨d, hd⟩
        subst hd
        step with most_spec D as ⟨mo, hmo, hmo'⟩
        have lu : (alloc.vec.Vec.deref v2).val.length = (u p.val).length := by rw [← hu _ hp, deref_val, hv2, elsK_length]
        have pl := h.place hp
        step with lasts_spec W e he P.terms.slots (alloc.vec.Vec.deref v2) mo (by omega) (by omega) hmo as ⟨v3, hv3⟩
        step as ⟨v4, back1, hv4, hback1⟩
        subst hback1
        step as ⟨s1, hs1⟩
        step with cell_spec w.bases a (by omega) as ⟨v5, _⟩
        step as ⟨b3, _⟩
        have key : s1.val.length = sums.val.length ∧ Tal P u p.val (s1.val[p.val]!).val (T p.val) ∧
            ∀ p' ≠ p.val, s1.val[p']! = sums.val[p']! := by
          have e2 : s1.val = sums.val.set p.val v3 := by simp [hs1]
          rw [e2]
          refine ⟨by simp, ?_, fun p' c => by rw [Groups.get_set (by omega), if_neg c]⟩
          rw [Groups.get_set (by omega), if_pos rfl, t0]
          exact ⟨_, hmo, hmo', by rwa [deref_val, hv2, hu _ hp] at hv3⟩
        split <;> simp only [bind_tc_ok] <;> refine tail fun r hr => (spec_ok _).2 ⟨_, rfl, fin _ key _ ?_, hr⟩
        · exact .inl rfl
        · exact .inr ha
      · rename_i c2
        have emp : (sums.val[p.val]!).val ≠ [] := by rw [← hv1]; simpa [hb2] using c2
        step with cell_spec w.bases a (by omega) as ⟨v5, _⟩
        step as ⟨b3, _⟩
        split <;> simp only [bind_tc_ok] <;>
          refine tail fun r hr => (spec_ok _).2 ⟨_, rfl, fin _ ⟨rfl, old.resolve_left fun c => emp c.1, fun _ _ => rfl⟩ _ ?_, hr⟩
        · exact .inl rfl
        · exact .inr ha
    · rename_i c
      refine tail fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, hr⟩
      rwa [usersIn_succ, if_neg fun c' => c (hb.2 c'), List.append_nil]
  · rintro it it' ⟨sums, done, users, kept, rooted, place⟩ e' ⟨f, -⟩
    simp only [link.State.add_shared_loop0_loop0.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_⟩
    rwa [usersTo_succ, ← hn]

theorem users_spec (h : Setting P s x pt u) (w : link.Powers) (hw : w.bases.val.length = P.numbers.val.length)
    (points : Slice (alloc.vec.Vec k.K)) (hl : points.val.length = (dealers P).length)
    (hu : ∀ p < (dealers P).length, elsK (points.val[p]!).val = u p) {v : alloc.vec.Vec Dealer} (hv : v.val = dealers P)
    (e : small.Small) (he : IsSmall e (deg P)) {T sums₀ done₀} (ho : Open P u first T sums₀) {sums done users kept rooted}
    (h0 : Found P u first T sums₀ done₀ [] sums done users kept rooted) :
    link.State.add_shared_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals w points sums done v (numbersAt P first) e users kept rooted
      ⦃ w' sums done users kept rooted => w' = w ∧
        Found P u first T sums₀ done₀ (usersTo P first (dealers P).length) sums done users kept rooted ⦄ := by
  have lv : (alloc.vec.Vec.len v).val = (dealers P).length := by simp [hv]
  unfold link.State.add_shared_loop0
  refine index_loop _ (fun p (z : keys.Terms × link.Powers × Slice (alloc.vec.Vec link.Last) × Slice Bool ×
      alloc.vec.Vec (Usize × Usize × Usize) × Usize × Bool) => z.1 = P.terms ∧ z.2.1 = w ∧
    Found P u first T sums₀ done₀ (usersTo P first p) z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) _ _ _ _ (by simp)
    ⟨rfl, rfl, h0⟩ ?_ ?_
  · rintro p it it' ⟨t, w', sums, done, users, kept, rooted⟩ hp e' ⟨rfl, rfl, f⟩
    rw [lv] at hp
    simp only [link.State.add_shared_loop0.body, e', bind_tc_ok]
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with users_inner h _ hw points hl hu hv e he ho p (alloc.vec.Vec.len (dealerAt P p.val).numbers) hp (by simp) f as ⟨t, w', sums, done, users, kept, rooted, h1, h2, h3⟩
    exact ⟨_, rfl, h1, h2, h3⟩
  · rintro it it' ⟨t, w', sums, done, users, kept, rooted⟩ e' ⟨rfl, rfl, f⟩
    simp only [link.State.add_shared_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, lv ▸ f⟩

end Refine.SeedEngine.Batch.Proof.Link
