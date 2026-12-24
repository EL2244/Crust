import Refine.Freshet.Statement.Prepare.Unnamed
import Refine.Freshet.Witness.Blame.Clears
import Refine.Freshet.Witness.Honest.Plans
/-! # The names of rounds 6 and 8 -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (list_ext! range_map_get seedBytes_length seedBytes_append seedsFit_seedBytes)
open Refine.RangeKeys.Honest (map_at)
open Refine.RangeKeys.Spec (Vals cut seedBytes robust pick packedLen SeedsFit)
variable {O : Oracles} {g : Group}

theorem onCurve_iff {len : ℕ} {r : ℕ → Vals} : OnCurve g len r ↔ Refine.RangeKeys.Honest.Curve g.s.f len r :=
  ⟨fun h => .of_lt h.1 h.2, fun h => ⟨h.1, fun k _ => h.2 k⟩⟩

/-! ## The decoder on a round of replies -/

theorem unzip_some {α : Type} (φ : ℕ → Option α) (z : α) (L : List ℕ) : (L.filterMap fun l => (φ l).map (l, ·)).unzip =
    (L.filter fun l => (φ l).isSome, (L.filter fun l => (φ l).isSome).map fun l => (φ l).getD z) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filterMap_cons, List.filter_cons]
    rcases e : φ a with _ | v
    · simpa using ih
    · simp only [Option.map_some, List.unzip_cons, ih, Option.isSome_some, if_true, List.map_cons, e, Option.getD_some]
theorem vectors_eq {replies : List Bytes} {count : ℕ} (pos : 0 < count) :
    let φ (l : ℕ) := (readVals replies[l - 1]! count).toOption; let S := g.s.parties.filter fun l => (φ l).isSome
    vectors g replies count = (S, S.map fun l => (φ l).getD []) := by
  intro φ S
  rw [vectors, List.filterMap_congr (g := fun l => (φ l).map (l, ·)) fun l hl => ?_]
  · exact unzip_some φ [] _
  split
  · rfl
  · have := mem_parties.1 hl
    simp only [φ]
    rw [getElem!_neg replies _ (by omega), readVals, Refine.RangeKeys.Spec.unpack, if_neg fun c => by
      have := c.1
      change 0 = packedLen count at this
      unfold packedLen at this
      omega]
    rfl
theorem pick_filter (S : List ℕ) (P : ℕ → Bool) : pick S ((List.range S.length).filter fun j => P S[j]!) = S.filter P := by
  have all : S = (List.range S.length).map (S[·]!) := list_ext! (by simp) fun m hm => (range_map_get (S[·]!) hm).symm
  conv_rhs => rw [all, List.filter_map]
  rfl
theorem robust_sub {x : List ℕ} {rows : List Vals} {f : ℕ} {w v : Vals} {L : List ℕ} (e : robust x rows f w = some (v, L)) : L ⊆ x := by
  obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  exact Laying.pick_mem (List.mem_range.1 (List.mem_of_mem_filter hj))

/-- The decoder passes and names false senders alone. If the sums part them, it names them all and gives the values at zero. -/
theorem Round.decoded (hs : g.s.Ok) (ρ : Round) (pos : 0 < ρ.count) (le : ρ.len ≤ ρ.count) (hw : ρ.w.length = 2 * ρ.len)
    (c : OnCurve g ρ.len ρ.right) (n : ρ.Near g) : let v := vectors g ρ.replies ρ.count
    ∃ u L, robust v.1 (v.2.map (·.take ρ.len)) g.s.f ρ.w = some (u, L) ∧ L ⊆ ρ.liars g ∧ (ρ.Apart g → u = ρ.right 0 ∧ L = ρ.liars g) := by
  intro v
  let φ (l : ℕ) := (readVals ρ.replies[l - 1]! ρ.count).toOption
  let S := g.s.parties.filter fun l => (φ l).isSome
  let r (l : ℕ) : Vals := ((φ l).getD []).take ρ.len
  have ev : v = (S, S.map fun l => (φ l).getD []) := vectors_eq pos
  have row : ∀ l, ρ.row l = if (φ l).isSome then some (r l) else none := fun l => by
    show (φ l).map _ = _
    simp only [r]
    cases φ l <;> rfl
  have len : ∀ l ∈ S, (r l).length = ρ.len := fun l hl => by
    have h := (List.mem_filter.1 hl).2
    simp only [r, φ] at h ⊢
    rcases e : readVals ρ.replies[l - 1]! ρ.count with _ | u
    · rw [e] at h; cases h
    · show (u.take _).length = _
      rw [List.length_take, read_length e]; omega
  have liars : ρ.liars g = S.filter fun l => r l ≠ ρ.right l := by
    rw [Round.liars, List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    rw [row]
    cases (φ l).isSome <;> simp
  have good : (g.s.parties.filter fun l => ρ.row l = some (ρ.right l)) = S.filter fun l => r l = ρ.right l := by
    rw [List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    rw [row]
    cases (φ l).isSome <;> simp
  have rise : Refine.Nilas.Rising 128 S := ⟨(parties_rising g.s).1.filter _, fun p hp =>
    have := mem_parties.1 (List.mem_of_mem_filter hp); ⟨this.1, this.2.trans hs.2⟩⟩
  choose P hP e using (onCurve_iff.1 c).2
  have right : ∀ l, ρ.right l = (List.range ρ.len).map fun k => (P k).eval (l : Fq) := fun l =>
    list_ext! (by simp [c.1]) fun k hk => by rw [range_map_get _ (c.1 l ▸ hk)]; exact e k l
  let T := ((List.range S.length).filter fun j => r S[j]! = ρ.right S[j]!).toFinset
  have mem : ∀ j, j ∈ T ↔ j < S.length ∧ r S[j]! = ρ.right S[j]! := fun j => by simp [T]
  have card : T.card = (S.filter fun l => r l = ρ.right l).length := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _), ← pick_filter S fun l => r l = ρ.right l, pick, List.length_map]
  have split := List.length_eq_length_filter_add (l := S) (f := fun l => r l = ρ.right l)
  obtain ⟨n1, n2⟩ := n
  rw [good] at n1
  rw [liars] at n2 ⊢
  have n3 : (S.filter fun l => !decide (r l = ρ.right l)).length ≤ g.s.f := by simpa only [ne_eq, decide_not] using n2
  obtain ⟨u, L, a, b, d⟩ := Refine.RangeKeys.Bridge.decodes S (S.map r) g.s.f ρ.len ρ.w P T rise (List.length_map _)
    (fun x hx => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx; exact len l hl) hw hP (fun j hj => ((mem j).1 hj).1) (by omega) (by omega)
    fun j hj => by rw [map_at r ((mem j).1 hj).1, ((mem j).1 hj).2]; exact right _
  refine ⟨u, L, by rw [ev, List.map_map]; exact a, fun p hp => ?_, fun ap => ?_⟩
  · have hS := robust_sub a hp
    refine List.mem_filter.2 ⟨hS, decide_eq_true fun t => ?_⟩
    exact b (S.idxOf p) ((mem _).2 ⟨List.idxOf_lt_length_of_mem hS, by rwa [at_idxOf hS]⟩) (by rwa [at_idxOf hS])
  · obtain ⟨d1, d2⟩ := d fun j hj nt => by
      have hS : S[j]! ∈ S := Laying.pick_mem hj
      beta_reduce
      rw [map_at r hj, ← right]
      refine ap _ (liars ▸ List.mem_filter.2 ⟨hS, decide_eq_true fun t => nt ((mem j).2 ⟨hj, t⟩)⟩) _ ?_
      rw [row, if_pos (List.mem_filter.1 hS).2]; rfl
    refine ⟨by rw [d1, right 0, Nat.cast_zero], ?_⟩
    rw [d2, ← pick_filter S]
    exact congrArg (pick S) (List.filter_congr fun j hj => decide_eq_decide.2 (by rw [mem, and_iff_right (List.mem_range.1 hj)]))

/-! ## Round 6 -/

theorem sifted (hs : g.s.Ok) {k : Counted} (ok : k.Ok g) (replies : List Bytes) (seed : Bytes) (right : ℕ → Vals) :
    Sifted g k (sixth O k replies seed right) (k.spares O g replies seed) := fun c n => by
  have q := ok.2.2.1
  obtain ⟨u, L, a, b, d⟩ := Round.decoded hs (sixth O k replies seed right) (by have := hs.sizes; show 0 < _ + 2 * k.dealers.length; omega)
    (Nat.le_add_right ..) (Sharing.valsG_length ..) c n
  dsimp only [sixth] at a
  refine ⟨_, by unfold Counted.spares; dsimp only; rw [a], fun p hp => (mem_notes.1 hp).imp_right (b ·),
    fun p hp => mem_notes.2 (.inl hp), fun ap => ⟨(d ap).1, fun p hp => mem_notes.2 (.inr ((d ap).2 ▸ hp))⟩⟩

/-! ## Round 8 -/

theorem seed_cut {u : Vals} {a x : ℕ} (hx : x < a) (len : 17 * a ≤ u.length) :
    cut (seedBytes (u.take (17 * a))) (51 * x) 51 = seedBytes (cut u (17 * x) 17) := by
  have e : u.take (17 * a) = u.take (17 * x) ++ (cut u (17 * x) 17 ++ (u.take (17 * a)).drop (17 * x + 17)) := by
    conv_lhs => rw [← List.take_append_drop (17 * x) (u.take (17 * a)), ← List.take_append_drop 17 ((u.take (17 * a)).drop (17 * x))]
    rw [List.take_take, min_eq_left (by omega), List.drop_drop, List.drop_take, List.take_take, min_eq_left (by omega), cut]
  rw [e, seedBytes_append, seedBytes_append, cut, List.drop_left' (by rw [seedBytes_length, List.length_take]; omega),
    List.take_left' (by rw [seedBytes_length, Refine.RangeKeys.cut_length]; omega)]
/-- The keys are refused for a maker with a place that fails, and else no place fails. -/
theorem keys_cases (π : Plan) (sid : Bytes) (sorted : List Sorted) (ds : List Bytes) (ops : Bytes) :
    let n := π.makers.length
    let Bad (x : ℕ) := let i := π.makers[x % n]!; let a := sorted[i - 1]!.keys[x / n]!
      ¬ (SeedsFit (cut ops (51 * x) 51) ∧ cut ds[i - 1]! (64 * a) 64 = (commit O sid i a (cut ops (51 * x) 51)).1)
    match π.keys O g sid sorted ds ops with
    | .ok _ => ∀ x < π.sums.length * n, ¬ Bad x
    | .error i => ∃ x < π.sums.length * n, π.makers[x % n]! = i ∧ Bad x := by
  intro n Bad
  unfold Plan.keys
  dsimp only
  rcases e : ((List.range (π.sums.length * π.makers.length)).filter _).getLast? with _ | x
  · intro x hx bad
    have := List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 e) x (List.mem_range.2 hx)
    exact this (decide_eq_true bad)
  · have := List.mem_filter.1 (List.mem_of_getLast? e)
    exact ⟨x, List.mem_range.1 this.1, rfl, of_decide_eq_true this.2⟩
theorem tabled (hs : g.s.Ok) {p : Planned} (ok : p.counted.Ok g) (pk : p.plan.Ok g p.counted.dealt.shape p.counted.dealers)
    (replies : List Bytes) (seed : Bytes) (right : ℕ → Vals) : Tabled O g p (eighth O p replies seed right) (p.open O g replies seed) := by
  intro c n
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := pk
  have party {i} (hi : i ∈ p.plan.passing) : i ∈ g.s.parties := rising_mem ok.2.1 (k5 hi)
  have pos : 0 < p.plan.passing.length := List.length_pos_of_mem (k4 (Laying.pick_mem (l := p.plan.makers) (i := 0) (by omega)))
  set len := 17 * (p.plan.sums.length * p.plan.makers.length + p.plan.passing.length) with hlen
  have lp : 0 < len := by omega
  obtain ⟨u, L, a, b, d⟩ := Round.decoded hs (eighth O p replies seed right) lp le_rfl (Sharing.valsG_length ..) c n
  have same : (vectors g replies len).2.map (·.take len) = (vectors g replies len).2 := by
    rw [vectors_eq lp]
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    refine List.take_of_length_le ?_
    beta_reduce
    rcases e : readVals replies[l - 1]! len with _ | v
    · exact Nat.zero_le _
    · exact (read_length e).le
  replace a : robust (vectors g replies len).1 (vectors g replies len).2 g.s.f (coins O seed (2 * len)) = some (u, L) := same ▸ a
  have key := keys_cases (O := O) (g := g) p.plan p.counted.dealt.sid p.counted.sorted
    (g.s.parties.map fun i => if i ∈ p.plan.passing then p.counted.digests g i else [])
    (seedBytes (u.take (17 * (p.plan.sums.length * p.plan.makers.length))))
  have maker (x : ℕ) : p.plan.makers[x % p.plan.makers.length]! ∈ p.plan.makers := Laying.pick_mem (Nat.mod_lt _ (by omega))
  have place (ap : (eighth O p replies seed right).Apart g) {x : ℕ} (hx : x < p.plan.sums.length * p.plan.makers.length) :
      cut (seedBytes (u.take (17 * (p.plan.sums.length * p.plan.makers.length)))) (51 * x) 51 = seedBytes (cut (right 0) (17 * x) 17) ∧
      (g.s.parties.map fun i => if i ∈ p.plan.passing then p.counted.digests g i else [])[p.plan.makers[x % p.plan.makers.length]! - 1]! =
        p.counted.digests g p.plan.makers[x % p.plan.makers.length]! :=
    ⟨by rw [(d ap).1]; exact seed_cut hx ((c.1 0).symm ▸ (by show _ ≤ len; omega)),
      (parties_at _ (party (k4 (maker x)))).trans (if_pos (k4 (maker x)))⟩
  unfold Planned.open
  dsimp only at key ⊢
  rw [← hlen, a]
  dsimp only
  revert key
  cases p.plan.keys O g p.counted.dealt.sid p.counted.sorted _ _ with
  | error i =>
    rintro ⟨x, hx, rfl, bad⟩
    refine ⟨_, maker x, rfl, ⟨fun i hi => mem_notes.2 (.inl hi),
      fun i hi => (mem_notes.1 hi).imp_right fun m => (List.mem_append.1 m).symm.imp (b ·) List.mem_of_mem_filter⟩,
      fun ap => ⟨⟨x, hx, rfl, fun e => bad ?_⟩, fun i => mem_notes.trans (or_congr_right ?_)⟩⟩
    · rw [(place ap hx).1, (place ap hx).2]
      exact ⟨seedsFit_seedBytes _, e⟩
    · obtain ⟨d1, d2⟩ := d ap
      rw [List.mem_append, List.mem_filter, decide_eq_true_iff, d1, d2, or_comm]
      rfl
  | ok keys =>
    intro key
    refine ⟨⟨fun i hi => mem_notes.2 (.inl hi), fun i hi => (mem_notes.1 hi).imp_right fun m => (List.mem_append.1 m).symm.imp (b ·) fun m => ?_⟩,
      fun ap => ⟨fun i ⟨x, hx, e, bad⟩ => ?_, fun i => mem_notes.trans (or_congr_right ?_)⟩⟩
    · obtain ⟨m1, m2⟩ := List.mem_filter.1 m
      exact ⟨m1, (parties_at _ (party m1)).trans (if_neg fun t => of_decide_eq_true m2 t.2)⟩
    · subst e
      have := not_not.1 (key x hx)
      rw [(place ap hx).1, (place ap hx).2] at this
      exact bad this.2
    · obtain ⟨d1, d2⟩ := d ap
      rw [List.mem_append, List.mem_filter, decide_eq_true_iff, d1, d2, or_comm]
      rfl

theorem decodings : Decodings := fun _ _ hs replies seed right =>
  ⟨fun _ ok => sifted hs ok replies seed right, fun _ ok pk => tabled hs ok pk replies seed right⟩

end Refine.Freshet.Prepare.Unnamed
