import Refine.OutsideTables.Proof.Coordinator.Read
/-! # All answers of a round -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

variable {f₀ f : Live}
theorem last_facts (h : FitLive p f) : f.last.length ≤ 34 ∧ f.last.countP (·.1 = 2) + f.numbers.length = f.picks.length ∧
    f.last.countP (·.1 = 3) + f.checks.length = f.opened ∧ (f.seeds = [] ↔ ∃ e ∈ f.last, e.1 = 0) ∧ ∀ e ∈ f.last, e.1 ∈ [0, 2, 3, 4, 5] ∧
      e.2 < f.positions.length ∧ (e.1 = 0 → f.last = [(0, 0)]) ∧ (e.1 = 2 → e.2 < f.picks.length) ∧ (e.1 = 3 → e.2 < f.opened) ∧
      (e.1 = 4 → e.2 < f.checks.length) ∧ (e.1 = 4 ∨ e.1 = 5 → 0 < f.answered) := by
  have o := h.order
  have k := h.first
  split at k
  · obtain ⟨e, pk, -⟩ := k
    rw [pk, List.length_nil] at o
    refine ⟨by simp [e], by simp [e, pk]; exact List.length_eq_zero_iff.1 (by omega), by simp [e]; omega, by simp [e, *], by simp [e]; omega⟩
  obtain ⟨-, -, head, e, k⟩ := k
  have hd : head.length ≤ 2 ∧ ∀ x ∈ head, (x.1 = 4 ∨ x.1 = 5) ∧ x.2 = f.answered - 1 ∧ 0 < f.answered := by
    split at k
    · rcases k with rfl | ⟨a, rfl | rfl⟩ <;> simp [*]
    · have s : head.Sublist [(5, f.answered - 1)] := by rw [← k.2, e, List.append_assoc]; exact List.sublist_append_left ..
      exact ⟨s.length_le.trans (by simp), fun x hx => by obtain rfl := List.mem_singleton.1 (s.subset hx); simp [k.1]⟩
  have c (n : ℕ) (hn : n ≠ 4 ∧ n ≠ 5) : head.countP (·.1 = n) = 0 := List.countP_eq_zero.2 fun x hx => by have := hd.2 x hx; simp; omega
  refine ⟨by rw [e]; simp; omega, by rw [e]; simp [c, List.countP_map, Function.comp_def]; omega, by rw [e]; simp [c, List.countP_map, Function.comp_def]; omega,
    iff_of_false ‹_› ?_, fun x hx => ?_⟩
  · rintro ⟨x, hx, z⟩
    simp only [e, List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
    · have := hd.2 x hx; omega
    all_goals cases z
  · simp only [e, List.mem_append, List.mem_map, List.mem_range'_1] at hx
    rcases hx with (hx | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · have := hd.2 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    all_goals simp; omega
/-- What the entries in done have made of the list f₀. -/
structure Inv (p : Profile) (f₀ : Live) (done : List (ℕ × ℕ)) (r : Board.Read) : Prop where
  alike : Alike f₀ r.live
  same : r.live.picks = f₀.picks ∧ r.live.opened = f₀.opened ∧ r.live.answered = f₀.answered ∧ r.live.last = f₀.last
  counts : r.live.numbers.length = f₀.numbers.length + done.countP (·.1 = 2) ∧ r.live.checks.length = f₀.checks.length + done.countP (·.1 = 3)
  numbers : ∀ x ∈ r.live.numbers, x < P
  seeds : if ∃ e ∈ done, e.1 = 0 then r.live.seeds.length = 32 * keepers p else r.live.seeds = f₀.seeds
  pass : r.live.pass ≠ none → f₀.pass ≠ none ∨ ∃ e ∈ done, e.1 = 4
  response : (∃ e ∈ done, e.1 = 5) → ∃ z : ℕ → Fq, r.live.response = residues 1280 z
  sizes : r.place ≤ 4000 * done.length ∧ r.out.length ≤ 400 * done.length ∧ r.tested ≤ done.length
attribute [local irreducible] residues in
theorem Inv.step {g : Record} (hp : Row g.profile) (rid : f₀.coin.rid.length = 64) {done r m kind i last r'} (h : Inv g.profile f₀ done r)
    (k : kind ∈ [0, 2, 3, 4, 5]) (e : b.readEntry g m r kind i last = .ok r') : Inv g.profile f₀ (done ++ [(kind, i)]) r' := by
  have z := OutsideTables.Proof.sizes hp
  have l := (lens_le g hp kind).2.2
  obtain ⟨a, s, c, n, sd, ps, rs, s1, s2, s3⟩ := h
  have en : ∀ kind i told, (entry kind r.live.coin i told).length = 12 + told.length := fun _ _ _ => by simp [entry, Item.short, a.2.1, rid]; omega
  rw [readEntry_eq] at e
  split at e
  · cases e
  rename_i t _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  have ex (n : ℕ) : (∃ e ∈ done ++ [(kind, i)], e.1 = n) ↔ (∃ e ∈ done, e.1 = n) ∨ kind = n := by simp [or_and_right, exists_or]
  rcases k with rfl | rfl | rfl | rfl | rfl <;> simp only [noted, Nat.reduceEqDiff, if_false, if_true, Except.ok.injEq] at e
  case inr.inr.inr.inl =>
    split at e <;> cases e
    have := showBytes_length (p := g.profile) 0 (‹ℕ × Vals›).2
    split
    · exact ⟨a, s, by simpa using c, n, by simpa only [ex, Nat.reduceEqDiff, or_false] using sd, fun _ => .inr (by simp),
        by simpa only [ex, Nat.reduceEqDiff, or_false] using rs, by simp; omega⟩
    · exact ⟨a, s, by simpa using c, n, by simpa only [ex, Nat.reduceEqDiff, or_false] using sd, fun _ => .inr (by simp),
        by simpa only [ex, Nat.reduceEqDiff, or_false] using rs, by simp [en]; omega⟩
  all_goals subst e
  · exact ⟨a, s, by simpa using c, n, by simp [valBytes_len, valLen, Board.lens], by simpa only [ex, Nat.reduceEqDiff, or_false] using ps,
      by simpa only [ex, Nat.reduceEqDiff, or_false] using rs, by simp [en, valBytes_len, valLen, Board.lens]; omega⟩
  · exact ⟨a, s, by simp [c, add_assoc], fun x hx => (List.mem_append.1 hx).elim (n x) fun c => List.mem_singleton.1 c ▸ ZMod.val_lt _,
      by simpa only [ex, Nat.reduceEqDiff, or_false] using sd, by simpa only [ex, Nat.reduceEqDiff, or_false] using ps,
      by simpa only [ex, Nat.reduceEqDiff, or_false] using rs, by simp; omega⟩
  · exact ⟨a, s, by simp [c, add_assoc], n, by simpa only [ex, Nat.reduceEqDiff, or_false] using sd,
      by simpa only [ex, Nat.reduceEqDiff, or_false] using ps, by simpa only [ex, Nat.reduceEqDiff, or_false] using rs, by simp; omega⟩
  · exact ⟨a, s, by simpa using c, n, by simpa only [ex, Nat.reduceEqDiff, or_false] using sd,
      by simpa only [ex, Nat.reduceEqDiff, or_false] using ps, fun _ => ⟨_, rfl⟩, by simp; omega⟩
theorem Inv.ready (h₀ : FitLive p f₀) {k r} (h : Inv p f₀ (f₀.last.take k) r) (hk : k < f₀.last.length) : Ready r.live f₀.last[k].1 f₀.last[k].2 := by
  obtain ⟨-, -, -, sd, ea⟩ := last_facts h₀
  obtain ⟨a, l, z, l2, l3, l4, -⟩ := ea _ (List.getElem_mem hk)
  have o := h₀.order; have c := h.counts
  refine ⟨a, h.alike.2.2.1 ▸ l, fun e => ?_, fun e => h.same.1 ▸ l2 e, fun e => by have := l3 e; rw [h.same.1]; omega, fun e => by have := l4 e; omega, h.numbers⟩
  have s := h.seeds
  have : k = 0 := by have := congrArg List.length (z e); simp at this; omega
  subst this
  rw [if_neg (by simp)] at s
  exact s.trans (sd.2 ⟨_, List.getElem_mem hk, e⟩)
/-- The list after all its answers. -/
structure After (p : Profile) (f : Live) : Prop where
  order : f.answered ≤ f.opened ∧ f.opened ≤ f.picks.length ∧ f.picks.length ≤ f.positions.length ∧ f.numbers.length = f.picks.length ∧
    f.checks.length = f.opened
  numbers : ∀ x ∈ f.numbers, x < P
  seeds : f.seeds.length = 32 * keepers p
  pass : f.pass ≠ none → 0 < f.answered
  last : ∀ e ∈ f.last, e.2 < 16
  response : (5, f.answered - 1) ∈ f.last → ∃ z : ℕ → Fq, f.response = residues 1280 z
theorem Inv.after (h₀ : FitLive p f₀) {r} (h : Inv p f₀ f₀.last r) : After p r.live := by
  obtain ⟨-, c2, c3, sd, ea⟩ := last_facts h₀
  obtain ⟨s1, s2, s3, s4⟩ := h.same
  have o := h₀.order; have c := h.counts; have k := h₀.first; have s := h.seeds
  refine ⟨by rw [s1, s2, s3, h.alike.2.2.1]; omega, h.numbers, ?_, fun e => ?_, fun e he => by have := (ea e (s4 ▸ he)).2.1; omega,
    fun e => h.response ⟨_, s4 ▸ e, rfl⟩⟩
  · split at s
    · exact s
    · rw [if_neg (mt sd.1 ‹_›)] at k; exact s ▸ k.1
  · rw [s3]
    rcases h.pass e with e | ⟨x, hx, e⟩
    · by_cases c : f₀.seeds = []
      · rw [if_pos c] at k; exact absurd k.2.2 e
      · rw [if_neg c] at k; obtain ⟨-, -, _, -, k⟩ := k; rw [if_neg e] at k; exact k.1
    · exact (ea x hx).2.2.2.2.2.2 (.inl e)

/-- One turn of read. -/
def turn (g : Record) (b : Board) (f : Live) (m : List Bytes) (x : Option Abort × Board.Read) (e : (ℕ × ℕ) × ℕ) : Option Abort × Board.Read :=
  if x.1 ≠ none then x else match b.readEntry g m x.2 e.1.1 e.1.2 (e.2 + 1 = f.last.length) with
    | .ok r => (none, r)
    | .error why => (some why, x.2)
theorem read_spec (W : Words64) (h : Core c b) (o : Out c.record.profile b f₀) (h₀ : FitLive c.record.profile f₀) {x} (e : IsLive c.record.profile x f₀)
    (lc : b.counts.tested < 2 ^ 62 + 2 ^ 40) (m : Messages) : let R := b.read c.record f₀ (owned m.val)
    Coordinator.read c x m ⦃ y c' x' => Goes c c' (plus b R.2.tested) ∧ IsLive c.record.profile x' R.2.live ∧ R.2.tested ≤ 34 ∧ Alike f₀ R.2.live ∧
      match R.1 with
      | some why => y = .Err why
      | none => ∃ out, y = .Ok out ∧ bytes out.val = R.2.out ∧ R.2.out.length < 2 ^ 20 ∧ After c.record.profile R.2.live ⦄ := by
  have row := h.row
  have g0 : Goes c c (plus b 0) := ⟨h, Same.refl c⟩
  have al : Alike f₀ f₀ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have l34 := (last_facts h₀).1
  have ord := h₀.order
  have ll : x.last.val.length = f₀.last.length := by rw [← e.asked.2, List.length_map]
  intro R
  unfold Coordinator.read
  dsimp only
  split
  · have : R = (some .Order, ⟨0, f₀, [], 0⟩) := if_pos (by simp only [owned, List.length_map]; scalar_tac)
    rw [this]
    exact (spec_ok _).2 ⟨g0, e, by simp, al, rfl⟩
  have eR : R = f₀.last.zipIdx.foldl (turn c.record b f₀ (owned m.val)) (none, ⟨0, f₀, [], 0⟩) := if_neg (by simp only [owned, List.length_map]; scalar_tac)
  refine spec_bind (Pₘ := fun y : Coordinator × coordinator.Run × core.result.Result Usize Abort × alloc.vec.Vec U8 =>
    Goes c y.1 (plus b R.2.tested) ∧ IsLive c.record.profile y.2.1 R.2.live ∧ ∃ j ≤ f₀.last.length, Inv c.record.profile f₀ (f₀.last.take j) R.2 ∧
      match R.1 with
      | some why => y.2.2.1 = .Err why
      | none => j = f₀.last.length ∧ (∃ a, y.2.2.1 = .Ok a) ∧ bytes y.2.2.2.val = R.2.out) ?_ ?_
  · unfold Coordinator.read_loop
    refine index_loop _ (fun k (y : Coordinator × coordinator.Run × core.result.Result Usize Abort × alloc.vec.Vec U8) =>
      ∀ s, s = (f₀.last.zipIdx.take k).foldl (turn c.record b f₀ (owned m.val)) (none, ⟨0, f₀, [], 0⟩) →
      Goes c y.1 (plus b s.2.tested) ∧ IsLive c.record.profile y.2.1 s.2.live ∧ ∃ j ≤ k, Inv c.record.profile f₀ (f₀.last.take j) s.2 ∧
      match s.1 with
      | some why => y.2.2.1 = .Err why
      | none => j = k ∧ (∃ a : Usize, y.2.2.1 = .Ok a ∧ a.val = s.2.place) ∧ bytes y.2.2.2.val = s.2.out) _ _ _ _ (by simp) ?_ ?_ ?_
    · rintro _ rfl
      exact ⟨g0, e, 0, le_rfl, ⟨al, ⟨rfl, rfl, rfl, rfl⟩, by simp, h₀.numbers, by simp, fun a => .inl a, by simp, by simp⟩, rfl, ⟨_, rfl, rfl⟩, rfl⟩
    · rintro k it it' ⟨d, y, a, out⟩ hk ei I
      have hk : k.val < f₀.last.length := by simpa [ll] using hk
      obtain ⟨⟨g, sm⟩, lv, j, hj, inv, I⟩ := I _ rfl
      simp only [Coordinator.read_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
      simp only [List.take_succ_eq_append_getElem (show k.val < f₀.last.zipIdx.length by simpa using hk), List.foldl_append, List.getElem_zipIdx, zero_add,
        List.foldl_cons, List.foldl_nil]
      generalize (f₀.last.zipIdx.take k.val).foldl (turn c.record b f₀ (owned m.val)) (none, ⟨0, f₀, [], 0⟩) = s at g lv inv I ⊢
      obtain ⟨_ | why, r⟩ := s
      swap
      · obtain rfl : a = _ := I
        simp only [Coordinator.sum, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, spec_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        refine ⟨_, rfl, ?_⟩
        rintro _ rfl
        exact ⟨⟨g, sm⟩, lv, j, by omega, inv, rfl⟩
      obtain ⟨rfl, ⟨a', (rfl : a = _), ea⟩, eo⟩ := I
      have sz := inv.sizes; have cn := inv.counts
      have c2 := List.countP_le_length (p := fun e : ℕ × ℕ => decide (e.1 = 2)) (l := f₀.last.take k.val)
      have c3 := List.countP_le_length (p := fun e : ℕ × ℕ => decide (e.1 = 3)) (l := f₀.last.take k.val)
      simp only [List.length_take] at sz c2 c3
      dsimp only at sz cn ea eo g lv
      have rd := inv.ready h₀ hk
      have e1 := sm.1
      dsimp only at e1
      refine spec_bind (sum_spec W g (e1 ▸ o.alike inv.alike) (e1 ▸ lv) a' k (by rw [inv.same.2.2.2]; exact List.getElem?_eq_getElem hk) rd m out ea eo
        (by omega) (by omega) (by omega)) fun ⟨y', d', x', out'⟩ q => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rintro _ rfl
      rw [e1, inv.same.2.2.2] at q
      have st := fun r' => Inv.step (b := b) (m := owned m.val) (i := f₀.last[k.val].2) (last := k.val + 1 = f₀.last.length) (r' := r') row
        (o.coin_rid h.named) inv rd.1
      simp only [turn, ne_eq, not_true, if_false]
      revert q st
      rcases b.readEntry c.record (owned m.val) r f₀.last[k.val].1 f₀.last[k.val].2 (k.val + 1 = f₀.last.length) with why | r'
      · rintro ⟨(rfl : y' = _), (rfl : d' = _), (rfl : x' = _)⟩ -
        exact ⟨⟨g, sm⟩, lv, _, by omega, inv, rfl⟩
      · rintro ⟨t, (rfl : y' = _), et, g', lv', eo'⟩ st
        exact ⟨⟨g'.1, sm.trans g'.2⟩, lv', k.val + 1, le_rfl, by rw [List.take_succ_eq_append_getElem hk]; exact st _ rfl, rfl, ⟨t, rfl, et⟩, eo'⟩
    · rintro it it' ⟨d, y, a, out⟩ ei I
      simp only [Coordinator.read_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
      obtain ⟨g, lv, j, hj, inv, I⟩ := I R (by rw [eR, List.take_of_length_le (by simp [ll])])
      refine ⟨_, rfl, g, lv, j, by simpa [ll] using hj, inv, ?_⟩
      revert I
      cases R.1
      · exact fun ⟨a, ⟨t, b, _⟩, c⟩ => ⟨by simpa [ll] using a, ⟨t, b⟩, c⟩
      · exact id
  rintro ⟨d, y, a, out⟩ ⟨g, lv, j, hj, inv, I⟩
  have sz := inv.sizes
  simp only [List.length_take] at sz
  revert I
  cases R.1
  · rintro ⟨rfl, ⟨t, (rfl : a = _)⟩, eo⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨g, lv, by omega, inv.alike, out, rfl, eo, by omega, Inv.after h₀ (by simpa using inv)⟩
  · rintro (rfl : a = _)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨g, lv, by omega, inv.alike, rfl⟩

end Refine.OutsideTables.Desk.Proof
