import Refine.OutsideTables.Proof.Coordinator.Verdict
import Refine.SeedEngine.Proof.Relay.Codes
/-! # The answers of a round -/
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

/-- What one answer adds under an entry. -/
def termOf (kind : ℕ) (l : Lens) (i n : ℕ) (last : Prop) (a : Bytes) : Option (Vals × (ℕ → Fq)) :=
  if i + n ≤ a.length ∧ (last → a.length = i + n) then
    if kind = 5 then (unpackQ 1280 (piece a i n)).map fun y => (0, cast y) else (readVals l (piece a i n)).map (·, 0)
  else none
theorem places0 : Array.index_usize frazil.profile.PLACES 0#usize ⦃ r => r.val = 1280 ⦄ := Frazil.Proof.places_spec 0#usize (by simp)
theorem add_response_spec (W : Words64) (a : Slice U8) (z : Slice U32) {w : ℕ → Fq} (hz : Holds 1280 z.val w) :
    coordinator.add_response a z ⦃ r z' => match unpackQ 1280 (bytes a.val) with
      | some y => r = .Ok () ∧ Holds 1280 z'.val (w + cast y)
      | none => r = .Err .Malformed ⦄ := by
  unfold coordinator.add_response coordinator.add_response_loop
  step with places0 as ⟨n, hn⟩
  step with take_residues_spec W a n (by omega) as ⟨r, hr⟩
  rw [hn] at hr
  rcases e : unpackQ 1280 (bytes a.val) with _ | y <;> rw [e] at hr <;> rcases r with v | x <;> simp only [orElse, Matches] at hr <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  · exact (spec_ok _).2 (hr ▸ rfl)
  obtain ⟨-, ly, lt, -⟩ := Batch.Proof.Codes.unpackQ_some e
  have hv := holdsQ.1 (holds_cast hr ly lt)
  have lz := Holds.length hz
  refine spec_bind (write_loop (ρ := IsQ) (n := 1280) (·.val) (fun _ _ => True) 0 w (w + cast y) _ (fun s : Slice U32 => Holds 1280 s.val (w + cast y)) z.len z
    (by simp [lz]) (holdsQ.1 hz) trivial ?_ ?_) fun s hs => (spec_ok _).2 ⟨rfl, hs⟩
  · intro i it it' s hi _ ei _ ls q
    simp only [zero_add] at hi q ⊢
    have := hv.1
    simp only [coordinator.add_response_loop.body, ei, bind_tc_ok]
    step as ⟨s0, h0⟩
    step as ⟨s1, h1⟩
    have q1 := hv.2 i.val (by omega)
    step with Mldsa.add_spec s0 s1 (h0 ▸ q.1) (h1 ▸ q1.1) as ⟨s2, h2, h3⟩
    step as ⟨t, ht⟩
    exact ⟨_, s2, rfl, by simp [ht], ⟨h2, by rw [Pi.add_apply, ← q.2, ← q1.2, ← h0, ← h1]; exact h3⟩⟩
  · intro it it' s ei _ hs
    simp only [coordinator.add_response_loop.body, ei, bind_tc_ok]
    exact ⟨_, rfl, holdsQ.2 (patch_all (by simpa [lz] using hs))⟩
theorem add_part_spec (W : Words64) (a : Slice U8) (kind : U8) (i n : Usize) (last : Bool) (sum : Both) (z : Slice U32) {l v} {w : ℕ → Fq}
    (hs : Has l sum v) (hz : Holds 1280 z.val w) (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32) (hi : i.val + n.val < 2 ^ 60) :
    coordinator.add_part (.Ok ()) a (kind, i, n, last) sum z ⦃ r s' z' => match termOf kind.val l i.val n.val (last = true) (bytes a.val) with
      | some t => r = .Ok () ∧ Has l s' (v + t.1) ∧ Holds 1280 z'.val (w + t.2)
      | none => r = .Err .Malformed ⦄ := by
  have := umax W
  have go : i.val + n.val ≤ a.val.length → (last = true → a.val.length = i.val + n.val) → (if kind = view.RESPOND then do
        let j ← i + n
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) a ⟨i, j⟩
        let (r, z1) ← coordinator.add_response s z
        ok (r, sum, z1)
      else do
        let j ← i + n
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) a ⟨i, j⟩
        let (r, sum1) ← coordinator.add_values s sum
        ok (r, sum1, z)) ⦃ r s' z' => match termOf kind.val l i.val n.val (last = true) (bytes a.val) with
      | some t => r = .Ok () ∧ Has l s' (v + t.1) ∧ Holds 1280 z'.val (w + t.2)
      | none => r = .Err .Malformed ⦄ := fun c1 c2 => by
    have c : i.val + n.val ≤ (bytes a.val).length ∧ (last = true → (bytes a.val).length = i.val + n.val) := by rw [bytes_length]; exact ⟨c1, c2⟩
    have five : kind = view.RESPOND ↔ kind.val = 5 := by simp [view.RESPOND, UScalar.eq_equiv]
    simp only [termOf, if_pos c, five]
    by_cases k : kind.val = 5 <;> simp only [k, if_true, if_false]
    all_goals
      step as ⟨j, hj⟩
      step as ⟨s, es, _⟩
      have es : bytes s.val = piece (bytes a.val) i.val n.val := by
        rw [es, List.slice, piece, bytes_take, bytes_drop, hj, Nat.add_sub_cancel_left]
      rw [← es]
    · refine spec_bind (add_response_spec W s z hz) fun ⟨r, z1⟩ h => (spec_ok _).2 ?_
      revert h
      cases unpackQ 1280 (bytes s.val) <;> simp [hs]
    · obtain ⟨lp, lk⟩ := Has.lens hs
      unfold coordinator.add_values
      simp only [bind_assoc_eq]
      refine spec_bind (take_spec W h₁ h₂ s _ (by have := isLens_make sum.p.len sum.k.len; simpa [lp, lk] using this)) fun r hr => ?_
      rcases e : readVals l (bytes s.val) with _ | y <;> rw [e] at hr <;> rcases r with u | x <;> simp only [orElse, Matches] at hr <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_assoc_eq]
      · exact (spec_ok _).2 (by simp [hr])
      · step with add_one hs hr le_rfl le_rfl as ⟨s1, h1⟩
        exact ⟨Has.congr h1 (fun i hi => by simp [upTo, hi]) fun i hi => by simp [upTo, hi], by simpa using hz⟩
  unfold coordinator.add_part
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨j, hj⟩
  split
  · rw [termOf, if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  have c1 : i.val + n.val ≤ a.val.length := by scalar_tac
  split
  · step as ⟨j', hj'⟩
    split
    · rw [termOf, if_neg (by simp only [bytes_length, not_and, Classical.not_imp]; exact fun _ => ⟨‹_›, by scalar_tac⟩)]; exact (spec_ok _).2 rfl
    · exact go c1 fun _ => by scalar_tac
  · exact go c1 fun h => absurd h ‹_›
theorem total_push {α R : Type} [AddCommMonoid R] (f : α → Option R) (l : List α) (a : α) :
    total (l ++ [a]) f = (total l f).bind fun x => (f a).map (x + ·) := by
  rcases e : total l f with _ | x
  · obtain ⟨y, hy, e⟩ := total_none.1 e; exact total_none.2 ⟨y, List.mem_append_left _ hy, e⟩
  rcases e' : f a with _ | y
  · exact total_none.2 ⟨a, by simp, e'⟩
  · obtain ⟨h, rfl⟩ := total_some.1 e
    exact total_some.2 ⟨fun t ht => (List.mem_append.1 ht).elim (h t) fun c => by simp [List.mem_singleton.1 c, e'], by simp [e']⟩
theorem sum_loop_spec (W : Words64) (m : Messages) (kind : U8) (i n : Usize) (last : Bool) (sum : Both) (z : alloc.vec.Vec U32) {l v}
    (hs : Has l sum v) (hz : Holds 1280 z.val (0 : ℕ → Fq)) (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32) (hi : i.val + n.val < 2 ^ 60) :
    Coordinator.sum_loop ⟨0#usize, m.len⟩ m i kind last sum z (.Ok ()) n ⦃ s' z' r =>
      match total (owned m.val) (termOf kind.val l i.val n.val (last = true)) with
      | some t => r = .Ok () ∧ Has l s' (v + t.1) ∧ Holds 1280 z'.val t.2
      | none => r = .Err .Malformed ⦄ := by
  unfold Coordinator.sum_loop
  refine index_loop _ (fun j (x : Both × alloc.vec.Vec U32 × core.result.Result Unit Abort) =>
    match total ((owned m.val).take j) (termOf kind.val l i.val n.val (last = true)) with
    | some t => x.2.2 = .Ok () ∧ Has l x.1 (v + t.1) ∧ Holds 1280 x.2.1.val t.2
    | none => x.2.2 = .Err .Malformed) _ _ _ _ (by simp) ⟨rfl, by simpa using hs, hz⟩ ?_ ?_
  · rintro j it it' ⟨s, y, r⟩ hj e h
    have hj : j.val < (owned m.val).length := by simpa [owned] using hj
    simp only [Coordinator.sum_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step with lend as ⟨y', back, hy, hb⟩
    have ea : (owned m.val)[j.val] = bytes a.deref.val := by simp [owned, ha]
    rw [List.take_succ_eq_append_getElem hj, total_push, ea]
    revert h
    rcases total ((owned m.val).take j.val) (termOf kind.val l i.val n.val (last = true)) with _ | t
    · rintro (rfl : r = _)
      simp [coordinator.add_part, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · rintro ⟨(rfl : r = _), h1, h2⟩
      refine spec_bind (add_part_spec W a.deref kind i n last s y' h1 (hy ▸ h2) h₁ h₂ hi) fun ⟨r, s', z'⟩ k => (spec_ok _).2 ⟨_, rfl, ?_⟩
      revert k
      rcases termOf kind.val l i.val n.val (last = true) (bytes a.deref.val) with _ | u <;> simp [hb, add_assoc]
  · rintro it it' ⟨s, y, r⟩ e h
    simp only [Coordinator.sum_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at h⟩

/-- What follows from the sums under an entry. -/
def noted (g : Record) (b : Board) (r : Board.Read) (kind i : ℕ) (sum : Vals) (z : ℕ → Fq) : Except Abort Board.Read := let f := r.live
  if kind = 5 then .ok { r with live := { f with response := residues 1280 z } } else match kind with
    | 0 => .ok { r with live := { f with seeds := valBytes (Board.lens g 0) sum }, out := r.out ++ entry 1 f.coin 0 (valBytes (Board.lens g 0) sum) }
    | 2 => .ok { r with live := { f with numbers := f.numbers ++ [(sum.1 0).val] } }
    | 3 => .ok { r with live := { f with checks := f.checks ++ [sum] } }
    | _ => match b.verdict g ((f.positions[i]?.map (·.1)).getD f.coin) sum with
      | .ok v => .ok (if v.1 = 1 then { r with live := { f with pass := some v.2 }, tested := r.tested + 1 }
        else { r with out := r.out ++ entry 6 f.coin i (showBytes g.profile 0 v.2), tested := r.tested + 1 })
      | .error e => .error e
theorem noted_place {g r kind i sum z r'} (e : noted g b r kind i sum z = .ok r') : r'.place = r.place := by
  unfold noted at e
  dsimp only at e
  split at e
  · cases e; rfl
  split at e <;> try (cases e; rfl)
  split at e <;> cases e
  split <;> rfl
theorem total_hom {α β R S : Type} [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S) (l : List α) (h : α → β) (f : β → Option R) (k : α → Option S)
    (e : ∀ a ∈ l, k a = (f (h a)).map φ) : total l k = (total (l.map h) f).map φ := by
  rcases c : total (l.map h) f with _ | y
  · obtain ⟨_, hy, c⟩ := total_none.1 c
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact total_none.2 ⟨a, ha, by rw [e a ha, c]; rfl⟩
  · obtain ⟨u, hu, rfl⟩ := total_terms c
    rw [total_of (g := fun a => φ (u (h a))) fun a ha => by rw [e a ha, hu _ (List.mem_map_of_mem ha)]; rfl, Option.map_some, map_list_sum]
    simp [Function.comp_def]
theorem readEntry_eq (g : Record) (b : Board) (m : List Bytes) (r : Board.Read) (kind i : ℕ) (last : Prop) : b.readEntry g m r kind i last =
    match total m (termOf kind (Board.lens g kind) r.place (Board.answerLen g kind) last) with
    | none => .error .Malformed
    | some t => noted g b { r with place := r.place + Board.answerLen g kind } kind i (b.own g r.live kind i + t.1) t.2 := by
  unfold Board.readEntry
  by_cases c : ∀ a ∈ m, r.place + Board.answerLen g kind ≤ a.length ∧ (last → a.length = r.place + Board.answerLen g kind)
  swap
  · obtain ⟨a, c⟩ := not_forall.1 c
    obtain ⟨ha, c'⟩ := Classical.not_imp.1 c
    rw [total_none.2 ⟨a, ha, if_neg c'⟩]
    simp only [need]
    rw [if_neg fun k => c' (k a ha)]; rfl
  simp only [need]
  rw [if_pos c]
  by_cases k : kind = 5
  · rw [total_hom (AddMonoidHom.inr Vals (ℕ → Fq)) m (piece · r.place (Board.answerLen g kind)) (fun a => (unpackQ 1280 a).map (cast (m := q)))
      _ fun a ha => by rw [termOf, if_pos (c a ha), if_pos k, Option.map_map]; rfl]
    simp only [k, noted, if_true]
    cases total (m.map _) (fun a => (unpackQ 1280 a).map (cast (m := q))) <;> rfl
  · rw [total_hom (AddMonoidHom.inl Vals (ℕ → Fq)) m (piece · r.place (Board.answerLen g kind)) (readVals (Board.lens g kind))
      _ fun a ha => by rw [termOf, if_pos (c a ha), if_neg k]; rfl]
    simp only [k, noted, if_false]
    cases total (m.map _) (readVals (Board.lens g kind))
    · rfl
    · simp only [Option.map_some, AddMonoidHom.inl_apply]
      split <;> try rfl
      all_goals
        show (Board.verdict _ _ _ _ >>= _) = _
        split <;> first | rfl | contradiction | skip
        cases Board.verdict _ _ _ _ <;> rfl

/-- The board after t verdicts. -/
def plus (b : Board) (t : ℕ) : Board := { b with counts := { b.counts with tested := b.counts.tested + t } }
theorem note_spec (W : Words64) {r : Board.Read} (h : Core c (plus b r.tested)) {x} (o : Out c.record.profile b r.live) (e : IsLive c.record.profile x r.live)
    (kind : U8) (i : Usize) (rd : Ready r.live kind.val i.val) (sum : Both) (z : alloc.vec.Vec U32) (out : alloc.vec.Vec U8) {v} {w : ℕ → Fq}
    (hs : Has (Board.lens c.record kind.val) sum v) (hz : Holds 1280 z.val w) (ho : bytes out.val = r.out) (lo : r.out.length < 2 ^ 40)
    (lc : b.counts.tested + r.tested < 2 ^ 63) (ln : r.live.numbers.length < 2 ^ 40 ∧ r.live.checks.length < 2 ^ 40) :
    Coordinator.note c x (kind, i) (sum, z) out ⦃ y c' x' out' => match noted c.record b r kind.val i.val v w with
      | .ok r' => y = .Ok () ∧ Goes c c' (plus b r'.tested) ∧ IsLive c.record.profile x' r'.live ∧ bytes out'.val = r'.out
      | .error why => y = .Err why ∧ c' = c ∧ x' = x ⦄ := by
  have := umax W
  have row := h.row
  have zz := sizes row
  have lo : out.val.length < 2 ^ 40 := by rwa [← bytes_length, ho]
  obtain ⟨k, lt, r0, -⟩ := rd
  have same : Goes c c (plus b r.tested) := ⟨h, Same.refl c⟩
  unfold Coordinator.note
  simp only [uncurry_apply_pair]
  split
  · have es : x.seeds.val = [] := by have := e.told.2.1; rw [r0 rfl] at this; simpa [bytes] using this
    have hs : Has (0, keepers c.record.profile) sum v := hs
    step with put_spec W (by simp) (by dsimp only; omega) x.seeds hs (by simp [es]) as ⟨u, hu⟩
    have lu : u.val.length = 32 * keepers c.record.profile := by rw [← bytes_length, hu, es]; simp [valBytes_len, valLen]
    step with entry_spec W _ _ _ u.deref out (by omega) (by simp; omega) as ⟨o', ho'⟩
    simp only [es, bytes_nil, List.nil_append] at hu
    exact ⟨same, { e with told := ⟨e.told.1, hu, e.told.2.2⟩ }, by rw [ho', ho, deref_val, hu, e.names.2.1]; simp [view.SEEDS, Board.lens]⟩
  · have hs : Has (1, 0) sum v := hs
    have := (Has.lens hs).1
    have : x.numbers.val.length < 2 ^ 40 := by rw [← nats_length, e.sums.1]; exact ln.1
    step as ⟨d, hd⟩
    step as ⟨u, hu⟩
    have ed : d.val = (v.1 0).val := by have := congrArg (·[0]?) hs.1; simpa [nats, residues, hd, ‹sum.p.val.length = _›] using this
    exact ⟨same, { e with sums := ⟨by simp [hu, e.sums.1, nats, ed, ← e.sums.1], e.sums.2⟩ }, ho⟩
  · have : x.checks.val.length < 2 ^ 40 := e.sums.2.1.length_eq ▸ ln.2
    step as ⟨u, hu⟩
    exact ⟨same, { e with sums := ⟨e.sums.1, hu ▸ forall₂_push e.sums.2.1 hs, e.sums.2.2⟩ }, ho⟩
  · obtain ⟨u, _, ev, eu, -⟩ := Paired.at e.names.2.2 lt
    have lv := Paired.length e.names.2.2
    unfold Coordinator.judge
    step as ⟨a, ha⟩
    step as ⟨n, hn⟩
    obtain rfl : n = u := by simp [hn, ha, ev]
    have vd := verdict_spec W h n (eu ▸ o.lies row (mem_items (List.getElem_mem lt)).1) (eu ▸ (o.kinds.2 _ (List.getElem_mem lt)).1) sum hs
    show _ ⦃ y c' x' out' => match noted c.record b r 4 i.val v w with | .ok r' => _ | .error why => _ ⦄
    simp only [noted, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, ← eu, Nat.reduceEqDiff, if_false]
    refine spec_bind vd fun ⟨y, s1⟩ k => ?_
    change (match b.verdict c.record (item n) v with | .ok y => _ | .error e => _) at k
    revert k
    rcases b.verdict c.record (item n) v with why | ⟨t, κ⟩
    · rintro (rfl : y = _)
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    rintro ⟨j, (rfl : y = _), (rfl : _ = t), j2, hκ⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    have ⟨p1, p2, p3⟩ := h.plain
    have et : c.counts.tested.val = b.counts.tested + r.tested := (congrArg Tally.tested p2).symm
    step as ⟨n1, h1⟩
    have more : Goes c { c with counts := { c.counts with tested := n1 } } (plus b (r.tested + 1)) :=
      ⟨⟨h.fixed, ⟨p1, by simp only [plus, tally, Tally.mk.injEq] at p2 ⊢; exact ⟨p2.1, p2.2.1, by omega, p2.2.2.2⟩, p3⟩, h.pools, h.batches, h.run⟩, Same.refl c⟩
    split
    · rename_i j1
      simp only [show j.val = 1 from congrArg UScalar.val j1, if_true]
      exact (spec_ok _).2 ⟨rfl, more, { e with sums := ⟨e.sums.1, e.sums.2.1, .some hκ, e.sums.2.2.2⟩ }, ho⟩
    · rename_i j1
      simp only [show ¬ j.val = 1 from fun c => j1 (UScalar.eq_of_val_eq c), if_false]
      step with showing_spec W row 0#usize s1 (by simp) hκ as ⟨s, hs'⟩
      have : s.val.length = 1 + 32 * keepers c.record.profile := by rw [← bytes_length, hs', showBytes_length]
      step with entry_spec W _ _ _ s.deref out (by omega) (by simp; omega) as ⟨o', ho'⟩
      exact ⟨more, e, by rw [ho', ho, deref_val, hs', e.names.2.1]; simp [view.SHOW]⟩
  · rename_i n0 n2 n3 n4
    have five : kind.val = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at k
      rcases k with k | k | k | k | k
      exacts [absurd (UScalar.eq_of_val_eq k) n0, absurd (UScalar.eq_of_val_eq k) n2, absurd (UScalar.eq_of_val_eq k) n3,
        absurd (UScalar.eq_of_val_eq k) n4, k]
    simp only [noted, five, if_true]
    exact (spec_ok _).2 ⟨rfl, same, ⟨e.names, e.told, e.picks, ⟨e.sums.1, e.sums.2.1, e.sums.2.2.1, by rw [Holds] at hz; dsimp only; rw [hz]⟩, e.asked⟩, ho⟩
theorem lens_le (g : Record) (hp : Row g.profile) (kind : ℕ) :
    (Board.lens g kind).1 ≤ 54 ∧ (Board.lens g kind).2 ≤ 18 ∧ Board.answerLen g kind ≤ 4000 := by
  have := sizes hp
  have : (Board.lens g kind).1 ≤ 54 ∧ (Board.lens g kind).2 ≤ 18 := by unfold Board.lens; split <;> dsimp only <;> omega
  refine ⟨this.1, this.2, ?_⟩
  unfold Board.answerLen valLen
  split <;> omega
theorem sum_spec (W : Words64) {r : Board.Read} (h : Core c (plus b r.tested)) {x} (o : Out c.record.profile b r.live) (e : IsLive c.record.profile x r.live)
    (at' k : Usize) {kind i} (ek : r.live.last[k.val]? = some (kind, i)) (rd : Ready r.live kind i) (m : Messages) (out : alloc.vec.Vec U8)
    (ha : at'.val = r.place) (ho : bytes out.val = r.out) (lo : r.out.length < 2 ^ 40 ∧ r.place < 2 ^ 40) (lc : b.counts.tested + r.tested < 2 ^ 63)
    (ln : r.live.numbers.length < 2 ^ 40 ∧ r.live.checks.length < 2 ^ 40) :
    Coordinator.sum c (.Ok at') x k m out ⦃ y c' x' out' => match b.readEntry c.record (owned m.val) r kind i (k.val + 1 = r.live.last.length) with
      | .ok r' => ∃ j : Usize, y = .Ok j ∧ j.val = r'.place ∧ Goes c c' (plus b r'.tested) ∧ IsLive c.record.profile x' r'.live ∧ bytes out'.val = r'.out
      | .error why => y = .Err why ∧ c' = c ∧ x' = x ⦄ := by
  have := umax W
  have row := h.row
  obtain ⟨lt, ek'⟩ := List.getElem?_eq_some_iff.1 ek
  have ll : x.last.val.length = r.live.last.length := by rw [← e.asked.2, List.length_map]
  have := x.last.property
  obtain ⟨l1, l2, l3⟩ := lens_le c.record row kind
  unfold Coordinator.sum
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨pr, hp⟩
  obtain ⟨kd, ix⟩ := pr
  obtain ⟨rfl, rfl⟩ : kd.val = kind ∧ ix.val = i := by
    have := congrArg (·[k.val]?) e.asked.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.val < x.last.val.length by omega), ← hp, ek, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at this
    exact this
  step as ⟨k1, hk1⟩
  step with own_spec W h (o.counts _ (by simpa using o.frame.plain.2.2.1)) e kd ix rd as ⟨s, hs⟩
  step with places0 as ⟨n, hn⟩
  step as ⟨z, hz⟩
  obtain ⟨lp, lk⟩ := Has.lens hs
  refine spec_bind (Pₘ := fun n : Usize => n.val = Board.answerLen c.record kd.val) ?_ fun len hl => ?_
  · have five : kd = view.RESPOND ↔ kd.val = 5 := by simp [view.RESPOND, UScalar.eq_equiv]
    unfold Board.answerLen
    split <;> rename_i k <;> rw [five] at k <;> simp only [k, if_true, if_false]
    · step with places0 as ⟨n', hn'⟩
      exact spec_mono (Frazil.Desk.Proof.wide_bytes_spec n' 23#usize (by simp [hn']; omega)) fun _ h => by simp [h, hn']
    · exact bytes_spec W (by omega) (by omega) _ (by have := isLens_make s.p.len s.k.len; simpa [lp, lk] using this)
  have z0 : Holds 1280 z.val (0 : ℕ → Fq) := holdsQ.2 (by rw [hz, hn]; exact Each.replicate _ fun _ => ⟨by decide, rfl⟩)
  have last : (decide (k1 = x.last.len) = true) = (k.val + 1 = r.live.last.length) := by simp [UScalar.eq_equiv, hk1, ll]
  refine spec_bind (sum_loop_spec W m kd at' len _ s z hs z0 (by omega) (by omega) (by omega)) fun ⟨s1, z1, y⟩ q => ?_
  simp only [readEntry_eq]
  rw [last, ha, hl] at q
  revert q
  rcases total (owned m.val) (termOf kd.val _ r.place _ _) with _ | t
  · rintro (rfl : y = _)
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rintro ⟨(rfl : y = _), h1, h2⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (note_spec W (r := { r with place := r.place + Board.answerLen c.record kd.val }) h o e kd ix rd s1 z1 out h1 h2 ho lo.1 lc ln)
    fun ⟨y, c', x', out'⟩ q => ?_
  have pl : ∀ r', noted c.record b { r with place := r.place + Board.answerLen c.record kd.val } kd.val ix.val (b.own c.record r.live kd.val ix.val + t.1) t.2 = .ok r' →
      r'.place = r.place + Board.answerLen c.record kd.val := fun r' => noted_place
  change (match noted c.record b _ kd.val ix.val (b.own c.record r.live kd.val ix.val + t.1) t.2 with | .ok r' => _ | .error why => _) at q
  revert q pl
  rcases noted c.record b _ kd.val ix.val (b.own c.record r.live kd.val ix.val + t.1) t.2 with why | r'
  · rintro - ⟨(rfl : y = _), (rfl : c' = _), (rfl : x' = _)⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · rintro pl ⟨(rfl : y = _), q⟩
    simp only [uncurry_apply_pair, bind_tc_ok]
    step as ⟨j, hj⟩
    exact ⟨j, rfl, by rw [pl _ rfl]; omega, q⟩

end Refine.OutsideTables.Desk.Proof
