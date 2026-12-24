import Refine.OutsideTables.Proof.Coordinator.After
import Refine.Frazil.Proof.View
/-! # The next entries of a list -/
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

variable {f : Live} {x : coordinator.Run}
theorem asked_two (h : IsLive p x f) : ∃ a d, x.asked.val = [a, d] ∧ a.val = f.opened ∧ d.val = f.answered := by
  obtain ⟨a, d, e⟩ := List.length_eq_two.1 (show x.asked.val.length = 2 from x.asked.property)
  have := h.asked.1
  simp only [e, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
  exact ⟨a, d, e, this⟩
def opens (n : ℕ) (f : Live) : Live := { f with last := f.last ++ (List.range' f.opened n).map (3, ·), opened := f.opened + n }
theorem open_spec' (W : Words64) (h : IsLive p x f) (n : Usize) (hn : f.opened + n.val < 2 ^ 32) (hl : f.last.length < 2 ^ 32) :
    coordinator.Run.open x n ⦃ y => IsLive p y (opens n.val f) ⦄ := by
  have := umax W
  unfold coordinator.Run.open coordinator.Run.open_loop
  refine index_loop _ (fun j y => IsLive p y (opens j f)) _ _ _ _ (by simp) (by simpa [opens] using h) ?_ ?_
  · intro j it it' y hj e hy
    obtain ⟨a, d, ea, e1, e2⟩ := asked_two hy
    have : y.last.val.length = f.last.length + j.val := by simpa [opens] using congrArg List.length hy.asked.2
    simp only [opens] at e1 e2
    simp only [coordinator.Run.open_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨v, hv⟩
    step as ⟨i1, h1⟩
    have ei : i.val = f.opened + j.val := by simp [hi, ea, e1]
    have : i1.val = f.opened + j.val := by simp [h1, ea, e1]
    step as ⟨i2, h2⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, hy.names, hy.told, hy.picks, hy.sums, by simp [hu, ea, nats, opens, h2, this, e2, add_assoc], ?_⟩
    have := hy.asked.2
    simp only [opens] at this ⊢
    simp [hv, this, List.range'_concat, ei, view.OPEN]
  · intro it it' y e hy
    simp only [coordinator.Run.open_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hy⟩
theorem ask_spec (W : Words64) (h : IsLive p x { f with last := [] }) (a : After p f) (n : f.positions.length ≤ 16) (s : Schedule) (hs : Suits s) :
    coordinator.Run.ask x s ⦃ m y => m.val = (Board.asked f s).2 ∧ IsLive p y (Board.asked f s).1 ⦄ := by
  have := umax W
  obtain ⟨o, d, ea, e1, e2⟩ := asked_two h
  dsimp only at e1 e2
  have ord := a.order
  have lp : x.picks.val.length = f.picks.length := h.picks.length_eq
  have el : x.last.val = [] := by simpa using h.asked.2
  have pass : x.pass.isSome ↔ f.pass ≠ none := by have := h.sums.2.2.1; dsimp only at this; revert this; cases x.pass <;> cases f.pass <;> simp
  unfold coordinator.Run.ask
  step as ⟨pd, hpd⟩
  have hpd : pd.val = if s.width.val = 0 then 1 else 0 := by rw [hpd]; by_cases c : s.width = 0#usize <;> simp [c, UScalar.eq_equiv] <;> scalar_tac
  step as ⟨o', ho⟩
  step as ⟨d', hd⟩
  obtain rfl : o' = o := by simp [ho, ea]
  obtain rfl : d' = d := by simp [hd, ea]
  refine spec_bind (Pₘ := fun y : Std.Array Usize 2#usize × alloc.vec.Vec (U8 × Usize) × Usize × Usize => ∃ g, IsLive p { x with asked := y.1, last := y.2.1 } g ∧
    (Board.asked f s).1 = opens y.2.2.2.val g ∧ y.2.2.1.val = (Board.asked f s).2 ∧ g.opened + y.2.2.2.val ≤ 16 ∧ g.last.length ≤ 2) ?_ ?_
  · by_cases c1 : x.pass.isSome = true
    · have z := a.pass (pass.1 c1)
      simp only [c1, if_true]
      rw [show Board.asked f s = ({ f with last := [(5, f.answered - 1)] }, 0) from if_pos (pass.1 c1)]
      step as ⟨i, hi⟩
      step as ⟨v, hv⟩
      exact ⟨{ f with last := [(5, f.answered - 1)] }, ⟨h.names, h.told, h.picks, h.sums, h.asked.1, by simp [hv, el, hi, e2, view.RESPOND]⟩,
        by simp [opens], rfl, by simp; omega, by simp⟩
    have np := mt pass.2 c1
    simp only [c1, Bool.false_eq_true, if_false]
    by_cases c2 : d' < o'
    · have lt : f.answered < f.opened := by scalar_tac
      rw [if_pos c2, show Board.asked f s = (opens ((if s.width.val = 0 then 1 else 0) * (f.picks.length - f.opened))
        { f with last := (4, f.answered) :: if s.early then [(5, f.answered)] else [], answered := f.answered + 1 }, if s.width.val = 0 then 1 else 0) from
          (if_neg np).trans (if_pos lt), ← hpd]
      step as ⟨v1, h1⟩
      refine spec_bind (Pₘ := fun v : alloc.vec.Vec (U8 × Usize) => v.val.map (fun x => (x.1.val, x.2.val)) =
        (4, f.answered) :: if s.early then [(5, f.answered)] else []) ?_ fun v hv => ?_
      · split
        · step as ⟨v, hv⟩; simp [hv, h1, el, e2, view.ANSWER, view.RESPOND]
        · simp [h1, el, e2, view.ANSWER]
      step as ⟨i, hi⟩
      have ei : i.val = f.answered := by simp [hi, ea, e2]
      step as ⟨i1, h1⟩
      step as ⟨a1, ha1⟩
      step as ⟨i2, h2⟩
      have : pd.val * i2.val ≤ i2.val := by rw [hpd]; split <;> omega
      step as ⟨op, hop⟩
      have e3 : i2.val = f.picks.length - f.opened := by simp [h2, lp, e1]
      exact ⟨{ f with last := (4, f.answered) :: if s.early then [(5, f.answered)] else [], answered := f.answered + 1 },
        ⟨h.names, h.told, h.picks, h.sums, by simp [ha1, ea, nats, e1, h1, ei], hv⟩, by rw [hop, e3], by dsimp only; omega, by dsimp only; split <;> simp⟩
    have n2 : ¬ f.answered < f.opened := by scalar_tac
    rw [if_neg c2]
    by_cases c3 : o' < x.picks.len
    · have lt : f.opened < f.picks.length := by scalar_tac
      rw [if_pos c3, show Board.asked f s = (opens (f.picks.length - f.opened) { f with last := [] }, if s.width.val = 0 then 1 else 0) from
        (if_neg np).trans ((if_neg n2).trans (if_pos lt)), ← hpd]
      step as ⟨op, hop⟩
      have e3 : op.val = f.picks.length - f.opened := by simp [hop, lp, e1]
      exact ⟨_, h, by rw [e3], by dsimp only; omega, by simp⟩
    · rw [if_neg c3, show Board.asked f s = ({ f with last := [] }, max s.width.val 1) from
        (if_neg np).trans ((if_neg n2).trans (if_neg (by scalar_tac)))]
      step as ⟨m, hm⟩
      exact ⟨_, h, by simp [opens], by simp [hm], by simp; omega, by simp⟩
  rintro ⟨a', v, m, op⟩ ⟨g, hg, e, em, l1, l2⟩
  simp only [uncurry_apply_pair]
  step with open_spec' W hg op (by dsimp only at l1; omega) (by omega) as ⟨y, hy⟩
  exact ⟨em, e ▸ hy⟩
theorem told_at (W : Words64) (h : IsLive p x f) (nb : ∀ y ∈ f.numbers, y < P) (kind : U8) (i : Usize) (h3 : kind.val = 3 → i.val < f.numbers.length)
    (h4 : kind.val = 4 → i.val < f.checks.length) (hi : i.val < 2 ^ 32) :
    coordinator.Run.told x kind i ⦃ r => bytes r.val = Board.toldFor f kind.val i.val ∧ r.val.length ≤ 100 ⦄ := by
  have := umax W
  have k3 : kind = view.OPEN ↔ kind.val = 3 := by simp [view.OPEN, UScalar.eq_equiv]
  have k4 : kind = view.ANSWER ↔ kind.val = 4 := by simp [view.ANSWER, UScalar.eq_equiv]
  unfold coordinator.Run.told Board.toldFor
  simp only [k3, k4]
  split
  · have lt := h3 ‹_›
    have ln : x.numbers.val.length = f.numbers.length := by rw [← h.sums.1, nats_length]
    step as ⟨j, hj⟩
    step as ⟨s, hs, _⟩
    have es : nats s.val = [f.numbers[i.val]!] := by
      rw [hs, List.slice, hj, Nat.add_sub_cancel_left, List.take_one_drop_eq_of_lt_length (by omega), getElem!_pos f.numbers _ lt]; simp [← h.sums.1, nats]
    have : f.numbers[i.val]! < 2 ^ 49 := by rw [getElem!_pos f.numbers _ lt]; exact (nb _ (List.getElem_mem lt)).trans (by decide)
    refine spec_mono (put_wide_spec W _ s 49#usize (by simp) (by rw [← nats_length, es]; simp) (by simp)) fun r hr => ?_
    have e : bytes r.val = pack 49 [f.numbers[i.val]!] := by
      rw [hr, es, List.map_singleton]; exact congrArg (fun y => pack 49 [y]) (Nat.mod_eq_of_lt this)
    exact ⟨e, by rw [← bytes_length, e]; simp [pack]⟩
  split
  · obtain ⟨l, k⟩ := forall₂_at h.sums.2.1 (List.getElem?_eq_getElem (h4 ‹_›))
    step as ⟨y, hy⟩
    refine spec_mono (put_spec W (by simp) (by simp) _ (hy ▸ k) (by simp)) fun r hr => ?_
    have e : bytes r.val = valBytes (4, 1) (f.checks.getD i.val 0) := by simpa [h4 ‹_›] using hr
    exact ⟨e, by rw [← bytes_length, e, valBytes_len]; decide⟩
  · simp
theorem tell_spec (W : Words64) (h : IsLive p x f) (nb : ∀ y ∈ f.numbers, y < P) (hl : f.last.length ≤ 64)
    (he : ∀ e ∈ f.last, e.2 < 2 ^ 32 ∧ (e.1 = 3 → e.2 < f.numbers.length) ∧ (e.1 = 4 → e.2 < f.checks.length)) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) :
    coordinator.Run.tell x out ⦃ r => bytes r.val = bytes out.val ++ f.last.flatMap fun e => entry e.1 f.coin e.2 (Board.toldFor f e.1 e.2) ⦄ := by
  have ll : x.last.val.length = f.last.length := by rw [← h.asked.2, List.length_map]
  unfold coordinator.Run.tell coordinator.Run.tell_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => o.val.length ≤ out.val.length + 200 * j ∧
    bytes o.val = bytes out.val ++ (f.last.take j).flatMap fun e => entry e.1 f.coin e.2 (Board.toldFor f e.1 e.2)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    have hj : j.val < f.last.length := by simpa [ll] using hj
    simp only [coordinator.Run.tell_loop.body, e, bind_tc_ok]
    step as ⟨k, i, hk⟩
    have ek : (k.val, i.val) = f.last[j.val] := by simp [← h.asked.2, ← hk]
    obtain ⟨a, b, c⟩ := he _ (List.getElem_mem hj)
    rw [← ek] at a b c
    step with told_at W h nb k i b c a as ⟨v, hv, lv⟩
    step with entry_spec W k x.coin i v.deref o (by omega) (by simp; omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, by rw [grown ho', entry_length W]; simp; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, ← List.append_assoc, ← h2, ho', ← ek, deref_val, hv, h.names.2.1]; simp
  · rintro it it' o e ⟨-, h2⟩
    simp only [coordinator.Run.tell_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at h2⟩
theorem Core.recount (h : Core c b) (n : coordinator.Counts) : Core { c with counts := n } { b with counts := tally n } :=
  ⟨h.fixed, ⟨h.plain.1, rfl, h.plain.2.2⟩, h.pools, h.batches, h.run⟩
/-- The pick at position i. -/
def pickOf (g : Record) (b : Board) (f : Live) (μ : Bytes) (i : ℕ) : Option (Option Chosen) := do
  pickAt g.group μ (bytes g.kid.val ++ f.coin.title ++ f.seeds) f.first i (← b.kept (← f.positions[i]?).1).w

variable [X : Ext]
theorem pick_spec {aes} (hX : Standard X aes) (h : Core c b) (o : Out c.record.profile b f) (e : IsLive c.record.profile x f) (μ : Digest) (masks : Usize)
    (hm : masks.val ≤ 16) (hp : f.picks.length ≤ f.positions.length) (hs : f.seeds.length < 2 ^ 30) (hl : f.last.length ≤ 32) (hc : b.counts.masked < 2 ^ 63) {picks}
    (ep : (List.range' f.picks.length (min f.positions.length (f.picks.length + masks.val) - f.picks.length)).mapM (pickOf c.record b f (bytes μ.val)) = some picks) :
    Coordinator.pick c x μ masks ⦃ good c' y => (good = true ↔ none ∉ picks) ∧
      Goes c c' { b with counts := { b.counts with masked := b.counts.masked + picks.reduceOption.length } } ∧ Ending y f ∧
      (none ∉ picks → IsLive c.record.profile y { f with picks := f.picks ++ picks.reduceOption, last := f.last ++
        (List.range' f.picks.length (min f.positions.length (f.picks.length + masks.val) - f.picks.length)).map (2, ·) }) ⦄ := by
  have W := hX.words
  have := umax W
  have row := h.row
  have sz := o.size.2
  have lp : x.picks.val.length = f.picks.length := e.picks.length_eq
  have lv := Paired.length e.names.2.2
  have ll : x.last.val.length = f.last.length := by rw [← e.asked.2, List.length_map]
  have each := Frazil.Desk.Proof.mapM_eq ep
  have lk : picks.length = min f.positions.length (f.picks.length + masks.val) - f.picks.length := by simpa using (congrArg List.length each).symm
  have ⟨p1, p2, p3⟩ := h.plain
  unfold Coordinator.pick
  step with coin_spec W c.record x.coin x.seeds.deref (by rw [deref_val, ← bytes_length, e.told.2.1]; omega) as ⟨cn, hcn⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = min f.positions.length (f.picks.length + masks.val) := by simp [h2, h1, lp, lv]
  refine spec_bind (Pₘ := fun y : Record × coordinator.Counts × alloc.vec.Vec frazil.view.Picked × alloc.vec.Vec (U8 × Usize) × Bool => y.1 = c.record ∧
    tally y.2.1 = { b.counts with masked := b.counts.masked + picks.reduceOption.length } ∧ (y.2.2.2.2 = true ↔ none ∉ picks) ∧
    List.Forall₂ (fun x y => IsChosen x y ∧ Picked x.pick y) y.2.2.1.val (f.picks ++ picks.reduceOption) ∧
    (none ∉ picks → y.2.2.2.1.val.map (fun x => (x.1.val, x.2.val)) = f.last ++ (List.range' f.picks.length picks.length).map (2, ·))) ?_ ?_
  · unfold Coordinator.pick_loop
    refine index_loop _ (fun j (y : coordinator.Counts × alloc.vec.Vec frazil.view.Picked × alloc.vec.Vec (U8 × Usize) × Bool) => ∃ k, j = f.picks.length + k ∧
      tally y.1 = { b.counts with masked := b.counts.masked + (picks.take k).reduceOption.length } ∧ (y.2.2.2 = true ↔ none ∉ picks.take k) ∧
      List.Forall₂ (fun x y => IsChosen x y ∧ Picked x.pick y) y.2.1.val (f.picks ++ (picks.take k).reduceOption) ∧ y.2.2.1.val.length ≤ 32 + k ∧
      (none ∉ picks.take k → y.2.2.1.val.map (fun x => (x.1.val, x.2.val)) = f.last ++ (List.range' f.picks.length k).map (2, ·))) _ _ _ _
      (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lp]; omega)
      ⟨0, by simp [lp], by simp [p2], by simp, by simpa using e.picks, by dsimp only; omega, by simp [e.asked.2]⟩ ?_ ?_
    · rintro j it it' ⟨n, v, l, g⟩ hj ei ⟨k, ek, t1, t2, t3, t4, t5⟩
      dsimp only at t1 t2 t3 t4 t5
      have lt : j.val < f.positions.length := by omega
      have lk' : k < picks.length := by omega
      obtain ⟨u, _, ev, eu, -⟩ := Paired.at e.names.2.2 lt
      obtain ⟨s, K, -, eK, -, -, of⟩ := attempt_at W (h.recount n) u (eu ▸ o.lies row (mem_items (List.getElem_mem lt)).1) (eu ▸ (o.kinds.2 _ (List.getElem_mem lt)).1)
      have pj : pickOf c.record b f (bytes μ.val) j.val = some picks[k] := by
        have := congrArg (·[k]?) each
        simpa [List.getElem?_range' (lk ▸ lk'), List.getElem?_eq_getElem lk', ek] using this
      have eK : b.kept (item u) = some K := eK
      simp only [pickOf, List.getElem?_eq_getElem lt, ← eu, eK, Option.bind_eq_bind, Option.bind_some, pickAt, Option.map_eq_some_iff] at pj
      obtain ⟨sh, es, pj⟩ := pj
      have lr := List.reduceOption_length_le (picks.take k)
      have lt3 := t3.length_eq
      simp only [List.length_take, List.length_append] at lr lt3
      simp only [Coordinator.pick_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a, ha⟩
      step as ⟨u', hu'⟩
      obtain rfl : u' = u := by simp [hu', ha, ev]
      step with of as ⟨t, ht, l1, hK⟩
      step as ⟨kp, hkp⟩
      refine spec_bind (Frazil.Proof.picked_spec hX c.record.group (h.fixed.1.group.1.mono h.fixed.1.group.1.row.served) c.table μ x.first cn.deref j
        kp.w.deref K.w sh h.fixed.2.2.1 (by rw [deref_val, hkp]; exact hK.w) (by rw [deref_val, hcn, deref_val, e.told.1, e.told.2.1, e.names.2.1]; exact es)) fun r hr => ?_
      have fit := fun y (q : picks[k] = some y) => Frazil.Proof.chosen_fit (pj.trans q)
      rw [pj] at hr
      simp only [List.take_succ_eq_append_getElem lk', ek, add_assoc, exists_eq_left', Nat.add_left_cancel_iff]
      generalize picks[k] = z at hr fit
      cases hr
      · rename_i y Y hy
        have : n.masked.val < 2 ^ 63 + 16 := by have := congrArg Tally.masked t1; simp only [tally] at this; omega
        step as ⟨v5, h5⟩
        step as ⟨v6, h6⟩
        step as ⟨i3, h3⟩
        refine ⟨_, rfl, ?_, by simpa using t2, ?_, by simp [h6]; omega, fun q => ?_⟩
        · simp only [tally, Tally.mk.injEq] at t1 ⊢
          simp only [List.reduceOption_append, List.length_append, List.reduceOption_cons_of_some, List.reduceOption_nil, List.length_singleton]
          exact ⟨t1.1, by omega, t1.2.2⟩
        · simpa [h5, List.reduceOption_append, ← List.append_assoc] using forall₂_push t3 ⟨hy, hy.2, fit _ rfl⟩
        · simp [h6, t5 (by simpa using q), List.range'_concat, ek, view.MASK]
      · exact (spec_ok _).2 ⟨_, rfl, by simpa [List.reduceOption_append] using t1, by simp, by simpa [List.reduceOption_append] using t3, by dsimp only; omega, by simp⟩
    · rintro it it' ⟨n, v, l, g⟩ ei ⟨k, ek, t1, t2, t3, -, t5⟩
      obtain rfl : k = picks.length := by omega
      simp only [Coordinator.pick_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
      rw [List.take_length] at t1 t2 t3 t5
      exact ⟨_, rfl, rfl, t1, t2, t3, t5⟩
  rintro ⟨r, n, v, l, g⟩ ⟨(rfl : r = _), t1, t2, t3, t5⟩
  exact (spec_ok _).2 ⟨t2, ⟨t1 ▸ h.recount n, Same.refl c⟩, ⟨e.names, e.told.2⟩, fun q => ⟨e.names, e.told, t3, e.sums, e.asked.1, lk ▸ t5 q⟩⟩

end Refine.OutsideTables.Desk.Proof
