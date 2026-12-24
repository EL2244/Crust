import Refine.MoulinMajorityFull.Proof.PackedProgReads
import Refine.MoulinMajorityFull.Proof.PackedProgReadyGame
import Refine.MoulinMajorityFull.Proof.PackedProgReadyView
import Refine.MoulinMajorityFull.Proof.PackedRunCoinLast
import Refine.MoulinMajorityFull.Proof.PackedRunCoinRec
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical

def Bits (y : ℕ → Fp) : Prop := ∀ c < 2, y c = 0 ∨ y c = 1
def firstOf (y : ℕ → Fp) : Option ℕ := if Bits y then (List.range 2).find? (y · = 1) else none
theorem good_in_spec (v : Slice U64) {y : ℕ → Fp} (h : Fps v.val 2 y) : circuit.Coin.good_in v ⦃ r =>
    if Bits y then ∃ o, r = .Ok o ∧ o.map (·.val) = firstOf y else r = .Err (.Failed .SquareOrBit) ⦄ := by
  unfold circuit.Coin.good_in
  step with are_bits_spec v 2 _ h as ⟨b, hb⟩
  step as ⟨r, hr⟩
  subst hr
  split
  · next q =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with first_one_spec v 2 _ h as ⟨o, ho⟩
    have q : Bits y := hb.1 q
    rw [if_pos q, firstOf, if_pos q]; exact ⟨o, rfl, ho⟩
  · next q =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [core.convert.FromSame.from, spec_ok]
    rw [if_neg (show ¬ Bits y from mt hb.2 q)]; trivial
theorem slot_firsts_spec (shown : Slice U64) (k : Usize) (hk : k.val ≤ 64) {y : ℕ → ℕ → Fp}
    (h : Fps shown.val (k.val * 2) fun x => y (x % k.val) (x / k.val)) :
    packed.prepare.slot_firsts shown k ⦃ z => z.1.val.map (·.map (·.val)) = (List.range k.val).map (fun s => firstOf (y s)) ∧
      z.2 = if ∀ s < k.val, Bits (y s) then .Ok () else .Err (.Failed .SquareOrBit) ⦄ := by
  unfold packed.prepare.slot_firsts packed.prepare.slot_firsts_loop0
  refine Fips.range_loop _ k.val (fun n (z : alloc.vec.Vec (Option Usize) × core.result.Result Unit End) =>
    z.1.val.map (·.map (·.val)) = (List.range n).map (fun s => firstOf (y s)) ∧
      z.2 = if ∀ s < n, Bits (y s) then .Ok () else .Err (.Failed .SquareOrBit)) _ _ _ rfl (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro s it it' ⟨fs, ft⟩ hs en ⟨e1, e2⟩
    dsimp only at e1 e2
    have len : fs.val.length = s.val := by simpa using congrArg List.length e1
    unfold packed.prepare.slot_firsts_loop0.body packed.prepare.slot_firsts_loop0_loop0
    simp only [en, bind_tc_ok]
    refine spec_bind (Fips.range_loop _ 2 (fun n (a : Std.Array U64 2#usize) => ∀ c < n, Fp1 a.val[c]! (y s.val c))
      (fun a => Fps a.val 2 (y s.val)) _ _ (by simp [dist.CANDIDATES]) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_) fun a ha => ?_
    · intro c it it' a hc en hI
      unfold packed.prepare.slot_firsts_loop0_loop0.body
      simp only [en, bind_tc_ok]
      have : k.val * c.val ≤ 64 := by interval_cases c.val <;> omega
      have lt : k.val * c.val + s.val < k.val * 2 := by interval_cases c.val <;> omega
      have hl := h.1
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨f, hf⟩
      step as ⟨a', ha'⟩
      have := h.2 _ lt
      beta_reduce at this
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero,
        getElem!_pos shown.val _ (by omega)] at this
      refine ⟨_, rfl, fun e he => ?_⟩
      by_cases q : e = c.val
      · subst q; simpa [ha', hf, hi1, hi, hc] using this
      · have := hI e (by omega)
        simpa [ha', List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)] using this
    · intro it a en hI
      unfold packed.prepare.slot_firsts_loop0_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp, hI⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (good_in_spec (y := y s.val) (Array.to_slice a) (by simpa using ha)) fun r hr => ?_
    have all : (∀ e < s.val + 1, Bits (y e)) ↔ (∀ e < s.val, Bits (y e)) ∧ Bits (y s.val) := Nat.forall_lt_succ_right
    split at hr
    · next q =>
      obtain ⟨o, rfl, ho⟩ := hr
      step as ⟨f1, e⟩
      exact ⟨_, rfl, by rw [e, List.map_append, e1, List.range_succ, List.map_append]; simp [ho], by simp only [e2, all, q, and_true]⟩
    · next q =>
      subst hr
      step as ⟨f1, e⟩
      exact ⟨_, rfl, by rw [e, List.map_append, e1, List.range_succ, List.map_append]; simp [firstOf, q], by simp only [all, q, and_false, if_false]⟩
  · rintro it ⟨fs, ft⟩ en hI
    unfold packed.prepare.slot_firsts_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G}
  {mw ms : Prog} {c : packed.program.Packed} {b p : ℕ → ℕ → Fp} {lt hot}
theorem clear_bounds (ht : Packed.Ok t) (h : Packed.Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed)
    (hf : Follows t V 11 (coinsLast (attemptGroups t) b p lt hot)) {l : List ℕ} (hs : l.sum = placesTo t 11)
    (he : lensOf c.wide = l ++ List.replicate (attemptGroups t) 2 ++ List.replicate (2 * attemptGroups t) 121) {g : ℕ} (hg : g < attemptGroups t)
    (place : Usize) (hp : place.val = placesTo t 11 + 2 * g) :
    c.clear_at place ⦃ s => Fps s.val (t.slots * 2) fun x => (got t γ (x % t.slots) (2 * g + x / t.slots)).1 ⦄ := by
  have ln : c.reveals.val.map (·.covers.val.length) = lensOf c.wide := by
    rw [← h.records.2.2, h.records_all hl, List.take_length]; rfl
  have pos : ∀ s ∈ c.reveals.val, 0 < s.covers.val.length := fun s hs => by
    obtain ⟨r, hr, e⟩ := List.mem_map.1 (show s.covers.val.length ∈ lensOf c.wide from ln ▸ List.mem_map_of_mem hs)
    exact e ▸ h.records.1 r hr
  have lt' : l.length + g < c.reveals.val.length := by have := congrArg List.length ln; simp [he] at this; omega
  have mem := placed_get 0 c.reveals.val lt'
  have at' : 0 + ((c.reveals.val.take (l.length + g)).map (·.covers.val.length)).sum = place.val := by
    rw [List.map_take, ln, he, List.append_assoc, List.take_append, List.take_of_length_le (by simp), List.sum_append, hs, hp,
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by simp; omega)]
    simp [min_eq_left hg.le]; ring
  have two : c.reveals.val[l.length + g].covers.val.length = 2 := by
    have := congrArg (·[l.length + g]?) ln
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt', he, List.append_assoc, Option.map_some] at this
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp; omega)] at this
    simpa [hg] using this
  rw [at'] at mem
  have kind : c.reveals.val[l.length + g].kind = .Good := by
    have := placed_kind mem (by rw [two]; omega)
    have sh : 2 * g < openedIn t 11 := by rw [shown_11]; omega
    rw [h.shows, Packed.roundsTo, show (12 - 3 : ℕ) = 8 + 1 from rfl, List.range'_concat, List.flatMap_append, List.flatMap_singleton,
      List.getElem?_append_right (by rw [show List.flatMap _ _ = Packed.roundsTo t (γ 3) 11 from rfl, Packed.roundsTo_eq, List.length_map, ← placesTo_eq]; dsimp only; omega),
      show List.flatMap _ _ = Packed.roundsTo t (γ 3) 11 from rfl, Packed.roundsTo_eq, List.length_map, ← placesTo_eq] at this
    dsimp only at this
    rw [hp, Nat.sub_zero, Nat.add_sub_cancel_left, Packed.opensIn, List.getElem?_map, List.getElem?_range sh] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [← this, kindAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos]
    have e := congrArg (fun l => l[2 * g]?.map (·.1.isEmpty)) (shows_last ht hf (γ 3))
    rw [last_facts.2.1, List.getElem?_append_left (by simp; omega)] at e
    simp only [List.getElem?_map, List.getElem?_range (show 2 * g < 2 * attemptGroups t by omega), Option.map_map, Option.map_some] at e
    cases q : (showsAt t (γ 3) 11)[2 * g]? with
    | none => rfl
    | some x => rw [q] at e; simpa [evalP] using e
  have cl := h.clear
  have inm : (place.val, outsOf t V γ .Good 11 (place.val - placesTo t 11) c.reveals.val[l.length + g].covers.val.length) ∈
      c.clear.val.map fun e => (e.1.val, wordsP e.2) := cl ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨mem, by simp [kind]⟩)
  obtain ⟨e0, he0, q0⟩ := List.mem_map.1 inm
  refine spec_mono (clear_at_spec place ⟨e0, he0, UScalar.eq_of_val_eq (congrArg Prod.fst q0)⟩) ?_
  rintro s ⟨e, he', rfl, es⟩
  have mm : (e.1.val, wordsP e.2) ∈ c.clear.val.map fun e => (e.1.val, wordsP e.2) := List.mem_map_of_mem he'
  rw [cl] at mm
  obtain ⟨x, hx, q⟩ := List.mem_map.1 mm
  obtain ⟨q1, w⟩ := Prod.mk.inj q
  obtain rfl := placed_one pos (List.mem_filter.1 hx).1 mem q1
  replace w := w.symm
  dsimp only at w
  rw [two, hp, Nat.add_sub_cancel_left, outsOf] at w
  have len : s.val.length = t.slots * 2 := by rw [es]; simpa [wordsP] using congrArg List.length w
  refine ⟨len, fun x hx => ?_⟩
  have hx' : x < e.2.val.length := es ▸ len ▸ hx
  have v := congrArg (·[x]?) w
  simp only [wordsP, List.getElem?_map, List.getElem?_eq_getElem hx', List.getElem?_range hx, Option.map_some, Option.some.injEq] at v
  have d : x / t.slots < 2 := Nat.div_lt_of_lt_mul hx
  rw [es, getElem!_pos e.2.val x hx']
  refine ⟨h.okClear e he' _ (List.getElem_mem hx'), v.trans ?_⟩
  simp only [got, if_pos (show 2 * g + x / t.slots < 2 * attemptGroups t by omega), zero_add]
  exact mul_one _
end Refine.MoulinMajorityFull.PackedRun
