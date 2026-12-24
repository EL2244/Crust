import Refine.StatelessKeygen.Proof.SeedsTakeOpen
/-! # Judging complaints -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open ControlFlow
namespace Take
variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law

theorem judge_deal_spec (purpose ids list) (h : keygen.seeds.Header) (i j : Usize) (c : keygen.seeds.Complaint)
    (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) (hL : (toList list).Pairwise (·.src < ·.src))
    (lt : i.val < 4) (hx : (toItem c.item).Fits) : keygen.seeds.judge_deal purpose ids list h i j c ⦃ r => r = .False ↔
      (toHeader h).src = i.val ∧ Under (toList list) (toHeader h) ∧ E.ValidHeader (toHeader h) ∧
      E.itemHash (toItem c.item) ∈ (toHeader h).hashes ∧
      ∀ b ∈ E.decrypt (bytes c.seed.val) (toItem c.item) "deal" (toHeader h).src (E.tableHash (toHeader h).src (toHeader h).table),
        ¬ E.TrueDeal (toHeader h) j.val b ⦄ := by
  unfold keygen.seeds.judge_deal
  split
  swap
  · rename_i d
    exact (spec_ok _).2 ⟨nofun, fun x => absurd (UScalar.eq_of_val_eq x.1) d⟩
  rename_i d
  subst d
  step with under_spec list h as ⟨b, _, eb⟩
  cases b
  · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using (eb hL).2 x.2.1⟩
  simp only [if_true]
  step with header_valid_spec law h ids purpose hi hp as ⟨b1, eb1⟩
  cases b1
  · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb1.2 x.2.2.1⟩
  simp only [if_true]
  step with item_digest_spec law c.item hx as ⟨a, ea⟩
  step with header_names_spec h a as ⟨b2, eb2⟩
  cases b2
  · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb2.2 (ea ▸ x.2.2.2.1)⟩
  simp only [if_true]
  step as ⟨s, es⟩
  step with table_digest_spec law purpose h.from h.table hp as ⟨ctx, ec⟩
  step with open_item_spec law c.seed c.item s purpose h.from ctx hp (by simp [es]) as ⟨body, _, eo⟩
  have opened := eo "deal" (by rw [es]; rfl)
  rw [ec] at opened
  have pre : (toHeader h).src = h.from.val ∧ Under (toList list) (toHeader h) ∧ E.ValidHeader (toHeader h) ∧
    E.itemHash (toItem c.item) ∈ (toHeader h).hashes := ⟨rfl, (eb hL).1 rfl, eb1.1 rfl, ea ▸ eb2.1 rfl⟩
  simp only [pre, true_and]
  rw [show (toHeader h).table = strings h.table.val from rfl, ← opened]
  cases body with
  | none => exact (spec_ok _).2 (by simp)
  | some y =>
    refine spec_mono (match_deal_spec law purpose h j y hp lt) fun r er => ?_
    subst er
    split_ifs with t <;> simp [t]
theorem judge_forward_spec (purpose ids list) (sig : Slice U8) (i j : Usize) (c : keygen.seeds.Complaint)
    (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) (hf : (toList list).Fits)
    (hL : (toList list).Pairwise (·.src < ·.src)) (hx : (toItem c.item).Fits) :
    keygen.seeds.judge_forward purpose ids list sig i j c ⦃ r => r = .False ↔
      E.ValidForward ⟨i.val, E.lambda (toList list), toItem c.item, bytes sig.val⟩ ∧
      ∀ b ∈ E.decrypt (bytes c.seed.val) (toItem c.item) "forward" i.val (E.lambda (toList list)),
        ¬ E.TrueForward (toList list) i.val j.val b ⦄ := by
  unfold keygen.seeds.judge_forward
  step with list_digest_spec law purpose list hp (by simpa [toList] using hf.1) as ⟨lam, el⟩
  rw [item_copy, bind_tc_ok]
  step as ⟨v, ev⟩
  step with forward_valid_spec law ⟨i, lam, c.item, v⟩ ids purpose hi hp hx as ⟨b, eb⟩
  rw [toForward, el, ev] at eb
  cases b
  · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb.2 x.1⟩
  simp only [if_true]
  step as ⟨s, es⟩
  step with open_item_spec law c.seed c.item s purpose i lam hp (by simp [es]) as ⟨body, _, eo⟩
  have opened := eo "forward" (by rw [es]; rfl)
  rw [el] at opened
  simp only [eb.1 rfl, true_and]
  rw [← opened]
  cases body with
  | none => exact (spec_ok _).2 (by simp)
  | some y =>
    refine spec_mono (match_forward_spec law purpose list i j y hp hf hL) fun r er => ?_
    subst er
    split_ifs with t <;> simp [t]
theorem judge_spec (π ids h L c) (hi : owned ids.val = E.ids) (hp : bytes π.val = E.π) (hh : (toHello h).Fits)
    (hL : (toList L).Fits) (hc : GoodComplaint c) : keygen.seeds.judge π ids h L c ⦃ r =>
      r = true ↔ E.Proves (toHello h) (toList L) (toComplaint c) ⦄ := by
  obtain ⟨h1, h2, hx, hs⟩ := hc
  have h4 := parties
  unfold keygen.seeds.judge
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  by_cases c1 : c.accused.val = c.by.val
  · rw [if_neg (by simp [UScalar.eq_equiv, c1])]
    simp only [bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨nofun, fun x => absurd c1 x.2.1⟩
  rw [if_pos (by simp [UScalar.eq_equiv, c1])]
  by_cases c2 : h.from = c.by
  swap
  · simp only [if_neg c2, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨nofun, fun x => absurd (UScalar.eq_of_val_eq x.2.2.1) c2⟩
  rw [if_pos c2]
  step with hello_valid_spec law h ids π hi hp hh as ⟨b, eb⟩
  cases b
  · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb.2 x.2.2.2.1⟩
  simp only [if_true]
  step with law.kemKey c.seed as ⟨v, ev, _⟩
  step as ⟨v1, ev1⟩
  have key : (toHello h).keys[c.accused.val]! = bytes v1.val := by
    rw [ev1, toHello]; simp [owned, List.getElem?_eq_getElem (show c.accused.val < h.keys.val.length by simpa using h2)]
  have lk : v1.val.length ≤ 1568 := by
    have := hh.2.1 _ h2; rw [key, bytes_length] at this; rw [this]; split <;> omega
  rw [vecs_ne, bind_tc_ok]
  split
  · rename_i d
    refine (spec_ok _).2 ⟨nofun, fun x => ?_⟩
    have : bytes v.val = bytes v1.val := ev.trans (x.2.2.2.2.1.trans key)
    simp [bytes_vec_inj.1 this] at d
  rename_i d1
  split
  · rename_i d
    refine (spec_ok _).2 ⟨nofun, fun x => ?_⟩
    have : c.item.to.val = c.by.val := x.2.2.2.2.2.1
    simp [UScalar.eq_equiv, this] at d
  rename_i d2
  step as ⟨v2, ev2⟩
  obtain rfl : v1 = v2 := ev1.trans ev2.symm
  step with key_hash_spec law v1.deref (by simp; omega) as ⟨a, ea⟩
  rw [array_ne, bind_tc_ok]
  have hk : (toItem c.item).hk = E.keyHash (bytes v1.val) ↔ c.item.key_hash = a := by
    rw [show bytes v1.val = bytes v1.deref.val by simp, ← ea, toItem, bytes_arr_inj]
  split
  · rename_i d
    exact (spec_ok _).2 ⟨nofun, fun x => by simpa [hk.1 (key ▸ x.2.2.2.2.2.2.1)] using d⟩
  rename_i d3
  step with list_valid_spec law ids π L hi hp as ⟨b2, eb2⟩
  cases b2
  · exact (spec_ok _).2 ⟨nofun, fun x => by simpa using eb2.2 x.2.2.2.2.2.2.2.1⟩
  simp only [if_true]
  have valid := eb2.1 rfl
  have pre : (toComplaint c).accused < 4 ∧ (toComplaint c).accused ≠ (toComplaint c).src ∧ (toHello h).src = (toComplaint c).src ∧
      E.ValidHello (toHello h) ∧ E.kemKey (toComplaint c).seed = (toHello h).keys[(toComplaint c).accused]! ∧
      (toComplaint c).item.dest = (toComplaint c).src ∧
      (toComplaint c).item.hk = E.keyHash (toHello h).keys[(toComplaint c).accused]! :=
    ⟨h2, c1, congrArg UScalar.val c2, eb.1 rfl, by
      have : v = v1 := by simpa using d1
      exact ev.symm.trans (this ▸ key.symm), (by simpa [UScalar.eq_equiv] using d2 : c.item.to.val = c.by.val), key ▸ hk.2 (by simpa using d3)⟩
  simp only [Setting.Proves, pre, valid, true_and, ne_eq, not_false_eq_true]
  cases e1 : c.header <;> cases e2 : c.forward <;> simp only [e1, e2] at hs
  · rename_i sig
    step with judge_forward_spec law π ids L sig.deref c.accused c.by c hi hp hL valid.2.2.2 hx as ⟨r, er⟩
    simp only [toComplaint, e1, e2, Option.elim, deref_val] at er ⊢
    cases r <;> exact (spec_ok _).2 (by rw [← er]; simp)
  · rename_i g
    step with judge_deal_spec law π ids L g c.accused c.by c hi hp valid.2.2.2 h2 hx as ⟨r, er⟩
    simp only [toComplaint, e1, e2, Option.elim, Function.comp] at er ⊢
    cases r <;> exact (spec_ok _).2 (by rw [← er]; simp)

end Take
end Refine.StatelessKeygen
