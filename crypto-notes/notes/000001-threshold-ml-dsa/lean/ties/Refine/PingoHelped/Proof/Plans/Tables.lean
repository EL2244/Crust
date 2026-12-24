import Refine.PingoHelped.Proof.Plans.Calls
/-! # The tables of rows -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

/-- The row that the nine numbers x give. -/
def made (k : rows.Kind) (s : Bool) (x : Std.Array I64 9#usize) (p : Std.Array U64 2#usize) (e : Std.Array rows.Estimate 3#usize) (c : U32) (d : Bool) : rows.Row :=
  ⟨⟨IScalar.hcast .Usize x.val[0]!, IScalar.hcast .Usize x.val[1]!, IScalar.hcast .Usize x.val[2]!, IScalar.hcast .Usize x.val[3]!, x.val[4]!, x.val[5]!,
    x.val[6]!, x.val[7]!, IScalar.hcast .Usize x.val[8]!⟩, k, s, p, e, c, d⟩
theorem row_eq (k s x p e) : rows.row k s x p e = ok (made k s x p e rows.CELL_BITS false) := by
  have g (i : Usize) (h : i.val < 9) : x.index_usize i = ok x.val[i.val]! := by
    obtain ⟨y, e1, e2⟩ := spec_imp_exists (Sto.aget x i h); rw [e1, e2]
  unfold rows.row
  rw [g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp), g _ (by simp)]
  simp only [lift, bind_tc_ok]
  rfl
def Args (k : rows.Kind) (s : Bool) (x : Std.Array I64 9#usize) (p : Std.Array U64 2#usize) (e : Std.Array rows.Estimate 3#usize) (c : U32) (d : Bool)
    (l : Line) : Prop := let r := l.base
  (x.val[0]!.val = r.T ∧ x.val[1]!.val = r.N ∧ x.val[2]!.val = r.f ∧ x.val[3]!.val = r.active ∧ x.val[4]!.val = r.dev1 ∧ x.val[5]!.val = r.dev2 ∧
    x.val[6]!.val = r.B4 ∧ x.val[7]!.val = r.level2 ∧ x.val[8]!.val = r.nE) ∧ (r.T < 64 ∧ r.N < 64 ∧ r.f < 64 ∧ r.active < 64 ∧ r.nE < 64) ∧
  (match k with | .Ramp => 0 | .Teams => 1 | .Triangle => 2) = l.kind ∧ s = l.stock ∧ nats p.val = [l.piece.1, l.piece.2] ∧ c.val = l.cell ∧ d = l.dealt ∧
  e.val.map (fun e => (e.size.val, nats e.noise.val, ints e.beta.val)) = (range 3).map fun s =>
    let e := l.estimates.getD s (0, (0, 0), []); (e.1, [e.2.1.1, e.2.1.2], (range 7).map fun a => ((e.2.2.getD a 0 : ℕ) : ℤ))
instance (k s x p e c d l) : Decidable (Args k s x p e c d l) := by unfold Args; infer_instance
theorem made_is {k s x p e c d l} (h : Args k s x p e c d l) : IsLine (made k s x p e c d) l := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b0, b1, b2, b3, b8⟩, h⟩ := h
  have u (y : I64) (n : ℕ) (e : y.val = n) (hn : n < 64) : (IScalar.hcast .Usize y).val = n := by
    have : 64 ≤ 2 ^ UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with q | q <;> simp [UScalarTy.numBits, q]
    rw [IScalar.hcast_val_eq, e, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn.trans_le this)]; rfl
  exact ⟨⟨u _ _ a0 b0, u _ _ a1 b1, u _ _ a2 b2, u _ _ a3 b3, a4, a5, a6, a7, u _ _ a8 b8⟩, h⟩
theorem rows_are : rows.ROWS ⦃ a => List.Forall₂ IsLine a.val online ⦄ := by
  unfold rows.ROWS
  simp only [rows.estimate, row_eq, bind_tc_ok, spec_ok, Array.make]
  iterate 20 refine .cons (made_is (by decide +kernel)) ?_
  exact .nil
theorem later_are : rows.LATER ⦃ a => List.Forall₂ IsLine a.val (aheadLines.take 5) ⦄ := by
  unfold rows.LATER
  simp only [rows.estimate, row_eq, bind_tc_ok, spec_ok, Array.make]
  iterate 5 refine .cons (made_is (by decide +kernel)) ?_
  exact .nil
theorem dealt_are : rows.DEALT_ROWS ⦃ a => List.Forall₂ IsLine a.val dealtLines ⦄ := by
  unfold rows.DEALT_ROWS rows.TEN rows.ELEVEN
  simp only [rows.dealt, row_eq, bind_tc_ok, spec_ok, Array.make]
  iterate 2 refine .cons (made_is (k := .Ramp) (s := false) (d := true) (by decide +kernel)) ?_
  exact .nil

theorem row_clone (s : Slice rows.Row) : alloc.slice.Slice.to_vec rows.Row.Insts.CoreCloneClone s ⦃ v => v.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun v e => by rw [e]; rfl
theorem Forall₂.at {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (i : ℕ) (hi : i < a.length) :
    R a[i] (b[i]'(h.length_eq ▸ hi)) := (List.forall₂_iff_get.1 h).2 i hi _
theorem ahead_are : rows.ahead ⦃ a => List.Forall₂ IsLine a.val aheadLines ⦄ := by
  obtain ⟨R, eR, hR⟩ := spec_imp_exists rows_are
  have big := @usize_big
  unfold rows.ahead
  step with later_are as ⟨a, ha⟩
  simp only [lift, bind_tc_ok, eR]
  step with row_clone a.to_slice as ⟨v, hv⟩
  have ln : online.length = 20 := by rw [← hR.length_eq]; simp
  unfold rows.ahead_loop
  refine index_loop _ (fun n (o : alloc.vec.Vec rows.Row) => List.Forall₂ IsLine o.val
    (aheadLines.take 5 ++ (online.take n).filter fun l => l.base.active = l.base.f + 1) ∧ o.val.length ≤ 5 + n) _ _ _ _ (by simp)
    ⟨by simpa [hv] using ha, by simp [hv]⟩ ?_ ?_
  · rintro i it it' o hi e ⟨q1, q2⟩
    have hi : i.val < 20 := by simpa using hi
    have g := Forall₂.at hR i.val (by simpa using hi)
    have f := fine_all _ (mem_all.2 (.inl (List.getElem_mem (l := online) (n := i.val) (by omega))))
    obtain ⟨-, -, g1, g2, -⟩ := id g.1
    have := f.1
    simp only [rows.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, eR]
    step as ⟨r, hr⟩
    step as ⟨r1, hr1⟩
    subst hr hr1
    step as ⟨j, hj⟩
    rw [List.take_succ_eq_append_getElem (l := online) (by omega), List.filter_append, ← List.append_assoc, List.filter_singleton]
    split
    · step as ⟨r2, hr2⟩
      step as ⟨o', ho⟩
      rw [decide_eq_true (by scalar_tac)]
      exact ⟨_, rfl, by rw [ho, hr2]; exact List.rel_append q1 (.cons g .nil), by simp [ho]; omega⟩
    · rw [decide_eq_false (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using q1, by omega⟩
  · rintro it it' o e q
    simp only [rows.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have := q.1
    rwa [List.take_of_length_le (l := online) (by simp [ln])] at this

/-- The numbers of a row fix it. -/
theorem IsLine.unique {r r' l} (h : IsLine r l) (h' : IsLine r' l) : r = r' := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ak, ao, ap, ac, ad, ae⟩ := h
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩, bk, bs, bp, bc, bd, be⟩ := h'
  have nj {ty} : Function.Injective (nats (ty := ty)) := List.map_injective_iff.2 fun _ _ e => UScalar.eq_of_val_eq e
  have ij {ty} : Function.Injective (ints (ty := ty)) := List.map_injective_iff.2 fun _ _ e => IScalar.eq_of_val_eq e
  have est : Function.Injective fun e : rows.Estimate => (e.size.val, nats e.noise.val, ints e.beta.val) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
    simp only [Prod.mk.injEq] at e
    rw [UScalar.eq_of_val_eq e.1, Aeneas.Std.Array.ext _ _ (nj e.2.1), Aeneas.Std.Array.ext _ _ (ij e.2.2)]
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, k, _, _, _, _, _⟩ := r
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, k', _, _, _, _, _⟩ := r'
  have u {ty} {x y : UScalar ty} {n : ℕ} (a : x.val = n) (b : y.val = n) : x = y := UScalar.eq_of_val_eq (a.trans b.symm)
  have v {x y : I64} {n : ℤ} (a : x.val = n) (b : y.val = n) : x = y := IScalar.eq_of_val_eq (a.trans b.symm)
  have : k = k' := by cases k <;> cases k' <;> first | rfl | exact absurd (ak.trans bk.symm) (by simp)
  simp only [rows.Row.mk.injEq, pingo.params.Row.mk.injEq]
  exact ⟨⟨u a0 b0, u a1 b1, u a2 b2, u a3 b3, v a4 b4, v a5 b5, v a6 b6, v a7 b7, u a8 b8⟩, this, ao.trans bs.symm,
    Aeneas.Std.Array.ext _ _ (nj (ap.trans bp.symm)), Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 est (ae.trans be.symm)), u ac bc, ad.trans bd.symm⟩
theorem listed_iff {a : List rows.Row} {L : List Line} (h : List.Forall₂ IsLine a L) (r : rows.Row) : r ∈ a ↔ ∃ l ∈ L, IsLine r l := by
  constructor
  · intro m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact ⟨_, List.getElem_mem _, Forall₂.at h i hi⟩
  · rintro ⟨l, m, q⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    rw [q.unique (Forall₂.at h i (h.length_eq ▸ hi))]; exact List.getElem_mem _
/-- A loop that keeps the last row with P gives the only one. -/
theorem last_with {a : List rows.Row} (P : rows.Row → Prop) (u : ∀ r ∈ a, ∀ r' ∈ a, P r → P r' → r = r') {o : Option rows.Row}
    (h : (∀ r ∈ o, r ∈ a ∧ P r) ∧ (o = none → ∀ r ∈ a, ¬ P r)) (r) : o = some r ↔ r ∈ a ∧ P r :=
  ⟨h.1 r, fun q => by
    cases o with
    | none => exact (h.2 rfl r q.1 q.2).elim
    | some y => rw [u y (h.1 y rfl).1 r q.1 (h.1 y rfl).2 q.2]⟩
theorem keep_step {a : List rows.Row} {P : rows.Row → Prop} {o : Option rows.Row} {i : ℕ} (hi : i < a.length)
    (q : (∀ r ∈ o, r ∈ a ∧ P r) ∧ (o = none → ∀ r ∈ a.take i, ¬ P r)) :
    (P a[i] → (∀ r ∈ some a[i], r ∈ a ∧ P r) ∧ (some a[i] = none → ∀ r ∈ a.take (i + 1), ¬ P r)) ∧
    (¬ P a[i] → (∀ r ∈ o, r ∈ a ∧ P r) ∧ (o = none → ∀ r ∈ a.take (i + 1), ¬ P r)) :=
  ⟨fun c => ⟨fun _ e => Option.some.inj e ▸ ⟨List.getElem_mem _, c⟩, fun e => by cases e⟩, fun c => ⟨q.1, fun e r m => by
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at m
    exact m.elim (q.2 e r) fun z => z ▸ c⟩⟩
theorem find_spec (k s n a) : rows.find k s n a ⦃ o => ∀ r, o = some r ↔ (∃ l ∈ online, IsLine r l) ∧ r.kind = k ∧ r.stock = s ∧ r.base.n = n ∧ r.base.active = a ⦄ := by
  obtain ⟨R, eR, hR⟩ := spec_imp_exists rows_are
  have apart : ∀ l ∈ online, ∀ l' ∈ online, l.kind = l'.kind → l.stock = l'.stock → l.base.N = l'.base.N → l.base.active = l'.base.active → l = l' := by
    decide +kernel
  unfold rows.find rows.find_loop
  simp only [eR, lift, bind_tc_ok]
  refine index_loop _ (fun i (o : Option rows.Row) => (∀ r ∈ o, r ∈ R.val ∧ r.kind = k ∧ r.stock = s ∧ r.base.n = n ∧ r.base.active = a) ∧
    (o = none → ∀ r ∈ R.val.take i, ¬ (r.kind = k ∧ r.stock = s ∧ r.base.n = n ∧ r.base.active = a))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e q
    have hi : i.val < R.val.length := by simpa using hi
    have := keep_step hi q
    simp only [rows.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, eR, kind_eq, decide_eq_true_eq]
    step as ⟨r, hr⟩
    subst hr
    split_ifs with c1 c2 c3 c4
    exacts [(spec_ok _).2 ⟨_, rfl, this.1 ⟨c1, c2, c3, c4⟩⟩, (spec_ok _).2 ⟨_, rfl, this.2 fun z => c4 z.2.2.2⟩,
      (spec_ok _).2 ⟨_, rfl, this.2 fun z => c3 z.2.2.1⟩, (spec_ok _).2 ⟨_, rfl, this.2 fun z => c2 z.2.1⟩, (spec_ok _).2 ⟨_, rfl, this.2 fun z => c1 z.1⟩]
  · rintro it it' o e q
    simp only [rows.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at q
    refine ⟨_, rfl, fun r => (last_with _ (fun x hx y hy p p' => ?_) q r).trans (by rw [listed_iff hR])⟩
    obtain ⟨l, m, c⟩ := (listed_iff hR x).1 hx
    obtain ⟨l', m', c'⟩ := (listed_iff hR y).1 hy
    obtain rfl := apart l m l' m' (by rw [← c.2.1, ← c'.2.1, p.1, p'.1]) (by rw [← c.2.2.1, ← c'.2.2.1, p.2.1, p'.2.1])
      (by rw [← c.1.2.1, ← c'.1.2.1, p.2.2.1, p'.2.2.1]) (by rw [← c.1.2.2.2.1, ← c'.1.2.2.2.1, p.2.2.2, p'.2.2.2])
    exact c.unique c'
theorem find_dealt_spec (n c) : rows.find_dealt n c ⦃ o => ∀ r, o = some r ↔ (∃ l ∈ dealtLines, IsLine r l) ∧ r.base.n = n ∧ r.cell = c ⦄ := by
  obtain ⟨R, eR, hR⟩ := spec_imp_exists dealt_are
  have apart : ∀ l ∈ dealtLines, ∀ l' ∈ dealtLines, l.cell = l'.cell → l = l' := by decide +kernel
  unfold rows.find_dealt rows.find_dealt_loop
  simp only [eR, lift, bind_tc_ok]
  refine index_loop _ (fun i (o : Option rows.Row) => (∀ r ∈ o, r ∈ R.val ∧ r.base.n = n ∧ r.cell = c) ∧
    (o = none → ∀ r ∈ R.val.take i, ¬ (r.base.n = n ∧ r.cell = c))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e q
    have hi : i.val < R.val.length := by simpa using hi
    have := keep_step hi q
    have ix : R.index_usize i = ok R.val[i.val] := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Array.index_usize_spec R i (by simpa using hi)); rw [e1, e2]
    simp only [rows.find_dealt_loop.body, e, bind_tc_ok, uncurry_apply_pair, eR, ix]
    split_ifs <;> exact (spec_ok _).2 ⟨_, rfl, by first | exact this.1 (by tauto) | exact this.2 (by tauto)⟩
  · rintro it it' o e q
    simp only [rows.find_dealt_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at q
    refine ⟨_, rfl, fun r => (last_with _ (fun x hx y hy p p' => ?_) q r).trans (by rw [listed_iff hR])⟩
    obtain ⟨l, m, d⟩ := (listed_iff hR x).1 hx
    obtain ⟨l', m', d'⟩ := (listed_iff hR y).1 hy
    obtain rfl := apart l m l' m' (by rw [← d.2.2.2.2.1, ← d'.2.2.2.2.1, p.2, p'.2])
    exact d.unique d'
theorem tables : Tables := ⟨rows_are, ahead_are, dealt_are, find_spec, find_dealt_spec⟩

end Refine.PingoHelped
