import Refine.Stateless.Proof.LateItems
/-! # Step 8 -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open nunatak_stateless Refine.Stateless.Setting

/-! ## The attempts by nonce -/

theorem filter_split {α : Type} (f : α → ℕ) (n : ℕ) : ∀ l : List α, l.Pairwise (fun x y => f x ≤ f y) →
    l.filter (fun x => n ≤ f x) = l.filter (fun x => f x = n) ++ l.filter fun x => n + 1 ≤ f x
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨hx, h⟩ := List.pairwise_cons.1 h
    have ih := filter_split f n l h
    rcases lt_trichotomy (f x) n with c | c | c
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_neg (by simp; omega), ih]
    · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simp; omega),
        List.filter_cons_of_neg (by simp; omega), ih, List.cons_append]
    · have e : l.filter (fun x => f x = n) = [] := List.filter_eq_nil_iff.2 fun y hy => by have := hx y hy; simp; omega
      rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_pos (by simp; omega), ih, e]; rfl
theorem idxOf_mono {l : List Index} (h : l.Pairwise (· < ·)) {a b : Index} (ha : a ∈ l) (hb : b ∈ l) (c : a ≤ b) :
    l.idxOf a ≤ l.idxOf b := by
  by_contra d
  have := List.pairwise_iff_getElem.1 h _ _ (List.idxOf_lt_length_of_mem hb) (List.idxOf_lt_length_of_mem ha) (by omega)
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact absurd c (not_le.2 this)
/-- The place of the nonce of an attempt, and the attempts on the nonces from place n on. -/
def spot (L : Setting) (i : Item) : ℕ := L.nonces.idxOf i.1
def later (L : Setting) (n : ℕ) : List Item := L.items.filter fun i => n ≤ spot L i
theorem lowFacts_eq (es : List Entry) (ν : Index) :
    lowFacts es ν = (es.filter fun e => e.i.1 = ν ∧ isLow e).flatMap fun e => failed e.i := rfl
theorem lowFacts_append (a b : List Entry) (ν : Index) : lowFacts (a ++ b) ν = lowFacts a ν ++ lowFacts b ν := by
  simp only [lowFacts_eq, List.filter_append, List.flatMap_append]
theorem lowFacts_one (e : Entry) (ν : Index) : lowFacts [e] ν = if e.i.1 = ν ∧ isLow e then failed e.i else [] := by
  rw [lowFacts_eq]; split <;> simp_all
theorem lowFacts_other {a : List Entry} {ν : Index} (h : ∀ e ∈ a, e.i.1 ≠ ν) : lowFacts a ν = [] := by
  rw [lowFacts_eq, List.filter_eq_nil_iff.2 fun e he => by simp [h e he]]; rfl
theorem group_facts {a m b : List Entry} {ν : Index} (ha : ∀ e ∈ a, e.i.1 ≠ ν) (hb : ∀ e ∈ b, e.i.1 ≠ ν) :
    lowFacts (a ++ m ++ b) ν = lowFacts m ν ∧ ((a ++ m ++ b).find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) =
      m.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys := by
  refine ⟨by simp [lowFacts_append, lowFacts_other ha, lowFacts_other hb], ?_⟩
  rw [List.find?_append, List.find?_append, List.find?_eq_none.2 fun e he => by simp [ha e he],
    (List.find?_eq_none (l := b)).2 fun e he => by simp [hb e he]]
  simp

variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {R : Reading} {pre : List Entry}
  {t : List Told}
theorem later_split (K : Keyed s L k) (F : Fixed s L r) (n : ℕ) :
    later L n = L.items.filter (fun i => spot L i = n) ++ later L (n + 1) := by
  have v := K.valid F
  refine filter_split _ _ _ (List.Pairwise.imp_of_mem (fun {x y} hx hy c => ?_) (K.items.1 ▸ v.listed_sorted))
  have sorted : L.nonces.Pairwise (· < ·) := by rw [Setting.nonces, K.items.1]; exact v.dedup_sorted
  exact idxOf_mono sorted (List.mem_dedup.2 (List.mem_map_of_mem hx)) (List.mem_dedup.2 (List.mem_map_of_mem hy))
    (c.elim le_of_lt fun d => d.1.le)

/-- Before the nonce at place n: the entries pre on lower nonces passed, and the rest reads the attempts on the others. -/
def Before (L : Setting) (R : Reading) (x : Slice U8) (n : ℕ) (a : Usize) : Prop := a.val ≤ x.val.length ∧ ∃ pre o,
  Splits L R pre (read7 (later L n) o (rest x a)) ∧ (∀ ν ∈ o, L.nonces.idxOf ν < n) ∧ ∀ e ∈ pre, spot L e.i < n

theorem eight_nonce_spec (K : Keyed s L k) (h : Ready s L [] t r) {n : Usize} {ν : Index} (hν : L.nonces[n.val]? = some ν)
    (x : Slice U8) (a : Usize) (free : Bool) (out : alloc.vec.Vec U8) (l : List Index) (B : Before L R x n.val a)
    (ho : out.val.length < 2 ^ 29) (ht : t.length < 2 ^ 19) : party.Run.eight_nonce r k n x a free out ⦃ z =>
      Rest r z.2.1 ∧ z.2.1.signature = r.signature ∧ match z.1 with
      | .Ok _ => Before L R x (n.val + 1) z.2.2.1 ∧ ∃ b t', Ready s L [] (t ++ t') z.2.1 ∧
        bytes z.2.2.2.2.val = bytes out.val ++ b ∧ z.2.2.2.2.val.length ≤ out.val.length + 5472 ∧ t'.length ≤ 129 ∧
        L.answer8 R.1 (ν :: l) free = (b ++ (L.answer8 R.1 l z.2.2.2.1).1, t' ++ (L.answer8 R.1 l z.2.2.2.1).2)
      | .Err e => L.refusal R = some e ⦄ := by
  obtain ⟨c64, -, la, -, -, -, nd⟩ := K.count h.fixed
  obtain ⟨ln, en⟩ := List.getElem?_eq_some_iff.1 hν
  have at_ν : L.nonces.idxOf ν = n.val := by rw [← en, nd.idxOf_getElem]
  obtain ⟨ha, pre, o, S, lo, lp⟩ := B
  have no : ν ∉ o := fun c => by have := lo ν c; omega
  have before : ∀ e ∈ pre, e.i.1 ≠ ν := fun e he c => by have := lp e he; rw [spot, c] at this; omega
  have after (o y) : ∀ e ∈ (read7 (later L (n.val + 1)) o y).1, e.i.1 ≠ ν :=
    read7_items (P := fun i => i.1 ≠ ν) _ _ _ fun i hi c => by
      have := of_decide_eq_true (List.mem_filter.1 hi).2; rw [spot, c] at this; omega
  have grown {m : List Entry} (hm : ∀ e ∈ m, e.i.1 = ν) : ∀ e ∈ pre ++ m, spot L e.i < n.val + 1 := fun e he =>
    (List.mem_append.1 he).elim (fun c => (lp e c).trans (Nat.lt_succ_self _)) fun c => by rw [spot, hm e c]; omega
  rw [later_split K h.fixed] at S
  let I (j : ℕ) (u : party.Run × Usize × Option Usize × Bool × Abort) : Prop := Rest r u.1 ∧ u.1.signature = r.signature ∧
    if u.2.2.2.1 then u.2.1.val ≤ x.val.length ∧ ∃ mid : List Entry, (∀ e ∈ mid, e.i.1 = ν ∧ e.claim.ps ≠ respPolys) ∧
      (lowFacts mid ν).length ≤ 2 * j ∧ Ready s L [] (t ++ lowFacts mid ν) u.1 ∧ match u.2.2.1 with
      | none => Splits L R (pre ++ mid) (read7 ((L.items.drop j).filter (fun i => spot L i = n.val) ++ later L (n.val + 1)) o
          (rest x u.2.1)) ∧ ∀ i ∈ L.items.take j, i.1 = ν → ∀ f ∈ failed i, f ∈ lowFacts mid ν
      | some i => ∃ it, L.items[i.val]? = some it ∧ it.1 = ν ∧
          Splits L R (pre ++ mid) (entry it highs .none (rest x u.2.1) (read7 (later L (n.val + 1)) (ν :: o)))
    else L.refusal R = some u.2.2.2.2
  unfold party.Run.eight_nonce
  refine spec_bind (Pₘ := I L.items.length) ?_ ?_
  · unfold party.Run.eight_nonce_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, rfl, ha, [], by simp, by simp [lowFacts], by simpa [lowFacts] using h,
      by simpa using S, by simp⟩ ?_ ?_
    · rintro j it1 it2 ⟨r1, a1, pass, ok1, why⟩ hj e ⟨h1, h2, hI⟩
      have hj : j.val < L.items.length := by simpa [la] using hj
      simp only [party.Run.eight_nonce_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      cases ok1
      · exact (spec_ok _).2 ⟨_, rfl, h1, h2, hI⟩
      obtain ⟨ha1, mid, hm, lm, h3, hI⟩ := hI
      rcases pass with _ | p
      swap
      · exact (spec_ok _).2 ⟨_, rfl, h1, h2, ha1, mid, hm, by omega, h3, hI⟩
      obtain ⟨T, seen⟩ := hI
      have hi := List.getElem?_eq_getElem hj
      obtain ⟨y, ey, hy⟩ := forall₂_at h3.attempts hi
      have same : y.nonce = n ↔ L.items[j.val].1 = ν := by
        have := nonce_at hi
        rw [← hy.2.2.1] at this
        refine ⟨fun d => by rw [d, hν] at this; exact (Option.some.inj this).symm, fun d => ?_⟩
        have := hy.2.2.1
        rw [d, at_ν] at this; scalar_tac
      rw [List.drop_eq_getElem_cons hj] at T
      simp only [if_true, core.option.Option.is_none, Option.isNone_none, get_eq ey, bind_tc_ok]
      split
      swap
      · rw [List.filter_cons_of_neg (by
          rw [decide_eq_true_eq, spot, ← hy.2.2.1]; exact fun d => ‹¬ y.nonce = n› (UScalar.eq_of_val_eq d))] at T
        refine (spec_ok _).2 ⟨_, rfl, h1, h2, ha1, mid, hm, by omega, h3, T, fun i hi d => ?_⟩
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hi
        rcases hi with c | rfl
        exacts [seen i c d, absurd (same.2 d) ‹_›]
      have d := same.1 ‹_›
      rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, spot, d, at_ν]), List.cons_append] at T
      refine spec_bind (eight_item_spec K h3 hi x a1 (d ▸ no) T (by rw [List.length_append]; omega)) ?_
      rintro ⟨_ | e', r2, a2, pass⟩ ⟨g1, g2, hz⟩
      swap
      · exact (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, g2.trans h2, hz⟩
      obtain ⟨ha2, e, ei, ep, hz⟩ := hz
      have hm' : ∀ z ∈ mid ++ [e], z.i.1 = ν ∧ z.claim.ps ≠ respPolys := fun z hz =>
        (List.mem_append.1 hz).elim (hm z) fun c => by rw [List.mem_singleton.1 c, ei]; exact ⟨d, ep⟩
      have lf : (failed L.items[j.val]).length ≤ 2 := by unfold failed; split <;> simp
      rcases hz with ⟨rfl, low, T', g3⟩ | ⟨rfl, low, T', g3⟩
      · have facts : lowFacts (mid ++ [e]) ν = lowFacts mid ν ++ failed L.items[j.val] := by
          rw [lowFacts_append, lowFacts_one, if_pos ⟨ei ▸ d, low⟩, ei]
        refine (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, g2.trans h2, ha2, mid ++ [e], hm',
          by rw [facts, List.length_append]; omega, by rwa [facts, ← List.append_assoc], List.append_assoc .. ▸ T',
          fun i hi c f hf => ?_⟩
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hi
        rw [facts, List.mem_append]
        rcases hi with b | rfl
        exacts [.inl (seen i b c f hf), .inr hf]
      · have facts : lowFacts (mid ++ [e]) ν = lowFacts mid ν := by
          rw [lowFacts_append, lowFacts_one, if_neg (by simp [low]), List.append_nil]
        rw [d, read7_skips List.mem_cons_self _ _ fun i hi => by
          have := List.mem_filter.1 hi
          have m : i.1 ∈ L.nonces := List.mem_dedup.2 (List.mem_map_of_mem (List.mem_of_mem_drop this.1))
          have c : L.nonces.idxOf i.1 = L.nonces.idxOf ν := (of_decide_eq_true this.2).trans at_ν.symm
          exact (List.idxOf_inj m).1 c] at T'
        exact (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, g2.trans h2, ha2, mid ++ [e], hm', by rw [facts]; omega, facts ▸ g3,
          _, hi, d, List.append_assoc .. ▸ T'⟩
    · rintro it1 it2 ⟨r1, a1, pass, ok1, why⟩ e hI
      simp only [party.Run.eight_nonce_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using hI⟩
  rintro ⟨r1, a1, pass, ok1, why⟩ ⟨h1, h2, hI⟩
  cases ok1
  · exact (spec_ok _).2 ⟨h1, h2, hI⟩
  obtain ⟨ha1, mid, hm, lm, h3, hI⟩ := hI
  have none : (mid.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) = none :=
    List.find?_eq_none.2 fun e he => by simp [(hm e he).2]
  simp only [Std.uncurry_apply_pair, if_true]
  rcases pass with _ | p
  · obtain ⟨T, seen⟩ := hI
    rw [List.drop_length, List.filter_nil, List.nil_append] at T
    rw [List.take_length] at seen
    obtain ⟨g1, g2⟩ := group_facts (m := mid) before (after o (rest x a1))
    have e1 : R.1 = pre ++ mid ++ (read7 (later L (n.val + 1)) o (rest x a1)).1 := by rw [T.1]
    rw [← e1] at g1 g2
    refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => ?_
    refine spec_bind (failed_all_spec K h3 hν fun c _ => List.mem_append_right _ (seen _ c rfl _ (by simp [failed]))) fun b hb => ?_
    have B : Before L R x (n.val + 1) a1 := ⟨ha1, _, o, T, fun ν c => (lo ν c).trans (Nat.lt_succ_self _), grown fun e c => (hm e c).1⟩
    have eq := answer8_none L l free (g2.trans none)
    rw [g1] at eq
    split
    · rw [decide_eq_true (hb.1 ‹_›).1, Bool.and_true] at eq
      exact (spec_ok _).2 ⟨h1, h2, B, [0], _, h3, byte0 ▸ e1, by dsimp only; omega, by omega, eq⟩
    · rw [decide_eq_false fun c => ‹¬ b = true› (hb.2 ⟨c, rfl⟩), Bool.and_false] at eq
      exact (spec_ok _).2 ⟨h1, h2, B, [0], _, h3, byte0 ▸ e1, by dsimp only; omega, by omega, eq⟩
  obtain ⟨it, hi, rfl, T⟩ := hI
  refine spec_bind (eight_decision_spec K h3 hi x a1 free out T ha1 ho (by rw [List.length_append]; omega)) ?_
  rintro ⟨b | e', r2, a2, out'⟩ ⟨g1, g2, hz⟩
  swap
  · simp only [Std.uncurry_apply_pair, halt, back, bind_tc_ok]
    exact (spec_ok _).2 ⟨rest_trans h1 g1, g2.trans h2, hz⟩
  obtain ⟨ha2, lo', cl, ps, T', hz⟩ := hz
  rw [List.append_assoc] at T'
  obtain ⟨f1, f2⟩ := group_facts (m := mid ++ [⟨it, cl, .none⟩]) before (after (it.1 :: o) (rest x a2))
  have e1 : R.1 = pre ++ (mid ++ [⟨it, cl, .none⟩]) ++ (read7 (later L (n.val + 1)) (it.1 :: o) (rest x a2)).1 := by rw [T'.1]
  rw [← e1, lowFacts_append, lowFacts_one, if_neg (by simp [isLow]), List.append_nil] at f1
  rw [← e1, List.find?_append, none, Option.none_or, List.find?_cons_of_pos (by simp [ps])] at f2
  have B : Before L R x (n.val + 1) a2 := ⟨ha2, _, it.1 :: o, T', fun ν c => (List.mem_cons.1 c).elim (fun d => by rw [d]; omega)
    fun d => (lo ν d).trans (Nat.lt_succ_self _), grown fun e c => (List.mem_append.1 c).elim (fun d => (hm e d).1)
      fun d => by rw [List.mem_singleton.1 d]⟩
  simp only [Std.uncurry_apply_pair, go, bind_tc_ok]
  rcases hz with ⟨w, ew, rfl, eb, g3⟩ | ⟨ew, rfl, eb, g3⟩
  · have eq := answer8_fails L l free f2 ew
    rw [f1] at eq
    exact (spec_ok _).2 ⟨rest_trans h1 g1, g2.trans h2, B, _, lowFacts mid it.1 ++ [.high it.1], List.append_assoc .. ▸ g3, eb, lo',
      by rw [List.length_append, List.length_singleton]; omega, eq.trans (by rw [List.append_assoc (lowFacts _ _)]; rfl)⟩
  · have eq := answer8_passes L l free f2 ew
    rw [f1] at eq
    exact (spec_ok _).2 ⟨rest_trans h1 g1, g2.trans h2, B, _, _, g3, eb, lo', by omega, eq⟩

theorem eight_spec (K : Keyed s L k) (h : Ready s L [] [] r) (x : Slice U8) : party.Run.step_eight r k x ⦃ y r' => Rest r r' ∧
    r'.signature = r.signature ∧ Gives y (L.step8 (bytes x.val)) fun m z => bytes m.val = z.1 ∧ Ready s L [] z.2 r' ⦄ := by
  obtain ⟨c, c', -, ln, -⟩ := K.count h.fixed
  unfold party.Run.step_eight Setting.step8
  simp only [vec_wipe, array_wipe, bind_ok_id]
  generalize eR : read7 L.items [] (bytes x.val) = R
  step
  refine room_mul (by simp [high_entry, ln]; omega) fun c1 _ => ?_
  let I (n : ℕ) (r1 : party.Run) (a : Usize) (out : alloc.vec.Vec U8) (free ok1 : Bool) (why : Abort) : Prop :=
    Rest r r1 ∧ r1.signature = r.signature ∧ if ok1 then Before L R x n a ∧ ∃ t, Ready s L [] t r1 ∧
      out.val.length ≤ 5472 * n ∧ t.length ≤ 129 * n ∧ L.answer8 R.1 L.nonces true =
        (bytes out.val ++ (L.answer8 R.1 (L.nonces.drop n) free).1, t ++ (L.answer8 R.1 (L.nonces.drop n) free).2)
    else L.refusal R = some why
  refine spec_bind (Pₘ := fun u => ∃ free, I L.nonces.length u.1 u.2.1 u.2.2.1 free u.2.2.2.1 u.2.2.2.2) ?_ ?_
  · unfold party.Run.step_eight_loop
    refine index_loop _ (fun n (u : party.Run × Usize × alloc.vec.Vec U8 × Bool × Bool × Abort) =>
      I n u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) _ _ _ _ (by simp)
      ⟨rfl, rfl, ⟨by simp, [], [], ?_, by simp, by simp⟩, [], h, by simp, by simp, by simp⟩ ?_ ?_
    · rw [show later L (0#usize).val = L.items from List.filter_eq_self.2 fun _ _ => by simp]
      exact eR ▸ Splits.start
    · rintro n it1 it2 ⟨r1, a, out, free, ok1, why⟩ hn e ⟨h1, h2, hI⟩
      have hn : n.val < L.nonces.length := by simpa [ln] using hn
      simp only [party.Run.step_eight_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      cases ok1
      · exact (spec_ok _).2 ⟨_, rfl, h1, h2, hI⟩
      obtain ⟨B, t, h3, lo, lt, eq⟩ := hI
      rw [if_pos rfl]
      refine spec_bind (eight_nonce_spec K h3 (List.getElem?_eq_getElem hn) x a free out (L.nonces.drop (n.val + 1)) B
        (by dsimp only at lo; omega) (by omega)) ?_
      rintro ⟨_ | e', r2, a', free', out'⟩ ⟨g1, g2, hz⟩
      · obtain ⟨B', b, t', g3, eb, lb, lt', eq'⟩ := hz
        refine (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, g2.trans h2, B', _, g3, by dsimp only at *; omega,
          by rw [List.length_append]; omega, ?_⟩
        rw [eq, List.drop_eq_getElem_cons hn, eq', eb]; simp
      · exact (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, g2.trans h2, hz⟩
    · rintro it1 it2 ⟨r1, a, out, free, ok1, why⟩ e hI
      simp only [party.Run.step_eight_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, free, by simpa [ln] using hI⟩
  rintro ⟨r1, a, out, ok1, why⟩ ⟨free, h1, h2, hI⟩
  cases ok1
  · refine pair_ok ⟨h1, h2, ?_⟩
    rw [show L.refusal R = some why from hI]; rfl
  obtain ⟨⟨ha, pre, o, S, -⟩, t, h3, -, -, eq⟩ := hI
  rw [show later L L.nonces.length = [] from List.filter_eq_nil_iff.2 fun i hi => by
    have : spot L i < L.nonces.length := List.idxOf_lt_length_of_mem (List.mem_dedup.2 (List.mem_map_of_mem hi))
    simpa using this, read7] at S
  have e2 := S.close.2
  simp only [Std.uncurry_apply_pair, if_true]
  split
  · refine pair_ok ⟨h1, h2, ?_⟩
    rw [e2, if_neg (mt (rest_nil ha).1 (bne_iff_ne.1 ‹_›))]; rfl
  refine pair_ok ⟨h1, h2, ?_⟩
  rw [e2, if_pos ((rest_nil ha).2 (not_ne_iff.1 (mt bne_iff_ne.2 ‹_›)))]
  rw [List.drop_length, answer8_nil] at eq
  show _ ∧ _
  rw [eq]
  exact ⟨by simp, by simpa using h3⟩

end Refine.Stateless.Late
