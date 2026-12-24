import Refine.Gyre.Proof.WorkAsk
/-! # work.rs, one round: the circuits take their answers -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

section
variable {β : Type} {a : mldsa.ring.Matrix} {Is : circuit.Ready → β → Prop} {n : ℕ} {ns : List ℕ}

theorem filterMap_at {γ δ : Type} (f : γ → Option δ) (l : List γ) {i : ℕ} (hi : i < l.length) {r : δ} (h : f l[i] = some r) :
    (l.filterMap f)[((l.take i).filterMap f).length]? = some r := by
  rw [show l.filterMap f = (l.take i).filterMap f ++ (l.drop i).filterMap f by
      rw [← List.filterMap_append, List.take_append_drop], List.getElem?_append_right le_rfl, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.filterMap_cons, h]; rfl
theorem forall₂_at {γ δ : Type} {R : γ → δ → Prop} {xs : List γ} {ys : List δ} (h : List.Forall₂ R xs ys) {i : ℕ} {y : δ}
    (hy : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | cons hr _ ih => cases i with
    | zero => simp at hy; exact ⟨_, rfl, hy ▸ hr⟩
    | succ i => exact ih (by simpa using hy)
theorem fed_ret {cs : List (Circ Fq (Option β))} (u : List Fq) {b : ℕ} {y} (h : cs[b]? = some (.ret y)) :
    (fed cs u)[b]? = some (.ret y) := by
  unfold fed; rw [List.getElem?_mapIdx, h]; rfl
theorem fed_ask {cs : List (Circ Fq (Option β))} (u : List Fq) {b : ℕ} {r k} (h : cs[b]? = some (.ask r k)) :
    (fed cs u)[b]? = some (k ((u.drop ((cs.take b).flatMap partOf).length).take (gatesOf r).length)) := by
  unfold fed; rw [List.getElem?_mapIdx, h]; rfl
theorem gatesOf_length (r : Round Fq) : (gatesOf r).length = r.gates.length + r.plain.length := by simp [gatesOf]
theorem RoundIs.opens {x : circuit.Round} {r : Round Fq} (hx : RoundIs x r) (h : (gatesOf r).length ≤ 2 ^ 31) :
    circuit.Round.opens x ⦃ k => k.val = (gatesOf r).length ⦄ := by
  have e : x.x.val.length + x.plain.val.length = (gatesOf r).length := by
    rw [hx.1.length, hx.2.2.2.length, gatesOf_length, List.length_map]
  exact spec_mono (round_opens x (by have := Usize.bounds_eq; scalar_tac)) fun k hk => hk.trans e
/-- A stretch of a slice holds the stretch of its values. -/
theorem stretch {o : Slice U32} {u : List Fq} (hu : Holds o.val u) (i e : Usize) (h : i.val ≤ e.val ∧ e.val ≤ u.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) o ⟨i, e⟩ ⦃ s =>
      Holds s.val ((u.drop i.val).take (e.val - i.val)) ⦄ := by
  have := hu.length
  step as ⟨s, hs, _⟩
  rw [hs, List.slice]
  exact (hu.drop _).take _

variable [Ext]
theorem take_one_spec (w : work.Work) (x : task.Task) {sharing : gyre.task.Sharing} (hsh : x.sharing = some sharing)
    (hk : w.keygen = none) (j : Usize) (o : Slice U32) {s : circuit.Attempt} (hs : w.attempts.val[j.val]? = some s)
    {P : Bool → circuit.Attempt → Prop} (h : circuit.Attempt.take s sharing.key.stock.a o ⦃ l s' => P l s' ⦄) :
    work.Work.take_one w x j o ⦃ l w' => ∃ s', w' = { w with attempts := w.attempts.set j s' } ∧ P l s' ⦄ := by
  obtain ⟨hj, hs⟩ := List.getElem?_eq_some_iff.1 hs
  simp only [work.Work.take_one, hsh, hk]
  step as ⟨a1, back, ha1, hback⟩
  rw [ha1, hs]
  refine spec_bind h ?_
  rintro ⟨l, s'⟩ hl
  exact (spec_ok _).2 ⟨s', by rw [hback], hl⟩
/-- The state of the loop of `take` after `j` circuits. -/
def TakeAt (a : mldsa.ring.Matrix) (Is : circuit.Ready → β → Prop) (ns : List ℕ) (atts : List circuit.Attempt) (live : List Bool)
    (cs : List (Circ Fq (Option β))) (u : List Fq) (i : Usize) (v2 : alloc.vec.Vec circuit.Round) (CS : List (Claim Fq)) (j : ℕ)
    (st : Usize × alloc.vec.Vec circuit.Attempt × alloc.vec.Vec Bool × Option circuit.Keygen × alloc.vec.Vec circuit.Round ×
      check.Claims × Usize × Usize) : Prop :=
  st.1 = i ∧ st.2.2.2.1 = none ∧ st.2.2.2.2.1 = v2 ∧ st.2.1.val.length = cs.length ∧ st.2.2.1.val.length = cs.length ∧
  (∀ b < j, ∀ s c, st.2.1.val[b]? = some s → (fed cs u)[b]? = some c →
    if st.2.2.1.val.getD b false then Attempts a Is ns c s else c = .ret none) ∧
  (∀ b, j ≤ b → st.2.1.val[b]? = atts[b]? ∧ st.2.2.1.val.getD b false = live.getD b false) ∧
  ClaimsAre st.2.2.2.2.2.1 (CS ++ claimsOf ((cs.take j).flatMap partOf) u) ∧
  st.2.2.2.2.2.2.1.val = ((cs.take j).flatMap partOf).length ∧ st.2.2.2.2.2.2.2.val = ((cs.take j).filterMap roundOf).length

theorem take_loop_spec (x : task.Task) (sharing : gyre.task.Sharing) (hsh : x.sharing = some sharing)
    (atts : alloc.vec.Vec circuit.Attempt) (live : alloc.vec.Vec Bool) (cs : List (Circ Fq (Option β)))
    (hS : Stand sharing.key.stock.a Is (n :: ns) atts.val live.val cs) (v2 : alloc.vec.Vec circuit.Round)
    (hv2 : List.Forall₂ RoundIs v2.val (cs.filterMap roundOf)) (c : check.Claims) (CS : List (Claim Fq)) (hc : ClaimsAre c CS)
    (opened : Slice U32) (u : List Fq) (hu : Holds opened.val u) (hul : u.length = (cs.flatMap partOf).length)
    (hCS : CS.length + (cs.flatMap partOf).length < 2 ^ 31) (i : Usize) :
    work.Work.take_loop ⟨0#usize, alloc.vec.Vec.len live⟩ i atts live none v2 c x opened 0#usize 0#usize ⦃ r =>
      r.1 = i ∧ r.2.2.2.1 = none ∧ Stand sharing.key.stock.a Is ns r.2.1.val r.2.2.1.val (fed cs u) ∧
        ClaimsAre r.2.2.2.2 (CS ++ claimsOf (cs.flatMap partOf) u) ⦄ := by
  unfold work.Work.take_loop
  have hl : live.val.length = cs.length := hS.2.1
  have hlen : (alloc.vec.Vec.len live).val = cs.length := by simp [hl]
  have hpre (j : ℕ) : ((cs.take j).flatMap partOf).length ≤ (cs.flatMap partOf).length := by
    have e := congrArg (fun l => (l.flatMap partOf).length) (List.take_append_drop j cs)
    simp only [List.flatMap_append, List.length_append] at e; omega
  refine spec_mono (index_loop _ (TakeAt sharing.key.stock.a Is ns atts.val live.val cs u i v2 CS) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl, hS.1, hS.2.1, fun b hb => absurd hb (Nat.not_lt_zero _), fun b _ => ⟨rfl, rfl⟩, by simpa [claimsOf] using hc,
      by simp, by simp⟩ ?_ ?_) fun r h => h
  · rintro j it it' ⟨i', v, v1, o, v2', c', at', k'⟩ hj e ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩
    simp only at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
    subst t1 t2 t3
    rw [hlen] at hj
    simp only [work.Work.take_loop.body, e, bind_tc_ok]
    obtain ⟨s, c0, hs, hc0, hlive, hask, hret⟩ := hS.asks hj
    obtain ⟨tv, tv1⟩ := t7 j.val le_rfl
    have ht := take_succ_getElem cs hj
    have hcj : cs[j.val] = c0 := by rw [List.getElem?_eq_getElem hj] at hc0; exact Option.some.inj hc0
    step as ⟨b, hb⟩
    have hb' : b = live.val.getD j.val false := by
      rw [hb, ← tv1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hp := hpre (j.val + 1)
    rw [ht, hcj, List.flatMap_append, List.length_append, List.flatMap_singleton] at hp
    split
    · rename_i hbt
      obtain ⟨r, k, rfl, hsz, -, htake⟩ := hask (hb' ▸ hbt)
      rw [partOf] at hp
      have hg := gatesOf_length r
      obtain ⟨x0, hx0, hxr⟩ := forall₂_at hv2 (filterMap_at roundOf cs hj (r := r) (by rw [hcj]; rfl))
      rw [← t10] at hx0
      obtain ⟨hk, hx0⟩ := List.getElem?_eq_some_iff.1 hx0
      step as ⟨r0, hr0⟩
      rw [hx0] at hr0; subst hr0
      refine spec_bind (hxr.opens (by omega)) fun size hsize => ?_
      step as ⟨r1, hr1⟩
      rw [hx0] at hr1; subst hr1
      have hcl : (CS ++ claimsOf ((cs.take j.val).flatMap partOf) u).length = CS.length + ((cs.take j.val).flatMap partOf).length := by
        rw [List.length_append, claimsOf, List.length_mapIdx]
      refine spec_bind (claims_add_spec t8 hxr hu (by omega) (by omega)) fun c1 hc1 => ?_
      step as ⟨i1, hi1⟩
      refine spec_bind (stretch hu at' i1 (by omega)) fun sl hsl => ?_
      rw [show i1.val - at'.val = (gatesOf r).length by omega, t9] at hsl
      refine spec_bind (take_one_spec ⟨i', v, v1, none, v2', c1⟩ x hsh rfl j sl (tv.trans hs)
        (htake sl _ hsl (by rw [List.length_take, List.length_drop]; omega))) ?_
      rintro ⟨l, _⟩ ⟨s', rfl, hl'⟩
      dsimp only
      step as ⟨_, back1, _, hback1⟩
      step as ⟨at1, hat1⟩
      have : k'.val ≤ j.val := by rw [t10]; exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
      step as ⟨k1, hk1⟩
      refine ⟨_, rfl, rfl, rfl, rfl, by simp [t4], by simp [hback1, t5], fun b hb s c hs' hc' => ?_, fun b hb => ?_, ?_, ?_, ?_⟩
      · simp only [hback1, alloc.vec.Vec.set_val_eq] at hs' ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
        · rw [List.getElem?_set_ne (by omega)] at hs'
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact t6 b h s c hs' hc'
        · rw [List.getElem?_set_self (by omega)] at hs'
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
          rw [fed_ask u hc0] at hc'
          cases hs'; cases hc'
          exact hl'
      · simp only [hback1, alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_ne (by omega), List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
        exact t7 b (by omega)
      · rw [ht, hcj, List.flatMap_append, List.flatMap_singleton, claimsOf_append, ← List.append_assoc, ← t9]
        exact hc1
      · rw [ht, hcj, List.flatMap_append, List.flatMap_singleton, List.length_append, partOf]; dsimp only; omega
      · rw [ht, hcj, List.filterMap_append, List.length_append]; dsimp only; rw [hk1, t10]; rfl
    · rename_i hbf
      have hf : live.val.getD j.val false = false := by rw [← hb']; simpa using hbf
      obtain rfl := hret hf
      refine ⟨_, rfl, rfl, rfl, rfl, t4, t5, fun b hb s c hs' hc' => ?_, fun b hb => t7 b (by omega), ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
        · exact t6 b h s c hs' hc'
        · rw [fed_ret u hc0] at hc'; cases hc'
          dsimp only; rw [tv1, hf]; rfl
      · rw [ht, hcj, List.flatMap_append, List.flatMap_singleton, partOf, List.append_nil]; exact t8
      · rw [ht, hcj, List.flatMap_append, List.flatMap_singleton, partOf, List.append_nil]; exact t9
      · rw [ht, hcj, List.filterMap_append, List.length_append]; dsimp only; rw [t10]; rfl
  · rintro it it' st e h
    simp only [work.Work.take_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := h
    rw [hlen, List.take_length] at t8
    refine ⟨t1, t2, ⟨by rw [t4, fed, List.length_mapIdx], by rw [t5, fed, List.length_mapIdx], fun b hb s c hs hc => ?_⟩, t8⟩
    exact t6 b (by rw [hlen]; simpa [fed] using hb) s c hs hc
end
end Refine.Gyre
