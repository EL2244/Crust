import Refine.Gyre.Proof.WorkModel
import Refine.Gyre.Proof.Circuit
import Refine.Gyre.Proof.CheckParts
/-! # work.rs, one round: what the circuits ask -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

/-- The attempts and their flags stand at the circuits, with the sizes `ns` of the rounds left. -/
def Stand {β : Type} (a : mldsa.ring.Matrix) (Is : circuit.Ready → β → Prop) (ns : List ℕ) (atts : List circuit.Attempt)
    (live : List Bool) (cs : List (Circ Fq (Option β))) : Prop :=
  atts.length = cs.length ∧ live.length = cs.length ∧
  ∀ b < cs.length, ∀ s c, atts[b]? = some s → cs[b]? = some c → if live.getD b false then Attempts a Is ns c s else c = .ret none

section
variable {β : Type} {a : mldsa.ring.Matrix} {Is : circuit.Ready → β → Prop} {n : ℕ} {ns : List ℕ}

theorem Stand.asks {atts : List circuit.Attempt} {live : List Bool} {cs : List (Circ Fq (Option β))}
    (hS : Stand a Is (n :: ns) atts live cs) {b : ℕ} (hb : b < cs.length) :
    ∃ s c, atts[b]? = some s ∧ cs[b]? = some c ∧ (live.getD b false = true ↔ Asks c) ∧
      (live.getD b false = true → ∃ r k, c = .ask r k ∧ r.gates.length + r.plain.length = n ∧
        circuit.Attempt.ask s ⦃ x => RoundIs x r ⦄ ∧ ∀ (o : Slice U32) v, Holds o.val v → v.length = n →
          circuit.Attempt.take s a o ⦃ l s' => if l then Attempts a Is ns (k v) s' else k v = .ret none ⦄) ∧
      (live.getD b false = false → c = .ret none) := by
  obtain ⟨h1, h2, h3⟩ := hS
  obtain ⟨s, hs⟩ : ∃ s, atts[b]? = some s := ⟨atts[b], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c, hc⟩ : ∃ c, cs[b]? = some c := ⟨cs[b], List.getElem?_eq_getElem hb⟩
  have h := h3 b hb s c hs hc
  refine ⟨s, c, hs, hc, ?_, ?_, ?_⟩
  · cases hl : live.getD b false <;> rw [hl] at h <;> simp only [true_iff, Bool.false_eq_true, false_iff]
    · rintro ⟨r, k, rfl⟩; simp at h
    · cases c with
      | ret x => simp [Attempts, Follows] at h
      | ask r k => exact ⟨r, k, rfl⟩
  · intro hl; rw [hl] at h
    cases c with
    | ret x => simp [Attempts, Follows] at h
    | ask r k => exact ⟨r, k, rfl, h.1, h.2.1, h.2.2⟩
  · intro hl; rw [hl] at h; exact h

theorem take_succ_getElem {γ : Type} (l : List γ) {j : ℕ} (hj : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl

variable [Ext]
/-- The first loop of `ask` gathers the rounds of the circuits that ask, and their size. -/
theorem ask_rounds (v : alloc.vec.Vec circuit.Attempt) (v1 : alloc.vec.Vec Bool) (cs : List (Circ Fq (Option β)))
    (hS : Stand a Is (n :: ns) v.val v1.val cs) (hn : n ≤ 2 ^ 17) (hc64 : cs.length ≤ 64) :
    work.Work.ask_loop0 ⟨0#usize, alloc.vec.Vec.len v1⟩ v v1 none (alloc.vec.Vec.new circuit.Round) 0#usize ⦃ r =>
      List.Forall₂ RoundIs r.1.val (cs.filterMap roundOf) ∧ r.2.val = (cs.flatMap partOf).length ⦄ := by
  unfold work.Work.ask_loop0
  have hl : v1.val.length = cs.length := hS.2.1
  have hlen : (alloc.vec.Vec.len v1).val = cs.length := by simp [hl]
  refine spec_mono (index_loop _ (fun j (s : alloc.vec.Vec circuit.Round × Usize) =>
      List.Forall₂ RoundIs s.1.val ((cs.take j).filterMap roundOf) ∧ s.2.val = ((cs.take j).flatMap partOf).length ∧
      ((cs.take j).flatMap partOf).length ≤ j * n) (fun r : alloc.vec.Vec circuit.Round × Usize =>
      List.Forall₂ RoundIs r.1.val (cs.filterMap roundOf) ∧ r.2.val = (cs.flatMap partOf).length) _ _ _ (by simp)
      ⟨by simp, by simp, by simp⟩ ?_ ?_) fun r h => h
  · rintro j it it' ⟨rs, size⟩ hj e ⟨h1, h2, h3⟩
    rw [hlen] at hj
    simp only [work.Work.ask_loop0.body, e, bind_tc_ok]
    obtain ⟨s, c, hs, hc, hlive, hask, hret⟩ := hS.asks hj
    have hcj : cs[j.val] = c := by rw [List.getElem?_eq_getElem hj] at hc; exact Option.some.inj hc
    have ht := take_succ_getElem cs hj
    step as ⟨b, hb⟩
    have hb' : b = v1.val.getD j.val false := by rw [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hj)]; rfl
    split
    · rename_i hbt
      obtain ⟨r, k, rfl, hsz, hr, -⟩ := hask (hb' ▸ hbt)
      have hs' : v.val[j.val]? = some s := hs
      step as ⟨a1, ha1⟩
      have : a1 = s := by rw [List.getElem?_eq_getElem (by have := hS.1; omega)] at hs'; rw [ha1]; exact Option.some.inj hs'
      subst this
      refine spec_bind hr fun x hx => ?_
      have hxl : x.x.val.length + x.plain.val.length = n := by
        rw [hx.1.length, hx.2.2.2.length]; simpa using hsz
      refine spec_bind (round_opens x (by have := Usize.bounds_eq; scalar_tac)) fun i hi => ?_
      have hp : (partOf (Circ.ask r k)).length = n := by simp [partOf, gatesOf, hsz]
      have hb3 : ((cs.take j.val).flatMap partOf).length + n ≤ (j.val + 1) * n := by rw [Nat.succ_mul]; omega
      step as ⟨size1, hs1⟩
      step as ⟨v3, hv3⟩
      · have := h1.length_eq; have : (List.filterMap roundOf (List.take j.val cs)).length ≤ 64 :=
          (List.length_filterMap_le _ _).trans ((List.length_take_le' _ _).trans hc64)
        have := Usize.bounds_eq; scalar_tac
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [hv3, ht, hcj, List.filterMap_append]
        simp only [List.filterMap_cons, roundOf, List.filterMap_nil]
        exact List.rel_append h1 (.cons hx .nil)
      · rw [hs1, hi, hxl, h2, ht, hcj, List.flatMap_append, List.length_append]; simp [hp]
      · rw [ht, hcj, List.flatMap_append, List.length_append]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hp]; omega
    · rename_i hbf
      have hcr := hret (by rw [← hb']; simpa using hbf)
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [ht, hcj, hcr, List.filterMap_append]
        simp only [List.filterMap_cons, roundOf, List.filterMap_nil, List.append_nil]; exact h1
      · rw [ht, hcj, hcr, List.flatMap_append]
        simp only [partOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact h2
      · rw [ht, hcj, hcr, List.flatMap_append]; simp only [partOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [Nat.succ_mul]; omega
  · rintro it it' ⟨rs, size⟩ e ⟨h1, h2, -⟩
    simp only [work.Work.ask_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_, ?_⟩ <;> rw [hlen, List.take_length] at * <;> assumption

theorem flatMap_partOf (cs : List (Circ Fq (Option β))) : cs.flatMap partOf = (cs.filterMap roundOf).flatMap gatesOf := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [List.flatMap_cons, List.filterMap_cons, partOf, roundOf, ih, List.nil_append]
/-- The values that one round opens: `x y - l` for each gate, then the plain values. -/
def sums (l : List (Fq × Fq × Fq)) : List Fq := l.map fun g => g.1 * g.2.1 - g.2.2
theorem sums_gatesOf (r : Round Fq) : sums (gatesOf r) = sums r.gates ++ r.plain := by
  simp [sums, gatesOf, Function.comp_def]

/-- The products of one round, less the masks. -/
theorem ask_gates (x : circuit.Round) (r : Round Fq) (hx : RoundIs x r) (loc : field.Shares) (m : List Fq)
    (hm : Holds loc.val m) (hb : m.length + r.gates.length ≤ 2 ^ 30) :
    work.Work.ask_loop1_loop0 ⟨0#usize, alloc.vec.Vec.len x.x⟩ loc x.x x.y x.l ⦃ l => Holds l.val (m ++ sums r.gates) ⦄ := by
  unfold work.Work.ask_loop1_loop0
  obtain ⟨h1, h2, h3, -⟩ := hx
  have e1 := h1.length; have e2 := h2.length; have e3 := h3.length
  simp only [List.length_map] at e1 e2 e3
  have hlen : (alloc.vec.Vec.len x.x).val = r.gates.length := by simp [e1]
  refine spec_mono (index_loop _ (fun j (s : field.Shares × field.Shares × field.Shares) =>
      Holds s.1.val (m ++ sums (r.gates.take j)) ∧ s.2.1 = x.y ∧ s.2.2 = x.l) (fun l : field.Shares => Holds l.val (m ++ sums r.gates))
      _ _ _ (by simp) ⟨by simpa [sums] using hm, rfl, rfl⟩ ?_ ?_) fun l h => h
  · rintro j it it' ⟨s, s1, s2⟩ hj e ⟨k1, rfl, rfl⟩
    rw [hlen] at hj
    simp only [work.Work.ask_loop1_loop0.body, e, bind_tc_ok]
    have g1 := h1.place (i := j.val) (by simpa using hj)
    have g2 := h2.place (i := j.val) (by simpa using hj)
    have g3 := h3.place (i := j.val) (by simpa using hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at g1 g2 g3
    rw [getElem!_pos _ _ (by omega)] at g1 g2 g3
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    rw [← ha1] at g1; rw [← ha2] at g2
    refine spec_bind (mul_is g1 g2) fun a3 h3' => ?_
    step as ⟨a4, ha4⟩
    rw [← ha4] at g3
    refine spec_bind (sub_is h3' g3) fun a5 h5 => ?_
    have := k1.length; simp [sums] at this
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    rw [hv1, take_succ_getElem _ hj, sums, List.map_append, ← sums, ← List.append_assoc]
    exact k1.push h5
  · rintro it it' ⟨s, s1, s2⟩ e ⟨k1, -, -⟩
    simp only [work.Work.ask_loop1_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [hlen, List.take_length] at k1

/-- The second loop of `ask` forms the local values of all rounds. -/
theorem ask_local (rs : alloc.vec.Vec circuit.Round) (Rs : List (Round Fq)) (h : List.Forall₂ RoundIs rs.val Rs)
    (loc : field.Shares) (hl : loc.val = []) (hb : (Rs.flatMap gatesOf).length ≤ 2 ^ 27) :
    work.Work.ask_loop1 ⟨0#usize, alloc.vec.Vec.len rs⟩ rs loc ⦃ l => Holds l.val (sums (Rs.flatMap gatesOf)) ⦄ := by
  unfold work.Work.ask_loop1
  have hlen : (alloc.vec.Vec.len rs).val = Rs.length := by simp [h.length_eq]
  refine spec_mono (index_loop _ (fun j (s : field.Shares) => Holds s.val (sums ((Rs.take j).flatMap gatesOf)))
      (fun l : field.Shares => Holds l.val (sums (Rs.flatMap gatesOf))) _ _ _ (by simp) (by simp [hl, sums, Holds, nats]) ?_ ?_)
    fun l h => h
  · rintro j it it' s hj e k1
    rw [hlen] at hj
    simp only [work.Work.ask_loop1.body, e, bind_tc_ok]
    have hj' : j.val < rs.val.length := by rw [h.length_eq]; exact hj
    step as ⟨x, hx⟩
    have hxr : RoundIs x Rs[j.val] := by rw [hx]; exact (List.forall₂_iff_get.1 h).2 _ _ _
    have hgl : ((Rs.take j.val).flatMap gatesOf).length + (gatesOf Rs[j.val]).length ≤ 2 ^ 27 := by
      refine le_trans ?_ hb
      have e := congrArg (fun l => (l.flatMap gatesOf).length) (List.take_append_drop (j.val + 1) Rs)
      simp only [List.flatMap_append, List.length_append] at e
      rw [take_succ_getElem _ hj, List.flatMap_append, List.length_append] at e
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at e
      omega
    have hgl' : (sums ((Rs.take j.val).flatMap gatesOf)).length + (sums (gatesOf Rs[j.val])).length ≤ 2 ^ 27 := by
      simpa [sums] using hgl
    have hxl := hxr.1.length; have hpl := hxr.2.2.2.length
    simp only [List.length_map] at hxl
    refine spec_bind (ask_gates x Rs[j.val] hxr s _ k1 (by simp [sums, gatesOf] at hgl ⊢; omega)) fun l1 hl1 => ?_
    have hl1l := hl1.length; simp only [sums, List.length_append, List.length_map] at hl1l
    refine spec_bind (extend_spec' core.clone.CloneU32 (fun _ => rfl) l1 _ (by
      simp only [sums, gatesOf, List.length_append, List.length_map] at hgl
      rw [deref_val, hl1l, hpl]; have := Usize.bounds_eq; scalar_tac)) fun v2 hv2 => ?_
    refine ⟨_, rfl, ?_⟩
    rw [hv2, deref_val, take_succ_getElem _ hj, List.flatMap_append, List.flatMap_singleton, sums, List.map_append, ← sums, ← sums,
      sums_gatesOf, ← List.append_assoc]
    exact hl1.append hxr.2.2.2
  · rintro it it' s e k1
    simp only [work.Work.ask_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [hlen, List.take_length] at k1
end
end Refine.Gyre
