import Refine.Mqom.Spec.Coordinator
import Refine.Mqom.Proof.Parties
import Refine.Mqom.Proof.TreeCipher
/-! sharing.rs: the loops of `recover` -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold Faest.Thr.Shamir Rounds
open mqom_threshold.sharing

theorem sumL_concat {ι : Type} (l : List ι) (a : ι) (f : ι → K) : sumL (l ++ [a]) f = sumL l f + f a := by
  induction l with
  | nil => exact GF.add_comm ..
  | cons b l ih => rw [List.cons_append, sumL_cons, sumL_cons, ih, GF.add_assoc]

/-- Both lists have `len` entries, and those of `r` are those of `s` plus `f`. -/
def Added (r s : List K) (f : Nat → K) : Prop := r.length = s.length ∧ ∀ c < s.length, r.getD c 0 = s.getD c 0 + f c

theorem Added.refl (s : List K) {f} (h : ∀ c, f c = 0) : Added s s f := ⟨rfl, fun c _ => by rw [h, GF.add_zero]⟩
theorem Added.trans {r s u f g h} (a : Added s u f) (b : Added r s g) (e : ∀ c, h c = f c + g c) : Added r u h :=
  ⟨b.1.trans a.1, fun c hc => by rw [b.2 c (a.1 ▸ hc), a.2 c hc, e, GF.add_assoc]⟩

theorem add_multiple_spec (s : Slice K) (w : K) (v : Slice K) (h : s.val.length ≤ v.val.length) :
    add_multiple s w v ⦃ r => Added r.val s.val fun c => w * v.val.getD c 0 ⦄ := by
  unfold add_multiple add_multiple_loop
  refine index_loop _ (fun k (r : Slice K) => Added r.val s.val fun c => if c < k then w * v.val.getD c 0 else 0)
    _ _ _ _ (by simp) (.refl _ (by simp)) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi' : i.val < s.val.length := by simpa using hi
    simp only [add_multiple_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, by simp [*], fun c hc => ?_⟩
    have := h2 c hc
    by_cases hc' : c = i.val
    · subst hc'
      have : i.val < v.val.length := by omega
      simp_all [GF.add_zero]
    · simp_all [List.getElem?_set, Ne.symm hc', show c < i.val + 1 ↔ c < i.val by omega]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [add_multiple_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun c hc => by simp only [h2 c hc, show c < s.len.val by simpa using hc, ite_true]⟩

def parties (shares : Slice Share) : List Nat := shares.val.map (·.party.val)

@[step] theorem answered_spec (shares : Slice Share) (j : U8) :
    answered shares j ⦃ b => b = decide (j.val ∈ parties shares) ⦄ := by
  unfold answered answered_loop
  refine index_loop _ (fun k b => b = decide (j.val ∈ (shares.val.take k).map (·.party.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < shares.val.length := by simpa using hi
    simp only [answered_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append]
    step*
    simp [*, -List.map_take, -List.mem_map, UScalar.eq_equiv, eq_comm]
  · intro it it' r e hr
    simp [answered_loop.body, e, hr, parties]

@[step] theorem have_length_spec (shares : Slice Share) (len : Usize) :
    have_length shares len ⦃ b => b = decide (∀ s ∈ shares.val, s.values.val.length = len.val) ⦄ := by
  unfold have_length have_length_loop
  refine index_loop _ (fun k b => b = decide (∀ s ∈ shares.val.take k, s.values.val.length = len.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < shares.val.length := by simpa using hi
    simp only [have_length_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi']
    step*
    simp [hr, s_post, UScalar.eq_equiv, or_imp, forall_and, -List.take_append_getElem]
  · intro it it' r e hr
    simp [have_length_loop.body, e, hr]

@[step] theorem corrected_spec (s : Sharing) (h : s.threshold.val ≤ (ones s.holders).length + 1) :
    s.corrected ⦃ k => k.val = (ones s.holders).length + 1 - s.threshold.val ∧ k.val ≤ 33 ⦄ := by
  unfold Sharing.corrected
  step*

/-- The Lagrange coefficient of `j` among `q`. -/
def coeff (q : List Nat) (j : Nat) : K :=
  prodL (q.map pointOf) fun x => if x = pointOf j then 1 else x * (x + pointOf j).inverse

theorem coeff_spec (q : alloc.vec.Vec U8) (j : U8) : answer.weight q.deref j ⦃ r => r = coeff (q.val.map (·.val)) j.val ⦄ :=
  spec_mono (weight_spec _ _) fun r hr => by simp [hr, coeff, Function.comp_def]

def chunk (l : List K) (rows k : Nat) : List K := (l.drop (k * rows)).take rows

theorem quorum_loop (shares : Slice Share) (h : alloc.vec.Vec U8) (q) (hq : q.val = []) :
    Sharing.recover_loop0 ⟨0#usize, h.len⟩ shares h q ⦃ r =>
      r.val.map (·.val) = (h.val.map (·.val)).filter (· ∈ parties shares) ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ k ∧
    r.val.map (·.val) = ((h.val.take k).map (·.val)).filter (· ∈ parties shares)) _ _ _ _ (by simp) (by simp [hq]) ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    have hi' : i.val < h.val.length := by simpa using hi
    simp only [Sharing.recover_loop0.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append,
      List.filter_append]
    step*
    all_goals simp_all [-List.map_take, List.filter_cons]
    all_goals omega
  · rintro it it' r e ⟨-, hr⟩
    simp [Sharing.recover_loop0.body, e, hr]

theorem answers_loop (shares : Slice Share) (weighted : Bool) (q s : alloc.vec.Vec _)
    (hs : ∀ x ∈ shares.val, x.values.val.length = s.val.length) :
    Sharing.recover_loop1 ⟨0#usize, shares.len⟩ shares weighted q s ⦃ r => Added r.val s.val fun c => sumL shares.val fun x =>
      (if weighted then 1 else coeff (q.val.map (·.val)) x.party.val) * x.values.val.getD c 0 ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => Added r.val s.val fun c => sumL (shares.val.take k) fun x =>
    (if weighted then 1 else coeff (q.val.map (·.val)) x.party.val) * x.values.val.getD c 0)
    _ _ _ _ (by simp) (.refl _ fun _ => rfl) ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < shares.val.length := by simpa using hi
    have hl := hs _ (List.getElem_mem hi')
    have hw : (if weighted then tf_core.gf128.Gf128.ONE else do
        let s1 ← shares.index_usize i
        answer.weight q.deref s1.party) ⦃ w =>
        w = if weighted then 1 else coeff (q.val.map (·.val)) shares.val[i.val].party.val ⦄ := by
      split
      · step*
      · step as ⟨x, hx⟩
        rw [← hx]; exact coeff_spec ..
    simp only [Sharing.recover_loop1.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', sumL_concat]
    step with hw as ⟨w, hw⟩
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    step as ⟨x, hx⟩
    step with add_multiple_spec as ⟨y, hy⟩
    · simp only [hx, deref_val, hl]; exact hr.1.le
    exact ⟨_, rfl, hr.trans hy fun c => by simp [hw, hx]⟩
  · intro it it' r e hr
    simpa [Sharing.recover_loop1.body, e] using hr

variable {T : Type} (inst : core.ops.function.Fn T (Slice K) (alloc.vec.Vec K)) (f : T) (L : List K → List K) (rows len : Nat)

/-- On `rows` entries the closure computes `L`, which gives `len` entries. -/
def Computes : Prop := ∀ s : Slice K, s.val.length = rows → inst.call f s ⦃ v => v.val = L s.val ∧ v.val.length = len ⦄

variable {inst f L rows len}

theorem corrections_loop (hf : Computes inst f L rows len) (shares : Slice Share) (t n r : Usize) (h q s : alloc.vec.Vec _)
    (x : Slice K) (ht : 0 < t.val) (hn : t.val - 1 + n.val ≤ h.val.length) (hr : r.val = rows)
    (hx : x.val.length = n.val * rows) (hs : s.val.length = len) :
    Sharing.recover_loop2 inst ⟨0#usize, n⟩ t x f shares h q r s ⦃ y => Added y.val s.val fun c =>
      sumL (List.range n.val) fun k => let j := (h.val.map (·.val)).getD (t.val - 1 + k) 0
        if j ∈ parties shares then coeff (q.val.map (·.val)) j * (L (chunk x.val rows k)).getD c 0 else 0 ⦄ := by
  refine index_loop _ (fun m (y : alloc.vec.Vec K) => Added y.val s.val fun c =>
    sumL (List.range m) fun k => let j := (h.val.map (·.val)).getD (t.val - 1 + k) 0
      if j ∈ parties shares then coeff (q.val.map (·.val)) j * (L (chunk x.val rows k)).getD c 0 else 0)
    _ _ _ _ (by simp) (.refl _ fun _ => rfl) ?_ ?_
  · intro k it it' y hk e hy
    have h1 : (k.val + 1) * rows ≤ x.val.length := hx ▸ Nat.mul_le_mul_right _ hk
    have h2 := Nat.add_one_mul k.val rows
    have h3 := x.property
    simp only [Sharing.recover_loop2.body, e, bind_tc_ok, List.range_succ, sumL_concat]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨j, hj⟩
    have hj' : (h.val.map (·.val)).getD (t.val - 1 + k.val) 0 = j.val := by
      simp [hj, hb, ha, show t.val - 1 + k.val < h.val.length by omega]
    step as ⟨u, hu⟩
    split
    · step as ⟨i3, h4⟩
      step as ⟨i4, h5⟩
      step as ⟨i5, h6⟩
      step as ⟨z, hz, hz'⟩
      have hz : z.val = chunk x.val rows k.val := by simp [hz, chunk, List.slice, h4, h5, h6, hr, h2]
      have hc := hf z (by simp [hz, chunk]; omega)
      step with hc as ⟨v, hv, hv'⟩
      simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      step with coeff_spec as ⟨w, hw⟩
      step with add_multiple_spec as ⟨y', hy'⟩
      · simp only [deref_val, hv', ← hs]; exact hy.1.le
      exact ⟨_, rfl, hy.trans hy' fun c => by simp_all⟩
    · exact (spec_ok _).2 ⟨_, rfl, hy.trans (.refl _ fun _ => rfl) fun c => by simp_all⟩
  · intro it it' r e hr
    simpa [Sharing.recover_loop2.body, e] using hr

/-- The holders that have answered. -/
def present (s : Sharing) (shares : Slice Share) : List Nat := (ones s.holders).filter (· ∈ parties shares)

theorem recover_spec (hf : Computes inst f L rows len) (s : Sharing) (x : Slice K) (shares : Slice Share) (weighted : Bool)
    (ht : 0 < s.threshold.val) (ht' : s.threshold.val ≤ (ones s.holders).length)
    (hx : x.val.length = ((ones s.holders).length + 1 - s.threshold.val) * rows) :
    Sharing.recover inst s x f shares weighted ⦃ r =>
      (s.threshold.val ≤ (present s shares).length → (present s shares).length = shares.val.length →
        (∀ y ∈ shares.val, y.values.val.length = len) → ∃ v, r = .Ok v) ∧
      (∀ v, r = .Ok v → v.val.length = len ∧ ∀ c < len, v.val.getD c 0 = (L (.replicate rows 0)).getD c 0 +
        (sumL shares.val fun y => (if weighted then 1 else coeff (present s shares) y.party.val) * y.values.val.getD c 0) +
        sumL (List.range ((ones s.holders).length + 1 - s.threshold.val)) fun k =>
          let j := (ones s.holders).getD (s.threshold.val - 1 + k) 0
          if j ∈ parties shares then coeff (present s shares) j * (L (chunk x.val rows k)).getD c 0 else 0) ∧
      ∀ v, r = .Ok v → Quorate s shares ⦄ := by
  unfold Sharing.recover
  step as ⟨h, hh⟩
  step with quorum_loop as ⟨q, hq⟩
  · simp [alloc.vec.Vec.with_capacity]
  rw [hh] at hq
  have hl : q.val.length = (present s shares).length := by rw [present, ← hq, List.length_map]
  have hl' : h.val.length = (ones s.holders).length := by rw [← hh, List.length_map]
  split
  · exact (spec_ok _).2 ⟨fun _ => by scalar_tac, nofun, nofun⟩
  split
  · exact (spec_ok _).2 ⟨fun _ _ => by scalar_tac, nofun, nofun⟩
  have quorate : Quorate s shares := by
    have : (present s shares).length = shares.val.length := by scalar_tac
    refine ⟨by scalar_tac, .trans ?_ this⟩
    simp [present, ones, parties, List.countP_eq_length_filter, List.filter_filter, Bool.and_comm]
  step as ⟨n, hn, hn'⟩
  step as ⟨r, hr⟩
  have hr : r.val = rows := by rw [hr, Slice.len_val, Slice.length, hx, hn, Nat.mul_div_cancel_left _ (by omega)]
  step as ⟨g, hg⟩
  step as ⟨z, hz⟩
  · rfl
  have hc := hf z.deref (by simp [hz, hr])
  step with hc as ⟨v, hv, hv'⟩
  step as ⟨b, hb⟩
  split
  · step with answers_loop as ⟨a, ha⟩
    step as ⟨n', hn2, _⟩
    step with corrections_loop hf as ⟨y, hy⟩
    refine ⟨fun _ _ _ => ⟨_, rfl⟩, ?_, fun _ _ => quorate⟩
    rintro _ ⟨⟩
    refine ⟨hy.1.trans (ha.1.trans hv'), fun c hc => ?_⟩
    rw [hy.2 c (by rw [ha.1, hv']; exact hc), ha.2 c (hv' ▸ hc), hv, hq, hh, hn2]
    simp [hz, hr, hg, present]
  · exact (spec_ok _).2 ⟨fun _ _ h => by simp_all, nofun, nofun⟩

end Refine.Mqom
