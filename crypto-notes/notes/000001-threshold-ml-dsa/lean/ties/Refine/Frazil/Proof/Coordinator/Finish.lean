import Refine.Frazil.Proof.Coordinator.Ends
/-! # The end of a list -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext] {p : Profile}

omit X in
theorem ends_eq (g : Group) (b : Board) (f : Live) (k : ℕ) : b.ends g f k =
    ((f.positions.zipIdx.reverse).foldl (fun (b : Board) (x : (Ident × Ident) × ℕ) =>
        if Three g.profile ∧ x.2 < max k (f.named + f.asked) then (if x.2 < k then b.spend 0 x.1.1 else b).spend 1 x.1.2
        else if x.2 < k then b.spend 0 x.1.1 else b)
      { b with attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
               kits := (if Three g.profile then (f.positions.drop (max k (f.named + f.asked))).map Prod.snd else []) ++ b.kits }).spend
      2 f.coin := by
  unfold Board.ends; rfl
theorem spend_at_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n + 13 < 2 ^ 50) (hr : Ends p r f) (i keep : Usize)
    (hi : i.val < f.positions.length) :
    Coordinator.spend_at c r i keep ⦃ c' => Moved c c' (
      if Three c.group.profile ∧ i.val < max keep.val (f.named + f.asked) then
        (if i.val < keep.val then b.spend 0 f.positions[i.val].1 else b).spend 1 f.positions[i.val].2
      else if i.val < keep.val then b.spend 0 f.positions[i.val].1 else b) ⦄ := by
  unfold Coordinator.spend_at
  have hl : i.val < r.positions.val.length := by have := congrArg List.length hr.positions; simp [pairs] at this; omega
  have hx : ∀ (hi' : i.val < r.positions.val.length), ident (r.positions.val[i.val]'hi').1 = f.positions[i.val].1 ∧
      ident (r.positions.val[i.val]'hi').2 = f.positions[i.val].2 := by
    intro hi'
    have := congrArg (fun l => l[i.val]?) hr.positions
    simp only [pairs, List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at this
    rw [← this]; exact ⟨rfl, rfl⟩
  by_cases hk : i < keep
  · rw [if_pos hk]
    step as ⟨p, hpq⟩
    obtain ⟨p1, p2⟩ := p
    have hp : p1 = (r.positions.val[i.val]'hl).1 := by rw [← hpq]
    step with spend_spec W h hn (by omega) 0#usize (by decide) p1 as ⟨c1, hc1⟩
    step with three_of c1 as ⟨t, ht⟩
    have hg : c1.group = c.group := hc1.2.1
    rw [hg] at ht
    have hk' : i.val < keep.val := hk
    have h1 : Room (n + 13) (b.spend 0 f.positions[i.val].1) := room_spend hn _ _
    have hid := (hx hl).1
    rw [show ident p1 = f.positions[i.val].1 by rw [hp, hid]] at hc1
    by_cases h3 : Three c.group.profile
    · rw [if_pos (ht.2 h3), if_pos hk, if_pos ⟨h3, by omega⟩, if_pos hk']
      step as ⟨p', q', hpq'⟩
      have hq : q' = (r.positions.val[i.val]'hl).2 := by rw [← hpq']
      have := spend_spec W hc1.1 h1 (by omega) 1#usize (by decide) q'
      rw [show ident q' = f.positions[i.val].2 by rw [hq, (hx hl).2], show ((1#usize : Usize).val) = 1 from rfl] at this
      exact spec_mono this fun c' hc' => hc1.trans hc'
    · have htf : t = false := by cases t <;> simp_all
      rw [htf, if_neg (show ¬ (Three c.group.profile ∧ i.val < max keep.val (f.named + f.asked)) from fun h => h3 h.1), if_pos hk']
      simp only [Bool.false_eq_true, if_false, spec_ok]
      exact hc1
  · rw [if_neg hk]
    simp only [bind_tc_ok]
    step with three_of c as ⟨t, ht⟩
    have hk' : ¬ i.val < keep.val := hk
    rw [if_neg hk']
    by_cases h3 : Three c.group.profile
    · rw [if_pos (ht.2 h3), if_neg hk]
      have hn' : r.named.val + r.asked.val ≤ 32 := by have := hr.order; rw [hr.named, hr.asked]; omega
      step as ⟨s1, hs1⟩
      by_cases h2 : i.val < f.named + f.asked
      · rw [if_pos (show i < s1 by show i.val < s1.val; rw [hs1, hr.named, hr.asked]; exact h2), if_pos ⟨h3, by omega⟩]
        step as ⟨p', q', hpq'⟩
        have hq : q' = (r.positions.val[i.val]'hl).2 := by rw [← hpq']
        have := spend_spec W h hn (by omega) 1#usize (by decide) q'
        rw [show ident q' = f.positions[i.val].2 by rw [hq, (hx hl).2], show ((1#usize : Usize).val) = 1 from rfl] at this
        exact this
      · rw [if_neg (show ¬ i < s1 by show ¬ i.val < s1.val; rw [hs1, hr.named, hr.asked]; exact h2),
          if_neg (show ¬ (Three c.group.profile ∧ i.val < max keep.val (f.named + f.asked)) from fun h => h2 (by have := h.2; omega)), spec_ok]
        exact Moved.refl h
    · have htf : t = false := by cases t <;> simp_all
      rw [htf, if_neg (show ¬ (Three c.group.profile ∧ i.val < max keep.val (f.named + f.asked)) from fun h => h3 h.1)]
      simp only [Bool.false_eq_true, if_false, spec_ok]
      exact Moved.refl h
theorem end_loop0_spec (v : alloc.vec.Vec (view.Name × view.Name)) (three : Bool) (masked keep : Usize)
    (hk : keep.val ≤ v.val.length) :
    Coordinator.end_loop0 ⟨keep, v.len⟩ v three masked (alloc.vec.Vec.new view.Name) (alloc.vec.Vec.new view.Name) ⦃ r =>
      r.1.val = (v.val.drop keep.val).map Prod.fst ∧
      r.2.val = if three then (v.val.drop (max keep.val masked.val)).map Prod.snd else [] ⦄ := by
  unfold Coordinator.end_loop0
  refine index_loop _ (fun i (st : Bool × alloc.vec.Vec view.Name × alloc.vec.Vec view.Name) => keep.val ≤ i ∧ st.1 = three ∧
      st.2.1.val = ((v.val.take i).drop keep.val).map Prod.fst ∧
      st.2.2.val = if three then ((v.val.take i).drop (max keep.val masked.val)).map Prod.snd else []) _ _ _ _ hk ?_ ?_ ?_
  · refine ⟨le_rfl, rfl, ?_, ?_⟩
    · simp [List.drop_eq_nil_of_le (by simp : (v.val.take keep.val).length ≤ keep.val)]
    · split_ifs <;> simp [List.drop_eq_nil_of_le (by simp; try omega : (v.val.take keep.val).length ≤ max keep.val masked.val)]
  · rintro i it it' ⟨t, A, K⟩ hi en ⟨hki, h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1
    unfold Coordinator.end_loop0.body
    simp only [en, bind_tc_ok]
    have hi' : i.val < v.val.length := by scalar_tac
    have hA : A.val.length ≤ i.val := by rw [h2]; simp; try omega
    step as ⟨p, p2, hpp⟩
    step as ⟨A1, hA1⟩
    have hdrop : (v.val.take (i.val + 1)).drop keep.val = (v.val.take i.val).drop keep.val ++ [v.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.drop_append_of_le_length (by simp; omega)]
    have hpv : p = (v.val[i.val]).1 := by rw [← hpp]
    have hA' : A1.val = ((v.val.take (i.val + 1)).drop keep.val).map Prod.fst := by
      simp only [hA1, h2, hdrop, List.map_append, List.map_cons, List.map_nil, hpv]
    split
    · rename_i ht
      split
      · rename_i hm
        have hm' : masked.val ≤ i.val := hm
        step as ⟨q1, q, hqq⟩
        have hqv : q = (v.val[i.val]).2 := by rw [← hqq]
        have hK : K.val.length ≤ i.val := by rw [h3, if_pos ht]; simp; try omega
        step as ⟨K1, hK1⟩
        refine ⟨_, rfl, by omega, ht.symm, hA', ?_⟩
        rw [if_pos ht] at h3
        show K1.val = _
        rw [hK1, h3]
        have hdrop2 : (v.val.take (i.val + 1)).drop (max keep.val masked.val) =
            (v.val.take i.val).drop (max keep.val masked.val) ++ [v.val[i.val]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
            List.drop_append_of_le_length (by simp; omega)]
        simp only [hdrop2, List.map_append, List.map_cons, List.map_nil, hqv]
      · rename_i hm
        have hm' : i.val < masked.val := by simp only [ge_iff_le, not_le] at hm; exact hm
        refine ⟨_, rfl, by omega, ht.symm, hA', ?_⟩
        rw [if_pos ht] at h3
        show K.val = _
        rw [h3, List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    · rename_i ht
      refine ⟨_, rfl, by omega, by simp_all, hA', ?_⟩
      rw [if_neg ht] at h3
      simp only [if_neg ht]
      exact h3
  · rintro it it' ⟨t, A, K⟩ en ⟨-, h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold Coordinator.end_loop0.body
    simp only [en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [h2, List.take_of_length_le (by simp)]
    · rw [h3, List.take_of_length_le (by simp)]
/-- One turn of the spends at the end of a list. -/
def endStep (g : Group) (f : Live) (k : ℕ) (b : Board) (x : (Ident × Ident) × ℕ) : Board :=
  if Three g.profile ∧ x.2 < max k (f.named + f.asked) then (if x.2 < k then b.spend 0 x.1.1 else b).spend 1 x.1.2
  else if x.2 < k then b.spend 0 x.1.1 else b
omit X in
theorem zipIdx_reverse_get {α : Type} (l : List α) (j : ℕ) (hj : j < l.length) :
    (l.zipIdx.reverse)[j]'(by simp; exact hj) = (l[l.length - 1 - j]'(by omega), l.length - 1 - j) := by
  rw [List.getElem_reverse]
  simp [List.getElem_zipIdx]
omit X in
theorem room_endStep {m : ℕ} {B : Board} (h : Room m B) (g : Group) (f : Live) (k : ℕ) (x : (Ident × Ident) × ℕ) :
    Room (m + 26) (endStep g f k B x) := by
  unfold endStep
  have a1 : Room (m + 13) (if x.2 < k then B.spend 0 x.1.1 else B) := by
    by_cases c1 : x.2 < k
    · rw [if_pos c1]; exact room_spend h _ _
    · rw [if_neg c1]; exact Room.mono h (by omega : m ≤ m + 13)
  by_cases c2 : Three g.profile ∧ x.2 < max k (f.named + f.asked)
  · rw [if_pos c2]; exact Room.mono (room_spend a1 _ _) (by omega : m + 13 + 13 ≤ m + 26)
  · rw [if_neg c2]; exact Room.mono a1 (by omega : m + 13 ≤ m + 26)
theorem end_loop1_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n + 26 * 16 + 13 < 2 ^ 50) (hr : Ends p r f)
    (keep : Usize) :
    Coordinator.end_loop1 ⟨0#usize, r.positions.len⟩ c r.coin r.positions r.first r.d r.shown r.chains r.picks r.named r.asked
      r.opened r.sealed r.index r.zeros r.due keep r.positions.len ⦃ c' => Moved c c' ((f.positions.zipIdx.reverse).foldl (endStep c.group f keep.val) b) ∧
        Room (n + 26 * 16) ((f.positions.zipIdx.reverse).foldl (endStep c.group f keep.val) b) ⦄ := by
  have hl : r.positions.val.length = f.positions.length := by have := congrArg List.length hr.positions; simpa [pairs] using this
  have h16 := hr.order.2
  have hlen' : r.positions.len.val = f.positions.length := by rw [← hl]; simp
  unfold Coordinator.end_loop1
  refine index_loop _ (fun j c' => Moved c c' (((f.positions.zipIdx.reverse).take j).foldl (endStep c.group f keep.val) b) ∧
      Room (n + 26 * j) (((f.positions.zipIdx.reverse).take j).foldl (endStep c.group f keep.val) b)) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by simpa using Moved.refl h, by simpa using hn⟩
  · rintro j it it' c' hj en ⟨h1, h2⟩
    unfold Coordinator.end_loop1.body
    simp only [en, bind_tc_ok]
    have hj' : j.val < f.positions.length := by rw [← hl]; scalar_tac
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = f.positions.length - 1 - j.val := by rw [hi4, hi3, hlen']
    have := spend_at_spec W h1.1 h2 (by omega) (hr) i4 keep (by omega)
    rw [show c'.group = c.group from h1.2.1] at this
    apply spec_bind this
    intro c'' hc''
    rw [spec_ok]
    refine ⟨_, rfl, ?_⟩
    have ht : ((f.positions.zipIdx.reverse).take (j.val + 1)) = (f.positions.zipIdx.reverse).take j.val ++
        [(f.positions[f.positions.length - 1 - j.val]'(by omega), f.positions.length - 1 - j.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), zipIdx_reverse_get _ _ hj', Option.toList_some]
    rw [ht, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [hi4'] at hc''
    exact ⟨h1.trans hc'', Room.mono (room_endStep h2 _ _ _ _) (by omega)⟩
  · rintro it it' c' en ⟨h1, h2⟩
    unfold Coordinator.end_loop1.body
    simp only [en, bind_tc_ok, spec_ok]
    have : (f.positions.zipIdx.reverse).take r.positions.len.val = f.positions.zipIdx.reverse :=
      List.take_of_length_le (by simp; omega)
    rw [this] at h1 h2
    exact ⟨_, rfl, h1, h2.mono (by omega)⟩
theorem put_first_spec (free names : alloc.vec.Vec view.Name) (h : names.val.length + free.val.length ≤ Usize.max) :
    coordinator.put_first free names ⦃ r => r.val = names.val ++ free.val ⦄ := by
  unfold coordinator.put_first
  have := extend_spec' view.Name.Insts.CoreCloneClone (fun x => by simp [view.Name.Insts.CoreCloneClone, view.Name.Insts.CoreCloneClone.clone]) names free.deref
    (by simpa [deref_val] using h)
  simpa [deref_val] using this
omit X in
theorem moved_free {c b} (h : At c b) (a : Std.Array (alloc.vec.Vec view.Name) 3#usize) (A K : List Ident)
    (ha : a.val.map idents = [A ++ b.attempts, K ++ b.kits, b.coins]) :
    Moved c { c with free := a } { b with attempts := A ++ b.attempts, kits := K ++ b.kits } := by
  obtain ⟨fx, ⟨p1, p2, p3, p4, p5, p6, p7⟩, fm, pb, pr, pf⟩ := h
  exact ⟨⟨fx, ⟨p1, p2, ha.symm, p4, p5, p6, p7⟩, fm, pb, pr, { pf with }⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem end_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 49) (hr : Ends p r f) (k : Usize) (hk : k.val ≤ f.positions.length) :
    Coordinator.end c r k ⦃ c' => Moved c c' (b.ends c.group f k.val) ⦄ := by
  have hl : r.positions.val.length = f.positions.length := by have := congrArg List.length hr.positions; simpa [pairs] using this
  have h16 := hr.order.2
  have hfr := h.plain.2.2.1
  have hfl : c.free.val.length = 3 := c.free.property
  unfold Coordinator.end
  step with three_of c as ⟨t, ht⟩
  step as ⟨masked, hm⟩
  · rw [hr.named, hr.asked]; have := hr.order.1; scalar_tac
  have hmv : masked.val = f.named + f.asked := by rw [hm, hr.named, hr.asked]
  step with end_loop0_spec r.positions t masked k (by omega) as ⟨A, K, hA, hK⟩
  obtain ⟨F0, F1, F2, hF⟩ : ∃ F0 F1 F2, c.free.val = [F0, F1, F2] := by
    match hf : c.free.val, hfl with
    | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
  rw [hF] at hfr
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfr
  obtain ⟨hb0, hb1, hb2⟩ := hfr
  have hAl : A.val.length ≤ 16 := by rw [hA]; simp; omega
  have hKl : K.val.length ≤ 16 := by rw [hK]; split_ifs <;> simp <;> omega
  have hF0 : F0.val.length < n := by have := hn.2.1 b.attempts (by simp); rw [hb0] at this; simpa [idents] using this
  have hF1 : F1.val.length < n := by have := hn.2.1 b.kits (by simp); rw [hb1] at this; simpa [idents] using this
  step as ⟨v0, back0, hv0, hback0⟩
  have hv0' : v0 = F0 := by rw [hv0]; simp [hF]
  subst hv0'
  step with put_first_spec v0 A (by rw [umax W]; omega) as ⟨w0, hw0⟩
  step as ⟨v2, back1, hv2, hback1⟩
  have hv2' : v2 = F1 := by rw [hv2, hback0]; simp [Std.Array.set_val_eq, hF]
  subst hv2'
  step with put_first_spec v2 K (by rw [umax W]; omega) as ⟨w1, hw1⟩
  have ha1 : (back1 w1).val = [w0, w1, F2] := by rw [hback1, hback0]; simp [Std.Array.set_val_eq, hF]
  have hpos : pairs r.positions.val = f.positions := hr.positions
  have hA' : idents A = (f.positions.drop k.val).map Prod.fst := by
    rw [idents, hA, ← hpos]; simp [pairs, List.map_drop, Function.comp_def]
  have hK' : idents K = if Three c.group.profile then (f.positions.drop (max k.val (f.named + f.asked))).map Prod.snd else [] := by
    rw [idents, hK, ← hmv, ← hpos]
    by_cases h3 : Three c.group.profile
    · rw [if_pos (ht.2 h3), if_pos h3]; simp [pairs, List.map_drop, Function.comp_def]
    · rw [if_neg (fun e => h3 (ht.1 e)), if_neg h3]; simp
  have e0 : idents w0 = (f.positions.drop k.val).map Prod.fst ++ b.attempts := by
    rw [hb0, ← hA']; simp only [idents, hw0, List.map_append]
  have e1 : idents w1 = (if Three c.group.profile then (f.positions.drop (max k.val (f.named + f.asked))).map Prod.snd else []) ++ b.kits := by
    rw [hb1, ← hK']; simp only [idents, hw1, List.map_append]
  have hM := moved_free h (back1 w1) _ _ (by rw [ha1]; simp only [List.map_cons, List.map_nil]; rw [e0, e1, hb2])
  have hR := room_free hn ((f.positions.drop k.val).map Prod.fst)
    (if Three c.group.profile then (f.positions.drop (max k.val (f.named + f.asked))).map Prod.snd else [])
    (by simp; omega) (by split_ifs <;> simp; omega)
  step with end_loop1_spec W hM.1 hR (by omega) hr k as ⟨c3, hc3, hr3⟩
  have := spend_spec W hc3.1 hr3 (by omega) 2#usize (by decide) r.coin
  rw [show ident r.coin = f.coin from hr.coin, show ((2#usize : Usize).val) = 2 from rfl] at this
  rw [ends_eq]
  exact spec_mono this fun c' hc' => hM.trans (hc3.trans hc')
omit X in
theorem owned_set_append {o : alloc.vec.Vec (alloc.vec.Vec U8)} {j : ℕ} (hj : j < o.val.length) (w : alloc.vec.Vec U8) (x : Bytes)
    (hw : bytes w.val = bytes (o.val[j]).val ++ x) : owned (o.val.set j w) = (owned o.val).modify j (· ++ x) := by
  apply List.ext_getElem (by simp [owned])
  intro k h1 h2
  simp only [owned, List.getElem_map, List.getElem_set, List.getElem_modify]
  by_cases hk : j = k
  · subst hk; simp [hw]
  · simp [hk, show ¬ k = j from fun e => hk e.symm]
omit X in
theorem zipIdx_take_succ {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (l.zipIdx.take (i + 1)) = l.zipIdx.take i ++ [(l[i], i)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hi)]
  simp [List.getElem_zipIdx]
omit X in
theorem length_modfold (l : List (ℕ × ℕ)) (F : ℕ → Bytes) (o : List Bytes) :
    (l.foldl (fun o y => o.modify y.1 (· ++ F y.2)) o).length = o.length := by
  induction l generalizing o with
  | nil => rfl
  | cons y l ih => simp [ih]
omit X in
theorem bound_modfold (l : List (ℕ × ℕ)) (F : ℕ → Bytes) (L : ℕ) (hF : ∀ i, (F i).length ≤ L) (o : List Bytes) (m : ℕ)
    (ho : ∀ y ∈ o, y.length < m) : ∀ y ∈ l.foldl (fun o y => o.modify y.1 (· ++ F y.2)) o, y.length < m + L * l.length := by
  induction l generalizing o m with
  | nil => intro y hy; simpa using ho y hy
  | cons x l ih =>
    intro y hy
    simp only [List.foldl_cons, List.length_cons] at hy ⊢
    have := ih _ (m + L) (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      rw [List.getElem_modify]
      have := ho (o[i]'(by simpa using hi)) (List.getElem_mem _)
      split_ifs <;> simp <;> have := hF x.2 <;> omega) y hy
    ring_nf at this ⊢; omega
theorem signers_spec {c b} (h : At c b) : Coordinator.signers c ⦃ r => nats r.val = b.task.elim [] (rising ·.1) ⦄ := by
  unfold Coordinator.signers
  have e := h.plain.2.2.2.2.2.2
  split
  · rename_i hn; rw [hn] at e; rw [spec_ok, e]; simp [nats]
  · rename_i p hp; rw [hp] at e; rw [e]; simp only [Option.map_some, Option.elim]
    exact members_spec _
/-- What the loops that owe entries to signers have done after i of them. -/
def Owing (c : Coordinator) (b : Board) (all : List ℕ) (F : ℕ → Bytes) (i : ℕ) (c' : Coordinator) : Prop :=
  ∃ o, c' = { c with owed := o } ∧ owned o.val = ((all.zipIdx.take i).foldl (fun o y => o.modify y.1 (· ++ F y.2)) b.owed)
omit X in
theorem owing_len {c b all F i c'} (hc : Owing c b all F i c') : ∃ o, c' = { c with owed := o } ∧ o.val.length = b.owed.length := by
  obtain ⟨o, rfl, ho⟩ := hc
  refine ⟨o, rfl, ?_⟩
  have := congrArg List.length ho; simp only [owned, List.length_map, length_modfold] at this; exact this
omit X in
theorem owing_next {c b} {all : List ℕ} {F : ℕ → Bytes} {i : ℕ} (hi : i < all.length) {o : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hc : Owing c b all F i { c with owed := o }) (j : Usize) (hjv : j.val = all[i]) (hj : j.val < o.val.length) (w : alloc.vec.Vec U8)
    (hw : bytes w.val = bytes (o.val[j.val]).val ++ F i) (back : alloc.vec.Vec U8 → alloc.vec.Vec (alloc.vec.Vec U8))
    (hback : back = o.set j) :
    Owing c b all F (i + 1) { c with owed := back w } := by
  obtain ⟨o', e, ho⟩ := hc
  have : o' = o := by have := congrArg Coordinator.owed e; simpa using this.symm
  subst this
  refine ⟨back w, rfl, ?_⟩
  rw [hback, alloc.vec.Vec.set_val_eq, owned_set_append hj w (F i) hw, ho, zipIdx_take_succ hi, List.foldl_append, List.foldl_cons,
    List.foldl_nil, hjv]
omit X in
theorem owing_bound {c b n} (hn : Room n b) {all : List ℕ} {F : ℕ → Bytes} (hF : ∀ i, (F i).length ≤ 128) {i : ℕ} (hi : i ≤ 32)
    {o : alloc.vec.Vec (alloc.vec.Vec U8)} (hc : Owing c b all F i { c with owed := o }) :
    ∀ y ∈ o.val, y.val.length < n + 128 * 32 := by
  obtain ⟨o', e, ho⟩ := hc
  have : o' = o := by have := congrArg Coordinator.owed e; simpa using this.symm
  subst this
  intro y hy
  have hb := bound_modfold (all.zipIdx.take i) F 128 hF b.owed n hn.2.2.2 (bytes y.val)
    (by rw [← ho]; exact List.mem_map.2 ⟨y, hy, rfl⟩)
  have h32 : 128 * (all.zipIdx.take i).length ≤ 128 * 32 := Nat.mul_le_mul_left _ (by simp; omega)
  simp [bytes] at hb; omega
theorem owing_moved {c b} (h : At c b) {all : List ℕ} (hall : all = b.task.elim [] (rising ·.1)) {F : ℕ → Bytes} {c'}
    (hc : Owing c b all F all.length c') : Moved c c' (b.oweSigners F) := by
  obtain ⟨o, rfl, ho⟩ := hc
  rw [List.take_of_length_le (by simp)] at ho
  have := moved_owed h o _ ho (length_modfold _ _ _)
  simp only [Board.oweSigners, ← hall]
  exact this
omit X in
theorem task_signers {c b} (h : At c b) : ∀ j ∈ b.task.elim [] (rising ·.1), j < b.owed.length := by
  intro j hj
  rw [h.fit.owed]
  rcases ht : b.task with _ | ⟨S, μ⟩
  · rw [ht] at hj; simp [Option.elim] at hj
  · rw [ht] at hj; simp only [Option.elim] at hj
    exact rising_lt (h.fit.task _ ht).1 hj
omit X in
theorem task_signers_le {b : Board} : (b.task.elim [] (rising ·.1)).length ≤ 32 := by
  rcases b.task with _ | ⟨S, μ⟩
  · simp [Option.elim]
  · simpa [Option.elim] using rising_le S
theorem close_loop_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 48) (all : alloc.vec.Vec Usize)
    (hall : nats all.val = b.task.elim [] (rising ·.1)) (x : alloc.vec.Vec U8) (F : Bytes) (hx : bytes x.val = F) (hF : F.length ≤ 128) :
    Coordinator.close_loop ⟨0#usize, all.len⟩ c all x ⦃ c' => Owing c b (nats all.val) (fun _ => F) all.val.length c' ⦄ := by
  have hal : all.val.length ≤ 32 := by have := congrArg List.length hall; simp [nats] at this; have := task_signers_le (b := b); omega
  have hlt := task_signers h
  unfold Coordinator.close_loop
  refine index_loop _ (fun i c' => Owing c b (nats all.val) (fun _ => F) i c') _ _ _ _ (by simp) ⟨c.owed, rfl, by simp [h.plain.2.2.2.1]⟩ ?_ ?_
  · rintro i it it' c' hi en hc
    unfold Coordinator.close_loop.body
    simp only [en, bind_tc_ok]
    obtain ⟨o, rfl, hol⟩ := owing_len hc
    have hi' : i.val < all.val.length := by scalar_tac
    step as ⟨j, hj⟩
    have hjv : j.val = (nats all.val)[i.val]'(by simp [nats]; exact hi') := by rw [hj]; simp [nats]
    have hjb : j.val < o.val.length := by rw [hol, hjv]; exact hlt _ (hall ▸ List.getElem_mem _)
    step as ⟨v, back, hv, hback⟩
    have hvl : v.val.length < n + 128 * 32 := by
      have := owing_bound hn (fun _ => hF) (by omega) hc v (by rw [hv]; exact List.getElem_mem _); exact this
    have hxl : x.val.length ≤ 128 := by have := congrArg List.length hx; simp [bytes] at this; omega
    step as ⟨w, hw⟩
    · rw [deref_val, umax W]; omega
    refine ⟨_, rfl, ?_⟩
    exact owing_next (by simp [nats]; exact hi') hc j hjv hjb w
      (by rw [hw, deref_val, ← hv, show bytes (v.val ++ x.val) = bytes v.val ++ bytes x.val from List.map_append .., hx]) back hback
  · rintro it it' c' en hc
    unfold Coordinator.close_loop.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hc⟩
/-- The entry Show for signer number i. -/
def showEntry (f : Live) (keys : List Bytes) (i : ℕ) : Bytes := entry 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)
omit X in
theorem showEntry_len (f : Live) (keys : List Bytes) (hk : ∀ k ∈ keys, k.length ≤ 64) (i : ℕ) : (showEntry f keys i).length ≤ 128 := by
  unfold showEntry
  have h1 := entry_len 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)
  have h2 : keys[i]!.length ≤ 64 := by
    by_cases hi : i < keys.length
    · rw [getElem!_pos keys i hi]; exact hk _ (List.getElem_mem _)
    · rw [getElem!_neg keys i hi]; exact Nat.zero_le _
  simp only [List.length_append, le_length] at h1
  omega
theorem show_loop_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 48) (hr : Ends p r f)
    (ho : r.opened.val = f.opened) (hp : 0 < f.opened) (keys : Messages) (hkl : keys.val.length = b.owed.length ∨ True)
    (hk : ∀ k ∈ keys.val, k.val.length ≤ 64) (all : alloc.vec.Vec Usize) (hall : nats all.val = b.task.elim [] (rising ·.1))
    (hka : all.val.length ≤ keys.val.length) :
    Coordinator.show_loop ⟨0#usize, all.len⟩ c r keys all ⦃ x => x.2 = r ∧
      Owing c b (nats all.val) (showEntry f (owned keys.val)) all.val.length x.1 ⦄ := by
  have hal : all.val.length ≤ 32 := by have := congrArg List.length hall; simp [nats] at this; have := task_signers_le (b := b); omega
  have hlt := task_signers h
  have hF : ∀ i, (showEntry f (owned keys.val) i).length ≤ 128 :=
    showEntry_len f _ (fun k hk' => by obtain ⟨k', hk'', rfl⟩ := List.mem_map.1 hk'; simpa [bytes] using hk k' hk'')
  unfold Coordinator.show_loop
  refine index_loop _ (fun i c' => Owing c b (nats all.val) (showEntry f (owned keys.val)) i c') _ _ _ _ (by simp)
    ⟨c.owed, rfl, by simp [h.plain.2.2.2.1]⟩ ?_ ?_
  · rintro i it it' c' hi en hc
    unfold Coordinator.show_loop.body
    simp only [en, bind_tc_ok]
    obtain ⟨o, rfl, hol⟩ := owing_len hc
    have hi' : i.val < all.val.length := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, hs⟩
    step as ⟨kv, hkv⟩
    step as ⟨s2, hs2⟩
    have hkl : kv.val.length ≤ 64 := by rw [hkv]; exact hk _ (List.getElem_mem _)
    have hent : (joined s2).length < 2 ^ 59 := by
      rw [hs2, hs]; simp [joined, parts, deref_val]; omega
    step with entry_spec W view.SHOW r.coin s2 hent as ⟨x, hx⟩
    step as ⟨j, hj⟩
    have hjv : j.val = (nats all.val)[i.val]'(by simp [nats]; exact hi') := by rw [hj]; simp [nats]
    have hjb : j.val < o.val.length := by rw [hol, hjv]; exact hlt _ (hall ▸ List.getElem_mem _)
    step as ⟨v, back, hv, hback⟩
    have hxb : bytes x.val = showEntry f (owned keys.val) i.val := by
      show sent x = _
      have hik : i.val < keys.val.length := by omega
      rw [hx, hs2, hs, hr.coin]
      simp [showEntry, joined, parts, deref_val, view.SHOW, owned, hkv, hik, hi2, bytes]
      have hb : byte (UScalar.cast UScalarTy.U8 i1) = Fin.ofNat 256 (f.opened - 1) := by
        apply Fin.ext
        simp [byte, Fin.ofNat, UScalar.cast_val_eq, hi1, ho]
      rw [hb]; simp [le]
    have hvl : v.val.length < n + 128 * 32 := by
      have := owing_bound hn hF (by omega) hc v (by rw [hv]; exact List.getElem_mem _); exact this
    have hxl : x.val.length ≤ 128 := by have := congrArg List.length hxb; have := hF i.val; simp [bytes] at *; omega
    step as ⟨w, hw⟩
    · rw [deref_val, umax W]; omega
    refine ⟨_, rfl, ?_⟩
    exact owing_next (by simp [nats]; exact hi') hc j hjv hjb w
      (by rw [hw, deref_val, ← hv, show bytes (v.val ++ x.val) = bytes v.val ++ bytes x.val from List.map_append .., hxb]) back hback
  · rintro it it' c' en hc
    unfold Coordinator.show_loop.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, by simpa using hc⟩
theorem show_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 48) (hr : Ends p r f) (ho : r.opened.val = f.opened)
    (hp : 0 < f.opened ∧ f.opened ≤ f.positions.length) (keys : Messages) (hl : keys.val.length = c.group.profile.t.val)
    (hk : ∀ k ∈ keys.val, k.val.length ≤ 64) : Coordinator.show c r keys ⦃ c' => Moved c c' (b.show c.group f (owned keys.val)) ⦄ := by
  unfold Coordinator.show
  step with signers_spec h as ⟨all, hall⟩
  have hka : all.val.length ≤ keys.val.length := by
    have := congrArg List.length hall; simp [nats] at this; rw [this, hl]
    rcases ht : b.task with _ | ⟨S, μ⟩
    · simp [Option.elim]
    · simp only [Option.elim]; rw [(h.fit.task _ ht).2]
  step with show_loop_spec W h hn e hr ho hp.1 keys (.inr trivial) hk all hall hka as ⟨c1, r1, hr1, hc1⟩
  subst hr1
  have hal : all.val.length = (nats all.val).length := by simp [nats]
  rw [hal] at hc1
  have hM := owing_moved h hall hc1
  have hR := room_oweSigners hn (showEntry f (owned keys.val)) 128
    (showEntry_len f _ (fun k hk' => by obtain ⟨k', hk'', rfl⟩ := List.mem_map.1 hk'; simpa [bytes] using hk k' hk''))
  have := end_spec W hM.1 hR (by omega) hr r1.opened (by omega)
  rw [ho, hM.2.1] at this
  unfold Board.show
  exact spec_mono this fun c' hc' => hM.trans hc'
theorem close_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 48) (hr : Ends p r f)
    (hd : f.due ≠ [] → r.opened.val = f.opened ∧ FitDue c.group.profile f) :
    Coordinator.close c r ⦃ c' => Moved c c' (b.close c.group f) ⦄ := by
  unfold Coordinator.close Board.close
  step as ⟨none', hz⟩
  have em : none' = true ↔ f.due = [] := by rw [hz, ← hr.due, List.isEmpty_iff, owned, List.map_eq_nil_iff]
  split
  swap
  · have full : f.due ≠ [] := mt em.2 ‹_›
    obtain ⟨ho, k⟩ := hd full
    have := k.order
    have sz := hr.due ▸ k.due
    rw [if_neg full, ← hr.due, ← deref_val r.due]
    exact show_spec W h hn e hr ho ⟨by omega, by split at this <;> omega⟩ _ (by simpa [owned, deref_val] using sz.1) fun v hv => by
      have := sz.2 _ (List.mem_map_of_mem (deref_val _ ▸ hv)); have := key_le c.group.profile; simp [bytes] at *; omega
  rw [if_pos (em.1 ‹_›)]
  step with signers_spec h as ⟨all, hall⟩
  step as ⟨s0, hs0⟩
  step with entry_spec W view.CLOSE r.coin s0 (by rw [hs0]; simp [joined, parts, Std.Array.empty, Std.Array.to_slice]) as ⟨x, hx⟩
  have hx' : bytes x.val = entry 3 f.coin [] := by
    show sent x = _
    rw [hx, hs0, hr.coin]; simp [joined, parts, view.CLOSE, Std.Array.empty, Std.Array.to_slice]
  step with close_loop_spec W h hn e all hall x _ hx' (by have := entry_len 3 f.coin []; simp at this; omega) as ⟨c1, hc1⟩
  have hal : all.val.length = (nats all.val).length := by simp [nats]
  rw [hal] at hc1
  have hM := owing_moved h hall hc1
  have hR := room_oweSigners hn (fun _ => entry 3 f.coin []) 11 (fun _ => by simpa using entry_len 3 f.coin [])
  have hl : r.positions.len.val = f.positions.length := by
    have := congrArg List.length hr.positions; simp [pairs] at this; simpa using this
  have := end_spec W hM.1 hR (by omega) hr r.positions.len (by omega)
  rw [hl, hM.2.1] at this
  exact spec_mono this fun c' hc' => hM.trans hc'

end Refine.Frazil.Desk.Proof
