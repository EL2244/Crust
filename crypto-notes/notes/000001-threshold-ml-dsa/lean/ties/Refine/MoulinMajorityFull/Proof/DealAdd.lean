import Refine.MoulinMajorityFull.Proof.DealCalls
open Common _root_.Rust Moulin MoulinMajority
attribute [-step] Rust.extend_spec Rust.to_vec_spec
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def dealPairStream (H : Here G) (w : String) (b : Bool) (m : ℕ) (pairs : List (Array Usize 2#usize)) (k : ℕ) : MoulinMajority.Stream :=
  runStream H.l.task H.runs H.l.party w (placeParty H.l.task ((pairs.getD k default).val.getD 0 0#usize).val H.l.party)
    (placeParty H.l.task ((pairs.getD k default).val.getD 1 0#usize).val H.l.party) (dealMore b (m == q))

def dealAddedAt (m : ℕ) (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize)) (starts : List ℕ)
    (count : ℕ) (adds : Bool) (i : ℕ) : ZMod m :=
  ∑ k ∈ range pairs.length, if starts.getD k 0 ≤ i ∧ i < starts.getD k 0 + count then
    (if adds then 1 else -1) * ((dealPairStream H w b m pairs k).draw m (i - starts.getD k 0) : ZMod m) else 0

def DealPairOk (H : Here G) (x : link.Link) (a : Array Usize 2#usize) : Prop :=
  let i := (a.val.getD 0 0#usize).val; let j := (a.val.getD 1 0#usize).val
  i < (allParties H.l.task).length ∧ j < (allParties H.l.task).length ∧ i ≠ j ∧ (i = x.place.val ∨ j = x.place.val) ∧
  placeParty H.l.task (if i = x.place.val then j else i) H.l.party ∈ H.l.task.partners H.l.party ∧
  (H.runs (placeParty H.l.task (if i = x.place.val then j else i) H.l.party)).length = 64

def dealTerm (m : ℕ) (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize)) (starts : List ℕ)
    (count : ℕ) (adds : Bool) (k i : ℕ) : ZMod m :=
  if starts.getD k 0 ≤ i ∧ i < starts.getD k 0 + count then
    (if adds then 1 else -1) * ((dealPairStream H w b m pairs k).draw m (i - starts.getD k 0) : ZMod m) else 0

theorem dealAddedAt_eq (m : ℕ) (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize))
    (starts : List ℕ) (count : ℕ) (adds : Bool) (i : ℕ) :
    dealAddedAt m H w b pairs starts count adds i =
      ∑ k ∈ range pairs.length, dealTerm m H w b pairs starts count adds k i := rfl

theorem deal_streams_inner {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) {b : Bool} {m : ℕ} {label : Str} {w : String} (hw : Spells label w)
    (pairs : Slice (Array Usize 2#usize)) (hp : ∀ a ∈ pairs.val, DealPairOk H x a) (nm : alloc.vec.Vec U8)
    (mo : Array U8 8#usize) (hnm : [bytes nm.val, bytes mo.val] = dealMore b (m == q))
    (first last : Usize) (hfl : first.val ≤ last.val) (hlast : last.val ≤ pairs.val.length)
    (st0 : alloc.vec.Vec hash.Stream) (h0 : st0.val = []) :
    engine.deal.Deal.add_streams_loop0_loop0 ⟨first, last⟩ x label pairs nm mo st0 ⦃ r =>
      r.val.length = last.val - first.val ∧
      ∀ l (h : l < r.val.length), Opens r.val[l] (dealPairStream H w b m pairs.val (first.val + l)) ⦄ := by
  unfold engine.deal.Deal.add_streams_loop0_loop0
  refine span_loop _ (fun k (st : alloc.vec.Vec hash.Stream) => first.val ≤ k ∧ st.val.length = k - first.val ∧
      ∀ l (h : l < st.val.length), Opens st.val[l] (dealPairStream H w b m pairs.val (first.val + l))) _ _ _ _ hfl
    ⟨le_refl _, by simp [h0], fun l h => by simp [h0] at h⟩ ?_ ?_
  · intro i it it' st hi en I0
    simp only [engine.deal.Deal.add_streams_loop0_loop0.body, en, bind_tc_ok]
    have hil : i.val < pairs.val.length := by omega
    have hF := I0.1
    have hI := I0.2.1
    have hO := I0.2.2
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp _ (List.getElem_mem hil)
    step as ⟨a, ha⟩
    step as ⟨i0, hi0⟩
    step as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    have e0 : i0.val = ((pairs.val[i.val]).val.getD 0 0#usize).val := by
      rw [hi0, ha]; simp [List.getD_eq_getElem?_getD]
    have e1 : i1.val = ((pairs.val[i.val]).val.getD 1 0#usize).val := by
      rw [hi1, ha1]; simp [List.getD_eq_getElem?_getD]
    step as ⟨s1, hs1⟩
    step with link.Link.stream_of_two_spec f hx hl hn hw i0 i1 (alloc.vec.Vec.deref nm) s1
      (by rw [e0]; exact p1) (by rw [e1]; exact p2)
      (by rw [e0, e1]; exact p4) (by rw [e0, e1]; exact p5) (by rw [e0, e1]; exact p6) as ⟨u, hu⟩
    step as ⟨st', est⟩
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [est, List.length_append, hI]; simp; omega
    · intro l hl
      by_cases e : l < st.val.length
      · simp only [est, List.getElem_append_left e]; exact hO l e
      · have el : l = st.val.length := by rw [est] at hl; simp at hl; omega
        have ei : first.val + l = i.val := by rw [el, hI]; omega
        simp only [est, el, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        rw [← el, ei]
        have hd : (alloc.vec.Vec.deref nm).val = nm.val := by simp [alloc.vec.Vec.deref]
        have hs : s1.val = mo.val := by rw [hs1]; simp [Array.to_slice]
        rw [hd, hs, hnm] at hu
        unfold dealPairStream
        rw [List.getD_eq_getElem _ _ hil, ← e0, ← e1]
        exact hu
  · intro it it' st en I0
    simp only [engine.deal.Deal.add_streams_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1, I0.2.2⟩

theorem deal_group_sum {m : ℕ} (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize)) (S : List ℕ)
    (count : ℕ) (adds : Bool) (fi n i : ℕ) (g : ℕ → MoulinMajority.Stream) (hg : ∀ l < n, g l = dealPairStream H w b m pairs (fi + l))
    (st : ℕ → ℕ) (hs : ∀ l < n, st l = S.getD (fi + l) 0) (ad : ℕ → Bool) (ha : ∀ l < n, ad l = adds) :
    drawnAt m n count g st ad i = ∑ k ∈ Ico fi (fi + n), dealTerm m H w b pairs S count adds k i := by
  rw [Finset.sum_Ico_eq_sum_range, show fi + n - fi = n by omega, drawnAt]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  simp only [dealTerm, hg l hl', hs l hl', ha l hl']

theorem deal_add_outer {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (hwid : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6) {H : Here G} {x : link.Link} {s : Stage}
    (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) {b : Bool}
    {label : Str} {w : String} (hw : Spells label w) (adds : Bool) (pairs : Slice (Array Usize 2#usize))
    (hp : ∀ a ∈ pairs.val, DealPairOk H x a) (nm : alloc.vec.Vec U8) (mo : Array U8 8#usize)
    (hnm : [bytes nm.val, bytes mo.val] = dealMore b (m == q)) (starts : Slice Usize)
    (hs : pairs.val.length ≤ starts.val.length) (count : Usize) (hc : count.val ≤ 2 ^ 21) (v0 : Slice F)
    (hi : ∀ k < pairs.val.length, starts.val[k]!.val + count.val ≤ v0.val.length)
    (hu : ∀ k < pairs.val.length, (dealPairStream H w b m pairs.val k).Unspent' m 0 count.val)
    (cur : Slice F) (first : Usize) (hf : first.val ≤ pairs.val.length) (hlen : cur.val.length = v0.val.length)
    (hg : Goods L cur.val)
    (hv : ∀ i < v0.val.length, (cur.val.map L.val).getD i 0 = (v0.val.map L.val).getD i 0 +
      ∑ k ∈ range first.val, dealTerm m H w b pairs.val (starts.val.map (·.val)) count.val adds k i) :
    engine.deal.Deal.add_streams_loop0 I x label adds pairs cur starts count nm mo first ⦃ r =>
      r.val.length = v0.val.length ∧ Goods L r.val ∧ ∀ i < v0.val.length, (r.val.map L.val).getD i 0 =
        (v0.val.map L.val).getD i 0 +
          ∑ k ∈ range pairs.val.length, dealTerm m H w b pairs.val (starts.val.map (·.val)) count.val adds k i ⦄ := by
  unfold engine.deal.Deal.add_streams_loop0
  refine loop.spec_decr_nat (fun y => pairs.val.length - y.2.val) (fun y => y.2.val ≤ pairs.val.length ∧
    y.1.val.length = v0.val.length ∧ Goods L y.1.val ∧ ∀ i < v0.val.length, (y.1.val.map L.val).getD i 0 =
      (v0.val.map L.val).getD i 0 +
        ∑ k ∈ range y.2.val, dealTerm m H w b pairs.val (starts.val.map (·.val)) count.val adds k i) _ _ _ ?_
    ⟨hf, hlen, hg, hv⟩
  rintro ⟨vs, fi⟩ ⟨a1, a2, a3, a4⟩
  unfold engine.deal.Deal.add_streams_loop0.body
  dsimp only at *
  split
  · rename_i lt
    step as ⟨i2, hi2⟩
    obtain ⟨last, hl1, hl2⟩ : ∃ last : Usize, (if i2 < 4#usize then ok (Slice.len pairs) else fi + 4#usize) = ok last ∧
        last.val = min pairs.val.length (fi.val + 4) := by
      split
      · exact ⟨_, rfl, by simp only [Slice.len_val]; scalar_tac⟩
      · obtain ⟨z, hz, hzv⟩ := spec_imp_exists (UScalar.add_spec (x := fi) (y := 4#usize) (by scalar_tac))
        exact ⟨z, hz, by scalar_tac⟩
    simp only [hl1, bind_tc_ok]
    step as ⟨i3, hi3⟩
    have ew : (alloc.vec.Vec.with_capacity hash.Stream i3).val = [] := by simp [alloc.vec.Vec.with_capacity]
    step with deal_streams_inner f hx hl hn hw pairs hp nm mo hnm fi last (by scalar_tac) (by scalar_tac) _ ew
      as ⟨ss, h1, h2⟩
    step as ⟨sl, hsl⟩
    step as ⟨i4, hi4⟩
    step as ⟨s1, hs1⟩
    have hlast4 : last.val - fi.val ≤ 4 := by rw [hl2]; omega
    have hls : last.val ≤ starts.val.length := by rw [hl2]; omega
    have hsll : sl.val.length = last.val - fi.val := by rw [hsl]; simp [List.slice]; omega
    have hsl' : ∀ l < last.val - fi.val, sl.val[l]! = starts.val[fi.val + l]! := by
      intro l hl
      rw [hsl]; unfold List.slice
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hl]
    have hs1l : s1.val.length = last.val - fi.val := by rw [hs1]; simp [List.slice, Array.repeat, Array.to_slice]; omega
    have hall : ∀ y ∈ s1.val, y = adds := by
      intro y hy
      rw [hs1] at hy; unfold List.slice at hy
      have h2 := List.mem_of_mem_drop (List.mem_of_mem_take hy)
      simpa [Array.repeat, Array.to_slice] using h2
    have hs1' : ∀ l < last.val - fi.val, s1.val[l]! = adds := by
      intro l hl
      have hm : s1.val[l]! ∈ s1.val := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
      exact hall _ hm
    have hlt2 : fi.val < last.val := by rw [hl2]; exact lt_min (by scalar_tac) (by omega)
    have hle2 : last.val ≤ pairs.val.length := by rw [hl2]; exact min_le_left _ _
    step with draws_into_spec L hwid ss count vs sl s1 (fun l => dealPairStream H w b m pairs.val (fi.val + l))
      (by rw [h1]; exact hlast4) hc h2 (fun l hl => by rw [h1] at hl; exact hu _ (by omega)) a3
      (by rw [h1, hsll]) (by rw [h1, hs1l])
      (fun l hl => by rw [h1] at hl; rw [hsl' l hl, a2]; exact hi _ (by omega))
      as ⟨vs', v1, v2, v3⟩
    refine ⟨hle2, by rw [v1, a2], v2, fun i hi' => ?_, by omega⟩
    rw [v3 i (by rw [a2]; exact hi'), a4 i hi', add_assoc, deal_group_sum H w b pairs.val (starts.val.map (·.val))
      count.val adds fi.val ss.val.length i _ (fun l _ => rfl) (fun l => (sl.val[l]!).val)
      (fun l hl => by
        rw [h1] at hl; rw [hsl' l hl, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show fi.val + l < starts.val.length by omega)]; rfl)
      (fun l => s1.val[l]!) (fun l hl => by rw [h1] at hl; exact hs1' l hl)]
    rw [h1, show fi.val + (last.val - fi.val) = last.val by omega, Finset.sum_range_add_sum_Ico _ (by omega)]
  · rename_i ge
    simp only [spec_ok]
    have e : fi.val = pairs.val.length := by scalar_tac
    refine ⟨a2, a3, fun i hi => by rw [a4 i hi, e]⟩

theorem dealAddedAt_rows (m : ℕ) (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize))
    (S : List ℕ) (count : ℕ) (adds : Bool) (off : ℕ) (hS : ∀ k < pairs.length, S.getD k 0 = count * (off + k))
    (r g : ℕ) (hg : g < count) :
    dealAddedAt m H w b pairs S count adds (count * r + g) = if off ≤ r ∧ r < off + pairs.length then
      (if adds then 1 else -1) * ((dealPairStream H w b m pairs (r - off)).draw m g : ZMod m) else 0 := by
  rw [dealAddedAt_eq]
  have key : ∀ k < pairs.length, (S.getD k 0 ≤ count * r + g ∧ count * r + g < S.getD k 0 + count) ↔ off + k = r := by
    intro k hk
    rw [hS k hk]
    constructor
    · rintro ⟨h1, h2⟩
      have a : off + k ≤ r := by
        by_contra hn
        have : count * r + count ≤ count * (off + k) := by
          have := Nat.mul_le_mul_left count (show r + 1 ≤ off + k by omega); linarith
        omega
      have c : r ≤ off + k := by
        by_contra hn
        have : count * (off + k) + count ≤ count * r := by
          have := Nat.mul_le_mul_left count (show off + k + 1 ≤ r by omega); linarith
        omega
      omega
    · intro h; rw [h]; omega
  split
  · rename_i hr
    rw [Finset.sum_eq_single (r - off)]
    · have hk : r - off < pairs.length := by omega
      simp only [dealTerm, hS _ hk, show off + (r - off) = r by omega,
        show count * r + g - count * r = g by omega]
      rw [if_pos ⟨by omega, by omega⟩]
    · intro k hk hne
      have hk' := Finset.mem_range.1 hk
      simp only [dealTerm]
      rw [if_neg (fun h => hne (by have := (key k hk').1 h; omega))]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rename_i hr
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    simp only [dealTerm]
    rw [if_neg (fun h => hr (by have := (key k hk').1 h; omega))]

@[step] theorem deal_add_streams_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (hm : m = Moulin.P ∨ m = q) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) {d : engine.deal.Deal} {b : Bool} (hkept : d.kept = b)
    {label : Str} {w : String} (hw : Spells label w) (adds : Bool) (pairs : Slice (Array Usize 2#usize))
    (hp : ∀ a ∈ pairs.val, DealPairOk H x a) (into : Slice F) (hg : Goods L into.val) (starts : Slice Usize)
    (hs : pairs.val.length ≤ starts.val.length) (count : Usize) (hc : count.val ≤ 2 ^ 21)
    (hi : ∀ k < pairs.val.length, starts.val[k]!.val + count.val ≤ into.val.length)
    (hu : ∀ k < pairs.val.length, (dealPairStream H w b m pairs.val k).Unspent' m 0 count.val) :
    d.add_streams I x label adds pairs into starts count ⦃ r => r.val.length = into.val.length ∧ Goods L r.val ∧
      ∀ i < into.val.length, (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 +
        dealAddedAt m H w b pairs.val (starts.val.map (·.val)) count.val adds i ⦄ := by
  have hq : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have hmod : dealMore b (m == q) = [text (if b then "kept" else "plain"), MoulinMajority.le 8 m] := by
    rcases hm with rfl | rfl <;> simp [dealMore, modulus]
  have hwid : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6 := by
    rcases hm with rfl | rfl
    · exact .inr (by decide +kernel)
    · exact .inl (by decide +kernel)
  unfold engine.deal.Deal.add_streams
  have ename : engine.deal.Deal.name d ⦃ v => bytes v.val = text (if b then "kept" else "plain") ⦄ := by
    unfold engine.deal.Deal.name; rw [hkept]
    cases b <;> step* <;> (rename_i _ e1; subst s_post; have e2 := congrArg (·.val) e1; rw [show (↑v : List U8) = v.slice.val from rfl, e2]; decide)
  step with ename as ⟨nm, hnm⟩
  obtain ⟨mo, emo, hmo⟩ := spec_imp_exists L.modulus
  simp only [emo, Std.lift, bind_tc_ok]
  have emod : bytes (core.num.U64.to_le_bytes mo).val = MoulinMajority.le 8 m := by rw [u64_to_le, hmo]
  refine spec_mono (deal_add_outer L hwid f hx hl hn hw adds pairs hp nm (core.num.U64.to_le_bytes mo)
    (by rw [hnm, emod, hmod]) starts hs count hc into hi hu into 0#usize (by simp) rfl hg (by simp)) ?_
  rintro r ⟨r1, r2, r3⟩
  exact ⟨r1, r2, fun i hi => by rw [r3 i hi, dealAddedAt_eq]⟩

end Refine.MoulinMajorityFull
