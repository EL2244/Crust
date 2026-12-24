import Refine.GraupelReshare.Proof.LeadTags
/-! # The coordinator's other rounds -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay
namespace Lead
variable {C : Setting} {st : graupel_reshare.Coordinator} {q : Request C.L}
/-- One string of m bytes from each new party. -/
def Each (x : Replies) (q : Request C.L) (m : ℕ) (l : ByParty (Fin m → Fin 256)) : Prop :=
  On (·.val < C.L.n q.new) l ∧ From x (news q) fun k => (l k.party).map List.ofFn
theorem each_iff (x : Replies) (m : ℕ) : (∃ l, Each x q m l) ↔ x.length = C.L.n q.new ∧ ∀ k < x.length, (at' x.val k).length = m := by
  have hn := card_news (q := q) (C.sizes q.new).2.2; have := (C.sizes q.new).2.2
  constructor
  · rintro ⟨l, h1, h2⟩
    obtain ⟨a, b⟩ := from_iff.1 h2
    refine ⟨by omega, fun k hk => ?_⟩
    have hk' : (⟨k, by omega⟩ : Party).val < C.L.n q.new := by simp; omega
    have := b _ (mem_news.2 ⟨_, rfl, hk'⟩)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((h1 _).2 hk')
    rw [place_news hk', party_new, hv] at this
    rw [Option.some.inj this]; simp
  · rintro ⟨a, b⟩
    refine ⟨fun i => if i.val < C.L.n q.new then some (fix m (at' x.val i)) else none, fun i => by dsimp only; split <;> simp_all,
      from_iff.2 ⟨by omega, fun k hk => ?_⟩⟩
    obtain ⟨i, rfl, hi⟩ := mem_news.1 hk
    rw [place_news hi, party_new]; dsimp only; rw [if_pos hi, Option.map_some, ofFn_fix _ _ (b _ (by omega))]
theorem each_row {x : Replies} {m : ℕ} {l : ByParty (Fin m → Fin 256)} (h : Each x q m l) :
    ((List.range x.length).flatMap fun f => cutAt (at' x.val f) m 0) = row (entries l) := by
  have hn := card_news (q := q) (C.sizes q.new).2.2; have h128 := (C.sizes q.new).2.2
  obtain ⟨a, b⟩ := from_iff.1 h.2
  have e := row_by_place {i : Party | i.val < C.L.n q.new} l (fun f => cutAt (at' x.val f) m 0) fun i hi => by
    have hi' : i.val < C.L.n q.new := by simpa using hi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((h.1 _).2 hi')
    have := b _ (mem_news.2 ⟨_, rfl, hi'⟩)
    rw [place_news hi', party_new, hv] at this
    have hp : place {i : Party | i.val < C.L.n q.new} i = i.val := by
      rw [← place_news hi', news_eq]; exact (place_map _ newE (fun a b h => show 128 + a.val < 128 + b.val from Nat.add_lt_add_left h _) i).symm
    rw [hp, Option.some.inj this, hv]; simp [cutAt]
  rw [card_lt_fin _ h128] at e
  rw [a, hn, e]
  refine congrArg (fun l => row (entries l)) (funext fun i => ?_)
  split
  · rfl
  · exact (Option.not_isSome_iff_eq_none.1 (mt (h.1 i).1 (by simp_all))).symm
theorem sized_each (h : C.Leads st q) (x : Replies) (size : Usize) (m : ℕ) (hm : size.val = m) :
    graupel_reshare.sized x 0#usize 0#usize st.new size ⦃ out =>
      (out = .Ok () ∧ ∃ l, Each x q m l) ∨ out = .Err .Malformed ∧ ¬ ∃ l, Each x q m l ⦄ := by
  have := sizes h
  subst hm
  refine spec_mono (sized_spec x _ _ _ _ (by simp; omega)) fun out e => ?_
  rw [each_iff, ← h.2.2.2.2.1, e]
  split <;> simp_all
theorem column_each (x : Replies) (size : Usize) (m : ℕ) (hm : size.val = m) (hs : size.val ≤ 2 ^ 10) (l) (h : Each x q m l) :
    graupel_reshare.column x size 0#usize ⦃ v => (∀ l, Each x q m l → bytes v.val = row (entries l)) ∧ v.length ≤ 2 ^ 24 ⦄ := by
  subst hm
  obtain ⟨a, b⟩ := (each_iff x _).1 ⟨l, h⟩
  have := (C.sizes q.new).2.2
  refine spec_mono (column_spec x size 0#usize (by omega) (by omega) (by simp) fun f hf => by simp [b f hf]) fun v hv =>
    ⟨fun l hl => hv.trans (each_row hl), ?_⟩
  have e := congrArg List.length (hv.trans (each_row h))
  rw [bytes_length, row_length, entries_length (S := {i | i.val < C.L.n q.new}) (by simpa [On] using h.1), card_lt_fin _ this] at e
  have := Nat.mul_le_mul hs this
  simp only [alloc.vec.Vec.length]; omega

variable (h : C.Leads st q) (x : Replies)
include h
theorem fresh_spec : @graupel_reshare.Coordinator.fresh C.X st x ⦃ out =>
    ((∀ b, ¬ Each x q 64 b) → out = (.Err .Malformed, st)) ∧ ∀ b, Each x q 64 b → ∃ y view, out = (.Ok y, { st with view }) ∧
      dig view = C.F.hash (.inr (.view (dig st.id) b)) ∧ bytes y.val = row (entries b) ⦄ := by
  unfold graupel_reshare.Coordinator.fresh graupel_reshare.FRESH
  refine spec_bind (sized_each h x 64#usize 64 rfl) ?_
  rintro r (⟨rfl, l, hl⟩ | ⟨rfl, c⟩)
  · simp only [branch_ok, bind_tc_ok]
    step with column_each x 64#usize 64 rfl (by simp) l hl as ⟨v, hv, _⟩
    refine spec_bind (C.hashes.view st.id v.deref l _ hl.1 (by simpa [alloc.vec.Vec.deref] using hv l hl)) fun d hd => ?_
    refine ok_of ⟨fun no => (no l hl).elim, fun b hb => ⟨v, d, rfl, ?_, hv b hb⟩⟩
    obtain rfl : b = l := entries_inj (S := {i | i.val < C.L.n q.new}) (by simpa [On] using hb.1) (by simpa [On] using hl.1)
      (row_inj (by decide) ((hv b hb).symm.trans (hv l hl)))
    exact hd
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact ok_of ⟨fun _ => rfl, fun b hb => (c ⟨b, hb⟩).elim⟩
theorem lists_spec : Relays (@graupel_reshare.Coordinator.lists C.X st x) (Each x q 840)
    fun l (y, k) => bytes y.val = row (entries l) ∧ k.threshold.val = C.L.t q.new ∧ k.parties.val = C.L.n q.new ∧
      k.public_key = st.group.public_key ∧ k.table = st.group.table ∧ ∀ v, On (·.val < C.L.n q.new) v →
        bytes y.val = listsBytes v → dig k.handle = C.F.hash (.inr (.handle (dig st.view) v)) := by
  have hs := sizes h; have e1 := h.2.2.2.2.1; have e2 := h.2.2.2.2.2.1
  unfold graupel_reshare.Coordinator.lists graupel_reshare.BLINDS Relays
  step with length_any 40#usize (by simp) as ⟨n, hn⟩
  obtain rfl : n = 840#usize := by scalar_tac
  refine spec_bind (sized_each h x 840#usize 840 rfl) ?_
  rintro r (⟨rfl, l, hl⟩ | ⟨rfl, c⟩)
  · simp only [branch_ok, bind_tc_ok]
    step with length_any 40#usize (by simp) as ⟨n, hn⟩
    obtain rfl : n = 840#usize := by scalar_tac
    step with column_each x 840#usize 840 rfl (by simp) l hl as ⟨v, hv, hlen⟩
    unfold graupel_reshare.new_handle graupel_reshare.moved
    simp only [bind_assoc_eq, bind_tc_ok]
    refine spec_bind (C.hashes.handle st.view v.deref (by simpa [alloc.vec.Vec.deref] using hlen)) fun d hd => ?_
    step as ⟨t, ht⟩
    step as ⟨p, hp⟩
    exact ⟨fun no => (no l hl).elim, fun b hb => ⟨_, rfl, hv b hb, by scalar_tac, by scalar_tac, rfl, rfl,
      fun w hw e => hd w _ hw (by simpa [alloc.vec.Vec.deref] using e)⟩⟩
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact ok_of ⟨fun _ => rfl, fun b hb => (c ⟨b, hb⟩).elim⟩

omit h in
theorem point_spec : graupel_reshare.POINT ⦃ n => n.val = 15400 ⦄ := by
  unfold graupel_reshare.POINT graupel_reshare.BLINDS; step*
omit h in
def Dealt (x : Replies) (q : Request C.L) (v : Number → (Number → Option Key) × ByParty (Fin 323400 → Fin 256)) : Prop :=
  From x (olds q) (fun k => some (row (entries (v k).1) ++ row (entries (v k).2))) ∧ ∀ k, On (· ∈ news q) (v k).1 ∧
    On (fun i => i.val < C.L.n q.new ∧ i ∉ Reshare.low (C.L.t q.new)) (v k).2
omit h in
theorem cutAt_append {a : Bytes} (b : Bytes) {m i : ℕ} (h : m * (i + 1) ≤ a.length) : cutAt (a ++ b) m i = cutAt a m i := by
  rw [Nat.mul_succ] at h
  rw [cutAt, cutAt, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem dealt_spec : Relays (graupel_reshare.Coordinator.dealt st x) (Dealt x q)
    (fun v y => To y (news q) fun k => row (entries fun j => if j ∈ olds q then (v j).1 k else none) ++
      row (entries fun j => if j ∈ q.signers then (v (oldNo j)).2 k.party else none)) := by
  have hs := sizes h; have e0 := h.2.2.2.1; have e1 := h.2.2.2.2.1; have e2 := h.2.2.2.2.2.1
  have ho := card_olds (q := q); have hn := card_news (q := q) (C.sizes q.new).2.2
  have := usize_big
  set far : Finset Party := {i | i.val < C.L.n q.new ∧ i ∉ Reshare.low (C.L.t q.new)} with hfar
  have mem : ∀ i, i ∈ far ↔ C.L.t q.new ≤ i.val + 1 ∧ i.val < C.L.n q.new := fun i => by simp [hfar, Reshare.low]; omega
  have cnt : ∀ c ≤ 128, C.L.t q.new - 1 ≤ c → c ≤ C.L.n q.new → #{i ∈ far | i.val < c} = c - (C.L.t q.new - 1) := fun c h1 h2 h3 => by
    have e : {i ∈ far | i.val < c} = ({i : Party | i.val < c} : Finset Party) \ ({i : Party | i.val < C.L.t q.new - 1} : Finset Party) :=
      Finset.ext fun i => by simp only [mem_filter, mem, mem_sdiff, mem_univ, true_and]; omega
    rw [e, card_sdiff_of_subset fun i => by simp only [mem_filter, mem_univ, true_and]; omega, card_lt_fin _ h1,
      card_lt_fin _ (by omega)]
  have hcard : #far = st.new.val - st.threshold.val + 1 := by
    have := cnt (C.L.n q.new) (by omega) (by omega) le_rfl
    rw [filter_true_of_mem fun i hi => ((mem i).1 hi).2] at this; omega
  have hplace : ∀ i ∈ far, place far i = i.val + 1 - st.threshold.val := fun i hi => by
    have := (mem i).1 hi
    have e := cnt i.val (by omega) (by omega) (by omega)
    exact e.trans (by omega)
  have on_iff : ∀ t : ByParty (Fin 323400 → Fin 256), On (fun i => i.val < C.L.n q.new ∧ i ∉ Reshare.low (C.L.t q.new)) t ↔ On (· ∈ far) t :=
    fun t => by simp [On, hfar]
  unfold graupel_reshare.Coordinator.dealt Relays
  rw [tag_eq]
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  step as ⟨a0, ha0⟩
  step with point_spec as ⟨p, hp⟩
  step with length_any p (by omega) as ⟨n, hn'⟩
  have : f.val * n.val ≤ 128 * 323400 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨a1, ha1⟩
  step as ⟨a, ha⟩
  have ha' : a.val = 32 * #(news q) + 323400 * #far := by rw [ha, ha0, ha1, hcard, hn', hp, hf, hi, hn, e1]; ring
  step with sized_spec x st.old a 0#usize 0#usize (by simp; omega) as ⟨r, hr⟩
  subst hr
  split
  · rename_i c
    have hl : x.length = #q.signers := by simpa [e0] using c.1
    have sz : ∀ k < x.length, (at' x.val k).length = 32 * #(news q) + 323400 * #far := fun k hk => by
      rw [c.2 k hk, if_pos (by omega), ha']
    simp only [branch_ok, bind_tc_ok]
    step as ⟨e, he⟩
    have main := push_loop (fun (it, v) => graupel_reshare.Coordinator.dealt_loop.body st.new st.threshold x it v)
      (fun y => bytes y.val)
      (fun t => ((List.range x.length).flatMap fun f => cutAt (at' x.val f) 32 t) ++ if t + 1 < st.threshold.val then [] else
        (List.range x.length).flatMap fun f => cutAt ((at' x.val f).drop (32 * #(news q))) 323400 (t + 1 - st.threshold.val))
      1#usize e (by simp; omega)
      (fun i it it' v h1 h2 hn₀ hv => by
        have h1' : 1 ≤ i.val := h1
        have h2' : i.val ≤ #(news q) := by omega
        simp only [graupel_reshare.Coordinator.dealt_loop.body, hn₀, bind_tc_ok, tag_eq]
        step as ⟨j, hj⟩
        step with column_spec x 32#usize j (by omega) (by simp) (by omega) (fun f hf => by
          rw [sz f hf]; show 32 * _ ≤ _; omega) as ⟨y₀, hy₀⟩
        have l₀ : y₀.val.length ≤ 32 * 128 := by
          have := flat_le (List.range x.length) (fun f => cutAt (at' x.val f) 32 j.val) 32 fun _ => cutAt_length_le ..
          rw [← hy₀, bytes_length, List.length_range] at this; omega
        have hj' : j.val = i.val - (1#usize).val := by simpa using hj
        have more : (if i ≥ st.threshold then (do
            let first ← 32#usize * st.new
            let i4 ← graupel_reshare.POINT
            let size ← graupel.sharing.length i4
            let i5 ← i - st.threshold
            let v ← graupel_reshare.column_after x first size i5
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 y₀ v.deref) else .ok y₀ : Result (alloc.vec.Vec U8)) ⦃ y =>
            bytes y.val = bytes y₀.val ++ if j.val + 1 < st.threshold.val then [] else (List.range x.length).flatMap fun f =>
              cutAt ((at' x.val f).drop (32 * #(news q))) 323400 (j.val + 1 - st.threshold.val) ⦄ := by
          split
          · step as ⟨first, hfirst⟩
            step with point_spec as ⟨p, hp⟩
            step with length_any p (by omega) as ⟨n, hn'⟩
            step as ⟨k, hk⟩
            have hn2 : n.val = 323400 := by omega
            have hf2 : first.val = 32 * #(news q) := by rw [hfirst, hn, e1]
            step with column_after_spec x first n k (by omega) (by omega) (by omega) (fun f hf => by
              rw [sz f hf, hn2, hf2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by scalar_tac)) _) as ⟨y, hy⟩
            have l₁ : y.val.length ≤ 323400 * 128 := by
              have := flat_le (List.range x.length) (fun f => cutAt ((at' x.val f).drop first.val) n.val k.val) n.val
                fun _ => cutAt_length_le ..
              rw [← hy, bytes_length, List.length_range, hn2] at this; omega
            refine spec_mono (extend_spec y₀ y.deref (by rw [Rust.deref_val]; omega)) fun z hz => ?_
            rw [hz, bytes_append, Rust.deref_val, if_neg (by scalar_tac), hy, hn2, hf2, hk, show j.val + 1 = i.val by omega]
          · exact ok_of (by rw [if_pos (by scalar_tac), List.append_nil])
        step with more as ⟨y, hy⟩
        step as ⟨v', hv'⟩
        exact ⟨_, _, rfl, hv', by rw [hy, hy₀, hj']⟩)
      fun it it' v hn => by simp [graupel_reshare.Coordinator.dealt_loop.body, hn]
    unfold graupel_reshare.Coordinator.dealt_loop
    step with main as ⟨y, hy⟩
    refine ⟨fun no => ?_, fun t ht => ⟨y, rfl, to_of hy (by omega) fun k hk => ?_⟩⟩
    · have : ∀ k, ∃ t : (Number → Option Key) × ByParty (Fin 323400 → Fin 256), On (· ∈ news q) t.1 ∧ On (· ∈ far) t.2 ∧
          (k ∈ olds q → row (entries t.1) ++ row (entries t.2) = at' x.val (place (olds q) k)) := fun k => by
        by_cases hk : k ∈ olds q
        · have s := sz _ (hl ▸ ho ▸ place_lt hk)
          obtain ⟨t, a, b⟩ := exists_on (m := 32) (news q) ((at' x.val (place (olds q) k)).take (32 * #(news q)))
            (by rw [List.length_take]; omega)
          obtain ⟨u, a', b'⟩ := exists_on (m := 323400) far ((at' x.val (place (olds q) k)).drop (32 * #(news q)))
            (by rw [List.length_drop]; omega)
          exact ⟨(t, u), a, a', fun _ => by rw [b, b', List.take_append_drop]⟩
        · exact ⟨(fun j => if j ∈ news q then some 0 else none, fun j => if j ∈ far then some 0 else none),
            fun j => by dsimp only; split <;> simp_all, fun j => by dsimp only; split <;> simp_all, fun c => absurd c hk⟩
      choose t h1 h2 h3 using this
      exact (no t ⟨from_iff.2 ⟨by omega, fun k hk => by rw [h3 k hk]⟩, fun k => ⟨h1 k, (on_iff _).2 (h2 k)⟩⟩).elim
    · have hp := place_lt hk
      have hon := fun k => (on_iff _).1 (ht.2 k).2
      have tl := fun k => row_on_length (ht.2 k).1
      congr 1
      · rw [hl, ← ho]
        refine row_by_place (olds q) _ _ fun j hj => ?_
        rw [Option.some.inj ((from_iff.1 ht.1).2 j hj), cutAt_append _ (by rw [tl]; omega), cut_row (ht.2 j).1 hk]
      obtain ⟨i, rfl, hi⟩ := mem_news.1 hk
      rw [place_news hi, party_new]
      split
      · have : ∀ j, (t (oldNo j)).2 i = none := fun j =>
          Option.not_isSome_iff_eq_none.1 (mt (hon _ i).1 (fun c => by have := (mem i).1 c; omega))
        simp [this, entries, row]
      · have hi' : i ∈ far := (mem i).2 (by omega)
        rw [hl]
        refine row_by_place q.signers _ _ fun j hj => ?_
        have := (from_iff.1 ht.1).2 (oldNo j) (by rw [olds_eq]; exact mem_map_of_mem oldE hj)
        rw [place_olds] at this
        rw [Option.some.inj this, List.drop_left' (tl _), ← hplace i hi', cut_row (hon _) hi']
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err]
    refine ok_of ⟨fun _ => rfl, fun t ht => (c ?_).elim⟩
    obtain ⟨h1, h2⟩ := from_iff.1 ht.1
    refine ⟨by rw [h1, ho, e0]; rfl, fun k hk => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_place (S := olds q) (k := k) (by omega)
    rw [if_pos (by omega), ha', Option.some.inj (h2 f hf), List.length_append, row_on_length (ht.2 f).1,
      row_on_length ((on_iff _).1 (ht.2 f).2)]
end Lead
end Refine.GraupelReshare
