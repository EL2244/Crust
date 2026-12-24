import Refine.Stateless.Proof.LinkRead
import Refine.Stateless.Proof.Listing
/-! # The rules of a session, its roles and its nonces -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

@[step] theorem kind_eq_spec (a b : link.Kind) : link.Kind.Insts.CoreCmpPartialEqKind.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [link.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, link.Kind.read_discriminant]
theorem attempts_iff (s : link.Session) : (listing s).attempts = false ↔ s.kind = .Nonces := by
  cases h : s.kind <;> simp [listing, h]
theorem clone_vec {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.deref) (clone := inst.clone) fun x _ => hc x)
  cases v; simp_all [alloc.vec.CloneVec.clone, alloc.vec.Vec.deref]
theorem clone_array {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : Std.Array T N) :
    core.array.CloneArray.clone inst v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Array.clone_spec (s := v) (clone := inst.clone) fun x _ => hc x)
  simp_all [core.array.CloneArray.clone]
@[step] theorem session_clone_spec (s : link.Session) : link.Session.Insts.CoreCloneClone.clone s ⦃ r => r = s ⦄ := by
  simp [link.Session.Insts.CoreCloneClone.clone, link.Kind.Insts.CoreCloneClone.clone, lift, vec_clone,
    clone_array core.clone.CloneUsize (fun _ => rfl), clone_vec (BuiltinClone (U32 × U32)) (fun _ => rfl)]
theorem role_read (s : link.Session) (i : Usize) (h : i.val < 3) :
    Std.Array.index_usize s.roles i ⦃ x => x = s.roles.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
@[step] theorem role_of_spec (s : link.Session) (p : Usize) : link.Session.role_of s p ⦃ r => r =
    if (listing s).D = p.val then some .Dealer else if (listing s).E₁ = p.val then some .First else
    if (listing s).E₂ = p.val then some .Second else none ⦄ := by
  unfold link.Session.role_of
  simp only [listing, ← UScalar.eq_equiv]
  step with role_read s 0#usize (by simp) as ⟨a, ha⟩
  split
  · rw [if_pos (ha ▸ ‹a = p›)]; simp
  · rw [if_neg (ha ▸ ‹¬ a = p›)]
    step with role_read s 1#usize (by simp) as ⟨b, hb⟩
    split
    · rw [if_pos (hb ▸ ‹b = p›)]; simp
    · rw [if_neg (hb ▸ ‹¬ b = p›)]
      step with role_read s 2#usize (by simp) as ⟨c, hc⟩
      split
      · rw [if_pos (hc ▸ ‹c = p›)]; simp
      · rw [if_neg (hc ▸ ‹¬ c = p›)]; simp
@[step] theorem fourth_spec (s : link.Session) (h : (listing s).Valid) : link.Session.fourth s ⦃ r =>
    r.val < 4 ∧ r.val ≠ (listing s).D ∧ r.val ≠ (listing s).E₁ ∧ r.val ≠ (listing s).E₂ ⦄ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
  simp only [listing] at *
  unfold link.Session.fourth
  step with role_read s 0#usize (by simp) as ⟨a, ha⟩
  have ha : a.val = (s.roles.val[0]!).val := by rw [ha]
  step as ⟨i, hi⟩
  step with role_read s 1#usize (by simp) as ⟨b, hb⟩
  have hb : b.val = (s.roles.val[1]!).val := by rw [hb]
  step as ⟨j, hj⟩
  step with role_read s 2#usize (by simp) as ⟨c, hc⟩
  have hc : c.val = (s.roles.val[2]!).val := by rw [hc]
  step as ⟨k, hk⟩
  omega
@[step] theorem adder_plan_spec (s : link.Session) : link.Session.adder_plan s ⦃ r => r =
    if s.plan.val = 0 then some (if (listing s).attempts then adder.COMMIT_SERIAL else adder.NONCE_SERIAL) else
    if s.plan.val = 1 then some (if (listing s).attempts then adder.COMMIT_GROUPS else adder.NONCE_PAIRS) else none ⦄ := by
  unfold link.Session.adder_plan link.Session.plans
  have k := attempts_iff s
  split
  · rename_i h
    have e : s.plan.val = 0 := by rw [h]; rfl
    simp only [bind_tc_ok, e, if_true]
    step as ⟨b, hb⟩
    split <;> simp_all
  · rename_i h
    have e : s.plan.val = 1 := by rw [h]; rfl
    simp only [bind_tc_ok, e, if_true, Nat.one_ne_zero, if_false]
    step as ⟨b, hb⟩
    split <;> simp_all
  · rename_i h0 h1
    have e0 : s.plan.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : s.plan.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    simp [e0, e1]

theorem item_read (v : alloc.vec.Vec (U32 × U32)) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val] ⦄ := alloc.vec.Vec.index_usize_spec v i h
theorem nonces_loop (s : link.Session) : link.Session.nonces s ⦃ r => r.val.length ≤ s.items.val.length ∧
    (∀ y, y ∈ r.val ↔ y ∈ s.items.val.map (·.1)) ∧
    ((s.items.val.map (·.1.val)).Pairwise (· ≤ ·) → (nats r.val).Pairwise (· < ·)) ⦄ := by
  unfold link.Session.nonces link.Session.nonces_loop
  have hv := s.items.property
  refine index_loop _ (fun i o => o.val.length ≤ i ∧ (∀ y, y ∈ o.val ↔ y ∈ (s.items.val.take i).map (·.1)) ∧
    (∀ h : 0 < i, ∀ h' : i - 1 < s.items.val.length, o.val.getLast? = some s.items.val[i - 1].1) ∧
    ((s.items.val.map (·.1.val)).Pairwise (· ≤ ·) → (nats o.val).Pairwise (· < ·))) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp, by simp [nats]⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < s.items.val.length := by simpa using hi
    have tk : ∀ y, y ∈ (s.items.val.take (i.val + 1)).map (·.1) ↔ y ∈ o.val ∨ y = s.items.val[i.val].1 := fun y => by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.mem_append, h2]; simp
    have pushed : ∀ o' : alloc.vec.Vec U32, o'.val = o.val ++ [s.items.val[i.val].1] →
        (∀ z ∈ o.val.getLast?, z ≠ s.items.val[i.val].1) → o'.val.length ≤ i.val + 1 ∧
        (∀ y, y ∈ o'.val ↔ y ∈ (s.items.val.take (i.val + 1)).map (·.1)) ∧
        (∀ h : 0 < i.val + 1, ∀ h' : i.val + 1 - 1 < s.items.val.length, o'.val.getLast? = some s.items.val[i.val + 1 - 1].1) ∧
        ((s.items.val.map (·.1.val)).Pairwise (· ≤ ·) → (nats o'.val).Pairwise (· < ·)) := fun o' eo ne => by
      refine ⟨by simp [eo]; omega, fun y => by rw [tk, eo]; simp, fun _ _ => by simp [eo], fun hs => ?_⟩
      rw [eo, nats_append, List.pairwise_append]
      refine ⟨h4 hs, by simp [nats], fun a ha b hb => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      have hb : b = s.items.val[i.val].1.val := by simpa [nats] using hb
      have i0 : 0 < i.val := by by_contra c; rw [List.eq_nil_of_length_eq_zero (l := o.val) (by omega)] at hy; simp at hy
      have last := h3 i0 (by omega)
      have srt := List.pairwise_iff_getElem.1 hs
      have lt : s.items.val[i.val - 1].1.val < b := by
        have := srt (i.val - 1) i.val (by simp; omega) (by simpa using hi) (by omega)
        simp only [List.getElem_map] at this
        exact hb ▸ lt_of_le_of_ne this fun c => ne _ last (UScalar.eq_equiv _ _ |>.2 c)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((h2 y).1 hy)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      have hj' : j < i.val := by simp at hj; omega
      rcases Nat.lt_or_ge j (i.val - 1) with c | c
      · have := srt j (i.val - 1) (by simp; omega) (by simp; omega) c
        simp only [List.getElem_map] at this; omega
      · have : j = i.val - 1 := by omega
        subst this; exact lt
    simp only [link.Session.nonces_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    split
    · step with item_read s.items i hi as ⟨x, y, hx⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, pushed o' (by rw [ho', ← hx]) fun z hz => ?_⟩
      have : o.val = [] := by simp_all
      simp [this] at hz
    · have ne : o.val ≠ [] := fun c => by simp_all
      have lo := List.length_pos_iff.2 ne
      step as ⟨j, hj⟩
      step as ⟨z, hz⟩
      have hz' : o.val.getLast? = some z := by
        rw [List.getLast?_eq_getElem?, hz, List.getElem?_eq_getElem (by omega)]; congr 2; simp [hj]
      step with item_read s.items i hi as ⟨x, y, hx⟩
      split
      · step with item_read s.items i hi as ⟨x', y', hx'⟩
        step as ⟨o', ho'⟩
        refine ⟨_, rfl, pushed o' (by rw [ho', ← hx']) fun w hw => ?_⟩
        rw [hz'] at hw; cases hw; rw [← hx]; simpa using ‹(z != _) = true›
      · have ez : z = s.items.val[i.val].1 := by rw [← hx]; exact UScalar.eq_equiv _ _ |>.2 (by simpa using ‹¬ (z != _) = true›)
        refine (spec_ok _).2 ⟨_, rfl, by omega, fun y => ?_, fun _ _ => by rw [hz', ez]; rfl, h4⟩
        rw [tk, or_iff_left_of_imp]
        rintro rfl
        exact ez ▸ List.mem_of_getLast? hz'
  · rintro it it' o e ⟨h1, h2, -, h4⟩
    simp only [link.Session.nonces_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2, h4⟩
/-- The nonces of any session: it returns, with at most one for each item. -/
theorem nonces_total (s : link.Session) : link.Session.nonces s ⦃ r => r.val.length ≤ s.items.val.length ∧
    (r.val = [] ↔ s.items.val = []) ∧ ∀ y, y ∈ r.val ↔ y ∈ s.items.val.map (·.1) ⦄ :=
  spec_mono (nonces_loop s) fun r ⟨h1, h2, _⟩ => ⟨h1, by
    rw [List.eq_nil_iff_forall_not_mem, ← List.map_eq_nil_iff (f := (·.1)), List.eq_nil_iff_forall_not_mem]
    simp only [h2], h2⟩
theorem nonces_sorted (s : link.Session) (h : ((listing s).items.map (·.1)).Pairwise (· ≤ ·)) :
    link.Session.nonces s ⦃ r => nats r.val = (listing s).nonces ⦄ := by
  have e : (listing s).items.map (·.1) = s.items.val.map (·.1.val) := by simp [listing]
  refine spec_mono (nonces_loop s) fun r ⟨_, h2, h3⟩ => ?_
  have sd : (listing s).nonces.Pairwise (· < ·) :=
    ((h.sublist (List.dedup_sublist _)).and (List.nodup_dedup _)).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
  refine List.Pairwise.eq_of_mem_iff (h3 (e ▸ h)) sd fun y => ?_
  simp only [Listing.nonces, List.mem_dedup, e, nats, List.mem_map, h2]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, e⟩ => ⟨x, hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩
@[step] theorem nonces_spec (s : link.Session) (h : (listing s).Valid) :
    link.Session.nonces s ⦃ r => nats r.val = (listing s).nonces ⦄ :=
  nonces_sorted s (List.pairwise_map.2 (h.sorted.imp fun h => by omega))

theorem runs_le (c : ℕ) (l : List (ℕ × ℕ)) : (∀ j < l.length, ((l.take (j + 1)).filter (·.1 = l[j]!.1)).length ≤ c) ↔
    ∀ ν, (l.filter (·.1 = ν)).length ≤ c := by
  refine ⟨?_, fun h j _ => ((List.take_sublist _ _).filter _).length_le.trans (h _)⟩
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    intro h ν
    by_cases e : x.1 = ν
    · have := h l.length (by simp)
      rwa [List.take_of_length_le (by simp), getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, e] at this
    · rw [List.filter_append, List.filter_singleton, decide_eq_false e, cond_false, List.append_nil]
      refine ih (fun j hj => ?_) ν
      have := h j (by simp; omega)
      rwa [List.take_append_of_le_length (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_append_left hj,
        ← getElem!_pos l j hj] at this
theorem item_at (s : link.Session) (i : Usize) (h : i.val < s.items.val.length) : alloc.vec.Vec.index_usize s.items i ⦃ x =>
    (listing s).items[i.val]! = (x.1.val, x.2.val) ⦄ := by
  refine spec_mono (item_read s.items i h) fun x e => ?_
  rw [getElem!_pos _ _ (by simpa [listing] using h), e]; simp [listing]
theorem increasing_spec (s : link.Session) (h : s.items.val ≠ []) :
    link.Session.valid_loop0 ⟨1#usize, s.items.len⟩ s.items true ⦃ b =>
      b = true ↔ (listing s).items.Pairwise (fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) ⦄ := by
  set L := (listing s).items with hL
  have ll : L.length = s.items.val.length := by simp [hL, listing]
  have := List.length_pos_iff.2 h
  unfold link.Session.valid_loop0
  refine spec_mono (all_loop _ (fun i => L[i - 1]!.1 < L[i]!.1 ∨ L[i - 1]!.1 = L[i]!.1 ∧ L[i - 1]!.2 < L[i]!.2) _ _ _
    (by simpa) ?_ ?_) fun b hb => ?_
  · intro i it it' x h1 h2 e
    have h1 : 1 ≤ i.val := h1
    have h2 : i.val < s.items.val.length := by simpa using h2
    simp only [link.Session.valid_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨j, hj⟩
    step with item_at s j (by omega) as ⟨p, hp⟩
    step with item_at s i h2 as ⟨c, hc⟩
    obtain ⟨p, p'⟩ := p
    obtain ⟨c, c'⟩ := c
    rw [show j.val = i.val - 1 from hj] at hp
    rw [hp, hc]
    dsimp only
    cases x
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · show (if p < c then ok (cont (it', true)) else if p = c then ok (cont (it', decide (p' < c'))) else ok (cont (it', false))) ⦃ _ ⦄
      split_ifs <;> exact (spec_ok _).2 ⟨_, rfl, by scalar_tac⟩
  · intro it it' x e
    simp [link.Session.valid_loop0.body, e]
  · haveI : Trans (fun x y : ℕ × ℕ => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) 
      (fun x y : ℕ × ℕ => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) (fun x y : ℕ × ℕ => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) := ⟨fun h h' => by omega⟩
    rw [hb, ← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    simp only [true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← ll]
    refine ⟨fun g i hi => ?_, fun g j h1 h2 => ?_⟩
    · have := g (i + 1) (by simp) hi
      rwa [Nat.add_sub_cancel, getElem!_pos L i (by omega), getElem!_pos L _ hi] at this
    · have h1 : 1 ≤ j := h1
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, getElem!_pos L k (by omega), getElem!_pos L _ h2]; exact g k h2
theorem forall_bang {l : List (ℕ × ℕ)} {P : ℕ × ℕ → Prop} : (∀ j < l.length, P l[j]!) ↔ ∀ x ∈ l, P x :=
  ⟨fun h x hx => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; simpa [hj] using h j hj,
    fun h j hj => by rw [getElem!_pos l j hj]; exact h _ (List.getElem_mem hj)⟩
theorem nonce_rules (s : link.Session) (b : Bool) : link.Session.valid_loop1 ⟨0#usize, s.items.len⟩ s.items b ⦃ r =>
    r = true ↔ b = true ∧ ∀ x ∈ (listing s).items, x.1 < 1024 ∧ x.2 = 0 ⦄ := by
  have ll : (listing s).items.length = s.items.val.length := by simp [listing]
  have lim : params.LIMIT.val = 1024 := by simp [global_simps]
  unfold link.Session.valid_loop1
  refine spec_mono (all_loop _ (fun i => (listing s).items[i]!.1 < 1024 ∧ (listing s).items[i]!.2 = 0) _ _ _
    (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ h2 e
    have h2 : i.val < s.items.val.length := by simpa using h2
    simp only [link.Session.valid_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    split
    · step with item_at s i h2 as ⟨p, p', hp⟩
      split
      · step with item_at s i h2 as ⟨c, c', hc⟩
        rw [hp] at hc ⊢
        refine ⟨_, rfl, ?_⟩
        simp only [Prod.mk.injEq] at hc
        scalar_tac
      · rw [hp]; simp only [spec_ok]; refine ⟨_, rfl, ?_⟩; scalar_tac
    · simp_all
  · intro it it' x e
    simp [link.Session.valid_loop1.body, e]
  · rw [hr, ← forall_bang, ll]; simp
theorem attempt_rules (s : link.Session) (least : U32) (hl : least.val = (listing s).items[0]!.1)
    (hs : (listing s).items.Pairwise (fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2)) :
    link.Session.valid_loop2 ⟨0#usize, s.items.len⟩ s.items least true 1#usize ⦃ r => r = true ↔
      (∀ x ∈ (listing s).items, x.1 < 1024 ∧ x.2 < 1024 ∧ x.1 < least.val + 4) ∧
      (listing s).items.IsChain (fun x y => x.1 = y.1 → x.2 + 1 = y.2) ∧
      ∀ ν, ((listing s).items.filter (·.1 = ν)).length ≤ 16 ⦄ := by
  set L := (listing s).items with hL
  have ll : L.length = s.items.val.length := by simp [hL, listing]
  have lim : params.LIMIT.val = 1024 := by simp [global_simps]
  have span : params.NONCE_SPAN.val = 4 := by simp [global_simps]
  have most : params.MOST_ATTEMPTS.val = 16 := by simp [global_simps]
  have hv := s.items.property
  let cnt (j : ℕ) := ((L.take (j + 1)).filter (·.1 = L[j]!.1)).length
  let P (j : ℕ) := (L[j]!.1 < 1024 ∧ L[j]!.2 < 1024 ∧ L[j]!.1 < least.val + 4) ∧
    (0 < j → L[j - 1]!.1 = L[j]!.1 → L[j - 1]!.2 + 1 = L[j]!.2) ∧ cnt j ≤ 16
  have cnt_step (i : ℕ) (hi : i < L.length) : cnt i = if 0 < i ∧ L[i - 1]!.1 = L[i]!.1 then cnt (i - 1) + 1 else 1 := by
    have e : cnt i = ((L.take i).filter (·.1 = L[i]!.1)).length + 1 := by
      simp only [cnt]
      rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, getElem!_pos L i hi]; simp
    rw [e]
    split_ifs with c
    · simp only [cnt]; rw [Nat.sub_add_cancel c.1, c.2]
    · rw [List.filter_eq_nil_iff.2, List.length_nil]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hj' : j < i := by simp at hj; omega
      have srt := List.pairwise_iff_getElem.1 hs
      have a := srt (i - 1) i (by omega) hi (by omega)
      rw [getElem!_pos L (i - 1) (by omega), getElem!_pos L i hi] at c
      rw [List.getElem_take, getElem!_pos L i hi, decide_eq_true_iff]
      rcases Nat.lt_or_ge j (i - 1) with d | d
      · have := srt j (i - 1) (by omega) (by omega) d; omega
      · obtain rfl : j = i - 1 := by omega
        omega
  unfold link.Session.valid_loop2
  refine index_loop _ (fun i x => x.2.val ≤ i + 1 ∧ (0 < i → x.2.val = cnt (i - 1) ∧ x.2.val ≤ i) ∧
    (x.1 = true ↔ ∀ j < i, P j)) _ _ _ _ (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, run⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < s.items.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    have all : (∀ j < i.val + 1, P j) ↔ o = true ∧ P i.val := by rw [Nat.forall_lt_succ_right, h3]
    have cs := cnt_step i.val (by omega)
    simp only [link.Session.valid_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with item_at s i hi as ⟨nu, a, hx⟩
    rw [← hL] at hx
    have lst : o = true → nu.val < 1024 → least.val < 1024 := fun ho hn => by
      rcases Nat.eq_zero_or_pos i.val with z | z
      · rw [z] at hx; rw [hl, hx]; exact hn
      · exact hl ▸ (h3.1 ho 0 z).1.1
    have first : (if o = true then (if nu < params.LIMIT then (do
          let b : Bool ← if a < params.LIMIT then (do let i1 ← least + params.NONCE_SPAN; ok (decide (nu < i1))) else ok false
          ok (it', b)) else ok (it', false)) else ok (it', false) : Result (Span × Bool)) ⦃ y z => y = it' ∧
        (z = true ↔ o = true ∧ nu.val < 1024 ∧ a.val < 1024 ∧ nu.val < least.val + 4) ⦄ := by
      split_ifs with c1 c2 c3
      · have := lst c1 (by scalar_tac)
        step as ⟨k, hk⟩
        scalar_tac
      all_goals simp only [bind_tc_ok, spec_ok, uncurry']; scalar_tac
    step with first as ⟨y, z, hy, hz⟩
    subst hy
    have second : (if i > 0#usize then (do
          let i1 ← i - 1#usize
          let (i2, _) ← alloc.vec.Vec.index_usize s.items i1
          if i2 = nu then
            let ok4 : Bool ← if z = true then (do
              let i3 ← i - 1#usize
              let (_, i4) ← alloc.vec.Vec.index_usize s.items i3
              let i5 ← i4 + 1#u32
              ok (decide (i5 = a))) else ok false
            let run2 ← run + 1#usize
            ok (ok4, run2)
          else ok (z, 1#usize)) else ok (z, 1#usize) : Result (Bool × Usize)) ⦃ w r => r.val = cnt i.val ∧ r.val ≤ i.val + 1 ∧
        (w = true ↔ z = true ∧ (0 < i.val → L[i.val - 1]!.1 = L[i.val]!.1 → L[i.val - 1]!.2 + 1 = L[i.val]!.2)) ⦄ := by
      split
      · have i0 : 0 < i.val := by scalar_tac
        obtain ⟨r1, r2⟩ := h2 i0
        step as ⟨j, hj⟩
        step with item_at s j (by omega) as ⟨p, p', hp⟩
        rw [show j.val = i.val - 1 from hj] at hp
        rw [hp, hx] at cs ⊢
        dsimp only at cs ⊢
        split
        · rename_i c
          have c : p.val = nu.val := by rw [c]
          rw [if_pos ⟨i0, c⟩] at cs
          split
          · rename_i hz'
            have := (h3.1 (hz.1 hz').1 (i.val - 1) (by omega)).1.2.1
            rw [hp] at this
            step as ⟨j', hj'⟩
            step with item_at s j' (by omega) as ⟨u, hu⟩
            obtain ⟨u, u'⟩ := u
            rw [show j'.val = i.val - 1 from hj', hp] at hu
            simp only [Prod.mk.injEq] at hu this
            step as ⟨k, hk⟩
            step as ⟨r, hr⟩
            refine ⟨by omega, by omega, ?_⟩
            simp only [hz', i0, c, true_and, forall_const]; scalar_tac
          · rename_i hz'
            simp only [bind_tc_ok]
            step as ⟨r, hr⟩
            exact ⟨by omega, by omega, by simp [hz']⟩
        · rename_i c
          have c : p.val ≠ nu.val := fun e => c (UScalar.eq_equiv _ _ |>.2 e)
          rw [if_neg fun h => c h.2] at cs
          simp [c, cs]
      · have i0 : i.val = 0 := by scalar_tac
        rw [cs]; simp [i0]
    step with second as ⟨w, r, hr, hr', hw⟩
    have fin : ∀ f : Bool, (f = true ↔ w = true ∧ r.val ≤ 16) → (f = true ↔ ∀ j < i.val + 1, P j) := fun f hf => by
      have : P i.val ↔ (nu.val < 1024 ∧ a.val < 1024 ∧ nu.val < least.val + 4) ∧
          (0 < i.val → L[i.val - 1]!.1 = L[i.val]!.1 → L[i.val - 1]!.2 + 1 = L[i.val]!.2) ∧ cnt i.val ≤ 16 :=
        and_congr_left' (by rw [hx])
      rw [hf, all, hw, hz, hr, this]; simp only [and_assoc]; rfl
    split
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun _ => ⟨hr, hr'⟩, fin _ (by scalar_tac)⟩
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun _ => ⟨hr, hr'⟩, fin _ (by simp_all)⟩
  · rintro it it' ⟨o, run⟩ e ⟨-, -, h3⟩
    simp only [link.Session.valid_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h3.trans ?_⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← ll, P]
    rw [← runs_le, ← forall_bang, List.isChain_iff_getElem, forall₂_and, forall₂_and (Q := fun j _ => cnt j ≤ 16)]
    refine and_congr Iff.rfl (and_congr_left fun _ => ⟨fun g i hi => ?_, fun g j h2 h1 => ?_⟩)
    · have := g (i + 1) hi (by simp)
      rwa [Nat.add_sub_cancel, getElem!_pos L i (by omega), getElem!_pos L _ hi] at this
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, getElem!_pos L k (by omega), getElem!_pos L _ h2]; exact g k h2
@[step] theorem valid_spec (s : link.Session) : link.Session.valid s ⦃ b => b = true ↔ (listing s).Valid ⦄ := by
  have par : params.PARTIES.val = 4 := by simp [global_simps]
  have most : params.MOST_NONCES.val = 8 := by simp [global_simps]
  have ll : (listing s).items.length = s.items.val.length := by simp [listing]
  have r0 : Std.Array.index_usize s.roles 0#usize = ok s.roles.val[0]! := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (role_read s 0#usize (by simp)); rw [e, h]; rfl
  have r1 : Std.Array.index_usize s.roles 1#usize = ok s.roles.val[1]! := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (role_read s 1#usize (by simp)); rw [e, h]; rfl
  have r2 : Std.Array.index_usize s.roles 2#usize = ok s.roles.val[2]! := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (role_read s 2#usize (by simp)); rw [e, h]; rfl
  have eD : (listing s).D = (s.roles.val[0]!).val := rfl
  have e1 : (listing s).E₁ = (s.roles.val[1]!).val := rfl
  have e2 : (listing s).E₂ = (s.roles.val[2]!).val := rfl
  have eP : (listing s).plan = s.plan.val := rfl
  unfold link.Session.valid Listing.Valid
  rw [eD, e1, e2, eP]
  simp only [r0, r1, r2, bind_tc_ok]
  generalize s.roles.val[0]! = a
  generalize s.roles.val[1]! = b
  generalize s.roles.val[2]! = c
  have roles : (if a < params.PARTIES then if b < params.PARTIES then if c < params.PARTIES then if (a != b) = true then
      if (a != c) = true then ok (b != c) else ok false else ok false else ok false else ok false else ok false : Result Bool) ⦃ r =>
      r = true ↔ a.val < 4 ∧ b.val < 4 ∧ c.val < 4 ∧ a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val ⦄ := by
    split_ifs <;> simp only [spec_ok] <;> scalar_tac
  step with roles as ⟨r, hr⟩
  clear roles r0 r1 r2
  split
  swap
  · rename_i n
    exact (spec_ok _).2 ⟨nofun, fun h => absurd (hr.2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩) n⟩
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hr.1 ‹_›
  simp only [g0, g1, g2, g3, g4, g5, ne_eq, not_false_eq_true, true_and]
  have plans : link.Session.plans s ⦃ o => o.isNone = true ↔ ¬ s.plan.val ≤ 1 ⦄ := by
    unfold link.Session.plans
    split
    · rename_i h; have e : s.plan.val = 0 := by rw [h]; rfl
      simp [e]
    · rename_i h; have e : s.plan.val = 1 := by rw [h]; rfl
      simp [e]
    · rename_i h0 h1
      have e0 : s.plan.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
      have e1 : s.plan.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
      simp; omega
  step with plans as ⟨o, ho⟩
  split
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 (ho.1 ‹_›)⟩
  have hp : s.plan.val ≤ 1 := by by_contra c; exact ‹¬ _› (ho.2 c)
  step as ⟨e, he⟩
  have em : ¬ (listing s).items = [] ↔ ¬ s.items.val = [] := by simp [listing]
  split
  · rename_i c
    exact (spec_ok _).2 ⟨nofun, fun h => absurd (List.isEmpty_iff.1 (he ▸ c)) (em.1 h.2.1)⟩
  have ne : s.items.val ≠ [] := fun c => ‹¬ e = true› (by rw [he, c]; rfl)
  step with increasing_spec s ne as ⟨i, hi⟩
  split
  swap
  · rename_i n
    exact (spec_ok _).2 ⟨nofun, fun h => absurd (hi.2 h.2.2.1) n⟩
  have hi := hi.1 ‹_›
  simp only [hp, em.2 ne, hi, not_false_eq_true, true_and]
  step as ⟨k, hk⟩
  rw [← attempts_iff] at hk
  split
  · have := hk.1 ‹_›
    refine spec_mono (nonce_rules s _) fun r h => ?_
    rw [h, if_neg (by simp [this]), ll]
    have : decide (s.items.len ≤ params.MOST_NONCES) = true ↔ s.items.val.length ≤ 8 := by scalar_tac
    rw [this]
  · have : (listing s).attempts = true := by
      rename_i n; by_contra c; exact n (hk.2 (by simpa using c))
    step with item_at s 0#usize (List.length_pos_iff.2 ne) as ⟨u, v, hu⟩
    have hu : (listing s).items[0]! = (u.val, v.val) := hu
    refine spec_mono (attempt_rules s u (by rw [hu]) hi) fun r h => ?_
    have hd : (listing s).items.head! = (u.val, v.val) := by
      rw [← hu]; cases (listing s).items <;> rfl
    rw [h, if_pos this, hd]

end Refine.Stateless
