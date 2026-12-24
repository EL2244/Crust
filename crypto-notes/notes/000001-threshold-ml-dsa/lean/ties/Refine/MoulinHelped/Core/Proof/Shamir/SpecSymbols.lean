import Refine.MoulinHelped.Core.Proof.Shamir.Mix
import Refine.MoulinHelped.Core.Proof.Shamir.SpecSmall
import Refine.MoulinHelped.Core.Proof.Shamir.SpecWeigh
/-! # symbols -/
noncomputable section
namespace Refine.Helped.PointsSym
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Finset Refine.Helped
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
omit X [Fact m.Prime] in
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

omit X [Fact m.Prime] in
theorem lt_groupsN {n f g : ℕ} : g < groupsN n f ↔ (f + 1) * g < n := by
  rw [groupsN_eq_per, MoulinMajority.Check.ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega),
    show n + (f + 1) - 1 = n + f by omega, show (g + 1) * (f + 1) = (f + 1) * g + (f + 1) by ring]
  omega

omit X [Fact m.Prime] in
theorem secret_push' {T : Type} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e

omit X [Fact m.Prime] in
theorem slice_map {α β : Type} (h : α → β) (a b : ℕ) (l : List α) :
    (List.slice a b l).map h = ((l.map h).drop a).take (b - a) := by
  simp [List.slice, List.map_take, List.map_drop]

def entryOf (vs : List (ZMod m)) (f : ℕ) (p : ZMod m) (g : ℕ) : ZMod m :=
  weighL ((vs.drop ((f + 1) * g)).take (f + 1)) (powL p (f + 1))

omit X in
theorem symbolsL_eq (vs ps : List (ZMod m)) (f : ℕ) :
    symbolsL vs ps f = ps.flatMap fun p => (List.range (groupsN vs.length f)).map (entryOf vs f p) := rfl

omit X in
theorem inner_spec (L : Laws I m) (values : Slice F) (hv : Goods L values.val) (f : ℕ) (size : Usize)
    (hsz : size.val = f + 1) (hs32 : size.val < 2 ^ 32) (powers : alloc.vec.Vec F) (p : ZMod m)
    (hp : Goods L powers.val ∧ powers.val.map L.val = powL p size.val) (length : Usize)
    (hlen : length.val = groupsN values.val.length f) (rows : secret.Secret (alloc.vec.Vec F)) (base : List (ZMod m))
    (hr : Goods L (show alloc.vec.Vec F from rows).val ∧ (show alloc.vec.Vec F from rows).val.map L.val = base)
    (hroom : (show alloc.vec.Vec F from rows).val.length + length.val ≤ Usize.max) :
    shamir.symbols_loop0_loop0 I ⟨0#usize, length⟩ values size rows powers ⦃ r =>
      Goods L (show alloc.vec.Vec F from r).val ∧ (show alloc.vec.Vec F from r).val.map L.val =
        base ++ (List.range length.val).map (entryOf (values.val.map L.val) f p) ⦄ := by
  unfold shamir.symbols_loop0_loop0
  refine span_loop _ (fun k (s : secret.Secret (alloc.vec.Vec F)) => Goods L (show alloc.vec.Vec F from s).val ∧
      (show alloc.vec.Vec F from s).val.map L.val = base ++ (List.range k).map (entryOf (values.val.map L.val) f p) ∧
      (show alloc.vec.Vec F from s).val.length = (show alloc.vec.Vec F from rows).val.length + k) _ _ _ _ (by simp)
    ⟨hr.1, by simp [hr.2], by simp⟩ ?_ ?_
  · intro g it it' s _ hg en J
    simp only [shamir.symbols_loop0_loop0.body, en, bind_tc_ok]
    have hgv : size.val * g.val < values.val.length := by
      have := lt_groupsN.1 (hlen ▸ hg); rwa [hsz]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2, hi2'⟩
    by_cases hl : i2 < size
    · simp only [hl, if_true, bind_tc_ok]
      step as ⟨i3, hi3⟩
      step as ⟨sl, hsl, hsl'⟩
      have vl : values.len.val = values.val.length := by simp
      have esl : sl.val.map L.val = ((values.val.map L.val).drop ((f + 1) * g.val)).take (f + 1) := by
        rw [hsl, slice_map, hi3, hsz]
        have : values.val.length - (f + 1) * g.val ≤ f + 1 := by
          have := hl; simp only [UScalar.lt_equiv] at this; rw [hi2, hi1, hsz] at this; simp at this; omega
        rw [vl, List.take_of_length_le (by simp only [List.length_drop, List.length_map]; omega),
          List.take_of_length_le (by simp only [List.length_drop, List.length_map]; omega)]
      have gs : Goods L sl.val := fun x hx => hv x (by
        rw [hsl] at hx; simp only [List.slice] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have dv : (alloc.vec.Vec.deref powers).val = powers.val := by first | rfl | simp [alloc.vec.Vec.deref]
      have gp : Goods L powers.deref.val := dv ▸ hp.1
      have hsl_len : sl.val.length ≤ f + 1 := by
        have h1 := congrArg List.length esl; simp only [List.length_map, List.length_take] at h1; omega
      have hmin : min sl.val.length powers.deref.val.length < 2 ^ 32 := by
        have := min_le_left sl.val.length powers.deref.val.length; omega
      step with points_weigh_spec L sl powers.deref gs gp hmin as ⟨t, ht, et⟩
      have jl := J.2.2
      have hr2 := hroom
      dsimp only at jl hr2
      step with secret_push' I.zeroizeDefaultIsZeroesInst s t (by omega) as ⟨r1, er1⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro x hx
        simp only [er1, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact J.1 x hx
        · exact ht
      · simp only [er1, List.map_append, J.2.1, List.range_succ, List.map_cons, List.map_nil, List.append_assoc, et]
        congr 2
        rw [entryOf, ← esl, dv, hp.2, hsz]
      · simp only [er1, List.length_append, List.length_singleton] at jl ⊢; omega
    · simp only [hl, if_false]
      step as ⟨x, hx⟩
      step as ⟨last, hlast⟩
      step as ⟨i3, hi3⟩
      step as ⟨sl, hsl, hsl'⟩
      have vl : values.len.val = values.val.length := by simp
      have esl : sl.val.map L.val = ((values.val.map L.val).drop ((f + 1) * g.val)).take (f + 1) := by
        rw [hsl, slice_map, hi3, hsz]
        rw [hlast, hx, hsz, show (f + 1) * g.val + (f + 1) - (f + 1) * g.val = f + 1 by omega]
      have gs : Goods L sl.val := fun x hx => hv x (by
        rw [hsl] at hx; simp only [List.slice] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have dv : (alloc.vec.Vec.deref powers).val = powers.val := by first | rfl | simp [alloc.vec.Vec.deref]
      have gp : Goods L powers.deref.val := dv ▸ hp.1
      have hsl_len : sl.val.length ≤ f + 1 := by
        have h1 := congrArg List.length esl; simp only [List.length_map, List.length_take] at h1; omega
      have hmin : min sl.val.length powers.deref.val.length < 2 ^ 32 := by
        have := min_le_left sl.val.length powers.deref.val.length; omega
      step with points_weigh_spec L sl powers.deref gs gp hmin as ⟨t, ht, et⟩
      have jl := J.2.2
      have hr2 := hroom
      dsimp only at jl hr2
      step with secret_push' I.zeroizeDefaultIsZeroesInst s t (by omega) as ⟨r1, er1⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro x hx
        simp only [er1, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact J.1 x hx
        · exact ht
      · simp only [er1, List.map_append, J.2.1, List.range_succ, List.map_cons, List.map_nil, List.append_assoc, et]
        congr 2
        rw [entryOf, ← esl, dv, hp.2, hsz]
      · simp only [er1, List.length_append, List.length_singleton] at jl ⊢; omega
  · intro it it' s en J
    simp only [shamir.symbols_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.1, J.2.1⟩

theorem outer_spec (L : Laws I m) (values : Slice F) (hv : Goods L values.val) (parties : Slice U8) (f : ℕ) (size : Usize)
    (hsz : size.val = f + 1) (hs32 : size.val < 2 ^ 32) (length : Usize)
    (hlen : length.val = groupsN values.val.length f) (rows : secret.Secret (alloc.vec.Vec F))
    (hr : (show alloc.vec.Vec F from rows).val = []) (hroom : parties.val.length * length.val ≤ Usize.max) :
    shamir.symbols_loop0 I ⟨0#usize, parties.len⟩ values parties size length rows ⦃ r =>
      Goods L (show alloc.vec.Vec F from r).val ∧ (show alloc.vec.Vec F from r).val.map L.val =
        (numL (parties.val.map (·.val)) : List (ZMod m)).flatMap fun p =>
          (List.range length.val).map (entryOf (values.val.map L.val) f p) ⦄ := by
  unfold shamir.symbols_loop0
  have sl : parties.len.val = parties.val.length := by simp
  refine span_loop _ (fun k (s : secret.Secret (alloc.vec.Vec F)) => Goods L (show alloc.vec.Vec F from s).val ∧
      (show alloc.vec.Vec F from s).val.map L.val = ((numL (parties.val.map (·.val)) : List (ZMod m)).take k).flatMap
        (fun p => (List.range length.val).map (entryOf (values.val.map L.val) f p)) ∧
      (show alloc.vec.Vec F from s).val.length = k * length.val) _ _ _ _ (by simp)
    ⟨fun x hx => by simp [hr] at hx, by simp [hr], by simp [hr]⟩ ?_ ?_
  · intro j it it' s _ hj en J
    simp only [shamir.symbols_loop0.body, en, bind_tc_ok]
    rw [sl] at hj
    step as ⟨b, hb⟩
    step as ⟨b1, hb1⟩
    step with L.small b1 as ⟨t, ht, et⟩
    step with points_powers_spec L t ht size as ⟨pw, hpw, epw⟩
    have jl := J.2.2
    dsimp only at jl
    have hroom' : (show alloc.vec.Vec F from s).val.length + length.val ≤ Usize.max := by
      have : (j.val + 1) * length.val ≤ parties.val.length * length.val := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; dsimp only; omega
    step with inner_spec L values hv f size hsz hs32 pw (L.val t) ⟨hpw, epw⟩ length hlen s _ ⟨J.1, rfl⟩ hroom' as ⟨r1, hr1, er1⟩
    refine ⟨_, rfl, hr1, ?_, ?_⟩
    · rw [er1, J.2.1]
      have hjn : j.val < (numL (parties.val.map (·.val)) : List (ZMod m)).length := by simp [numL]; omega
      rw [List.take_succ_eq_append_getElem hjn, List.flatMap_append]
      congr 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2
      rw [et]
      simp only [numL, hb1, hb, List.getElem_map, UScalar.hcast_val_eq]
      rw [Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)]
      simp
    · have h1 := congrArg List.length er1
      simp only [List.length_map, List.length_append, List.length_range] at h1
      rw [h1, jl, Nat.succ_mul]
  · intro it it' s en J
    simp only [shamir.symbols_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J.1, ?_⟩
    rw [J.2.1, sl]
    simp only [numL, List.map_map]
    rw [List.take_of_length_le (by simp)]

/-- symbols computes symbolsL. -/
@[step] theorem _root_.Refine.Helped.points_symbols_spec (L : Laws I m) (values : Slice F) (parties : Slice U8) (degree : Usize)
    (hv : Goods L values.val) (hd : degree.val + 1 < 2 ^ 32)
    (hs : parties.val.length * groupsN values.val.length degree.val ≤ Usize.max) :
    shamir.symbols I values parties degree ⦃ r => Goods L r.val ∧
      r.val.map L.val = symbolsL (values.val.map L.val) (numL (parties.val.map (·.val))) degree.val ⦄ := by
  unfold shamir.symbols
  step as ⟨size, hsize⟩
  step with points_groups_spec values.len degree (by scalar_tac) as ⟨length, hlength⟩
  have vl : values.len.val = values.val.length := by simp
  rw [vl] at hlength
  step as ⟨i2, hi2⟩
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_mono (outer_spec L values hv parties degree.val size hsize (by omega) length hlength _
    rfl
    (by rw [hlength]; exact hs)) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, symbolsL_eq, hlength]
  simp

end Refine.Helped.PointsSym
