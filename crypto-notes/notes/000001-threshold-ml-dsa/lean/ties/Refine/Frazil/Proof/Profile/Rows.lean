import Refine.Frazil.Proof.Profile.Valid
/-! # Profiles and bodies from their bytes -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

/-- The profile that five bytes name. -/
def Spelt (b : List U8) (p : Profile) : Prop := Tabled p ∧ p.signers.val = 0 ∧ namedSet p = 0 ∧ profileBytes p = bytes b
theorem spelt_iff {b : List U8} : Spelt b p ↔ Tabled p ∧ p.signers.val = 0 ∧ namedSet p = 0 ∧
    [if p.firm then 4 else (if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p, p.t.val, p.n.val, p.f.val, 1 + 8 * p.levers.val] = nats b :=
  and_congr_right fun h => by rw [bytes_eq_iff, profileBytes_eq h]
theorem spelt_some {b : List U8} {q : Profile} (h : Spelt b q) : (ok (some q) : Result (Option Profile)) ⦃ r => ∀ p, r = some p ↔ Spelt b p ⦄ :=
  (spec_ok _).2 fun p => ⟨by rintro ⟨rfl⟩; exact h, fun x => by
    rw [profileBytes_on h.1 x.1 (h.2.1.trans x.2.1.symm) (h.2.2.1.trans x.2.2.1.symm) (h.2.2.2.trans x.2.2.2.symm)]⟩
theorem spelt_none {b : List U8} (h : ∀ p, ¬ Spelt b p) : (ok none : Result (Option Profile)) ⦃ r => ∀ p, r = some p ↔ Spelt b p ⦄ :=
  (spec_ok _).2 fun p => ⟨nofun, fun x => absurd x (h p)⟩
theorem index_five {b : Slice U8} {b0 b1 b2 b3 b4 : U8} (eb : b.val = [b0, b1, b2, b3, b4]) : Slice.index_usize b 0#usize = ok b0 ∧
    Slice.index_usize b 1#usize = ok b1 ∧ Slice.index_usize b 2#usize = ok b2 ∧ Slice.index_usize b 3#usize = ok b3 ∧ Slice.index_usize b 4#usize = ok b4 ∧
    Slice.len b = profile.PROFILE_BYTES := by
  refine ⟨?_, ?_, ?_, ?_, ?_, UScalar.eq_of_val_eq ?_⟩ <;> simp [Slice.index_usize, eb]
theorem byte_masks (x : U8) : ((x &&& ~~~17#u8) = 2#u8 ↔ x.val = 2 ∨ x.val = 3 ∨ x.val = 18 ∨ x.val = 19) ∧ ((x &&& 1#u8) = 1#u8 ↔ x.val % 2 = 1) ∧
    (x &&& 31#u8).val = x.val % 32 ∧ (x &&& 7#u8).val = x.val % 8 := by
  refine ⟨?_, ?_, Nat.and_two_pow_sub_one_eq_mod x.val 5 ▸ UScalar.val_and .., Nat.and_two_pow_sub_one_eq_mod x.val 3 ▸ UScalar.val_and ..⟩
  all_goals
    obtain ⟨x⟩ := x
    have : ∀ x : BitVec 8, ((x &&& ~~~17#8) = 2#8 ↔ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 18 ∨ x.toNat = 19) ∧ ((x &&& 1#8) = 1#8 ↔ x.toNat % 2 = 1) := by
      decide +kernel
  · exact ⟨fun e => (this x).1.1 (congrArg UScalar.bv e), fun e => UScalar.eq_of_val_eq (congrArg BitVec.toNat ((this x).1.2 e))⟩
  · exact ⟨fun e => (this x).2.1 (congrArg UScalar.bv e), fun e => UScalar.eq_of_val_eq (congrArg BitVec.toNat ((this x).2.2 e))⟩
theorem u8_eq (x y : U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := by simp
theorem decode_low (b : Slice U8) {b0 b1 b2 b3 b4 : U8} (eb : b.val = [b0, b1, b2, b3, b4]) (l0 : b0.val < 32) (l4 : b4.val < 8) :
    Profile.decode b ⦃ r => ∀ p, r = some p ↔ Spelt b.val p ⦄ := by
  obtain ⟨g0, g1, g2, g3, g4, len⟩ := index_five eb
  have sp : ∀ p, Spelt b.val p ↔ Tabled p ∧ p.signers.val = 0 ∧ namedSet p = 0 ∧
      (if p.firm then 4 else (if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p) = b0.val ∧ p.t.val = b1.val ∧ p.n.val = b2.val ∧ p.f.val = b3.val ∧
      1 + 8 * p.levers.val = b4.val := fun p => by simp only [spelt_iff, eb, nats, List.map, List.cons.injEq, and_true]
  have c : ∀ x : U8, (UScalar.cast .Usize x).val = x.val := fun x => by scalar_tac
  rw [Profile.decode]
  simp only [len, g0, g1, g2, g3, g4, if_true, bind_tc_ok, lift, bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  split
  · have h0 : b0.val = 4 := by scalar_tac
    have firm : ∀ p, Spelt b.val p → Tabled p ∧ p.firm = true ∧ p.f = UScalar.cast .Usize b3 := fun p x => by
      obtain ⟨h, -, -, a, -, -, d, -⟩ := (sp p).1 x
      refine ⟨h, by_contra fun e => ?_, UScalar.eq_of_val_eq (d.trans (c _).symm)⟩
      have := guardByte_cases p
      rw [if_neg e] at a
      split_ifs at a <;> omega
    step as ⟨o, ho⟩
    rcases o with _ | q
    · rw [branch_none, bind_tc_ok]
      exact spelt_none fun p x => nomatch (ho p).2 (firm p x)
    obtain ⟨h, e, -⟩ := (ho q).1 rfl
    rw [branch_some, bind_tc_ok]
    step with encode_spec q h as ⟨a, ha⟩
    step with Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec _ u8_eq as ⟨s, hs⟩
    split
    · exact spelt_some ⟨h, (h.firm_facts e).2.2.2.2.1, by simp [namedSet, (h.firm e).2.1], by rw [← ha]; simp_all⟩
    · refine spelt_none fun p x => ‹¬ _› ?_
      obtain ⟨rfl⟩ := (ho p).2 (firm p x)
      rw [hs, decide_eq_true_eq]
      exact bytes_inj.1 (ha.trans x.2.2.2)
  have h0 : b0.val ≠ 4 := by scalar_tac
  have bare : ∀ p, Spelt b.val p → Bare p ∧ (if Three p then 3 else 2) + 16 * p.late.toNat = b0.val ∧ b4.val = 1 := fun p x => by
    obtain ⟨h, -, -, a, -, -, -, v⟩ := (sp p).1 x
    have e : p.firm = false := by cases e : p.firm; rfl; rw [e, if_pos rfl] at a; omega
    rw [e, if_neg Bool.false_ne_true] at a
    rcases guardByte_cases p with g | g | g
    · exact ⟨⟨e, g.1, by omega⟩, by omega, by omega⟩
    all_goals omega
  split
  · rename_i c
    have c : ¬ (b0.val = 2 ∨ b0.val = 3 ∨ b0.val = 18 ∨ b0.val = 19) := fun x => by rw [(byte_masks b0).1.2 x] at c; simp at c
    exact spelt_none fun p x => by have := p.late.toNat_le; have e := (bare p x).2.1; split_ifs at e <;> omega
  rename_i c0
  have c0 := (byte_masks b0).1.1 (by by_contra x; exact c0 (bne_iff_ne.2 x))
  split
  · exact spelt_none fun p x => by have := (bare p x).2.2; scalar_tac
  have h4 : b4.val = 1 := by scalar_tac
  obtain ⟨form, ef, hf⟩ : ∃ form : Form, (if (b0 &&& 1#u8) = 1#u8 then ok Form.Three else ok Form.Two : Result Form) = ok form ∧
      ∀ p : Profile, p.form = form ↔ (if Three p then 1 else 0) = b0.val % 2 := by
    have := (byte_masks b0).2.1
    split
    · exact ⟨_, rfl, fun p => by unfold Three; cases p.form <;> simp_all⟩
    · exact ⟨_, rfl, fun p => by unfold Three; cases p.form <;> simp_all <;> omega⟩
  have late : ∀ l : Bool, (decide (b0 ≥ 16#u8) = l ↔ l.toNat = b0.val / 16) := fun l => by
    by_cases x : b0 ≥ 16#u8 <;> cases l <;> simp [x] <;> scalar_tac
  rw [ef, bind_tc_ok]
  step as ⟨o, ho⟩
  have early : ∀ p, Spelt b.val p → o = some { p with late := false } ∧ decide (b0 ≥ 16#u8) = p.late := fun p x => by
    obtain ⟨h, z, -, -, x1, x2, x3, -⟩ := (sp p).1 x
    obtain ⟨y, e, -⟩ := bare p x
    have := p.late.toNat_le
    exact ⟨(ho _).2 ⟨Tabled.early h, z, (hf p).2 (by split_ifs at e ⊢ <;> omega), UScalar.eq_of_val_eq (x1.trans (c _).symm),
      UScalar.eq_of_val_eq (x2.trans (c _).symm), UScalar.eq_of_val_eq (x3.trans (c _).symm), rfl, y⟩, (late _).2 (by split_ifs at e <;> omega)⟩
  rcases o with _ | q
  · rw [branch_none, bind_tc_ok]
    exact spelt_none fun p x => nomatch (early p x).1
  rw [branch_some, bind_tc_ok]
  simp only [Profile.with_late_approval, bind_tc_ok]
  step as ⟨v, hv⟩
  split
  · obtain ⟨-, z, x, x1, x2, x3, -, y⟩ := (ho q).1 rfl
    have l := (late _).1 rfl
    have t := (hf q).1 x
    refine spelt_some ((sp _).2 ⟨hv.1 ‹_›, z, by simp [namedSet, y.2.1], ?_, by simp [x1], by simp [x2], by simp [x3], by simp [y.2.2, h4]⟩)
    simp only [y.1, guardByte, y.2.1, l]
    change (if Three q then 3 else 2) + _ + _ = _
    split_ifs at t ⊢ <;> omega
  · refine spelt_none fun p x => ‹¬ _› (hv.2 ?_)
    obtain ⟨⟨rfl⟩, e⟩ := early p x
    rw [e]; exact x.1
theorem decode_plain (b : Slice U8) {b0 b1 b2 b3 b4 : U8} (eb : b.val = [b0, b1, b2, b3, b4]) (l4 : b4.val < 8) :
    Profile.decode b ⦃ r => ∀ p, r = some p ↔ Spelt b.val p ⦄ := by
  by_cases l0 : b0.val < 32
  · exact decode_low b eb l0 l4
  obtain ⟨g0, g1, g2, g3, g4, len⟩ := index_five eb
  rw [Profile.decode]
  simp only [len, g0, g4, if_true, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_pos (by scalar_tac), sealed.decode]
  obtain ⟨g, eg, n, hg⟩ : ∃ g : sealed.Guards, (if b0 < 64#u8 then ok .All else ok (.Signers 0#u32) : Result sealed.Guards) = ok g ∧
      (∀ q : Profile, namedSet { q with guards := g } = 0) ∧ ∀ p : Profile, Spelt b.val p → p.firm = false ∧ p.guards = g := by
    have : ∀ p, Spelt b.val p → p.firm = false ∧ (if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p = b0.val := fun p x => by
      have a := (spelt_iff.1 x).2.2.2
      simp only [eb, nats, List.map, List.cons.injEq] at a
      have a := a.1
      have e : p.firm = false := by cases e : p.firm; rfl; rw [e, if_pos rfl] at a; omega
      exact ⟨e, by rwa [e, if_neg Bool.false_ne_true] at a⟩
    split
    · refine ⟨_, rfl, fun _ => rfl, fun p x => ⟨(this p x).1, ?_⟩⟩
      have a := (this p x).2; have := p.late.toNat_le
      rcases guardByte_cases p with g | g | g
      · split_ifs at a <;> omega
      · exact g.1
      · exfalso; scalar_tac
    · refine ⟨_, rfl, fun _ => rfl, fun p x => ⟨(this p x).1, ?_⟩⟩
      have a := (this p x).2; have := p.late.toNat_le
      rcases guardByte_cases p with g | g | ⟨⟨S, g⟩, -⟩
      · split_ifs at a <;> omega
      · split_ifs at a <;> scalar_tac
      · rw [g, show S = 0#u32 from UScalar.eq_of_val_eq ((naming_of g).2.2.symm.trans x.2.2.1)]
  simp only [g0, g1, g2, g3, g4, eg, bind_tc_ok, lift]
  refine spec_bind (decode_low _ (b0 := b0 &&& 31#u8) rfl (by rw [(byte_masks b0).2.2.1]; omega) l4) fun o ho => ?_
  have inner : ∀ p, Spelt b.val p → o = some { p with guards := .None } := fun p x => by
    obtain ⟨h, z, -, a⟩ := spelt_iff.1 x
    refine (ho _).2 (spelt_iff.2 ⟨Tabled.unguarded h, z, rfl, ?_⟩)
    simp only [eb, nats, List.map, List.cons.injEq, (hg p x).1, Bool.false_eq_true, if_false, to_slice_val, Array.make, Array.from_val, (byte_masks b0).2.2.1] at a ⊢
    refine ⟨?_, a.2⟩
    have := guardByte_cases p; have := p.late.toNat_le; have a := a.1
    change (if Three p then 3 else 2) + 16 * p.late.toNat + 0 = _
    split_ifs at a ⊢ <;> omega
  have back : ∀ p q, Spelt b.val p → o = some q → p = { q with guards := g } := fun p q x e => by
    obtain ⟨rfl⟩ := e.symm.trans (inner p x)
    rw [← (hg p x).2]
  rcases o with _ | q
  · rw [branch_none, bind_tc_ok]
    exact spelt_none fun p x => nomatch inner p x
  rw [branch_some, bind_tc_ok]
  simp only [sealed.Profile.with_guards, bind_tc_ok]
  step as ⟨v, hv⟩
  split
  swap
  · exact spelt_none fun p x => ‹¬ _› (hv.2 (back p q x rfl ▸ x.1))
  have h := hv.1 ‹_›
  step with encode_spec _ h as ⟨a, ha⟩
  step with Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec _ u8_eq as ⟨s, hs⟩
  split
  · exact spelt_some ⟨h, ((ho q).1 rfl).2.1, n q, by rw [← ha]; simp_all⟩
  · refine spelt_none fun p x => ‹¬ _› ?_
    rw [hs, decide_eq_true_eq]
    exact bytes_inj.1 (ha.trans (back p q x rfl ▸ x.2.2.2))
@[step] theorem decode_spec (b : Slice U8) :
    Profile.decode b ⦃ r => ∀ p, r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ namedSet p = 0 ∧ profileBytes p = bytes b.val ⦄ := by
  change _ ⦃ r => ∀ p, r = some p ↔ Spelt b.val p ⦄
  by_cases hl : b.val.length = 5
  swap
  · have len : Slice.len b ≠ profile.PROFILE_BYTES := fun e => hl (by simpa using congrArg UScalar.val e)
    rw [Profile.decode]
    simp only [len, if_false, bne_iff_ne.2 len, if_true]
    exact spelt_none fun p x => hl (by rw [← bytes_length, ← x.2.2.2, profileBytes_length])
  obtain ⟨b0, b1, b2, b3, b4, eb⟩ : ∃ b0 b1 b2 b3 b4, b.val = [b0, b1, b2, b3, b4] := by
    match b.val, hl with
    | [b0, b1, b2, b3, b4], _ => exact ⟨_, _, _, _, _, rfl⟩
  by_cases l4 : b4.val < 8
  · exact decode_plain b eb l4
  obtain ⟨g0, g1, g2, g3, g4, len⟩ := index_five eb
  rw [Profile.decode]
  simp only [len, g4, if_true, bind_tc_ok]
  rw [if_pos (by scalar_tac), levers.decode]
  simp only [g0, g1, g2, g3, g4, bind_tc_ok, lift]
  refine spec_bind (decode_plain _ (b4 := b4 &&& 7#u8) rfl (by rw [(byte_masks b4).2.2.2]; omega)) fun o ho => ?_
  have inner : ∀ p, Spelt b.val p → o = some { p with levers := 0#u8 } ∧ p.levers.val = b4.val / 8 := fun p x => by
    obtain ⟨h, z, s, a⟩ := spelt_iff.1 x
    simp only [eb, nats, List.map, List.cons.injEq, and_true] at a
    refine ⟨(ho _).2 (spelt_iff.2 ⟨Tabled.unlevered h, z, s, ?_⟩), by omega⟩
    simp only [nats, List.map, List.cons.injEq, to_slice_val, Array.make, Array.from_val, (byte_masks b4).2.2.2, and_true]
    exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, by change 1 + 8 * 0 = _; omega⟩
  rcases o with _ | q
  · rw [branch_none, bind_tc_ok]
    exact spelt_none fun p x => nomatch (inner p x).1
  rw [branch_some, bind_tc_ok]
  dsimp only
  step as ⟨l, hl⟩
  have hl : l.val = b4.val / 8 := by rw [hl, Nat.shiftRight_eq_div_pow]
  simp only [levers.Profile.with_levers, bind_tc_ok]
  step as ⟨v, hv⟩
  split
  · obtain ⟨-, z, s, a⟩ := spelt_iff.1 ((ho q).1 rfl)
    simp only [nats, List.map, List.cons.injEq, to_slice_val, Array.make, Array.from_val, (byte_masks b4).2.2.2, and_true] at a
    refine spelt_some (spelt_iff.2 ⟨hv.1 ‹_›, z, s, ?_⟩)
    simp only [eb, nats, List.map, List.cons.injEq, and_true]
    exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, by omega⟩
  · refine spelt_none fun p x => ‹¬ _› (hv.2 ?_)
    obtain ⟨⟨rfl⟩, e⟩ := inner p x
    rw [show l = p.levers from UScalar.eq_of_val_eq (hl.trans e.symm)]
    exact x.1

/-! ## The body of a request -/
theorem orderBytes_val (o : Order) : (orderBytes o).map (·.val) = [o.attempts.val % 256, o.attempts.val / 256 % 256, o.kits.val % 256,
    o.kits.val / 256 % 256, o.coins.val % 256, o.coins.val / 256 % 256, o.short.toNat, o.turn.val % 256] := by
  cases e : o.short <;> simp [orderBytes, le, List.range_succ, e]
theorem orderBytes_inj {o o' : Order} (hp : Tabled p) (h : Admits p o) (h' : Admits p o') (e : orderBytes o = orderBytes o') : o = o' := by
  have := orderBytes_val o
  rw [e, orderBytes_val] at this
  simp only [List.cons.injEq] at this
  have s := hp.sizes
  have t : o.turn.val < 256 ∧ o'.turn.val < 256 := by
    have := h.turn hp; have := h'.turn hp
    omega
  obtain ⟨a, b, c, -⟩ := h
  obtain ⟨a', b', c', -⟩ := h'
  have sh : o.short = o'.short := by
    have := this.2.2.2.2.2.2.1
    revert this; cases o.short <;> cases o'.short <;> simp
  cases o; cases o'
  simp only [Order.mk.injEq, UScalar.eq_equiv] at *
  exact ⟨by omega, by omega, by omega, sh, by omega⟩
theorem order_decode_on (b : Slice U8) (hp : Tabled p) : Order.decode p b ⦃ r => Matches (· = ·) r (orderOf p (bytes b.val)) ⦄ := by
  have big := usize_big
  unfold Order.decode orderOf
  dsimp only
  split
  · rw [spec_ok, if_pos (.inl (by simp; scalar_tac))]; rfl
  have hl : b.val.length = 8 := by scalar_tac
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, eb⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7, b.val = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    match b.val, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have get : ∀ (i : Usize) (x : U8), b.val[i.val]? = some x → Slice.index_usize b i = ok x := fun i x e => by simp [Slice.index_usize, e]
  simp only [get 0#usize b0 (by simp [eb]), get 1#usize b1 (by simp [eb]), get 2#usize b2 (by simp [eb]), get 3#usize b3 (by simp [eb]),
    get 4#usize b4 (by simp [eb]), get 5#usize b5 (by simp [eb]), get 6#usize b6 (by simp [eb]), get 7#usize b7 (by simp [eb]), bind_tc_ok, lift]
  have six : ((bytes b.val).getD 6 0).val = b6.val := by simp [eb]
  split
  · rw [spec_ok, if_pos (.inr (by scalar_tac))]; rfl
  rw [if_neg (by simp only [bytes_length]; scalar_tac)]
  have c : ∀ x : U8, (UScalar.cast .Usize x).val = x.val := fun x => by scalar_tac
  have c0 := c b0; have c1 := c b1; have c2 := c b2; have c3 := c b3; have c4 := c b4; have c5 := c b5; have c7 := c b7
  step as ⟨x1, h1⟩
  step as ⟨a, ha⟩
  step as ⟨x2, h2⟩
  step as ⟨k, hk⟩
  step as ⟨x3, h3⟩
  step as ⟨n, hn⟩
  generalize ho : (⟨a, k, n, decide (b6 = 1#u8), UScalar.cast .Usize b7⟩ : Order) = o
  have eo : orderBytes o = bytes b.val := by
    rw [bytes_eq_iff, orderBytes_val, ← ho, eb]
    simp only [nats, List.map, List.cons.injEq, and_true]
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    by_cases e : b6 = 1#u8 <;> simp [e] <;> scalar_tac
  step with order_fits_on o hp as ⟨f, hf⟩
  split
  · have ex : ∃ o, Admits p o ∧ orderBytes o = bytes b.val := ⟨o, hf.1 ‹_›, eo⟩
    rw [spec_ok, dif_pos ex]
    exact orderBytes_inj hp (hf.1 ‹_›) ex.choose_spec.1 (eo.trans ex.choose_spec.2.symm)
  · rw [spec_ok, dif_neg]; rfl
    rintro ⟨o', a', e'⟩
    have v := orderBytes_val o'
    rw [e', ← eo, orderBytes_val, ← ho] at v
    simp only [List.cons.injEq] at v
    have s := hp.sizes
    have t : o'.turn.val < 256 := by have := a'.turn hp; omega
    have : Admits p o := by
      obtain ⟨u1, u2, u3, u4, u5⟩ := a'
      rw [← ho]
      have e1 : a.val = o'.attempts.val := by scalar_tac
      have e2 : k.val = o'.kits.val := by scalar_tac
      have e3 : n.val = o'.coins.val := by scalar_tac
      have e4 : (UScalar.cast .Usize b7).val = o'.turn.val := by scalar_tac
      simp only [Admits, e1, e2, e3, e4]
      exact ⟨u1, u2, u3, u4, u5⟩
    simp_all
@[step] theorem order_decode_spec (b : Slice U8) (hp : Listed p) : Order.decode p b ⦃ r => Matches (· = ·) r (orderOf p (bytes b.val)) ⦄ :=
  order_decode_on b hp
/-- The batch that bytes name is admitted and has these bytes. -/
theorem orderOf_ok {b : Common.Bytes} {o : Order} (h : orderOf p b = .ok o) : Admits p o ∧ orderBytes o = b := by
  unfold orderOf at h
  split_ifs at h with _ c
  cases h
  exact c.choose_spec

end Refine.Frazil.Proof
