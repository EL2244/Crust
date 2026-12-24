import Refine.Frazil.Proof.Profile.Row
/-! # The test of a profile, and its bytes -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

theorem Tabled.early (h : Tabled p) : Tabled { p with late := false } :=
  ⟨h.row, h.kind, h.seeds, h.signers, nofun, fun e => ⟨rfl, (h.firm e).2⟩, h.guards, fun e => ⟨(h.levers e).1, (h.levers e).2.1, rfl, (h.levers e).2.2.2⟩⟩
theorem Tabled.unguarded (h : Tabled p) : Tabled { p with guards := .None } :=
  ⟨h.row, h.kind, h.seeds, h.signers, h.approval, fun e => ⟨(h.firm e).1, rfl, (h.firm e).2.2⟩, fun c => absurd rfl c,
    fun e => ⟨(h.levers e).1, (h.levers e).2.1, (h.levers e).2.2.1, fun c => c rfl, (h.levers e).2.2.2.2⟩⟩
theorem Tabled.unlevered (h : Tabled p) : Tabled { p with levers := 0#u8 } :=
  ⟨h.row, h.kind, h.seeds, h.signers, h.approval, fun e => ⟨(h.firm e).1, (h.firm e).2.1, rfl⟩, h.guards, fun c => absurd rfl c⟩
/-- The profile of a batch that names its signers. -/
theorem Tabled.named (h : Tabled p) (c : Naming p) {S : U32} (q : Quorum p S.val) : Tabled { p with guards := .Signers S } :=
  ⟨h.row, h.kind, h.seeds, h.signers, h.approval, fun e => absurd (h.firm e).2.1 c.guarded,
    fun _ => ⟨(h.guards c.guarded).1, (h.guards c.guarded).2.1, fun _ => ⟨((h.guards c.guarded).2.2 c).1, .inr q⟩⟩,
    fun e => absurd c.guarded (h.levers e).2.2.2.1⟩
theorem valid_bare (x : Bare p) : Profile.valid p ⦃ r => (r = true ↔ Tabled p) ⦄ := by
  rw [Profile.valid, if_neg (by simp [x.1]), if_neg (by have := x.2.2; scalar_tac), guarded_plain x.guarded, bind_tc_ok, if_neg Bool.false_ne_true]
  step as ⟨o, ho⟩
  apply spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ profile_eq _ _)
  intro b hb
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ho] at hb
  have ne : core.cmp.PartialEq.ne.trait_default profile.Seeds.Insts.CoreCmpPartialEqSeeds p.seeds .All = ok (decide (p.seeds ≠ .All)) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, profile.Seeds.Insts.CoreCmpPartialEqSeeds, seeds_eq]
  split
  · have h := (hb.1 ‹_›).1
    have mk : p.signers.val = 0 ∨ Serving p p.signers.val → (p.late = true → p.seeds = .All) → Tabled p := fun s l =>
      ⟨h.row, h.kind, h.seeds, s, l, by simp [x.1], fun c => absurd c x.guarded, fun c => absurd x.2.2 c⟩
    have fin : (p.late = true → p.seeds = .All) → (if p.signers = 0#u32 then ok true else Profile.serves p p.signers) ⦃ r => (r = true ↔ Tabled p) ⦄ := by
      intro l
      split
      · exact (spec_ok _).2 ⟨fun _ => mk (.inl (by scalar_tac)) l, fun _ => rfl⟩
      · exact spec_mono (serves_on h.sizes.2.2.2.2.1 _) fun r e => e.trans
          ⟨fun c => mk (.inr c) l, fun c => c.signers.resolve_left (by scalar_tac)⟩
    split
    · rw [ne, bind_tc_ok]
      split
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        exact fun c => absurd (c.approval ‹_›) (by simpa using ‹decide (p.seeds ≠ .All) = true›)
      · exact fin fun _ => by simpa using ‹¬ decide (p.seeds ≠ .All) = true›
    · exact fin fun c => absurd c ‹_›
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    refine fun h => ‹¬ _› (hb.2 ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, x⟩)
    have h := Tabled.early h
    exact ⟨h.row, h.kind, h.seeds, .inl rfl, nofun, h.firm, h.guards, h.levers⟩
theorem spreads_eq (h : Tabled p) : Profile.spreads p = ok (decide (Spreads p)) := by
  obtain ⟨s, es, hs⟩ := spec_imp_exists (spreads_on h)
  rw [es, Bool.eq_iff_iff.2 (hs.trans decide_eq_true_iff.symm)]
theorem valid_plain (e : p.firm = false) (v : p.levers.val = 0) : Profile.valid p ⦃ r => (r = true ↔ Tabled p) ⦄ := by
  by_cases c : Guarded p
  swap
  · exact valid_bare ⟨e, not_not.1 c, v⟩
  rw [Profile.valid, if_neg (by simp [e]), if_neg (by scalar_tac), guarded_eq, decide_eq_true c, bind_tc_ok, if_pos rfl, sealed.valid,
    if_neg (by scalar_tac), sealed.Profile.with_guards, bind_tc_ok]
  step with valid_bare (p := { p with guards := .None }) ⟨e, rfl, v⟩ as ⟨b, hb⟩
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => ‹¬ _› (hb.2 (Tabled.unguarded h))
  have h := hb.1 ‹_›
  have sp : ∀ g, Profile.spreads { p with guards := g } = ok (decide (Spreads p)) := fun _ => spreads_eq (p := { p with guards := .None }) h
  have key : Tabled p ↔ (Naming p → p.t.val < p.n.val ∧ (namedSet p = 0 ∨ Quorum p (namedSet p))) ∧ p.seeds = .All ∧ ¬ Spreads p :=
    ⟨fun t => ⟨(t.guards c).2.2, (t.guards c).1, (t.guards c).2.1⟩, fun t =>
      ⟨h.row, h.kind, h.seeds, h.signers, h.approval, by simp [e], fun _ => ⟨t.2.1, t.2.2, t.1⟩, fun x => absurd v x⟩⟩
  rw [key]
  have fin : ∀ (g : sealed.Guards) (named : Bool) (N : Prop), (named = true ↔ N) → (if named then do
      let b1 ← profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq p.seeds profile.Seeds.All
      if b1 then do
        let b2 ← Profile.spreads { p with guards := g }
        ok (decide (¬ b2))
      else ok false
    else ok false : Result Bool) ⦃ r => (r = true ↔ N ∧ p.seeds = .All ∧ ¬ Spreads p) ⦄ := fun g named N hN => by
    rw [seeds_eq, sp, ← hN]
    cases named <;> by_cases s : p.seeds = .All <;> simp [s]
  split
  · exact absurd ‹_› c
  · rw [bind_tc_ok]
    exact fin _ _ _ ⟨fun _ n => absurd ‹_› ((naming_iff p).1 n).2, fun _ => rfl⟩
  · rename_i S g
    obtain ⟨n, -, s⟩ := naming_of g
    have : (if p.t < p.n then if S = 0#u32 then ok true else sealed.Profile.quorum p S else ok false : Result Bool)
        ⦃ r => (r = true ↔ (Naming p → p.t.val < p.n.val ∧ (namedSet p = 0 ∨ Quorum p (namedSet p)))) ⦄ := by
      rw [s]
      split_ifs with c1 c2
      · exact (spec_ok _).2 ⟨fun _ _ => ⟨c1, .inl (by scalar_tac)⟩, fun _ => rfl⟩
      · exact spec_mono (quorum_on h.sizes.2.2.2.2.1 S) fun r x => x.trans ⟨fun q _ => ⟨c1, .inr q⟩, fun q => (q n).2.resolve_left (by scalar_tac)⟩
      · exact (spec_ok _).2 ⟨nofun, fun q => absurd (q n).1 c1⟩
    rw [bind_assoc]
    refine spec_bind this fun b1 h1 => ?_
    rw [bind_tc_ok]
    exact fin _ _ _ h1
@[step] theorem valid_spec (p : Profile) : Profile.valid p ⦃ r => (r = true ↔ Tabled p) ⦄ := by
  cases e : p.firm
  swap
  · rw [Profile.valid, if_pos e]
    step as ⟨o, ho⟩
    refine spec_mono (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ profile_eq _ _) fun r hr => ?_
    rw [hr, decide_eq_true_eq, ho]
    exact ⟨fun x => x.1, fun x => ⟨x, e, rfl⟩⟩
  by_cases v : p.levers.val = 0
  · exact valid_plain e v
  rw [Profile.valid, if_neg (by simp [e]), if_pos (by scalar_tac), levers.valid, levers.Profile.with_levers, bind_tc_ok]
  step with valid_plain (p := { p with levers := 0#u8 }) e rfl as ⟨b, hb⟩
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => ‹¬ _› (hb.2 (Tabled.unlevered h))
  have h := hb.1 ‹_›
  have sp : Profile.spreads p = ok (decide (Spreads p)) := spreads_eq (p := { p with levers := 0#u8 }) h
  have key : Tabled p ↔ p.seeds = .All ∧ ¬ Spreads p ∧ p.late = false ∧ ¬ Guarded p ∧ p.levers.val < 32 ∧ (Pulls p 1 → Pulls p 0) ∧ (Pulls p 2 → p.f.val = 1) :=
    ⟨fun t => t.levers v, fun t => ⟨h.row, h.kind, h.seeds, h.signers, h.approval, by simp [e], h.guards, fun _ => t⟩⟩
  have lt : p.levers < 32#u8 ↔ p.levers.val < 32 := by scalar_tac
  have one : p.f = 1#usize ↔ p.f.val = 1 := by scalar_tac
  simp only [key, sp, seeds_eq, guarded_eq, pulls_shared, pulls_half, pulls_adders, bind_tc_ok, lt, one, decide_eq_true_eq]
  by_cases p.seeds = .All <;> by_cases Spreads p <;> by_cases p.late = true <;> by_cases Guarded p <;> by_cases p.levers.val < 32 <;>
    by_cases Pulls p 0 <;> by_cases Pulls p 1 <;> by_cases Pulls p 2 <;> by_cases p.f.val = 1 <;> simp [*]

/-! ## The five bytes -/
theorem le_byte {k : ℕ} (x : U8) (e : x.val = k) : le 1 k = [byte x] := e ▸ le_one x
theorem guardByte_cases (p : Profile) : p.guards = .None ∧ guardByte p = 0 ∨ p.guards = .All ∧ guardByte p = 32 ∨ Naming p ∧ guardByte p = 96 := by
  unfold guardByte Naming; cases p.guards <;> simp
/-- The first byte and the last byte, as numbers. -/
def FiveBytes (p : Profile) (first last : ℕ) (r : Array U8 5#usize) : Prop := ∃ a b : U8, a.val = first ∧ b.val = last ∧
  r.val = [a, UScalar.cast .U8 p.t, UScalar.cast .U8 p.n, UScalar.cast .U8 p.f, b]
theorem encode_bare (x : Bare p) : Profile.encode p ⦃ FiveBytes p ((if Three p then 3 else 2) + 16 * p.late.toNat) 1 ⦄ := by
  rw [Profile.encode, if_neg (by simp [x.1]), if_neg (by have := x.2.2; scalar_tac), guarded_plain x.guarded, bind_tc_ok, if_neg Bool.false_ne_true]
  step with three_spec as ⟨b, hb⟩
  step as ⟨i, hi⟩
  have hi : i.val = if Three p then 1 else 0 := by
    cases b <;> simp_all
  step with U8.add_spec (x := 2#u8) (y := i) (by split_ifs at hi <;> scalar_tac) as ⟨j, hj⟩
  step as ⟨l, hl⟩
  have hl : l.val = p.late.toNat := by cases e : p.late <;> simp_all
  have := p.late.toNat_le
  step with U8.mul_spec (x := 16#u8) (y := l) (by scalar_tac) as ⟨u, hu⟩
  step with U8.add_spec (x := j) (y := u) (by split_ifs at hi <;> scalar_tac) as ⟨v, hv⟩
  simp only [lift, bind_tc_ok, spec_ok]
  exact ⟨v, 1#u8, by split_ifs at * <;> scalar_tac, rfl, rfl⟩
theorem encode_plain (e : p.firm = false) (v : p.levers.val = 0) :
    Profile.encode p ⦃ FiveBytes p ((if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p) 1 ⦄ := by
  by_cases c : Guarded p
  swap
  · rw [guardByte, not_not.1 c]; exact encode_bare ⟨e, not_not.1 c, v⟩
  rw [Profile.encode, if_neg (by simp [e]), if_neg (by scalar_tac), guarded_eq, decide_eq_true c, bind_tc_ok, if_pos rfl, sealed.encode,
    sealed.Profile.with_guards, bind_tc_ok]
  step with encode_bare (p := { p with guards := .None }) ⟨e, rfl, v⟩ as ⟨o, ho⟩
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  have ha : a.val = (if Three p then 3 else 2) + 16 * p.late.toNat := ha
  have := p.late.toNat_le
  obtain ⟨i, ei, hi⟩ : ∃ i : U8, (if decide (p.guards = .All) = true then ok 32#u8 else ok 96#u8 : Result U8) = ok i ∧ i.val = guardByte p := by
    rcases guardByte_cases p with g | g | g
    · exact absurd g.1 c
    · exact ⟨32#u8, by simp [g.1], g.2.symm⟩
    · exact ⟨96#u8, by simp [((naming_iff p).1 g.1).2], g.2.symm⟩
  have g := guardByte_cases p
  rw [guards_eq, bind_tc_ok, ei, bind_tc_ok]
  step as ⟨x, hx⟩
  have hx : x = a := by simp [hx, ho]
  have : guardByte p ≤ 96 ∧ a.val ≤ 19 := by split_ifs at ha <;> omega
  step with U8.add_spec (x := x) (y := i) (by rw [hx, hi, show U8.max = 255 by simp [U8.max, U8.numBits]]; omega) as ⟨y, hy⟩
  step as ⟨r, hr⟩
  exact ⟨y, b, by rw [hy, hx, ha, hi], hb, by simp [hr, ho]⟩
@[step] theorem encode_spec (p : Profile) (h : Tabled p) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  have fin : ∀ r first, FiveBytes p first (1 + 8 * p.levers.val) r →
      first = (if p.firm then 4 else (if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p) → bytes r.val = profileBytes p := by
    rintro r first ⟨a, b, ha, hb, e⟩ rfl
    rw [profileBytes, ← cast8, ← cast8, ← cast8, le_byte a ha, le_byte b hb, e]
    rfl
  cases e : p.firm
  swap
  · rw [Profile.encode, if_pos e]
    simp only [lift, bind_tc_ok, spec_ok]
    exact fin _ 4 ⟨4#u8, 1#u8, rfl, by rw [(h.firm e).2.2]; rfl, rfl⟩ (by simp [e])
  by_cases v : p.levers.val = 0
  · exact spec_mono (encode_plain e v) fun r x => fin r _ (by rwa [v]) (by simp [e])
  rw [Profile.encode, if_neg (by simp [e]), if_pos (by scalar_tac), levers.encode, levers.Profile.with_levers, bind_tc_ok]
  step with encode_plain (p := { p with levers := 0#u8 }) e rfl as ⟨o, ho⟩
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  have lt := (h.levers v).2.2.2.2.1
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  have hx : x = b := by simp [hx, ho]
  step as ⟨y, hy⟩
  step as ⟨r, hr⟩
  refine fin r _ ⟨a, y, ha, ?_, by simp [hr, ho]⟩ (by simp only [e]; rfl)
  rw [hy, UScalar.val_or, hx, hb, hi]
  simp only [U8.size, U8.numBits]
  generalize p.levers.val = k at lt
  revert k; decide
theorem profileBytes_length (p : Profile) : (profileBytes p).length = 5 := by simp [profileBytes]
theorem le_one_val {k : ℕ} (h : k < 256) : le 1 k = [⟨k, h⟩] := by simp [le, Fin.ext_iff, Nat.mod_eq_of_lt h]
theorem le_two_val (k : ℕ) : le 2 k = [.ofNat 256 k, .ofNat 256 (k / 256)] := by simp [le, List.range_succ]
theorem profileBytes_eq (h : Tabled p) : (profileBytes p).map (·.val) = [if p.firm then 4 else (if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p,
    p.t.val, p.n.val, p.f.val, 1 + 8 * p.levers.val] := by
  have : p.f.val ≤ 10 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 := ⟨h.sizes.2.1, h.sizes.2.2.2.1, h.sizes.2.2.2.2.1⟩
  have := p.late.toNat_le
  have := guardByte_cases p
  have : p.levers.val < 32 := by by_cases v : p.levers.val = 0; omega; exact (h.levers v).2.2.2.2.1
  rw [profileBytes, le_one_val (k := p.t.val) (by omega), le_one_val (k := p.n.val) (by omega), le_one_val (k := p.f.val) (by omega),
    le_one_val (k := 1 + 8 * p.levers.val) (by omega), le_one_val (by split_ifs <;> omega)]
  rfl
theorem guards_ext {p p' : Profile} (a : guardByte p = guardByte p') (b : namedSet p = namedSet p') : p.guards = p'.guards := by
  unfold guardByte namedSet at *
  revert a b
  cases p.guards <;> cases p'.guards <;> simp
  exact UScalar.eq_of_val_eq
theorem profileBytes_on {p p' : Profile} (h : Tabled p) (h' : Tabled p') (g : p.signers.val = p'.signers.val) (s : namedSet p = namedSet p')
    (e : profileBytes p = profileBytes p') : p = p' := by
  have := profileBytes_eq h
  rw [e, profileBytes_eq h'] at this
  simp only [List.cons.injEq] at this
  obtain ⟨a, b, c, d, v, -⟩ := this
  have k : p.firm = p'.firm ∧ (Three p ↔ Three p') ∧ p.late.toNat = p'.late.toNat ∧ guardByte p = guardByte p' := by
    have := guardByte_cases p; have := guardByte_cases p'
    have := p.late.toNat_le; have := p'.late.toNat_le
    cases x : p.firm <;> cases y : p'.firm <;> simp only [x, y, if_true, if_false, Bool.false_eq_true] at a
    · by_cases x : Three p <;> by_cases y : Three p' <;> simp only [x, y, if_true, if_false, true_and] at a ⊢ <;> omega
    · split_ifs at a <;> omega
    · split_ifs at a <;> omega
    · simp [(h.firm_facts x).1, (h'.firm_facts y).1, h.firm x, h'.firm y, guardByte]
  refine tabled_ext h h' ?_ (UScalar.eq_of_val_eq b.symm) (UScalar.eq_of_val_eq c.symm) (UScalar.eq_of_val_eq d.symm) g ?_ k.1 (guards_ext k.2.2.2 s) (by omega)
  · by_cases x : Three p
    · exact x.trans (k.2.1.1 x).symm
    · exact (not_three.1 x).trans (not_three.1 fun y => x (k.2.1.2 y)).symm
  · have := k.2.2.1
    revert this; cases p.late <;> cases p'.late <;> simp
theorem profileBytes_inj {p p' : Profile} (h : Listed p) (h' : Listed p') (e : profileBytes p = profileBytes p') : p = p' :=
  profileBytes_on h h' (h.unsigned.trans h'.unsigned.symm) ((namedSet_zero h.bare.naming).trans (namedSet_zero h'.bare.naming).symm) e
theorem bytes_val (l : List U8) : (bytes l).map (·.val) = nats l := by induction l <;> simp_all [nats]
theorem bytes_eq_iff {l : List U8} {b : Common.Bytes} : b = bytes l ↔ b.map (·.val) = nats l :=
  ⟨fun e => e ▸ bytes_val l, fun e => List.map_injective_iff.2 Fin.val_injective (e.trans (bytes_val l).symm)⟩

end Refine.Frazil.Proof
