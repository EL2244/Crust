import Refine.Yedoma.Proof.Seals
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Lines.Codes
import Refine.SeedEngine.Proof.Keys
/-! # Profiles -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)

theorem Profile.Valid.known {p : Profile} (h : p.Valid) : p.codeOf.Known := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h.code
  exact .inl ⟨p.f, p.m, by rw [Profile.codeOf, hk]; rfl⟩
theorem Profile.Valid.slots {p : Profile} (h : p.Valid) : 1 ≤ p.slots ∧ p.slots ≤ p.f + 1 ∧ p.slots ≤ 11 := by
  have := h.sizes
  rcases h.packs with e | ⟨a, b, c, d, -⟩
  · omega
  · have := h.forms.1 d; omega
theorem sizes_spec (c : profile.Profile) : profile.Profile.sizes c ⦃ r => (r = true ↔
    1 ≤ c.f.val ∧ c.f.val ≤ 12 ∧ 2 * c.f.val < c.t.val ∧ c.t.val ≤ c.m.val ∧ c.m.val ≤ c.n.val ∧ c.n.val ≤ 31) ⦄ := by
  unfold profile.Profile.sizes
  split
  · split
    · step as ⟨i, hi⟩
      repeat' split
      all_goals simp only [spec_ok, decide_eq_true_eq]; scalar_tac
    · rw [spec_ok]; scalar_tac
  · rw [spec_ok]; scalar_tac
theorem online_spec (c : profile.Profile) (h : c.f.val ≤ 12 ∧ c.t.val ≤ 31 ∧ c.m.val ≤ 31) : profile.Profile.online c ⦃ r => (r = true ↔
    c.f.val < c.approvers.val ∧ c.approvers.val ≤ c.t.val ∧ (c.fixed ∨ c.t.val < c.m.val ∧ c.m.val + c.f.val < 2 * c.t.val)) ⦄ := by
  unfold profile.Profile.online
  repeat' split
  · rw [spec_ok]; simp_all
  · step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    simp_all
  all_goals rw [spec_ok]; simp_all
theorem forms_spec (c : profile.Profile) (h : c.f.val ≤ 12) : profile.Profile.forms c ⦃ r => (r = true ↔
    (c.flat → 3 * c.f.val < c.t.val) ∧ (c.approval → c.fixed)) ⦄ := by
  unfold profile.Profile.forms
  split
  · step as ⟨i, hi⟩
    repeat' split
    all_goals rw [spec_ok]; simp_all
  · split <;> (rw [spec_ok]; simp_all)
theorem packs_spec (c : profile.Profile) (h : c.f.val ≤ 12) : profile.Profile.packs c ⦃ r => (r = true ↔
    c.slots.val = 1 ∨ 1 ≤ c.slots.val ∧ c.slots.val ≤ c.f.val + 1 ∧ c.n.val = c.t.val ∧ c.flat ∧ (c.approval ∨ c.fixed ∧ c.seals ≠ .None)) ⦄ := by
  unfold profile.Profile.packs
  apply spec_bind (Pₘ := fun b : Bool × Bool => b.1 = c.flat ∧ (b.2 = true ↔ c.n.val = c.t.val ∧ c.flat ∧ c.approval))
  · repeat' split
    all_goals rw [spec_ok]; simp_all [UScalar.eq_equiv]
  rintro ⟨flat, most⟩ ⟨rfl, hmost⟩
  apply spec_bind (Pₘ := fun b : Bool => b = true ↔ c.n.val = c.t.val ∧ c.flat ∧ (c.approval ∨ c.fixed ∧ c.seals ≠ .None))
  · simp only [profile_sealed]
    repeat' split
    all_goals rw [spec_ok]; simp_all [UScalar.eq_equiv, Profile.of]
  intro all hall
  repeat' split
  · rw [spec_ok]; simp_all
  · step as ⟨i, hi⟩
    split <;> (rw [spec_ok]; simp_all [UScalar.eq_equiv])
  · rw [spec_ok]; simp_all [UScalar.eq_equiv]
@[step] theorem valid_spec (c : profile.Profile) : profile.Profile.valid c ⦃ r => (r = true ↔ (Profile.of c).Valid) ⦄ := by
  unfold profile.Profile.valid
  step with seals_fit_eq as ⟨b0, h0⟩
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (h0.2 h.sealing) ‹_›⟩
  step with sizes_spec as ⟨b, hb⟩
  split
  · have s := hb.1 ‹_›
    step with online_spec c (by omega) as ⟨b1, h1⟩
    split
    · step with forms_spec c (by omega) as ⟨b2, h2⟩
      split
      · step with packs_spec c (by omega) as ⟨b3, h3⟩
        split
        · step with of_spec as ⟨o, ho⟩
          have : o.isSome ↔ Code.of c.f.val c.m.val ≠ none := by
            generalize Code.of c.f.val c.m.val = k at ho
            cases ho <;> simp
          exact ⟨fun x => ⟨s, h1.1 ‹_›, h2.1 ‹_›, h3.1 ‹_›, this.1 x, h0.1 ‹_›⟩, fun h => this.2 h.code⟩
        · exact (spec_ok _).2 ⟨nofun, fun h => absurd (h3.2 h.packs) ‹_›⟩
      · exact (spec_ok _).2 ⟨nofun, fun h => absurd (h2.2 h.forms) ‹_›⟩
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (h1.2 h.online) ‹_›⟩
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (hb.2 h.sizes) ‹_›⟩
theorem byte_cast (x : Usize) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (by simp [UScalar.cast_val_eq, Fin.ofNat])
@[step] theorem profile_encode_spec (c : profile.Profile) : profile.Profile.encode c ⦃ r => bytes r.val = (Profile.of c).bytes ⦄ := by
  unfold profile.Profile.encode
  have v : byte profile.VERSION = 1 := by simp [profile.VERSION]; rfl
  have d : (IScalar.hcast .U8 (read_discriminant c.seals : Isize)).val = sealFlags c.seals := by
    cases c.seals <;> simp [read_discriminant, sealed.Seals.read_discriminant, sealFlags, IScalar.hcast_val_eq]
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast .U8 (read_discriminant c.seals : Isize) = u at d ⊢
  step as ⟨i2, h2⟩
  step as ⟨i5, h5⟩
  step as ⟨i8, h8⟩
  have : (UScalar.cast_fromBool .U8 c.fixed ||| i2 ||| i5 ||| i8).val =
      c.fixed.toNat + 2 * c.flat.toNat + 4 * c.approval.toNat + 8 * sealFlags c.seals := by
    simp only [UScalar.val_or, h2, h5, h8, d]
    cases c.fixed <;> cases c.flat <;> cases c.approval <;> cases c.seals <;> simp [U8.size, U8.numBits, sealFlags]
  generalize UScalar.cast_fromBool .U8 c.fixed ||| i2 ||| i5 ||| i8 = w at this ⊢
  have := w.hBounds
  simp only [Profile.bytes, Profile.of, ← ‹w.val = _›]
  simp [bytes, Fin.ext_iff, UScalar.cast_val_eq, profile.VERSION]
/-- The seals that the flags above the low three give. -/
def sealsOf (k : ℕ) : sealed.Seals := if k = 1 then .All else if k = 3 then .Lean else .None
theorem seals_of_spec (k : U8) : sealed.Seals.of k ⦃ s => s = sealsOf k.val ⦄ := by
  unfold sealed.Seals.of
  split
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl
  · next a b =>
    rw [spec_ok, sealsOf, if_neg fun e : k.val = 1 => a (UScalar.eq_of_val_eq e), if_neg fun e : k.val = 3 => b (UScalar.eq_of_val_eq e)]
theorem flags_of : ∀ x y z : Bool, ∀ u, ∀ k : ℕ, k = x.toNat + 2 * y.toNat + 4 * z.toNat + 8 * sealFlags u →
    (decide (k &&& 1 = 1) = x ∧ decide (k &&& 2 = 2) = y ∧ decide (k &&& 4 = 4) = z ∧ sealsOf (k >>> 3) = u) := by
  intro x y z u k h; subst h; cases u <;> (revert x y z; decide)
theorem flags_lt (x y z : Bool) (u) : x.toNat + 2 * y.toNat + 4 * z.toNat + 8 * sealFlags u < 256 := by
  cases u <;> (revert x y z; decide)
theorem Profile.bytes_inj {p p' : Profile} (h : p.Valid) (h' : p'.Valid) (e : p.bytes = p'.bytes) : p = p' := by
  have := h.sizes; have := h'.sizes; have := h.online; have := h'.online; have := h.slots; have := h'.slots
  obtain ⟨n, f, m, t, a, s, x, y, z, u⟩ := p
  obtain ⟨n', f', m', t', a', s', x', y', z', u'⟩ := p'
  simp only [Profile.bytes, List.map_cons, List.cons.injEq, Fin.ext_iff, Fin.ofNat] at e
  dsimp only at *
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := e
  have : x = x' ∧ y = y' ∧ z = z' ∧ u = u' := by
    have a := flags_of x y z u _ rfl
    have b := flags_of x' y' z' u' _ rfl
    rw [Nat.mod_eq_of_lt (flags_lt ..), Nat.mod_eq_of_lt (flags_lt ..)] at e7
    rw [e7] at a
    exact ⟨a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.1.symm.trans b.2.2.1, a.2.2.2.symm.trans b.2.2.2⟩
  simp only [Profile.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, this⟩
theorem Profile.decode_bytes {p : Profile} (h : p.Valid) : Profile.decode p.bytes = .ok p := by
  have e : ∃ p' : Profile, p'.Valid ∧ p'.bytes = p.bytes := ⟨p, h, rfl⟩
  rw [Profile.decode, if_neg (by simp [Profile.bytes]), dif_pos e, Profile.bytes_inj e.choose_spec.1 h e.choose_spec.2]
theorem Profile.decode_ok {b p} (h : Profile.decode b = .ok p) : p.Valid ∧ p.bytes = b := by
  unfold Profile.decode at h
  split at h
  · cases h
  split at h
  · rename_i e
    cases h; exact e.choose_spec
  · cases h
theorem Profile.of_inj {c c' : profile.Profile} (h : Profile.of c = .of c') : c = c' := by
  cases c; cases c'
  simp only [Profile.of, Profile.mk.injEq] at h
  simp only [profile.Profile.mk.injEq, UScalar.eq_equiv]
  exact h
@[step] theorem profile_eq_spec (c c' : profile.Profile) :
    profile.Profile.Insts.CoreCmpPartialEqProfile.eq c c' ⦃ r => (r = true ↔ Profile.of c = .of c') ⦄ := by
  have : Profile.of c = .of c' ↔ c = c' := ⟨Profile.of_inj, fun h => h ▸ rfl⟩
  rw [this]
  unfold profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  cases c; cases c'
  repeat' split
  all_goals first | rw [spec_ok] | rw [seals_eq, spec_ok]
  all_goals simp_all
@[step] theorem profile_decode_spec (b : Slice U8) :
    profile.Profile.decode b ⦃ r => Matches (Profile.of · = ·) r (Profile.decode (bytes b.val)) ⦄ := by
  unfold profile.Profile.decode
  dsimp only
  split
  · rw [spec_ok, Profile.decode, if_pos (by simp; scalar_tac)]; rfl
  have hl : b.val.length = 8 := by scalar_tac
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7, b.val = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    match b.val, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  iterate 20 step
  step with seals_of_spec as ⟨u, hu⟩
  generalize hc : profile.Profile.mk .. = c
  have ec : Profile.of c = ⟨b0.val, b1.val, b2.val, b3.val, b4.val, b5.val, decide (b6.val &&& 1 = 1), decide (b6.val &&& 2 = 2),
      decide (b6.val &&& 4 = 4), sealsOf (b6.val >>> 3)⟩ := by
    subst hc; simp_all [Profile.of, UScalar.eq_equiv]
  have sole : ∀ p : Profile, p.Valid → p.bytes = bytes b.val → p = .of c := fun p hp e => by
    have := hp.sizes; have := hp.online; have := hp.slots
    rw [ec]
    obtain ⟨n, f, m, t, a, s, x, y, z, u⟩ := p
    simp only [Profile.bytes, hb, bytes, List.map_cons, List.cons.injEq, Fin.ext_iff, Fin.ofNat, byte_val] at e
    dsimp only at *
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := e
    have := flags_of x y z u b6.val (by rw [← e7]; cases x <;> cases y <;> cases z <;> cases u <;> rfl)
    simp only [Profile.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
  have no : ¬ ((Profile.of c).Valid ∧ (Profile.of c).bytes = bytes b.val) → Profile.decode (bytes b.val) = .error .Order := fun h => by
    rw [Profile.decode, if_neg (by simp [hl]), dif_neg]
    rintro ⟨p, hp, e⟩
    exact h (sole p hp e ▸ ⟨hp, e⟩)
  step as ⟨v, hv⟩
  split
  · step as ⟨a, ha⟩
    step as ⟨e, he⟩
    · intro x y; rfl
    split
    · have : (Profile.of c).bytes = bytes b.val := by rw [← ha]; simp_all
      rw [spec_ok, ← this, Profile.decode_bytes (hv.1 ‹_›)]; rfl
    · rename_i ne
      rw [spec_ok, no fun h => ne (by rw [he, decide_eq_true_iff]; exact bytes_injective (ha.trans h.2))]; rfl
  · rw [spec_ok, no fun h => by simp_all]; rfl
@[step] theorem profile_fits_spec (h64 : Words64) (c : profile.Profile) (t) :
    profile.Profile.fits c t ⦃ r => (r = true ↔ (Profile.of c).Fits t) ⦄ := by
  unfold profile.Profile.fits
  step with SeedEngine.Proof.valid_spec h64 as ⟨b, hb⟩
  repeat' split
  all_goals rw [spec_ok]; simp_all [Profile.Fits, Profile.of, UScalar.eq_equiv]
@[step] theorem code_spec (c : profile.Profile) (h : (Profile.of c).Valid) :
    profile.Profile.code c ⦃ r => IsCode r (Profile.of c).codeOf ⦄ := by
  unfold profile.Profile.code
  step with of_spec as ⟨o, ho⟩
  have := h.code
  dsimp only [Profile.codeOf, Profile.of] at *
  generalize Code.of c.f.val c.m.val = k at *
  cases ho with
  | none => exact absurd rfl this
  | some h => simpa using h
@[step] theorem gate_range_spec (c : profile.Profile) (h : (Profile.of c).Valid) :
    profile.Profile.gate_range c ⦃ r => r.val = (Profile.of c).range ⦄ := by
  have : c.f.val ≤ 12 := h.sizes.2.1
  have g : profile.GATE_BITS.val = 10 := by simp [profile.GATE_BITS]
  unfold profile.Profile.gate_range
  step as ⟨i, hi⟩
  have hi : i.val = c.f.val := by rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i1, h1⟩
  step as ⟨i2, h2, _⟩
  have h2 : i2.val = 1024 := by rw [h2, g]; simp [U32.size, U32.numBits]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  simp only [Profile.range, Profile.of]
  rw [h4, h1, hi, h3, h2]
@[step] theorem top_spec (c : profile.Profile) (h : (Profile.of c).Valid) (s : Usize) (hs : s.val < c.slots.val) :
    profile.Profile.top c s ⦃ a b => (a.val, b.val) = (Profile.of c).top s.val ⦄ := by
  have : 1 ≤ c.slots.val ∧ c.slots.val ≤ 11 := ⟨h.slots.1, h.slots.2.2⟩
  have g : profile.LOW.val = 1536 := by simp [profile.LOW]
  have fits : ∀ k ≤ 11, ∀ s < k, upTo 1536 k ≤ 1536 ∧ upTo 1536 k * s ≤ 1536 := by decide
  obtain ⟨f1, f2⟩ := fits _ this.2 _ hs
  unfold profile.Profile.top
  step as ⟨e, he⟩
  have he : e.val = upTo 1536 c.slots.val := by rw [he, g]; rfl
  rw [← he] at f1 f2
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have : e.val * i1.val ≤ 1536 * 12 := Nat.mul_le_mul f1 (by omega)
  step as ⟨i2, h2⟩
  simp only [Profile.top, Profile.of, ← he]
  split
  · rw [spec_ok, if_pos (by scalar_tac), ← hi]; rfl
  · step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [if_neg (by scalar_tac), hi, h4, h3, g]
    exact ⟨rfl, rfl⟩
@[step] theorem short_slot_spec (h64 : Words64) (c : profile.Profile) (h : 0 < c.slots.val) (i j : Usize) (hs : i.val + j.val < 2 ^ 64) :
    profile.Profile.short_slot c i j ⦃ r => r.val = (Profile.of c).shortSlot i.val j.val ⦄ := by
  have w : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from h64]
  unfold profile.Profile.short_slot
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha]; rfl
@[step] theorem bit_slot_spec (c : profile.Profile) (h : 0 < c.slots.val) (i j : Usize) (hj : 0 < j.val) :
    profile.Profile.bit_slot c i j ⦃ r => r.val = (Profile.of c).bitSlot i.val j.val ⦄ := by
  unfold profile.Profile.bit_slot
  step as ⟨a, ha⟩
  have : 0 < a.val := by rw [ha]; exact Nat.div_pos (by omega) h
  step as ⟨b, hb⟩
  rw [hb, ha]; rfl

theorem Proof.onProfiles : OnProfiles := fun h64 => by
  have w : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from h64]
  refine ⟨profile_decode_spec, fun f hf => ⟨?_, ?_⟩, fun c => ⟨valid_spec c, profile_encode_spec c, profile_fits_spec h64 c, fun h =>
    ⟨spec_mono (code_spec c h) fun _ x => ⟨x, h.known⟩, gate_range_spec c h, top_spec c h, fun i j =>
      ⟨short_slot_spec h64 c h.slots.1 i j, bit_slot_spec c h.slots.1 i j⟩⟩⟩⟩
  · unfold profile.Profile.least
    step*
    simp_all [Profile.of]
  · unfold profile.Profile.packed
    step*
    simp_all [Profile.of]

end Refine.Yedoma
