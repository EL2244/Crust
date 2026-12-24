import Refine.FrazilLarge.Proof.Profile.Seats
import Refine.FrazilLarge.Proof.Profile.Consts
import Refine.LargeEngine.Proof.Calls.Numbers
/-! The rows, the test of a profile and its five bytes. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
open Refine.LargeEngine.Calls Calls
namespace Proof

theorem table_mem {n f : ℕ} {x : ℕ × List ℕ} (h : x ∈ table n f) : n = 7 ∧ f = 2 ∧ x.1 = 5 ∨ n = 13 ∧ f = 4 ∧ x.1 = 9 ∨
    n = 25 ∧ f = 8 ∧ x.1 = 17 ∨ n = 50 ∧ f = 16 ∧ x.1 = 34 ∨ n = 100 ∧ f = 33 ∧ x.1 = 67 := by
  unfold table at h
  split at h <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp
theorem listed_ext {p p' : Profile} (h : Listed p) (h' : Listed p') (ht : p.t.val = p'.t.val) (hn : p.terms.n.val = p'.terms.n.val)
    (hf : p.terms.f.val = p'.terms.f.val) (e : [p.chain, p.groups, p.absent, p.few] = [p'.chain, p'.groups, p'.absent, p'.few]) : p = p' := by
  have hs : p.terms.slots.val = p'.terms.slots.val := by rw [h.terms.2.2.1, h'.terms.2.2.1, hn, hf]
  have e1 := terms_ext hn hf hs (by rw [h.base, h'.base, hs]) fun j hj => by rw [h.number hj, h'.number hj]
  obtain ⟨x, hx, u, -⟩ := h.row
  obtain ⟨x', hx', u', -⟩ := h'.row
  rw [hn, hf, Option.mem_def, hx'] at hx
  rw [← Option.some.inj hx, ← u'] at u
  obtain ⟨u1, u2⟩ := List.append_inj' u rfl
  have e2 : p.panels = p'.panels := Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) u1)
  have e3 : p.digits = p'.digits := UScalar.eq_of_val_eq (by simpa using u2)
  have e4 := UScalar.eq_of_val_eq ht
  cases p; cases p'; simp_all
theorem listed_forms {p : Profile} (h : Listed p) (c g : Bool) : Listed { p with chain := c, groups := g } := ⟨h.terms, h.row⟩
theorem listed_absent {p : Profile} (h : Listed p) (e : p.few = false) (c g a : Bool) : Listed { p with chain := c, groups := g, absent := a } :=
  ⟨h.terms, let ⟨x, hx, u, v⟩ := h.row; ⟨x, hx, u, by simpa [e] using v⟩⟩

theorem row_listed {t n f t' r : Usize} {T : Terms} {a : Array Usize 2#usize} {N F S : ℕ} (hT : IsList T N F S) (hS : S = (N + 1 - 2 * F) / 2)
    (e : table N F = some (t'.val, nats a.val ++ [r.val])) {u : ℕ} (hu : t'.val = u) (ht : t.val = u) (hn : n.val = N) (hf : f.val = F) :
    Listed ⟨t', T, a, r, false, false, false, false⟩ ∧ t' = t ∧ T.n = n ∧ T.f = f := by
  obtain ⟨a, b, c, d⟩ := hT
  subst a b
  exact ⟨⟨⟨rfl, rfl, c.trans hS, d⟩, _, e, rfl, rfl⟩, by scalar_tac, by scalar_tac, by scalar_tac⟩

variable [W : Fact Words64]
theorem row_spec (t n f : Usize) : Profile.row t n f ⦃ r => match r with
    | some p => Listed p ∧ p.t = t ∧ p.terms.n = n ∧ p.terms.f = f ∧ [p.chain, p.groups, p.absent, p.few] = [false, false, false, false]
    | none => ∀ x ∈ table n.val f.val, x.1 ≠ t.val ⦄ := by
  unfold Profile.row
  split <;> (try split) <;> (try split)
  all_goals try exact (spec_ok _).2 fun x hx e => by have := table_mem hx; simp only [imp_false] at *; omega
  all_goals
    step as ⟨T, hT⟩
    exact row_listed hT rfl rfl rfl ‹_› ‹_› ‹_›
theorem few_spec (t n f : Usize) (h : f.val < 2 ^ 62) : Profile.impl.few t n f ⦃ r => match r with
    | some p => Listed p ∧ p.t = t ∧ p.terms.n = n ∧ p.terms.f = f ∧ [p.chain, p.groups, p.absent, p.few] = [false, false, true, true]
    | none => table n.val f.val = none ∨ t.val ≤ f.val ∨ n.val < t.val ⦄ := by
  have := max64 W.out
  unfold Profile.impl.few
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨c, hc⟩
  have hc : c.val = if n.val = 50 then 1 else 0 := by split <;> scalar_tac
  have : c.val ≤ 1 := by split at hc <;> omega
  step as ⟨k, hk⟩
  step with row_spec as ⟨o, ho⟩
  rcases o with _ | p
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    left
    cases e : table n.val f.val
    · rfl
    · have := table_mem (Option.mem_def.2 e)
      have := ho _ (Option.mem_def.2 e)
      split at hc <;> omega
  · obtain ⟨hp, -, rfl, rfl, e⟩ := ho
    simp only [branch_some, bind_tc_ok]
    split
    · split
      · obtain ⟨x, hx, u, -⟩ := hp.row
        exact (spec_ok _).2 ⟨⟨hp.terms, x, hx, u, by simp; scalar_tac⟩, rfl, rfl, rfl, by simp_all⟩
      · exact (spec_ok _).2 (by scalar_tac)
    · exact (spec_ok _).2 (by scalar_tac)
theorem profile_eq (a b : Profile) : profile.Profile.Insts.CoreCmpPartialEqProfile.eq a b = .ok (decide (a = b)) := by
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (Terms.eq_spec a.terms b.terms)
  have ey : core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a.panels b.panels = .ok (decide (a.panels = b.panels)) := by
    obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.panels.to_slice b.panels.to_slice
      fun x y => by simp)
    have : a.panels.to_slice = b.panels.to_slice ↔ a.panels = b.panels := by
      rw [Slice.eq_iff]; exact ⟨fun h => Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
    have e' : r = decide (a.panels = b.panels) := by rw [Bool.eq_iff_iff, h, this]; simp
    rw [← e', ← e]
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  unfold profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  rw [ex, ey]
  cases a; cases b
  simp only [bind_tc_ok, Profile.mk.injEq] at hx ⊢
  split_ifs <;> simp_all
theorem option_eq (a b : Option Profile) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq profile.Profile.Insts.CoreCmpPartialEqProfile a b ⦃ r => r = decide (a = b) ⦄ :=
  core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec profile.Profile.Insts.CoreCmpPartialEqProfile profile_eq a b
theorem valid_spec (p : Profile) (h : p.terms.f.val < 2 ^ 62) : Profile.valid p ⦃ r => (r = true ↔ Listed p) ⦄ := by
  unfold Profile.valid
  split
  · rename_i c
    step with few_spec as ⟨o, ho⟩
    step with option_eq as ⟨r, hr⟩
    rw [hr, decide_eq_true_iff]
    rcases o with _ | q
    · refine ⟨nofun, fun l => ?_⟩
      obtain ⟨x, hx, -⟩ := l.row
      have := l.few c
      rw [Option.mem_def.1 hx] at ho
      simp at ho; omega
    · obtain ⟨hq, e1, e2, e3, e4⟩ := ho
      refine ⟨fun e => ?_, fun l => congrArg _ (listed_ext hq (listed_forms l _ _) (by rw [e1]) (by rw [e2]) (by rw [e3]) ?_)⟩
      · obtain rfl := Option.some.inj e
        exact listed_forms hq p.chain p.groups
      · rw [e4, (l.few c).1, c]
  · rename_i c
    have c : p.few = false := by simpa using c
    step with row_spec as ⟨o, ho⟩
    step with option_eq as ⟨r, hr⟩
    rw [hr, decide_eq_true_iff]
    rcases o with _ | q
    · refine ⟨nofun, fun l => ?_⟩
      obtain ⟨x, hx, -, u⟩ := l.row
      exact (ho x hx (Eq.symm (by simpa [c] using u))).elim
    · obtain ⟨hq, e1, e2, e3, e4⟩ := ho
      refine ⟨fun e => ?_, fun l => congrArg _ (listed_ext hq (listed_absent l c _ _ _) (by rw [e1]) (by rw [e2]) (by rw [e3]) ?_)⟩
      · obtain rfl := Option.some.inj e
        exact listed_absent hq c p.chain p.groups p.absent
      · rw [e4, c]
omit W in
theorem encode_spec (p : Profile) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  unfold Profile.encode profileBytes
  have := p.chain.toNat_le
  have := p.groups.toNat_le
  have := p.absent.toNat_le
  have := p.few.toNat_le
  step*
  rw [show p.chain.toNat + 2 * p.groups.toNat + 4 * p.absent.toNat + 8 * p.few.toNat = form.val by omega, le_one]
  simp only [← cast8, *]
  rfl

/-- The form byte. -/
def formOf (p : Profile) : ℕ := p.chain.toNat + 2 * p.groups.toNat + 4 * p.absent.toNat + 8 * p.few.toNat
omit W in
theorem profileBytes_eq {p : Profile} (h : Listed p) (l : List U8) : profileBytes p = bytes l ↔
    nats l = [p.t.val, p.terms.n.val, p.terms.f.val, formOf p, 1] := by
  have s := h.sizes
  have t := h.signers
  have u : formOf p < 16 := by unfold formOf; cases p.chain <;> cases p.groups <;> cases p.absent <;> cases p.few <;> simp
  have e : (bytes l).map Fin.val = nats l := by simp [bytes, nats]
  rw [← e, ← List.map_injective_iff.2 Fin.val_injective |>.eq_iff, eq_comm]
  simp only [profileBytes, le, List.range_one, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Fin.val_ofNat, pow_zero,
    Nat.div_one]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold formOf at u; omega)]
  rfl
omit W in
theorem forms_iff (p : Profile) (n : ℕ) (h : n = formOf p) :
    p.chain = decide (n % 2 = 1) ∧ p.groups = decide (n / 2 % 2 = 1) ∧ p.absent = decide (n / 4 % 2 = 1) ∧ p.few = decide (8 ≤ n) ∧ n < 16 := by
  subst h; unfold formOf; cases p.chain <;> cases p.groups <;> cases p.absent <;> cases p.few <;> simp
omit W in
theorem profile_inj {p p' : Profile} (h : Listed p) (h' : Listed p') (e : profileBytes p = profileBytes p') : p = p' := by
  have a := (profileBytes_eq h (unbytes (profileBytes p))).1 (by simp)
  have b := (profileBytes_eq h' (unbytes (profileBytes p))).1 (by simp [e])
  rw [a] at b
  simp only [List.cons.injEq, and_true] at b
  obtain ⟨c1, c2, c3, c4, -⟩ := forms_iff p _ rfl
  obtain ⟨d1, d2, d3, d4, -⟩ := forms_iff p' _ b.2.2.2
  exact listed_ext h h' b.1 b.2.1 b.2.2.1 (by rw [c1, c2, c3, c4, d1, d2, d3, d4])
theorem decode_spec (b : Slice U8) : Profile.decode b ⦃ r => match r with
    | some p => Listed p ∧ profileBytes p = bytes b.val
    | none => ¬ ∃ p, Listed p ∧ profileBytes p = bytes b.val ⦄ := by
  have := PROFILE_BYTES_val
  unfold Profile.decode
  dsimp only
  split
  · refine (spec_ok _).2 fun ⟨p, _, e⟩ => ?_
    have := congrArg List.length e
    simp at this
    scalar_tac
  have l : b.val.length = 5 := by scalar_tac
  obtain ⟨x0, x1, x2, x3, x4, eb⟩ : ∃ x0 x1 x2 x3 x4, b.val = [x0, x1, x2, x3, x4] := by
    match b.val, l with
    | [x0, x1, x2, x3, x4], _ => exact ⟨_, _, _, _, _, rfl⟩
  have i0 : Slice.index_usize b 0#usize = .ok x0 := by simp [Slice.index_usize, eb]
  have i1 : Slice.index_usize b 1#usize = .ok x1 := by simp [Slice.index_usize, eb]
  have i2 : Slice.index_usize b 2#usize = .ok x2 := by simp [Slice.index_usize, eb]
  have i3 : Slice.index_usize b 3#usize = .ok x3 := by simp [Slice.index_usize, eb]
  have i4 : Slice.index_usize b 4#usize = .ok x4 := by simp [Slice.index_usize, eb]
  have key : ∀ p, Listed p → (profileBytes p = bytes b.val ↔ x0.val = p.t.val ∧ x1.val = p.terms.n.val ∧ x2.val = p.terms.f.val ∧
      x3.val = formOf p ∧ x4.val = 1) := fun p h => by rw [profileBytes_eq h, eb]; simp [nats]
  simp only [i0, i1, i2, i3, i4, bind_tc_ok, lift]
  split
  · refine (spec_ok _).2 fun ⟨p, h, e⟩ => ?_
    have := forms_iff p _ ((key p h).1 e).2.2.2.1
    scalar_tac
  step as ⟨s, hs⟩
  split
  · refine (spec_ok _).2 fun ⟨p, h, e⟩ => ?_
    obtain ⟨-, -, a, c, -⟩ := forms_iff p _ ((key p h).1 e).2.2.2.1
    have : x3.val / 4 = 2 := by scalar_tac
    rw [(h.few (by rw [c]; simp; omega)).1] at a
    simp [this] at a
  split
  · exact (spec_ok _).2 fun ⟨p, h, e⟩ => by have := ((key p h).1 e).2.2.2.2; scalar_tac
  have lt : x3.val < 16 := by scalar_tac
  have ne : x3.val / 4 ≠ 2 := by scalar_tac
  have m : ∀ a f : Bool, a = decide (3 < x3.val) → f = decide (7 < x3.val) →
      x3.val = (decide (x3 &&& 1#u8 = 1#u8)).toNat + 2 * (decide (x3 &&& 2#u8 = 2#u8)).toNat + 4 * a.toNat + 8 * f.toNat := by
    rintro _ _ rfl rfl
    simp only [UScalar.eq_equiv, UScalar.val_and]
    exact (by decide : ∀ x < 16, x / 4 ≠ 2 → x = (decide (x &&& 1 = 1)).toNat + 2 * (decide (x &&& 2 = 2)).toNat + 4 * (decide (3 < x)).toNat +
      8 * (decide (7 < x)).toNat) _ lt ne
  have c : ∀ x : U8, (UScalar.cast .Usize x).val = x.val := fun x => by scalar_tac
  split
  · step with few_spec as ⟨o, ho⟩
    rcases o with _ | p
    · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      rintro ⟨p, h, e⟩
      obtain ⟨e0, e1, e2, e3, -⟩ := (key p h).1 e
      have := h.few (by rw [(forms_iff p _ e3).2.2.2.1]; scalar_tac)
      obtain ⟨x, hx, -⟩ := h.row
      rw [c, c, c, e0, e1, e2, Option.mem_def.1 hx] at ho
      simp at ho; omega
    · obtain ⟨h, e0, e1, e2, e3⟩ := ho
      simp only [branch_some, bind_tc_ok, spec_ok]
      refine ⟨listed_forms h _ _, (key _ (listed_forms h _ _)).2 ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩⟩
      simp only [List.cons.injEq] at e3
      exact m _ _ (by rw [e3.2.2.1]; scalar_tac) (by rw [e3.2.2.2.1]; scalar_tac)
  · step with row_spec as ⟨o, ho⟩
    rcases o with _ | p
    · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      rintro ⟨p, h, e⟩
      obtain ⟨e0, e1, e2, e3, -⟩ := (key p h).1 e
      have d : p.few = false := by rw [(forms_iff p _ e3).2.2.2.1]; scalar_tac
      obtain ⟨x, hx, -, u⟩ := h.row
      rw [c, c, c, e0, e1, e2] at ho
      exact ho x hx (Eq.symm (by simpa [d] using u))
    · obtain ⟨h, e0, e1, e2, e3⟩ := ho
      have c : p.few = false := by simp only [List.cons.injEq] at e3; exact e3.2.2.2.1
      simp only [branch_some, bind_tc_ok, spec_ok]
      refine ⟨listed_absent h c _ _ _, (key _ (listed_absent h c _ _ _)).2 ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩⟩
      exact m _ _ rfl (by have : ¬ 7 < x3.val := by scalar_tac
                          rw [decide_eq_false this]; exact c)

end Proof
end Refine.FrazilLarge
