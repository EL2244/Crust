import Refine.OutsideTables.Statement.Profile
import Refine.Frazil.Proof.Profile
/-! # Rows and their bytes -/
noncomputable section
namespace Refine.OutsideTables.Proof.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open Common (Bytes)
open Refine.Frazil (Tabled Listed Three)
variable {p : Profile}

theorem table_mem {m h : ℕ} {x} (e : table m h = some x) : (m, h, x) ∈ [(3, 1, [2, 3, 11]), (4, 1, [2, 3, 11]), (5, 2, [3, 5, 12]), (7, 2, [3, 4, 11]),
    (10, 3, [5, 6, 11]), (13, 4, [6, 9, 11]), (13, 6, [9, 13, 12]), (19, 6, [9, 13, 12]), (17, 8, [12, 17, 13]), (25, 8, [11, 17, 12])] := by
  unfold table at e
  split at e <;> simp_all
theorem listed_of {m h : ℕ} {x} {q : frazil.profile.Profile} (e : table m h = some x) (t : Tabled q)
    (a : nats [q.t, q.n, q.f] = [2 * h + 1, m, h]) (b : Frazil.Bare q) : Listed q := by
  simp only [nats, List.map, List.cons.injEq, and_true] at a
  obtain ⟨y, hy, s, -⟩ := t.row
  have u := t.seeds_eq
  rw [b.1, if_neg Bool.false_ne_true] at hy
  rw [a.1, a.2.1, a.2.2] at hy u
  have all : q.seeds = .All ∧ ¬ Frazil.Spreads q := by
    unfold Frazil.Spreads Frazil.Folds
    rw [a.2.1, a.2.2, s, u]
    have := table_mem e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, -⟩ := h <;> cases hy <;> exact ⟨rfl, by decide⟩
  exact ⟨⟨t, by simp [Frazil.Fixed, all.1]⟩, all.1, all.2, b⟩
theorem two {T : Type} (a : Array T 2#usize) : ∃ x y, a.val = [x, y] := by
  have := a.property
  match h : a.val, this with
  | [x, y], _ => exact ⟨x, y, rfl⟩
theorem nats_inj {ty} {a b : List (UScalar ty)} (e : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e : Function.Injective fun x : UScalar ty => x.val) e
/-- M, h, N and T fix a row. -/
theorem row_ext {p p' : Profile} (h : Row p) (h' : Row p') (a : p.m = p'.m) (b : p.h = p'.h) (c : p.n = p'.n) (d : p.t = p'.t) : p = p' := by
  have s := h.sizes
  rw [a, b, h'.sizes] at s
  have s := List.append_inj' (Option.some.inj s) rfl
  have e := h.base.2.2.2
  rw [a, b, ← h'.base.2.2.2] at e
  have e := nats_inj e
  simp only [List.cons.injEq, and_true] at e
  have i : p.inner = p'.inner := Frazil.Proof.listed_ext h.base.1.toTabled h'.base.1.toTabled (h.base.2.1.trans h'.base.2.1.symm) e.1 e.2.1 e.2.2
    (h.base.1.unsigned.trans h'.base.1.unsigned.symm) (h.base.2.2.1.trans h'.base.2.2.1.symm) h.base.1.bare h'.base.1.bare
  have k : p.makers = p'.makers := Aeneas.Std.Array.ext _ _ (nats_inj s.1).symm
  have g : p.digits = p'.digits := UScalar.eq_of_val_eq (List.cons.inj s.2).1.symm
  cases p; cases p'
  simp only [Profile.mk.injEq] at *
  exact ⟨a, b, c, d, i, k, g⟩
theorem sizes (h : Row p) : 1 ≤ p.h.val ∧ p.h.val ≤ 8 ∧ 2 * p.h.val + 1 ≤ p.m.val ∧ p.m.val ≤ 25 ∧ 2 ≤ p.t.val ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 64 ∧
    p.h.val + 1 ≤ makers p 0 ∧ makers p 0 ≤ makers p 1 ∧ makers p 1 ≤ p.m.val := by
  have a := table_mem h.sizes; have b := h.holders
  obtain ⟨x, y, e⟩ := two p.makers
  simp only [makers, e, nats, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.cons.injEq,
    List.not_mem_nil, or_false, and_true, List.getElem!_cons_zero, List.getElem!_cons_succ] at a ⊢
  omega
theorem inner_eq (h : Row p) : p.inner.t.val = 2 * p.h.val + 1 ∧ p.inner.n.val = p.m.val ∧ p.inner.f.val = p.h.val := by
  simpa [nats] using h.base.2.2.2
theorem slots_eq (h : Row p) : p.inner.slots.val = slots p ∧ 0 < slots p := by
  have := h.base.1.shape; have := inner_eq h
  unfold slots; omega

/-- What row does after it has read its table. -/
theorem tail_spec (m h n t m' h' a b d i : Usize) (em : m' = m) (eh : h' = h) (e : table m.val h.val = some [a.val, b.val, d.val]) (hi : i.val = 2 * h.val + 1) :
    (do
      let o ← frazil.profile.Profile.impl.row .Three i m' h'
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | .Continue val =>
        (if 2#usize <= t then if t <= n then if n <= profile.MOST_HOLDERS then
          ok (some ({ m := m', h := h', n, t, inner := val, makers := (Array.make 2#usize [a, b]), digits := d } : Profile))
          else ok none else ok none else ok none)
      | .Break residual => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual Profile residual)
      ⦃ r => ∀ p, r = some p ↔ Row p ∧ p.m = m ∧ p.h = h ∧ p.n = n ∧ p.t = t ⦄ := by
  subst em eh
  step as ⟨o, ho⟩
  have no : (¬ ∃ p, Row p ∧ p.m = m' ∧ p.h = h' ∧ p.n = n ∧ p.t = t) → (ok none : Result (Option Profile)) ⦃ r =>
      ∀ p, r = some p ↔ Row p ∧ p.m = m' ∧ p.h = h' ∧ p.n = n ∧ p.t = t ⦄ := fun c => (spec_ok _).2 fun p => ⟨nofun, fun x => (c ⟨p, x⟩).elim⟩
  cases o with
  | none =>
    rw [branch_none, bind_tc_ok]
    refine no fun ⟨p, r, e1, e2, _⟩ => ?_
    have := inner_eq r
    exact nomatch (ho p.inner).2 ⟨r.base.1.toTabled, r.base.1.unsigned, r.base.2.1, UScalar.eq_of_val_eq (by rw [hi, ← e2]; omega),
      UScalar.eq_of_val_eq (by rw [← e1]; omega), UScalar.eq_of_val_eq (by rw [← e2]; omega), r.base.2.2.1, r.base.1.bare⟩
  | some q =>
    obtain ⟨tq, -, f, e1, e2, e3, l, bare⟩ := (ho q).1 rfl
    rw [branch_some, bind_tc_ok]
    have most : profile.MOST_HOLDERS.val = 64 := by simp [profile.MOST_HOLDERS]
    dsimp only
    split_ifs with c1 c2 c3
    · have s : nats [q.t, q.n, q.f] = [2 * h'.val + 1, m'.val, h'.val] := by simp [nats, e1, e2, e3, hi]
      have r : Row ⟨m', h', n, t, q, Array.make 2#usize [a, b], d⟩ :=
        ⟨by simpa [nats, Array.make] using e, ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩, listed_of e tq s bare, f, l, s⟩
      exact (spec_ok _).2 fun p => ⟨by rintro ⟨rfl⟩; exact ⟨r, rfl, rfl, rfl, rfl⟩,
        fun ⟨r', x1, x2, x3, x4⟩ => congrArg some (row_ext r r' x1.symm x2.symm x3.symm x4.symm)⟩
    all_goals
      refine no fun ⟨p, r, _, _, e1, e2⟩ => ?_
      have := r.holders
      subst e1 e2
      scalar_tac
theorem row_spec (m h n t : Usize) : Profile.row m h n t ⦃ r => ∀ p, r = some p ↔ Row p ∧ p.m = m ∧ p.h = h ∧ p.n = n ∧ p.t = t ⦄ := by
  have no : table m.val h.val = none → (ok none : Result (Option Profile)) ⦃ r =>
      ∀ p, r = some p ↔ Row p ∧ p.m = m ∧ p.h = h ∧ p.n = n ∧ p.t = t ⦄ := fun c => (spec_ok _).2 fun p => ⟨nofun, fun ⟨r, e1, e2, _⟩ => by
    have := r.sizes; rw [e1, e2, c] at this; cases this⟩
  unfold Profile.row
  split <;> (try split)
  all_goals first
    | (refine no ?_; unfold table; split <;> first | rfl | (exfalso; simp only [imp_false] at *; omega))
    | (simp only [Frazil.Proof.at3, bind_tc_ok]
       rename_i e1 _ e2
       step as ⟨i, hi⟩
       step as ⟨j, hj⟩
       refine tail_spec m h n t _ _ _ _ _ j (UScalar.eq_of_val_eq ?_) (UScalar.eq_of_val_eq ?_) ?_ (by rw [hj, hi, e2])
       exacts [e1.symm, e2.symm, by rw [e1, e2]; rfl])
theorem profile_eq (a b : Profile) : Profile.Insts.CoreCmpPartialEqProfile.eq a b = ok (decide (a = b)) := by
  by_cases e : a = b
  · subst e
    simp only [Profile.Insts.CoreCmpPartialEqProfile.eq, Frazil.Proof.profile_eq, Frazil.Proof.sizes_eq, bind_tc_ok, decide_true, if_true]
  rw [decide_eq_false e]
  simp only [Profile.Insts.CoreCmpPartialEqProfile.eq, Frazil.Proof.profile_eq, Frazil.Proof.sizes_eq, bind_tc_ok, decide_eq_true_eq]
  iterate 6 (refine ite_eq_right_iff.2 fun _ => ?_)
  rw [decide_eq_false fun c : a.digits = b.digits => e ?_]
  cases a; cases b
  simp only [Profile.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem valid_spec (p : Profile) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := by
  unfold Profile.valid
  refine spec_bind (row_spec ..) fun o ho => ?_
  refine spec_mono (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ profile_eq o (some p)) fun r hr => ?_
  rw [hr, decide_eq_true_iff, ho]; simp
theorem encode_spec (p : Profile) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  simp only [Profile.encode, lift, bind_tc_ok, spec_ok, profileBytes, ← Frazil.Proof.cast8]
  rfl
theorem terms_spec (p : Profile) (t : seed_engine.keys.Terms) : Profile.fits p t ⦃ r => (r = true ↔ Frazil.Serves t p.inner) ⦄ := by
  have := Frazil.Proof.fits_spec p.inner t
  unfold Profile.fits
  cases t.long <;>
    simpa [seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, seed_engine.keys.Long.read_discriminant] using this
theorem profileBytes_val (h : Row p) : (profileBytes p).map (·.val) = [p.m.val, p.h.val, p.n.val, p.t.val, 1] := by
  have := sizes h
  simp only [profileBytes, le, List.range_one, List.map, pow_zero, Nat.div_one, List.cons_append, List.nil_append, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
theorem profileBytes_length (p : Profile) : (profileBytes p).length = 5 := by simp [profileBytes]
theorem profileBytes_inj {p p' : Profile} (h : Row p) (h' : Row p') (e : profileBytes p = profileBytes p') : p = p' := by
  have := profileBytes_val h
  rw [e, profileBytes_val h'] at this
  simp only [List.cons.injEq] at this
  exact row_ext h h' (UScalar.eq_of_val_eq this.1.symm) (UScalar.eq_of_val_eq this.2.1.symm) (UScalar.eq_of_val_eq this.2.2.1.symm)
    (UScalar.eq_of_val_eq this.2.2.2.1.symm)
theorem decode_spec (b : Slice U8) : Profile.decode b ⦃ r => ∀ p, r = some p ↔ Row p ∧ profileBytes p = bytes b.val ⦄ := by
  have five : profile.PROFILE_BYTES.val = 5 := by simp [profile.PROFILE_BYTES]
  unfold Profile.decode
  dsimp only
  split
  · refine (spec_ok _).2 fun p => ⟨nofun, fun ⟨_, e⟩ => ?_⟩
    have := congrArg List.length e
    rw [profileBytes_length, bytes_length] at this
    scalar_tac
  have hl : b.val.length = 5 := by scalar_tac
  obtain ⟨b0, b1, b2, b3, b4, eb⟩ : ∃ b0 b1 b2 b3 b4, b.val = [b0, b1, b2, b3, b4] := by
    match b.val, hl with
    | [b0, b1, b2, b3, b4], _ => exact ⟨_, _, _, _, _, rfl⟩
  have get : ∀ (i : Usize) (x : U8), b.val[i.val]? = some x → Slice.index_usize b i = ok x := fun i x e => by simp [Slice.index_usize, e]
  simp only [get 0#usize b0 (by simp [eb]), get 1#usize b1 (by simp [eb]), get 2#usize b2 (by simp [eb]), get 3#usize b3 (by simp [eb]),
    get 4#usize b4 (by simp [eb]), bind_tc_ok, lift]
  have c : ∀ x : U8, (UScalar.cast .Usize x).val = x.val := fun x => by scalar_tac
  have key : ∀ p, Row p → (profileBytes p = bytes b.val ↔ p.m.val = b0.val ∧ p.h.val = b1.val ∧ p.n.val = b2.val ∧ p.t.val = b3.val ∧ 1 = b4.val) :=
    fun p r => by rw [Frazil.Proof.bytes_eq_iff, profileBytes_val r, eb]; simp [nats]
  split
  · refine (spec_ok _).2 fun p => ⟨nofun, fun ⟨r, e⟩ => ?_⟩
    have := (key p r).1 e
    scalar_tac
  refine spec_mono (row_spec ..) fun r hr p => ?_
  rw [hr]
  refine and_congr_right fun r => ?_
  rw [key p r]
  simp only [UScalar.eq_equiv, c]
  have : 1 = b4.val := by scalar_tac
  simp [← this]

end Refine.OutsideTables.Proof.Rows
