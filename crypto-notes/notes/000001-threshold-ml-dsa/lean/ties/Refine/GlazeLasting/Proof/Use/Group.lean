import Refine.GlazeLasting.Statement.Group
import Refine.GlazeJoined.Proof.Group
/-! # What the steps read of a built group -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Glaze (Words64 cshake fp ip setOf)
open glaze_proof.field (Fp)
open Mldsa (par)
open GlazeJoined
set_option linter.unusedSectionVars false

/-- The group, read in the plain form. -/
def plainOf (g : keys.Group) : keys.Group := { g with row := { g.row with form := ⟨1#u8, 192#u8⟩ } }

variable [Ext] {g : keys.Group} {A Φ} (h : Built g A Φ)
include h
theorem Built.layout : layoutOf g.row.form = narrow := by unfold layoutOf; rw [if_neg (by have := h.row.2.2; omega)]
theorem Built.secret : (setting g A Φ).secret = 32 := by
  show secretOf _ = 32
  unfold secretOf; rw [if_neg (by have := h.row.2.2; omega)]
theorem Built.plain : Made (plainOf g) A Φ := by
  refine ⟨⟨⟨h.row.1.1, h.row.1.2.1, .inl ⟨by simp [plainOf], by simp [plainOf]⟩, fun _ => ⟨by simp [plainOf], by simp [plainOf]⟩⟩, by simp [plainOf], by simp [plainOf]⟩,
    ⟨⟨h.follows.numbers.1, ?_⟩, h.follows.score, h.follows.check, h.follows.widened⟩, h.key, h.named, h.steers, h.samplers, h.centre⟩
  have := h.follows.numbers.2
  rw [h.layout] at this
  exact this
theorem Built.sizes : RowSizes g.row := row_sizes h.row.1
theorem Built.params : (setting g A Φ).S.P = par (setOf g.row.core.format) := h.plain.params
theorem Built.shape : let P := (setting g A Φ).S.P; (P.k = 6 ∧ P.l = 5 ∧ P.lambda / 4 = 48 ∨ P.k = 8 ∧ P.l = 7 ∧ P.lambda / 4 = 64) ∧ (setting g A Φ).l = P.l :=
  h.plain.sizes
theorem Built.cells_bytes : wire.cells_bytes g ⦃ r => r.val = (setting g A Φ).cb ⦄ := by
  have := cells_bytes_spec h.plain
  unfold wire.cells_bytes at this ⊢
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok] at this ⊢
  exact this
theorem Built.hash_bytes : wire.hash_bytes g ⦃ r => r.val = (setting g A Φ).hb ∧ (r.val = 48 ∨ r.val = 64) ⦄ := by
  have := hash_bytes_spec h.plain
  unfold wire.hash_bytes at this ⊢
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok] at this ⊢
  exact this
theorem Built.response_bytes : wire.response_bytes g ⦃ r => r.val = (setting g A Φ).l * 640 ⦄ := by
  have := response_bytes_spec h.plain
  unfold wire.response_bytes at this ⊢
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok] at this ⊢
  exact this
theorem Built.in_window (x : Slice Fp) (hx : Words x.val) : wire.in_window g x ⦃ r => r = true ↔ InWindow (setting g A Φ) (x.val.map fp) ⦄ := by
  have := in_window_spec h.plain x hx
  unfold wire.in_window at this ⊢
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok] at this ⊢
  exact this
theorem Built.challenge (w : Words64) (ct : Slice U8) (x : Bytes) (hc : bytes ct.val = x.take (setting g A Φ).hb ∧ ct.length = (setting g A Φ).hb) :
    wire.challenge g ct ⦃ c => ip c = Glaze.Steering.challenge (setting g A Φ).S x ∧ Glaze.Small 1 (ip c) ⦄ := by
  have := challenge_spec h.plain w ct x hc
  unfold wire.challenge at this ⊢
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok] at this ⊢
  exact this
theorem Built.mu (M : Slice U8) : glaze.fips.mu g.public M ⦃ r => bytes r.val = (setting g A Φ).mu (bytes M.val) ⦄ := Glaze.mu_spec g.public M
theorem Built.seed_eq : wire.seed_bytes g = ok 32#usize := by
  obtain ⟨k, l⟩ := h.row.2
  have e : late.serves g = ok false := by
    simp only [late.serves, keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, form.LATE]
    rw [decide_eq_false (by scalar_tac)]
  have s : g.row.form.secret = ok 32#usize := by
    unfold form.Form.secret form.BOUND form.LATE
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [wire.seed_bytes, keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, late.root_bytes, e, s, bind_tc_ok, Bool.false_eq_true, if_false]
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Usize.add_spec (x := 32#usize) (y := 0#usize) (by scalar_tac))
  rw [er]; congr 1; scalar_tac
theorem Built.open_sum (w64 : Words64) (sid : Digest) (set : Slice Usize) (hs : set.length < 2 ^ 32) (b k : Usize) (sum seeds : Slice U8) (hl : sum.length < 2 ^ 40) :
    wire.open_sum g sid set b k sum seeds ⦃ r => r.map (Glaze.cellsOf ·.val) =
      openSum cshake (setting g A Φ).cells 32 (bytes sid.val) (nats set.val) b.val k.val (bytes sum.val) (bytes seeds.val) ⦄ := by
  have p : Built (plainOf g) A Φ := ⟨⟨h.plain.row.1, .inl (by simp [plainOf]), by simp [plainOf]⟩, h.plain.follows, h.key, h.named, h.steers, h.samplers, h.centre⟩
  have := open_sum_spec h.plain w64 sid set hs b k sum seeds hl
  dsimp only at this
  rw [p.secret] at this
  unfold wire.open_sum at this ⊢
  rw [p.seed_eq] at this
  rw [h.seed_eq]
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok] at this ⊢
  exact this
theorem Built.scale : rows.scale g.row ⦃ d => d.val = scaleOf g.row ⦄ := by
  have := scale_spec h.plain.row.1 h.plain.row.2
  obtain ⟨k, l⟩ := h.row.2
  unfold rows.scale grid.bits form.LATE at this ⊢
  rw [if_neg (by simp [plainOf])] at this
  rw [if_neg (by scalar_tac)]
  exact this
theorem Built.serves (K : keys.Key) : K.serves g ⦃ r => r = true ↔ (keyOf g A K).Serves (setting g A Φ) ⦄ := by
  obtain ⟨d, ed, hd⟩ := spec_imp_exists h.scale
  have n := h.follows.numbers.1
  have m0 : g.follows.numbers.m0.val = (numbers g.row).m0 := congrArg Numbers.m0 n
  have b : g.follows.numbers.b.val = (numbers g.row).b := congrArg Numbers.b n
  unfold keys.Key.serves Key.Serves
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, bind_tc_ok, ed, array_eq,
    form.Form.Insts.CoreCmpPartialEqForm.eq, Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqI64.eq, keyOf, keyWith, setting, formOf, Prod.mk.injEq,
    ← m0, ← b, ← hd, bytes_inj, Glaze.strs, nats_length, List.length_map, ← UScalar.eq_equiv, ← IScalar.eq_equiv]
  have e1 : K.set.len = g.row.core.signers ↔ K.set.val.length = g.row.core.signers.val := by rw [UScalar.eq_equiv]; simp
  have e2 : K.pairs.len = g.row.core.n ↔ K.pairs.val.length = g.row.core.n.val := by rw [UScalar.eq_equiv]; simp
  rw [← e1, ← e2, ← Aeneas.Std.Array.eq_iff]
  by_cases c1 : K.row = g.row.core.number <;> by_cases c2 : K.set.len = g.row.core.signers <;> by_cases c3 : K.pairs.len = g.row.core.n <;>
    by_cases c4 : K.group = g.digest <;> by_cases c5 : K.form.kind = g.row.form.kind <;> by_cases c6 : K.form.level = g.row.form.level <;>
    by_cases c7 : K.tested.bound.1 = g.follows.numbers.m0 <;> by_cases c8 : K.tested.bound.2 = g.follows.numbers.b <;> simp [c1, c2, c3, c4, c5, c6, c7, c8]
omit h in
theorem Tested.plain {K} (t : Tested g.row K) : Tested (plainOf g).row K := ⟨t.set, t.share, t.kappa, t.rest, t.variances, t.range⟩

end Refine.GlazeLasting
