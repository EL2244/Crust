import Refine.Serac.Proof.Keys.Write
/-! # A group from rho and t, and from its bytes -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open serac.key (Group Share Place)
open Refine.NunatakCores (polyBytes bytesF bytesK publicKey deg Serves)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read)
open Refine.NunatakCores.Proof.Keys (umax pack_length slots_val polyBytes_length bytesF_length bytesK_length push_byte full_slice append_loop grown publicKey_length publicKey_take reds polyBytes_flat matrix_eq)
variable {p : Profile}
open Keys Residue

namespace Keys
theorem six {a b c d e g a' b' c' d' e' g' : Bytes} (h : a ++ b ++ c ++ d ++ e ++ g = a' ++ b' ++ c' ++ d' ++ e' ++ g') (ha : a.length = a'.length)
    (hb : b.length = b'.length) (hc : c.length = c'.length) (hd : d.length = d'.length) (he : e.length = e'.length) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ g = g' := by
  obtain ⟨h, r6⟩ := List.append_inj h (by simp [*])
  obtain ⟨r1, r2, r3, r4, r5⟩ := NunatakCores.Proof.Keys.five h ha hb hc hd
  exact ⟨r1, r2, r3, r4, r5, r6⟩
theorem cut6 (l : List U8) : bytes l = bytes (l.take 5) ++ bytes (l.slice 5 69) ++ bytes (l.slice 69 133) ++ bytes (l.slice 133 197) ++
    bytes (l.slice 197 229) ++ bytes (l.drop 229) := by
  simp only [← bytes_append, List.slice]
  rw [← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add, List.take_append_drop]
theorem decode_loop_spec (v : alloc.vec.Vec U32) (t : Array Mldsa.Poly 6#usize) (h : v.val.length = 1536) :
    Group.decode_loop ⟨0#usize, 6#usize⟩ v t ⦃ r => r.val.flatMap (·.val) = v.val ⦄ := NunatakCores.Proof.Keys.decode_loop_spec v t h
/-- The first five bytes are those of a row exactly if they hold its numbers and the version. -/
theorem five_bytes (h : Row p) {l : List U8} (hl : 5 ≤ l.length) : profileBytes p = bytes (l.take 5) ↔
    T p = (l[0]!).val ∧ N p = (l[1]!).val ∧ f p = (l[2]!).val ∧ stages p = (l[3]!).val ∧ (l[4]!).val = 1 + if p.sealed then 128 else 0 := by
  have := h.sizes
  have := h.stages
  have : (1 + if p.sealed then 128 else 0) < 256 := by split <;> omega
  obtain ⟨a, b, c, d, e, r, rfl⟩ : ∃ a b c d e r, l = a :: b :: c :: d :: e :: r := by
    match l, hl with | a :: b :: c :: d :: e :: r, _ => exact ⟨_, _, _, _, _, _, rfl⟩
  have one {n : ℕ} {x : U8} (hn : n < 256) : le 1 n = [byte x] ↔ n = x.val := by
    rw [← le_one]; exact ⟨Store.le_one_inj hn x.hBounds, fun e => by rw [e]⟩
  have e5 : bytes (List.take 5 (a :: b :: c :: d :: e :: r)) = [byte a] ++ [byte b] ++ [byte c] ++ [byte d] ++ [byte e] := rfl
  rw [e5, profileBytes]
  refine ⟨fun k => ?_, fun ⟨k1, k2, k3, k4, k5⟩ => ?_⟩
  · obtain ⟨k1, k2, k3, k4, k5⟩ := NunatakCores.Proof.Keys.five k (by simp) (by simp) (by simp) (by simp)
    exact ⟨(one (by omega)).1 k1, (one (by omega)).1 k2, (one (by omega)).1 k3, (one (by omega)).1 k4, ((one (by omega)).1 k5).symm⟩
  · rw [(one (by omega)).2 k1, (one (by omega)).2 k2, (one (by omega)).2 k3, (one (by omega)).2 k4, (one (by omega)).2 k5.symm]
    rfl
end Keys

@[step] theorem group_new_spec (p : Profile) (names : Array (Array U8 64#usize) 3#usize) (ρ : Array U8 32#usize) (t : Array Mldsa.Poly 6#usize)
    (h : Row p) (ht : AllRed t.val 6) : Group.new p names ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ [g.holders, g.setup, g.kid] = names.val ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄ := by
  unfold Group.new
  step with Mldsa.try_expand_a_exact as ⟨a, whole, h1, h2, h3⟩
  step with Mldsa.pk_len_spec as ⟨n, hn⟩
  have hn : n.val = 1952 := hn.trans (by decide +kernel)
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl as ⟨pk, hpk⟩
  have hpk : pk.val.length = 1952 := by rw [hpk, List.length_replicate, hn]
  simp only [lift, bind_tc_ok, Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with Mldsa.split_public_spec .MlDsa65 ρ t.to_slice pk.slice (by rw [to_slice_val]; exact ht)
    (by show 1952 ≤ pk.val.length; omega) as ⟨t0, r, r1, r2, r3, r4⟩
  have lr : (bytes ρ.val).length = 32 := by simp
  have w : bytes r.val = publicKey (bytes ρ.val) (vq t.val 6) := by
    have r4 := r4.1
    rw [to_slice_val] at r4
    refine r4.trans ?_
    erw [publicKey_length lr]
    rw [List.take_zero, List.nil_append, List.drop_of_length_le (by rw [bytes_length]; show pk.val.length ≤ _; omega), List.append_nil]
    rfl
  step with Mldsa.tr_spec as ⟨tr, htr⟩
  have er : (bytes r.val).take 32 = bytes ρ.val := by rw [w, publicKey_take lr]
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  split
  · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (h3 ▸ ‹whole = true›)
    refine (spec_ok _).2 ⟨⟨h, ht, ⟨?_, ?_⟩, by simpa using htr, ?_, h2⟩, rfl, ?_, er, rfl⟩
    · show r.val.length = _
      rw [← bytes_length, w, publicKey_length lr]
    · show bytes r.val = publicKey ((bytes r.val).take 32) _
      rw [er]; exact w
    · show expandA ml65 real used ((bytes r.val).take 32) = some (matrixOf ml65 real used ((bytes r.val).take 32)) ∧
        IsMatrix a (matrixOf ml65 real used ((bytes r.val).take 32))
      rw [er]
      exact ⟨hA.trans (congrArg some (Mldsa.expandA_total hA)), h1⟩
    · have l3 : names.val.length = 3 := names.property
      refine List.ext_getElem l3.symm fun i hi _ => ?_
      have hi : i < 3 := hi
      interval_cases i <;> assumption
  · refine (spec_ok _).2 (Option.not_isSome_iff_eq_none.1 ?_)
    rw [h3] at *; assumption
/-- A group is fixed by its profile, its names, rho and t. -/
theorem group_ext {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e1 : g.profile = g'.profile) (e2 : g.holders = g'.holders)
    (e0 : g.setup = g'.setup) (e3 : g.kid = g'.kid) (e4 : rho g = rho g') (e5 : g.t = g'.t) : g = g' := by
  have pk : bytes g.pk.val = bytes g'.pk.val := by rw [h.pk.2, h'.pk.2, e4, tOf, tOf, e5]
  have tr : g.tr = g'.tr := Std.Array.ext _ _ (bytes_injective (by rw [h.tr, h'.tr, pk]))
  have a : g.a = g'.a := matrix_eq h.matrix.2 (by have := h'.matrix.2; rwa [matrix, ← e4] at this) h.spare h'.spare
  have pk : g.pk = g'.pk := alloc.vec.Vec.ext _ _ (bytes_injective pk)
  cases g; cases g'; simp_all
theorem group_inj (_ : Words64) {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e : groupBytes g = groupBytes g') : g = g' := by
  obtain ⟨e1, e2, e0, e3, e4, e5⟩ := six e (by simp [profileBytes_length]) (by simp) (by simp) (by simp) (by rw [rho_length h, rho_length h'])
  exact group_ext h h' (profileBytes_inj h.row h'.row e1) (Std.Array.ext _ _ (bytes_injective e2)) (Std.Array.ext _ _ (bytes_injective e0))
    (Std.Array.ext _ _ (bytes_injective e3)) e4
    (Std.Array.ext _ _ (NunatakCores.Proof.polyBytes_inj (by simpa using h.t) (by simpa using h'.t) e5))
theorem names_group {g : Group} (h : FitGroup g) : NamesRow (groupBytes g) :=
  ⟨_, h.row, by simp [groupBytes, List.append_assoc, profileBytes_length]⟩
@[step] theorem group_decode_spec (W : Words64) (b : Slice U8) : Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => e = (if b.val.length = 4645 ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val ⦄ := by
  unfold Group.decode
  step as ⟨n, hn⟩
  split
  · have : b.val.length ≠ 4645 := by scalar_tac
    refine (spec_ok _).2 ⟨by rw [if_neg (by omega)], fun ⟨g, hg, e⟩ => this ?_⟩
    rw [← bytes_length, ← e, groupBytes_length hg]
  have hl : b.val.length = 4645 := by scalar_tac
  have parts {g : Group} (hg : FitGroup g) (e : groupBytes g = bytes b.val) := six (e.trans (cut6 b.val))
    (by simp [profileBytes_length, hl]) (by simp [List.slice, hl]) (by simp [List.slice, hl]) (by simp [List.slice, hl])
    (by simp [rho_length hg, List.slice, hl])
  have foreign (no : ¬ NamesRow (bytes b.val)) : seed_engine.Abort.Order = (if b.val.length = 4645 ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
      ¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val := ⟨(if_pos ⟨hl, no⟩).symm, fun ⟨g, hg, e⟩ => no (e ▸ names_group hg)⟩
  step with slice_at_spec as ⟨x0, e0⟩
  step as ⟨y0, f0⟩
  step with slice_at_spec as ⟨x1, e1⟩
  step as ⟨y1, f1⟩
  step with slice_at_spec as ⟨x2, e2⟩
  step as ⟨y2, f2⟩
  step with slice_at_spec as ⟨x3, e3⟩
  step as ⟨y3, f3⟩
  step with row_spec W as ⟨row, hrow⟩
  step with slice_at_spec as ⟨x4, e4⟩
  obtain ⟨x5, e5, ef⟩ := form_eq row x4
  rw [ef, bind_tc_ok]
  generalize eo : row.map _ = o
  have named {p : Profile} (h : Row p) : profileBytes p = bytes (b.val.take 5) ↔ o = some p ∧ x5.val = 1 := by
    have lt : x4.val < 256 := x4.hBounds
    have form : o = some p ↔ row = some { p with sealed := false } ∧ p.sealed = decide (128 ≤ x4.val) := by
      rw [← eo, Option.map_eq_some_iff]
      refine ⟨?_, fun ⟨a, b⟩ => ⟨_, a, by rw [← b]⟩⟩
      rintro ⟨q, rfl, rfl⟩
      exact ⟨by rw [← ((hrow q).1 rfl).2.2.2.2.2], rfl⟩
    rw [five_bytes h (by omega), form, hrow, ← e0, ← e1, ← e2, ← e3, ← e4, ← U8.cast_Usize_val_eq x0, ← U8.cast_Usize_val_eq x1,
      ← U8.cast_Usize_val_eq x2, ← U8.cast_Usize_val_eq x3, ← f0, ← f1, ← f2, ← f3, e5]
    simp only [row_form, h, true_and, and_true, ← UScalar.eq_equiv, and_assoc]
    iterate 4 refine and_congr_right fun _ => ?_
    cases p.sealed <;> simp <;> omega
  cases o with
  | none => exact (spec_ok _).2 (foreign fun ⟨p, h, e⟩ => by simpa using (named h).1 (by rwa [bytes_take]))
  | some p =>
    have row : Row p := by
      obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 eo
      exact (row_form _ _).2 ((hrow q).1 rfl).1
    simp only [uncurry_apply_pair]
    split
    swap
    · rename_i c
      exact (spec_ok _).2 (foreign fun ⟨p, h, e⟩ => c (UScalar.eq_of_val_eq ((named h).1 (by rwa [bytes_take])).2))
    have hp := (named row).2 ⟨rfl, rfl⟩
    have yes : ¬ (b.val.length = 4645 ∧ ¬ NamesRow (bytes b.val)) := fun c => c.2 ⟨p, row, by rw [hp, bytes_take]⟩
    step as ⟨s1, hs1, hs1'⟩
    step with take_residues_spec W s1 1536#usize (by simp) as ⟨r1, hr1⟩
    rcases Take.cases hr1 with ⟨rfl, no⟩ | ⟨v, l, rfl, some', hv⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
      refine ⟨by rw [if_neg yes], fun ⟨g, hg, e⟩ => ?_⟩
      have rd := reds (v := g.t.val) (by simpa using hg.t)
      have lf : (nats (g.t.val.flatMap (·.val))).length = 1536 := by
        rw [nats_length, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun x _ => x.property]; simp
      have := Batch.Proof.Codes.unpackQ_pack (l := nats (g.t.val.flatMap (·.val))) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
        exact rd a ha y hy
      rw [lf, ← polyBytes_flat rd, (parts hg e).2.2.2.2.2, ← hs1] at this
      exact absurd (this.symm.trans no) (by simp)
    · obtain ⟨-, ll, lq, lp⟩ := Batch.Proof.Codes.unpackQ_some some'
      have hv : nats v.val = l := hv
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
      step as ⟨s3, h3, h3'⟩
      step as ⟨s4, h4⟩
      step as ⟨u3, k3, k3'⟩
      step as ⟨u4, k4⟩
      step as ⟨s6, h6, h6'⟩
      step as ⟨s7, h7⟩
      step as ⟨s9, h9, h9'⟩
      step as ⟨s10, h10⟩
      step with decode_loop_spec v _ (by rw [← nats_length, hv]; simpa using ll) as ⟨t, ht⟩
      have rd : ∀ a ∈ t.val, Red a.val := fun a ha y hy => lq _ (by
        rw [← hv, ← ht]; exact List.mem_map.2 ⟨y, List.mem_flatMap.2 ⟨a, ha, hy⟩, rfl⟩)
      have red : AllRed t.val 6 := ⟨by simp, fun i hi j _ => red_get (rd _ (by
        rw [getElem!_pos t.val i (by simpa using hi)]; exact List.getElem_mem _)) j⟩
      have er : ((Array.repeat 32#usize 0#u8).from_slice s10).val = b.val.slice 197 229 := by
        rw [h10, Array.from_slice_val _ _ (by simpa using h9'), h9]
      step with group_new_spec p _ _ t row red as ⟨o, ho⟩
      cases o with
      | none =>
        refine (spec_ok _).2 ⟨by rw [if_neg yes], fun ⟨g, hg, e⟩ => ?_⟩
        have := hg.matrix.1
        rw [(parts hg e).2.2.2.2.1, ← er, ho] at this
        cases this
      | some g =>
        obtain ⟨hg, e1, e2, e4, e5⟩ := ho
        obtain ⟨e2, e0⟩ := List.cons.inj e2
        obtain ⟨e0, e3⟩ := List.cons.inj e0
        obtain ⟨e3, -⟩ := List.cons.inj e3
        refine (spec_ok _).2 ⟨hg, ?_⟩
        rw [cut6 b.val, groupBytes, e1, e2, e0, e3, e4, e5, hp, er, polyBytes_flat rd, ht, hv, lp, hs1, h4, k4, h7,
          Array.from_slice_val _ _ (by simpa using h3'), Array.from_slice_val _ _ (by simpa using k3'),
          Array.from_slice_val _ _ (by simpa using h6'), h3, k3, h6]

end Refine.Serac.Proof
