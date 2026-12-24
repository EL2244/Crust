import Refine.RangeKeys.Statement.Claims
import Refine.RangeKeys.Proof.Base
import Refine.Nilas.Proof.Coordinator.Shared
import Refine.Nilas.Proof.Open
import Refine.Nilas.Proof.Challenge
import Refine.Nilas.Proof.Draw
import Refine.Nilas.Proof.Ledger
import Refine.Nilas.Proof.Vector
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Verify
import Common.Tools.RingRot
/-! # Calls into nilas and mldsa, in the terms of this tie -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem nilas_vectors : Refine.Nilas.Vectors := Refine.Nilas.vectors
theorem nilas_challenges (O : Refine.Nilas.Oracles) : Refine.Nilas.Challenges O := Refine.Nilas.challenges O
theorem nilas_groups (O : Refine.Nilas.Oracles) : Refine.Nilas.Groups O := Refine.Nilas.groups O

theorem rot_half {n : ℕ} {S : Type} [CommRing S] (v : Vec n S) : rot ((256 : ℕ) : ZMod 512) v = -v := Refine.Nilas.rot_half v
theorem row_spec (t : Usize) : nilas.params.row t ⦃ w => nilas.params.row t = ok w ∧ RowFits w ∧
    (t.val ≤ 128 → Refine.Nilas.RowFor w t.val) ⦄ := by
  obtain ⟨w, e, hw⟩ := spec_imp_exists (Refine.Nilas.params_row_spec t)
  have cap : ∀ i < 7, ∀ r, nilas.suite.ROWS.val[i]? = some r → r.cap.val ≤ 8192 := by
    intro i hi r h
    unfold nilas.suite.ROWS at h
    interval_cases i <;> (cases h; decide)
  rw [e]
  exact (spec_ok _).2 ⟨rfl, ⟨Refine.Nilas.row_ok hw, cap _ (Refine.Nilas.rowPlace_lt _) _ hw⟩,
    fun h => Refine.Nilas.row_for h hw⟩
theorem put_pad_spec (out : alloc.vec.Vec U8) (v : Slice Words) (n : Usize) (b : U32) (hn : n.val = 6) (h1 : 1 ≤ b.val)
    (hb : b.val ≤ 23) (hl : v.val.length = 6) (hv : Within (2 ^ b.val) 6 v.val) (h : out.val.length + 192 * b.val ≤ Usize.max) :
    nilas.vector.put_polys out v n b ⦃ r => bytes r.val = bytes out.val ++ padBytes (modB b.val 6 v.val) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, hput, -⟩ := nilas_vectors
  refine spec_mono (hput out v n b (by omega) h1 hb (hn ▸ hv) (by rw [hn]; omega)) fun r hr => ?_
  rw [hr, hn, Refine.Nilas.packed_pad hv]
theorem put_body_spec (out : alloc.vec.Vec U8) (v : Slice Words) (n : Usize) (b : U32) (hn : n.val = 6) (hb : b.val = 23)
    (hl : v.val.length = 6) (hv : Within q 6 v.val) (h : out.val.length + 4416 ≤ Usize.max) :
    nilas.vector.put_polys out v n b ⦃ r => bytes r.val = bytes out.val ++ bodyBytes (modQ 6 v.val) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, hput, -⟩ := nilas_vectors
  have hv' : Within (2 ^ b.val) n.val v.val := by
    rw [hn, hb]; exact fun i hi => (hv i hi).trans (by norm_num [q])
  refine spec_mono (hput out v n b (by omega) (by omega) (by omega) hv' (by rw [hn, hb]; omega)) fun r hr => ?_
  rw [hr, hn, hb, Refine.Nilas.packed_body hv]
theorem GroupIs.pk_len (h : GroupIs grp g) : Refine.Nilas.pkLen grp.list.set = if g.set = 65 then 1952 else 2592 := by
  have he := h.set
  rcases h.ok.2.2.2.1 with e | e <;> cases hv : grp.list.set <;>
    simp_all [Refine.Nilas.setNo, Refine.Nilas.setNum, Refine.Nilas.pkLen]
theorem GroupIs.list_length (h : GroupIs grp g) :
    grp.list.bytes.val.length = 11 + grp.list.n.val * Refine.Nilas.pkLen grp.list.set := by
  have e := congrArg List.length h.list
  rw [bytes_length, Refine.Nilas.encodeList] at e
  simp only [List.length_append, Refine.Nilas.le_len, List.length_flatten] at e
  rw [e, h.listed, h.pk_len, List.map_congr_left h.ok.2.2.2.2.1, List.map_const', List.sum_replicate, h.ok.1.2.2.2.2,
    smul_eq_mul]
theorem bytes_of_fixed {n : ℕ} {l : List U8} {x : Bytes} (hl : l.length = n) (hx : n ≤ x.length) (e : Rust.fixed n l = fix n x) :
    bytes l = x.take n := by
  rw [← ofFn_fixed n l hl, e, Refine.Nilas.ofFn_fix_le n x hx]
@[step] theorem sig_len_spec (h : GroupIs grp g) : mldsa.params.Set.sig_len grp.list.set ⦃ n => n.val = g.sigLen ⦄ := by
  have he := h.set
  refine spec_mono (Refine.Nilas.sig_len_spec grp.list.set) fun r hr => ?_
  rcases h.ok.2.2.2.1 with e | e <;> cases hv : grp.list.set <;>
    simp_all [Refine.Nilas.setNo, Refine.Nilas.setNum, Group.sigLen]
@[step] theorem list_key_spec (h : GroupIs grp g) (l : U8) (h1 : 1 ≤ l.val) (hn : l.val ≤ g.n) :
    nilas.list.List.key grp.list l ⦃ k => bytes k.val = g.key l.val ⦄ := by
  refine spec_mono (Refine.Nilas.key_spec grp.list l h.list_length) fun r hr => ?_
  have hk : l.val - 1 < g.L.keys.length := by rw [h.ok.1.2.2.2.2]; show _ < g.n; omega
  rw [hr, if_pos ⟨h1, h.listed ▸ hn⟩, h.list, Refine.Nilas.encodeList, ← List.drop_drop, List.drop_left' (by simp),
    Refine.Nilas.chunk_flatten _ _ (fun k hk' => (h.ok.2.2.2.2.1 k hk').trans h.pk_len.symm) _ hk, Group.key,
    Refine.Nilas.getD_bang _ hk]
@[step] theorem rising_spec (h : GroupIs grp g) (S : Slice U8) :
    nilas.list.List.rising grp.list S ⦃ r => r = true ↔ g.Rising (numbers (bytes S.val)) ⦄ := by
  refine spec_mono (Refine.Nilas.rising_spec grp.list S) fun r hr => ?_
  rw [hr, h.listed, Group.Rising, numbers, Refine.Nilas.map_val_bytes]
@[step] theorem fit_spec (h : GroupIs grp g) (τ : nilas.certificate.Terms) :
    nilas.certificate.Terms.fit τ grp.list ⦃ r => r = true ↔ g.Allows (terms τ) ⦄ := by
  refine spec_mono (Refine.Nilas.fit_spec grp.list τ) fun r hr => ?_
  rw [hr, h.last]
  simp [Group.Allows, terms]
@[step] theorem terms_clone_spec (τ : nilas.certificate.Terms) :
    nilas.certificate.Terms.Insts.CoreCloneClone.clone τ ⦃ r => r = τ ⦄ := by
  rw [Refine.Nilas.terms_clone]; exact (spec_ok _).2 rfl
@[step] theorem read_terms_spec (x : Slice U8) (a : Usize) (h : x.val.length + 256 ≤ Usize.max) :
    nilas.certificate.Terms.decode x a ⦃ r => match r with
      | .Ok y => readTerms (bytes x.val) a.val = .ok (terms y.1, y.2.val) ∧ y.2.val ≤ x.val.length ∧ y.1.note.val.length ≤ 255
      | .Err _ => readTerms (bytes x.val) a.val = .error .Malformed ⦄ := by
  refine spec_mono (Refine.Nilas.decode_fields_spec x a h) fun r hr => ?_
  have e : Refine.Nilas.termsEnd (bytes x.val) a.val = a.val + 17 + ((bytes x.val)[a.val + 16]!).val := by
    simp only [Refine.Nilas.termsEnd, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
  split at hr
  · rename_i c
    subst hr
    simp only [readTerms]
    rw [if_pos (Or.inr (by rw [← e, bytes_length]; exact c))]
  · rename_i c
    obtain ⟨τ, n, rfl, h1, h2, h3, h4⟩ := hr
    refine ⟨?_, by simp only []; omega, h4⟩
    simp only [readTerms]
    rw [if_neg (by rw [← e, bytes_length]; omega), ← e, h1, h2]
    rfl
@[step] theorem digest_from_spec (x : Slice U8) (a : Usize) (h : a.val + 64 ≤ x.val.length) :
    nilas.commit.digest_from x a ⦃ r => bytes r.val = cut (bytes x.val) a.val 64 ⦄ :=
  spec_mono (Refine.Nilas.digest_from_spec x a h) fun r hr => bytes_of_fixed r.property (by simp; omega) hr
@[step] theorem salt_from_spec (x : Slice U8) (a : Usize) (h : a.val + 32 ≤ x.val.length) :
    nilas.commit.salt_from x a ⦃ r => bytes r.val = cut (bytes x.val) a.val 32 ⦄ :=
  spec_mono (Refine.Nilas.salt_from_spec x a h) fun r hr => bytes_of_fixed r.property (by simp; omega) hr
@[step] theorem digest_at_spec (x : Slice U8) (a : Usize) (d : A64) (h : a.val + 64 ≤ x.val.length) :
    nilas.commit.digest_at x a d ⦃ r => r = true ↔ cut (bytes x.val) a.val 64 = bytes d.val ⦄ := by
  refine spec_mono (Refine.Nilas.digest_at_spec x a d h) fun r hr => hr.trans ⟨fun e => ?_, fun e => ?_⟩
  · exact (bytes_of_fixed d.property (by simp; omega) e.symm).symm
  · rw [Rust.fixed, ← e, cut, Refine.Nilas.fix_take]
@[step] theorem verify_spec [X : Ext] (hX : Runs X O) (set : mldsa.params.Set) (k ctx m σ : Slice U8) (hc : ctx.val.length ≤ 255) :
    nilas.ext.verify set k ctx m σ ⦃ r => r = O.verify (Refine.Nilas.setNo set) (bytes k.val)
      (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val) ⦄ :=
  spec_mono (Refine.Nilas.ext_verify_spec hX.nilas set k ctx m σ) fun r hr => by simp [hr, hc]
@[step] theorem key_hash_spec [X : Ext] (hX : Runs X O) (pk : Slice U8) :
    nilas.challenge.key_hash pk ⦃ r => bytes r.val = take 64 (O.h (bytes pk.val)) ⦄ :=
  spec_mono (Refine.Nilas.key_hash_spec hX.nilas pk) fun r hr => by rw [Refine.Nilas.bytes64, hr]
@[step] theorem message_hash_spec [X : Ext] (hX : Runs X O) (hw : Wide) (tr : A64) (ctx M : Slice U8) (h : M.val.length < 2 ^ 61) :
    nilas.challenge.message_hash tr ctx M ⦃ r => r.map (fun d => bytes d.val) = if 255 < ctx.val.length then none else
      some (take 64 (O.h (bytes tr.val ++ Nilas.formatted (bytes ctx.val) (bytes M.val)))) ⦄ := by
  by_cases c : 255 < ctx.val.length
  · unfold nilas.challenge.message_hash
    dsimp only
    rw [if_pos (by scalar_tac), if_pos c]
    exact (spec_ok _).2 rfl
  · have := hw
    unfold Wide at this
    refine spec_mono (Refine.Nilas.message_hash_spec hX.nilas tr ctx M (by omega)) fun r hr => ?_
    rw [if_pos (by omega)] at hr
    rw [if_neg c, ← hr]
    simp only [Refine.Nilas.bytes64]
@[step] theorem challenge_spec [X : Ext] (U : Under X O grp g) (x w : WordsK) (mu : A64) (_hx : Within (2 ^ g.b) 6 x.val)
    (hw : Within q 6 w.val) (e : modQ 6 w.val = ShortLived.dec (modB g.b 6 x.val)) :
    nilas.challenge.Challenge.new w grp.basis.column grp.row.radius mu ⦃ y =>
      let c := challenge O g (bytes mu.val) (modB g.b 6 x.val); let R : ℤ := g.row.radius.val
      foundOf y = ⟨(ShortLived.pick R g.a.2 (modQ 6 w.val)).val, ShortLived.steered R g.a.2 (modQ 6 w.val), c.1, c.2⟩ ∧
      y.kappa.val < 16 ∧ Within 16 6 y.w1.val ∧ Within q 1 [y.c] ∧ ∀ k : Fin 256, ((y.c.val[k.val]!).val : Fq) = c.2 k ⦄ := by
  have hG := U.group
  have hR : grp.row.radius.val < 2 ^ 20 := by rw [hG.row]; exact hG.ok.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  refine spec_mono (Refine.Nilas.new_spec U.runs.nilas w grp.basis.column grp.row.radius mu g.a.2 hw hG.red hG.column hR) ?_
  rintro y ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [hG.row] at h1 h3 h4 h6 h7
  simp only [challenge, ← e]
  refine ⟨by rw [foundOf, h1, h3, h4, h6], h1 ▸ (ShortLived.pick _ _ _).isLt, h2, h5, fun k => ?_⟩
  have := congrArg (Int.cast : ℤ → Fq) (h7 k)
  rw [ZMod.intCast_mod, Int.cast_natCast] at this
  exact this
@[step] theorem public_key_spec (h : GroupIs grp g) (t : WordsK) (ht : Within q 6 t.val) :
    keygen.public_key grp t ⦃ pk => bytes pk.val = (PK.of g.a (modQ 6 t.val)).encode ∧ pk.val.length = 1952 ⦄ := by
  have hp : nilas.suite.PK_LEN.val = 1952 := by unfold nilas.suite.PK_LEN; rfl
  unfold keygen.public_key
  step as ⟨pk, h0, h1⟩
  have k := Refine.Nilas.split_key_spec grp.basis.rho g.a.2 t.to_slice pk.slice (by simp) (by simpa using ht) (h1.trans hp)
  rw [Refine.Nilas.set_eq, h.rho] at k
  simp only [lift, bind_tc_ok, Array.to_slice_mut, alloc.vec.Vec.deref_mut]
  refine spec_bind k ?_
  rintro ⟨t0, r⟩ hr
  rw [to_slice_val] at hr
  exact (spec_ok _).2 ⟨by rw [vec_mk_val]; exact hr.1, by rw [vec_mk_val]; exact hr.2⟩

end Refine.RangeKeys
