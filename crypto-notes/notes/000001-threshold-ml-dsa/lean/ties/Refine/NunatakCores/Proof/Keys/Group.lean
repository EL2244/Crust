import Refine.NunatakCores.Proof.Keys.Write
import Refine.NunatakCores.Proof.Keys.Secret
import Refine.SeedEngine.Proof.Relay.Codes
/-! # A group from rho and t, and from its bytes -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Residue
namespace Keys
theorem publicKey_length {ρ : Bytes} (h : ρ.length = 32) (t : Vector Rq 6) : (publicKey ρ t).length = 1952 := by
  have b : Fips204.bitlen (2 ^ (Fips204.bitlen (Fips204.q - 1) - Fips204.d) - 1) = 10 := by decide +kernel
  simp only [publicKey, Fips204.pkEncode, List.length_append, h, List.length_flatMap, Fips204.simpleBitPack_length, b]
  simp
theorem publicKey_take {ρ : Bytes} (h : ρ.length = 32) (t : Vector Rq 6) : (publicKey ρ t).take 32 = ρ := by
  rw [publicKey, Fips204.pkEncode, List.take_left' h]
theorem pack_append {a b : List ℕ} {m : ℕ} (hm : a.length * 23 = 8 * m) (ha : ∀ x ∈ a, x < 2 ^ 23) :
    pack 23 (a ++ b) = pack 23 a ++ pack 23 b := by
  have lt := Put.ofDigits_lt ha
  have e : (2 ^ 23) ^ a.length = 256 ^ m := by rw [← pow_mul, Nat.mul_comm, hm, pow_mul]; norm_num
  rw [Nat.pow_mul, e] at lt
  rw [pack, pack, pack, List.length_append, show ((a.length + b.length) * 23 + 7) / 8 = m + (b.length * 23 + 7) / 8 by omega,
    show (a.length * 23 + 7) / 8 = m by omega, Put.le_add, Nat.ofDigits_append, e, Put.le_high,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
theorem reds {v : List Mldsa.Poly} (h : AllRed v v.length) : ∀ a ∈ v, Red a.val := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [← getElem!_pos v i hi]; exact red_poly h hi
theorem polyBytes_flat {v : List Mldsa.Poly} (h : ∀ a ∈ v, Red a.val) : polyBytes v = pack 23 (nats (v.flatMap (·.val))) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have : a.val.length = 256 := a.property
    rw [List.flatMap_cons, nats_append, pack_append (m := 736) (by simp [this]) (Secret.small (h a List.mem_cons_self)),
      ← ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl
theorem matrix_eq {A : Vector (Vector Rq 5) 6} {m m' : mldsa.ring.Matrix} (h : IsMatrix m A) (h' : IsMatrix m' A)
    (z : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (m.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32)
    (z' : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (m'.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32) : m = m' := by
  obtain ⟨k, l, rows⟩ := m
  obtain ⟨k', l', rows'⟩ := m'
  have cells {T : Type} [Inhabited T] {N : Usize} {a b : Array T N} (e : ∀ i < N.val, a.val[i]! = b.val[i]!) : a = b :=
    Std.Array.ext _ _ (List.ext_getElem (a.property.trans b.property.symm) fun i h1 h2 => by
      have := e i (a.property ▸ h1); rwa [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this)
  congr 1
  · exact UScalar.eq_of_val_eq (h.1.trans h'.1.symm)
  · exact UScalar.eq_of_val_eq (h.2.1.trans h'.2.1.symm)
  · refine cells fun r hr => cells fun s hs => ?_
    by_cases c : 6 ≤ r ∨ 5 ≤ s
    · exact (z r hr s hs c).trans (z' r hr s hs c).symm
    · obtain ⟨a1, a2⟩ := h.2.2.2.2 ⟨r, by omega⟩
      obtain ⟨b1, b2⟩ := h'.2.2.2.2 ⟨r, by omega⟩
      refine Mldsa.rq_inj (a1.2 s (by omega)) (b1.2 s (by omega)) ?_
      rw [← Mldsa.vq_getElem _ 5 s (by omega), ← Mldsa.vq_getElem _ 5 s (by omega), a2, b2]
theorem decode_loop_spec (v : alloc.vec.Vec U32) (t : Array Mldsa.Poly 6#usize) (h : v.val.length = 1536) :
    Group.decode_loop ⟨0#usize, 6#usize⟩ v t ⦃ r => r.val.flatMap (·.val) = v.val ⦄ := by
  unfold Group.decode_loop
  refine index_loop _ (fun k (x : Array Mldsa.Poly 6#usize) => (x.val.take k).flatMap (·.val) = v.val.take (256 * k)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < 6 := by simpa using hi
    have lx : x.val.length = 6 := x.property
    simp only [Group.decode_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut]
    step as ⟨a, back, ha, hb⟩
    step as ⟨j, hj⟩
    step as ⟨i1, hi1⟩
    step as ⟨j1, hj1⟩
    step as ⟨s, hs, hs'⟩
    have ls : s.val.length = 256 := by simp only [Slice.length] at hs'; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ a.to_slice s (by simp [Slice.length, ls]) as ⟨s2, hs2⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ_flat _ _ (by rw [Array.property]; exact hi), hb, set_same _ _ _ hi, hs2, Array.from_slice_val _ _ ls, Array.set_val_eq,
      List.take_set_of_le le_rfl, hx, hs, List.slice, Nat.mul_succ, List.take_add, hj, show j1.val - 256 * i.val = 256 by omega]
  · intro it it' x e hx
    simp only [Group.decode_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨x, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp [h])] at hx
theorem five {a b c d e a' b' c' d' e' : Bytes} (h : a ++ b ++ c ++ d ++ e = a' ++ b' ++ c' ++ d' ++ e') (ha : a.length = a'.length)
    (hb : b.length = b'.length) (hc : c.length = c'.length) (hd : d.length = d'.length) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  obtain ⟨h, r5⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r4⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r3⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r2⟩ := List.append_inj h ha
  exact ⟨h, r2, r3, r4, r5⟩
theorem rho_length {g : Group} (h : FitGroup g) : (rho g).length = 32 := by simp [rho, h.pk.1]
theorem cut5 (l : List U8) : bytes l = bytes (l.take 4) ++ bytes (l.slice 4 68) ++ bytes (l.slice 68 132) ++ bytes (l.slice 132 164) ++
    bytes (l.drop 164) := by
  simp only [← bytes_append, List.slice]
  rw [← List.take_add, ← List.take_add, ← List.take_add, List.take_append_drop]
end Keys

variable (W : Words64)
include W
omit W in
theorem group_new_spec (p : Profile) (holders kid : Array U8 64#usize) (ρ : Array U8 32#usize) (t : Array Mldsa.Poly 6#usize) (h : Row p)
    (ht : AllRed t.val 6) : Group.new p holders kid ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ g.holders = holders ∧ g.kid = kid ∧ rho g = bytes ρ.val ∧ g.t = t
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
  split
  · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (h3 ▸ ‹whole = true›)
    refine (spec_ok _).2 ⟨⟨h, ht, ⟨?_, ?_⟩, by simpa using htr, ?_, h2⟩, rfl, rfl, rfl, er, rfl⟩
    · show r.val.length = _
      rw [← bytes_length, w, publicKey_length lr]
    · show bytes r.val = publicKey ((bytes r.val).take 32) _
      rw [er]; exact w
    · show expandA ml65 real used ((bytes r.val).take 32) = some (matrixOf ml65 real used ((bytes r.val).take 32)) ∧
        IsMatrix a (matrixOf ml65 real used ((bytes r.val).take 32))
      rw [er]
      exact ⟨hA.trans (congrArg some (Mldsa.expandA_total hA)), h1⟩
  · refine (spec_ok _).2 (Option.not_isSome_iff_eq_none.1 ?_)
    rw [h3] at *; assumption
omit W in
theorem polyBytes_inj {a b : List Mldsa.Poly} (ha : AllRed a a.length) (hb : AllRed b b.length) (e : polyBytes a = polyBytes b) : a = b := by
  have := congrArg List.length e
  rw [polyBytes_length, polyBytes_length] at this
  exact Secret.flat_inj (reds ha) (reds hb) (by omega) e
omit W in
/-- A group is fixed by its profile, its holders, kid, rho and t. -/
theorem group_ext {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e1 : g.profile = g'.profile) (e2 : g.holders = g'.holders)
    (e3 : g.kid = g'.kid) (e4 : rho g = rho g') (e5 : g.t = g'.t) : g = g' := by
  have pk : bytes g.pk.val = bytes g'.pk.val := by rw [h.pk.2, h'.pk.2, e4, tOf, tOf, e5]
  have tr : g.tr = g'.tr := Std.Array.ext _ _ (bytes_injective (by rw [h.tr, h'.tr, pk]))
  have a : g.a = g'.a := matrix_eq h.matrix.2 (by have := h'.matrix.2; rwa [matrix, ← e4] at this) h.spare h'.spare
  have pk : g.pk = g'.pk := alloc.vec.Vec.ext _ _ (bytes_injective pk)
  cases g; cases g'; simp_all
theorem group_inj {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e : groupBytes g = groupBytes g') : g = g' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := five e (by simp [profileBytes_length]) (by simp) (by simp) (by rw [rho_length h, rho_length h'])
  exact group_ext h h' (profile_inj W h.row h'.row e1) (Std.Array.ext _ _ (bytes_injective e2)) (Std.Array.ext _ _ (bytes_injective e3)) e4
    (Std.Array.ext _ _ (polyBytes_inj (by simpa using h.t) (by simpa using h'.t) e5))
theorem group_decode_spec (b : Slice U8) : Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => e = (if b.val.length = 4580 ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val ⦄ := by
  unfold Group.decode
  step as ⟨n, hn⟩
  split
  · have : b.val.length ≠ 4580 := by scalar_tac
    refine (spec_ok _).2 ⟨by rw [if_neg (by omega)], fun ⟨g, hg, e⟩ => this ?_⟩
    rw [← bytes_length, ← e, groupBytes_length hg]
  have hl : b.val.length = 4580 := by scalar_tac
  have parts {g : Group} (hg : FitGroup g) (e : groupBytes g = bytes b.val) := five (e.trans (cut5 b.val))
    (by simp [profileBytes_length, hl]) (by simp [List.slice, hl]) (by simp [List.slice, hl]) (by simp [rho_length hg, List.slice, hl])
  step as ⟨s, hs, hs'⟩
  have hs : s.val = b.val.take 4 := by simpa using hs
  step with profile_of' W s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    have no : ¬ NamesRow (bytes b.val) := by rw [NamesRow, ← bytes_take, ← hs]; exact hr.2
    exact ⟨by rw [hr.1, if_pos (by simp [hs, hl]), if_pos ⟨hl, no⟩], fun ⟨g, hg, e⟩ => hr.2 ⟨_, hg.row, hs ▸ (parts hg e).1⟩⟩
  | Ok p =>
    obtain ⟨row, hp⟩ := hr
    have yes : ¬ (b.val.length = 4580 ∧ ¬ NamesRow (bytes b.val)) := fun c => c.2 ⟨p, row, by rw [hp, hs, bytes_take]⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨s1, hs1, hs1'⟩
    step with take_residues_spec W s1 1536#usize (by simp) as ⟨r1, hr1⟩
    rcases Take.cases hr1 with ⟨rfl, no⟩ | ⟨v, l, rfl, some', hv⟩
    · simp only [bind_tc_ok, Take.passed_on, spec_ok]
      refine ⟨by rw [if_neg yes], fun ⟨g, hg, e⟩ => ?_⟩
      have rd := reds (v := g.t.val) (by simpa using hg.t)
      have lf : (nats (g.t.val.flatMap (·.val))).length = 1536 := by
        rw [nats_length, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun x _ => x.property]; simp
      have := Batch.Proof.Codes.unpackQ_pack (l := nats (g.t.val.flatMap (·.val))) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
        exact rd a ha y hy
      rw [lf, ← polyBytes_flat rd, (parts hg e).2.2.2.2, ← hs1] at this
      exact absurd (this.symm.trans no) (by simp)
    · obtain ⟨-, ll, lq, lp⟩ := Batch.Proof.Codes.unpackQ_some some'
      have hv : nats v.val = l := hv
      simp only [bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
      step as ⟨s3, h3, h3'⟩
      step as ⟨s4, h4⟩
      step as ⟨s6, h6, h6'⟩
      step as ⟨s7, h7⟩
      step as ⟨s9, h9, h9'⟩
      step as ⟨s10, h10⟩
      step with decode_loop_spec v _ (by rw [← nats_length, hv]; simpa using ll) as ⟨t, ht⟩
      have rd : ∀ a ∈ t.val, Red a.val := fun a ha y hy => lq _ (by
        rw [← hv, ← ht]; exact List.mem_map.2 ⟨y, List.mem_flatMap.2 ⟨a, ha, hy⟩, rfl⟩)
      have red : AllRed t.val 6 := ⟨by simp, fun i hi j _ => red_get (rd _ (by
        rw [getElem!_pos t.val i (by simpa using hi)]; exact List.getElem_mem _)) j⟩
      have er : ((Array.repeat 32#usize 0#u8).from_slice s10).val = b.val.slice 132 164 := by
        rw [h10, Array.from_slice_val _ _ (by simpa using h9'), h9]
      step with group_new_spec p _ _ _ t row red as ⟨o, ho⟩
      cases o with
      | none =>
        refine (spec_ok _).2 ⟨by rw [if_neg yes], fun ⟨g, hg, e⟩ => ?_⟩
        have := hg.matrix.1
        rw [(parts hg e).2.2.2.1, ← er, ho] at this
        cases this
      | some g =>
        obtain ⟨hg, e1, e2, e3, e4, e5⟩ := ho
        refine (spec_ok _).2 ⟨hg, ?_⟩
        rw [cut5 b.val, groupBytes, groupWith, e1, e2, e3, e4, e5, hp, hs, er, polyBytes_flat rd, ht, hv, lp, hs1, h4, h7,
          Array.from_slice_val _ _ (by simpa using h3'), Array.from_slice_val _ _ (by simpa using h6'), h3, h6]

end Refine.NunatakCores.Proof
