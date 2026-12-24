import Refine.Stateless.Witness.States
import Refine.Stateless.Proof.Calls
import Refine.Nunatak.Witness.Import
/-! # Whole keys in the long form decode, and so do the keys of an import -/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak (IsTag RustTag IsKey IsPair bitsAt below_iff ints_iff)
open nunatak_stateless

/-- Some keys with the marks of the game, with all pair keys held and all sets whole, decode from the long form. -/
def Calm : Prop := Words64 → ∀ [nunatak_stateless.Ext] (O : Oracles) (T : Streams), Runs O → Draws T →
  ∃ (K : Keys) (n : ℕ → ℕ → Fin 64 → Fin 256) (k : keys.Keys) (b : Slice U8), K.M = .full n ∧ HoldsKeys K 0 k ∧
    keys.Keys.decode b = ok (.Ok k) ∧ b.val.length ≠ 258885
/-- Under some outside calls, a key passes the import's test, and each party's imported keys decode. The proof takes the zero key
and constant streams, on which the four seeds are equal. -/
def Imported : Prop := Words64 → ∀ O : Oracles, ∃ (X : nunatak_stateless.Ext) (T : Streams), @Runs X O ∧ @Draws X T ∧
  ∃ sk seed out, @keys.import X sk seed = ok (.Ok out) ∧ ∀ e : Party, ∃ k K,
    @keys.Keys.decode X ((out.val.map zeroize.Zeroizing.val)[e.val]!).deref = ok (.Ok k) ∧ HoldsKeys K e k ∧ K.M = .whole

theorem holds_pk {k : keys.Keys} (h : Shaped k) (c : Consistent k) (mac : Mac) :
    ∃ (K : Keys) (e : Party), bytes k.pk.val = (PK.of K.a K.t).encode ∧ K.Z.mac = mac ∧ HoldsKeys K e k := by
  obtain ⟨s, l, ⟨A, eA, m⟩, rest⟩ := h.key
  have pk := h.pk_length
  have key := h.key.2
  revert A; rw [s]; intro A eA m
  let P := Fips204.toPK (bytes k.pk.val) A
  have enc : P.encode = bytes k.pk.val := Fips204.encode_toPK (by simpa using pk) A
  let t : Vec 6 Fq := fun i => ((8192 * ((P.t1 i).val : ℤ) + (k.t0.val[i.val]!).val : ℤ) : Fq)
  have both (i : Fin (6 * 256)) := parts_of (u := (P.t1 i).val) (h.t0.2 i i.isLt) (by
    have := c i i.isLt
    rwa [← enc, t1_bits] at this)
  have hi : high t = P.t1 := funext fun i => Fin.ext (by
    simp only [high_form, t, (both i).2, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (P.t1 i).isLt)
  have pe : (PK.of (P.rho, Fips204.toMat A) t).encode = bytes k.pk.val := by
    rw [← enc]; simp only [PK.encode_form, PK.of, hi]
  refine ⟨⟨(P.rho, Fips204.toMat A), t, fun j => (fun i => (((k.pieces.val[j.val]!).val[i.val]!).val : Fq),
      fun i => (((k.pieces.val[j.val]!).val[1280 + i.val]!).val : Fq)), fun j => bytes (k.seeds.val[j.val]!).val, k.rules.val,
      fun _ j g p n r => (((((k.key_tags.val[j.val]!).val[g.val]!).val[256 * place p + n.val]!).val[r.val]!).val : Fq),
      ⟨mac, bytes k.kd.val, fun _ => bytes k.cookie.val, fun _ l => bytes (k.pair.val[l]!).val⟩,
      ⟨fun _ l => k.lacks.val[l]!, fun _ l => bytes (k.names.val[l]!).val,
        fun _ j g => decide (((k.key_tags.val[j]!).val[g]!).val ≠ [])⟩⟩, ⟨k.me.val, h.me⟩, pe.symm, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨⟨s, pe ▸ key, A, m, rfl⟩, ints_iff.2 ⟨h.t0.1, fun i => (both i).1.symm.trans (low_form t i).symm⟩⟩, fun j hj => ?_,
    fun _ => ⟨rfl, rfl⟩⟩
  have ne : j.val ≠ k.me.val := fun e => hj (Fin.ext e)
  refine ⟨rfl, rfl, piece_of (h.pieces j j.isLt ne).1 (h.pieces j j.isLt ne).2, fun g _ _ => ?_⟩
  dsimp only
  split_ifs with c
  · have t := (h.tags j j.isLt g g.isLt).resolve_left (of_decide_eq_true c)
    exact lasting_of t.1 t.2
  · simpa using c
theorem calm : Calm := by
  intro W _ O T R D
  obtain ⟨pk, pub, er, base⟩ := key_of_zero
  obtain ⟨now, early, -⟩ := present D
  obtain ⟨u, eu⟩ : ∃ u, u = setAll 0#u32 := ⟨_, rfl⟩
  have un : u.val ≠ [] := eu ▸ setAll_ne _
  let n : alloc.vec.Vec Nunatak.RustTag := .new _
  let i : Std.Array U8 32#usize := .repeat _ 1#u8
  let a : Std.Array U8 64#usize := .repeat _ 1#u8
  let k := keysOn now pk pub (.make 4#usize [.repeat _ 0#u8, i, i, i]) (.repeat _ false) (.make 4#usize [.repeat _ 0#u8, a, a, a])
    (.make 4#usize [.make 4#usize [n, n, n, n], .make 4#usize [n, n, u, u], .make 4#usize [n, u, n, u], .make 4#usize [n, u, u, n]])
  obtain ⟨pd, fits, shape⟩ : k.pk.deref = pk ∧ Consistent k ∧ (_ → Shaped k) := base ..
  have sets (j : ℕ) (hj : j < 4) (g : ℕ) (hg : g < 4) : Stored.setOf k j g = if j = 0 ∨ g = 0 ∨ g = j then [] else u.val := by
    interval_cases j <;> interval_cases g <;> rfl
  have lacks (l : ℕ) (hl : l < 4) : k.lacks.val[l]! = false := by interval_cases l <;> rfl
  replace shape := shape fun j hj g hg => by
    rw [sets j hj g hg]
    split_ifs
    exacts [.inl rfl, .inr ⟨0#u32, by decide, by rw [eu]⟩]
  obtain ⟨K, p, pe, -, hk⟩ := holds_pk shape fits O.mac
  obtain rfl : p = 0 := Fin.ext hk.me.1.symm
  have named : bytes a.val ≠ List.replicate 64 0 := fun c => absurd (congrArg List.head? c) (by decide)
  have nz : ¬ ∀ x ∈ i.val, x.val = 0 := fun c => absurd (c 1#u8 (by decide)) (by decide)
  have zz {m : Usize} : ∀ x ∈ (Std.Array.repeat m 0#u8).val, x.val = 0 := fun x hx => by
    rw [Std.Array.repeat_val] at hx; rw [List.eq_of_mem_replicate hx]; rfl
  let nm : ℕ → ℕ → Fin 64 → Fin 256 := fun _ l _ => if l = 0 then 0 else 1
  have hk' : HoldsKeys { K with M := .full nm } 0 k := ⟨hk.me, hk.key, fun j hj => ⟨(hk.others j hj).1, (hk.others j hj).2.1,
    (hk.others j hj).2.2.1, fun g h0 hg => by
      have y := (hk.others j hj).2.2.2 g h0 hg
      have ne : Stored.setOf k j g ≠ [] := by
        rw [sets j j.isLt g g.isLt, if_neg (by simp only [Fin.ext_iff, ne_eq] at hj h0 hg; simp at hj h0; omega)]; exact un
      dsimp only at y
      split at y
      · exact y
      · exact absurd y ne⟩, fun l => ⟨lacks l l.isLt, by
        have b0 : bytes (Std.Array.repeat 64#usize 0#u8).val = List.ofFn (fun _ : Fin 64 => (0 : Fin 256)) := by decide
        have b1 : bytes (Std.Array.repeat 64#usize 1#u8).val = List.ofFn (fun _ : Fin 64 => (1 : Fin 256)) := by decide
        fin_cases l
        exacts [b0, b1, b1, b1]⟩⟩
  have C := calls W O T R D
  obtain ⟨c, -, ec⟩ := spec_imp_exists (C.2.2.2.1 k (.inr ⟨_, 0, hk', early, pe, pd ▸ er, zz, rfl, rfl, fun j hj =>
    ⟨fun g hg c => (sets j hj g hg).trans (if_pos c), by
      rw [lacks j hj]; interval_cases j
      exacts [iff_of_true zz (.inl rfl), iff_of_false nz (by decide), iff_of_false nz (by decide), iff_of_false nz (by decide)], by
      rw [lacks j hj]; interval_cases j
      exacts [iff_of_true rfl (.inl rfl), iff_of_false named (by decide), iff_of_false named (by decide), iff_of_false named (by decide)]⟩⟩))
  refine ⟨_, nm, k, c.val.deref, rfl, hk', ec, fun l => ?_⟩
  have d := C.2.2.1 c.val.deref
  rw [ec, spec_ok] at d
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, all⟩ := d.2
  have := (all 1 (by omega)).2.2.2.1
  rw [nameAt, if_pos l] at this
  exact named this
theorem pair_ne_zero (T : Streams) (h : ∀ k p x n, T.prf k p x n ≠ 0) (O : Oracles) (rules : ℕ) (a : Rho × Mat) (s : Pair)
    (seed tr : Bytes) (e j : ℕ) : (dealt T O rules a s seed tr).Z.pair e j ≠ List.replicate 32 0 := by
  intro c
  have m : ∀ x ∈ (dealt T O rules a s seed tr).Z.pair e j, x = 0 := by rw [c]; exact fun x hx => List.eq_of_mem_replicate hx
  exact h _ _ _ _ (m _ (List.mem_ofFn.2 ⟨0, rfl⟩))
theorem imported : Imported := by
  intro W O
  obtain ⟨X, T, R, D, nz⟩ := outside.2 O
  obtain ⟨ρ, hρ⟩ := seed_ends
  let A := Code.expand ρ
  let S : Fips204.Secret Fips204.ml65 := ⟨.ofFn ρ, List.replicate 32 0, Fips204.real.h (PK.of (ρ, A) (image A 0)).encode 64,
    Fips204.ofVec (0 : Pair).1, Fips204.ofVec (0 : Pair).2, Fips204.ofVec (low (image A 0))⟩
  have l : (List.ofFn ρ).length = 32 := List.length_ofFn
  have z1 : size (0 : Pair).1 ≤ 4 := by simp [size]
  have z2 : size (0 : Pair).2 ≤ 4 := by simp [size]
  have d : Fips204.skDecode Fips204.ml65 (Fips204.skEncode Fips204.ml65 S) = S :=
    Fips204.skDecode_skEncode (.inr (.inl rfl)) _ ⟨l, List.length_replicate, Fips204.h_length _ _⟩
      (Nunatak.Keygen.Witness.norm_ofVec z1) (Nunatak.Keygen.Witness.norm_ofVec z2) fun i j => by
      simp only [S, Fips204.ofVec, Fin.getElem_fin, Vector.getElem_ofFn, low_form, modpm]
      split <;> omega
  have n : (Fips204.skEncode Fips204.ml65 S).length = 4032 :=
    Fips204.skEncode_length _ l List.length_replicate (Fips204.h_length _ _)
  obtain ⟨sk, e⟩ := Code.exists_slice (Fips204.skEncode Fips204.ml65 S) (by rw [n]; norm_num)
  have c0 {m : ℕ} : centred (modq (0 : Vec m ℤ)) = 0 := by funext i; simp [centred, modq]
  have I := (calls W O T R D).2.2.2.2.2.1 sk (.repeat _ 1#u8)
  dsimp only at I
  rw [e, d] at I
  simp only [S, fix_ofFn, Fips204.Derived.toVec_ofVec, Prod.fst_zero, Prod.snd_zero, c0] at I
  obtain ⟨r, er, h⟩ := spec_imp_exists I
  have hρ' : (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn ρ)).isSome := hρ
  have ln : sk.val.length = 4032 := by rw [← bytes_length, e, n]
  rw [if_pos (by refine ⟨ln, ?_, ?_, ?_, ?_, ?_, fun c => absurd (congrArg List.head? c) (by decide)⟩; exacts [by simpa only using hρ', by simp [size], by simp [size], by simp only [A]; congr 3, by simp only [A]; congr 4])] at h
  obtain ⟨out, v, rfl, -, h⟩ := h
  refine ⟨X, T, R, D, sk, _, out, er, fun p => ?_⟩
  have y := (h p).2
  rw [if_neg] at y
  · obtain ⟨k, a, b, -⟩ := y
    exact ⟨k, _, a, b, rfl⟩
  · rintro ⟨j, -, c⟩
    exact pair_ne_zero T nz _ _ _ _ _ _ _ _ c

end Refine.Stateless.Witness
