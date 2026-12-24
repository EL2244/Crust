import Refine.Seed.Statement.KeyForms
import Refine.Seed.Proof.Batch.Fits
import Refine.Seed.Proof.Batch.Keyed
import Refine.Seed.Proof.Conv
import Refine.Seed.Proof.LockTop.Tables
import Refine.Seed.Proof.KeyPlay
import Seed.Proof.PhaseKeys

/-! # The code's layout of keys, read with the model's maps -/

noncomputable section
namespace Refine.Seed.KeyForms.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Classical Finset varve Refine.Seed.Batch Refine.Seed.Batch.Proof Refine.Seed.Proof
open Refine.Seed.Session.Proof (getD_drop is_iff)
open Refine.Seed.Session (packF)
open _root_.Seed (share)
open _root_.Seed.Keys hiding root
open _root_.Seed.Setup (unsign unpackLow signs HasKey)
open _root_.Seed.Setup.Bt (signs_pos signs_unsign signs_smul app_add app_smul pack_eq packL_low)
open _root_.Seed.Phase (Kinds Game Slot unsign_lin)
open _root_.Seed.Epoch (avg ind avg_congr avg_const avg_prod avg_put)
open LockTop (ntts ekBytes)

/-! ## The inverse transform -/

theorem invNtt_form (g : Fin 256 → F) : invNtt g = fun m =>
    3303 * ∑ i : Fin 128, g ⟨2 * i.val + m.val % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * (m.val / 2)) := by
  delta invNtt; refine (Seal.wrap_eq _).trans ?_; exact funext (_root_.Seed.MlKem.NTTinv_form g)
attribute [eqns invNtt_form] invNtt

theorem brv_lt' : ∀ i < 128, bitRev7 i < 128 := by decide +kernel
theorem brv_brv : ∀ i < 128, bitRev7 (bitRev7 i) = i := by decide +kernel
theorem order17 : orderOf (17 : F) = 256 :=
  orderOf_eq_prime_pow (p := 2) (n := 7) (by decide +kernel) (by decide +kernel)

theorem orth {i k : ℕ} (hi : i < 128) (hk : k < 128) :
    ∑ j : Fin 128, (17 : F) ^ ((255 - 2 * bitRev7 i) * j.val) * 17 ^ ((2 * bitRev7 k + 1) * j.val) =
      if i = k then 128 else 0 := by
  have bi := brv_lt' i hi
  have bk := brv_lt' k hk
  obtain ⟨e, he⟩ : ∃ e, 255 - 2 * bitRev7 i + (2 * bitRev7 k + 1) = 2 * e := ⟨128 - bitRev7 i + bitRev7 k, by omega⟩
  have one : ∀ n, (17 : F) ^ n = 1 ↔ 256 ∣ n := fun n => by rw [← order17, orderOf_dvd_iff_pow_eq_one]
  simp only [← pow_add, ← add_mul, he, pow_mul (17 : F) (2 * e)]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((17 : F) ^ (2 * e)) ^ j)]
  split
  · rename_i c
    rw [(one _).2 ⟨1, by subst c; omega⟩]
    simp
  · rename_i c
    rw [geom_sum_eq fun z => c ?_, ← pow_mul, (one _).2 ⟨e, by ring⟩, sub_self, zero_div]
    obtain ⟨d, hd⟩ := (one _).1 z
    rw [← brv_brv i hi, ← brv_brv k hk, show bitRev7 i = bitRev7 k by omega]

theorem ntt_inv (g : Fin 256 → F) : nttOne (invNtt g) = g := funext fun m => by
  have hm := m.isLt
  have e : ∀ j : Fin 128, invNtt g ⟨2 * j.val + m.val % 2, by omega⟩ =
      3303 * ∑ i : Fin 128, g ⟨2 * i.val + m.val % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * j.val) := fun j => by
    simp only [invNtt, show (2 * j.val + m.val % 2) % 2 = m.val % 2 by omega, show (2 * j.val + m.val % 2) / 2 = j.val by omega]
  simp only [nttOne, e, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp only [← mul_sum, orth (Fin.isLt _) (show m.val / 2 < 128 by omega)]
  rw [sum_eq_single ⟨m.val / 2, by omega⟩ (fun i _ c => by rw [if_neg fun z => c (Fin.ext z), mul_zero]) (by simp), if_pos rfl,
    mul_left_comm, show (3303 : F) * 128 = 1 by decide +kernel, mul_one]
  exact congrArg g (Fin.ext (by dsimp only; omega))
theorem inv_ntt (f : Fin 256 → F) : invNtt (nttOne f) = f := Locks.nttOne_inj (ntt_inv _)

theorem matrix_of [varve_keys.Ext] {H L kem} (hH : CallsAre H) (hk : LockTop.KemIs L kem) : kem.Ex = matrixOf H :=
    funext fun r => funext fun i => funext fun j => by
  let l : List U8 := (LockTop.rhoBytes r).map fun n => ⟨BitVec.ofNat 8 n⟩
  have ll : l.length = 32 := by simp [l, LockTop.rhoBytes]
  let s : Slice U8 := .from l (by rw [ll]; scalar_tac)
  have es : Rust.nats s.val = LockTop.rhoBytes r := by
    rw [Slice.from_val, Rust.nats, List.map_map]
    refine (List.map_congr_left fun n hn => ?_).trans (List.map_id _)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hn
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  let u (k : Fin 4) : Usize := UScalar.ofNatCore k.val (by have := k.isLt; scalar_tac)
  have eu : ∀ k, (u k).val = k.val := fun k => UScalar.ofNatCore_val_eq _
  obtain ⟨e, -, ⟨-, -, a⟩, -, b⟩ := Locks.spec_both (hk.2.2 r s es (u i) (u j) (eu i ▸ i.isLt) (eu j ▸ j.isLt))
    (hH.2.2.2.2.2.2.2 s (u i) (u j))
  have b' : fvs e.val = H.matrix (Rust.nats s.val) (u i).val (u j).val := (is_iff.1 b).2
  rw [matrixOf, ← es, ← eu i, ← eu j, ← b', a i j (eu i).symm (eu j).symm, inv_ntt]
theorem kem_matrix : KemMatrix := fun H hH => ⟨fun _ _ => matrix_of hH, fun kem e => by
  obtain ⟨X, L, -, h⟩ := LockTop.Proof.kem_exists kem
  refine ⟨L, h.1, h.2.1, fun r s es i j _ _ => spec_mono (hH.2.2.2.2.2.2.2 s i j) fun v ⟨a, b⟩ =>
    ⟨a, (is_iff.1 b).1, fun i' j' c d => ?_⟩⟩
  rw [e, matrixOf, ntt_inv, c, d, ← es, show fvs v.val = _ from (is_iff.1 b).2]⟩

/-! ## One rank -/

/-- A pair of vectors as 2,048 values. -/
def flat (x : Fin 2 → Vec) : List F := List.ofFn fun c : Fin 2048 =>
  x ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩ ⟨c.val % 256, by omega⟩
theorem flat_at (x : Fin 2 → Vec) (t : Fin 2) (i : Fin 4) (c : Fin 256) :
    (flat x).getD (256 * (4 * t.val + i.val) + c.val) 0 = x t i c := by
  have := t.isLt; have := i.isLt; have := c.isLt
  refine (Session.Proof.Params.getD_of (Session.Proof.Params.ofFn_at' _ ⟨_, by omega⟩)).trans ?_
  have key : ∀ (t' : Fin 2) (i' : Fin 4) (c' : Fin 256), t'.val = t.val → i'.val = i.val → c'.val = c.val →
      x t' i' c' = x t i c := fun _ _ _ a b c => by rw [Fin.ext a, Fin.ext b, Fin.ext c]
  exact key _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

/-- The squares give a key. -/
def Rooted (Q : Fin 8224 → F) : Prop := HasKey Q ∧ ∀ x, Q x = 0 ∨ HasRoot (Q x)
theorem Rooted.sq {Q : Fin 8224 → F} (h : Rooted Q) : ∃ a : Fin 8224 → F, Q = a * a := by
  have : ∀ x, ∃ b : F, Q x = b * b := fun x => (h.2 x).elim (fun z => ⟨0, by rw [z, mul_zero]⟩) fun ⟨b, _, _, e⟩ => ⟨b, e.symm⟩
  choose a ha using this
  exact ⟨a, funext ha⟩
theorem rooted_sq (a : Fin 8224 → F) : Rooted (a * a) ↔ HasKey (a * a) :=
  and_iff_left fun _ => (eq_or_ne _ _).imp_right VarveKeys.hasRoot_sq

theorem secretWith_signs (a q : List F) : secretWith a q =
    if Rooted (fun x => q.getD x.val 0) then some (flat (signs (fun x => q.getD x.val 0) fun x => a.getD x.val 0)) else none := by
  rw [VarveKeys.secretWith_eq]
  by_cases all : ∀ i < 8224, q.getD i 0 = 0 ∨ HasRoot (q.getD i 0)
  swap
  · rw [if_neg fun w => all w.1, if_neg fun w => all fun i hi => w.2 ⟨i, hi⟩]
  unfold Rooted HasKey signs
  generalize hs : @Finset.filter (Fin 8224) _ (_) Finset.univ = s
  have mem : ∀ u : Fin 8224, u ∈ s ↔ q.getD u.val 0 ≠ 0 := fun u => by rw [← hs, mem_filter_univ]
  have e : s.sort.map Fin.val = VarveKeys.rooted q 8224 := VarveKeys.sort_filter _ s fun u => by
    rw [mem, @decide_eq_true_eq _ (_)]
    exact ⟨fun h => ⟨h, (all _ u.isLt).resolve_left h⟩, fun h => h.1⟩
  have card : (VarveKeys.rooted q 8224).length = s.card := by rw [← e, List.length_map, length_sort]
  by_cases h : 8192 ≤ s.card
  · rw [if_pos ⟨all, card ▸ h⟩, if_pos ⟨h, fun x => all _ x.isLt⟩, dif_pos h]
    refine congrArg some (congrArg List.ofFn (funext fun c => ?_))
    dsimp only
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have ne := (mem _).1 (s.orderEmbOfCardLe_mem h (slot ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩
      ⟨c.val % 256, by omega⟩ k))
    have rt := (all _ (Fin.isLt _)).resolve_left ne
    rw [VarveKeys.emb_filter e h] at rt ⊢
    have place : (slot ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩ ⟨c.val % 256, by omega⟩ k).val =
        4 * c.val + k.val := by simp only [slot]; omega
    rw [place] at rt ⊢
    rw [VarveKeys.term, invRoot, if_pos rt, div_eq_mul_inv, mul_comm]
  · rw [if_neg fun w => h (card ▸ w.2), if_neg fun w => h w.1]

theorem ntts_length (T : Vec) : (ntts T).length = 1024 := List.length_ofFn
theorem block_ntts (T : Vec) (R : List F) (i : Fin 4) : block (ntts T ++ R) i.val = nttOne (T i) := funext fun k => by
  have := i.isLt; have := k.isLt
  rw [block, List.getD_append _ _ _ _ (by rw [ntts_length]; omega)]
  refine (Session.Proof.Params.getD_of (Session.Proof.Params.ofFn_at' _ ⟨_, by omega⟩)).trans ?_
  have key : ∀ (i' : Fin 4) (k' : Fin 256), i'.val = i.val → k'.val = k.val → nttOne (T i') k' = nttOne (T i) k :=
    fun _ _ a b => by rw [Fin.ext a, Fin.ext b]
  exact key _ _ (by dsimp only; omega) (by dsimp only; omega)
theorem flat_length {α : Type} (l : List α) (g : α → List F) (n : ℕ) (h : ∀ a ∈ l, (g a).length = n) :
    (l.flatMap g).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
/-- The piece of the k-th item in a list of pieces of one length. -/
theorem flat_drop {α : Type} (l : List α) (g : α → List F) (n : ℕ) (h : ∀ a, (g a).length = n) {k : ℕ} (hk : k < l.length) :
    ∃ R, (l.flatMap g).drop (n * k) = g l[k] ++ R := by
  refine ⟨(l.drop (k + 1)).flatMap g, ?_⟩
  conv_lhs => rw [← List.take_append_drop k l, List.flatMap_append]
  rw [List.drop_left' (by rw [flat_length _ _ n fun a _ => h a, List.length_take_of_le hk.le]), List.drop_eq_getElem_cons hk,
    List.flatMap_cons]
theorem ntts_eq (T : Vec) : ((List.finRange 4).flatMap fun i => List.ofFn (nttOne (T i))) = ntts T := by
  have len : ((List.finRange 4).flatMap fun i => List.ofFn (nttOne (T i))).length = 1024 :=
    flat_length _ _ 256 fun _ _ => List.length_ofFn
  refine List.ext_getElem (by rw [len, ntts_length]) fun c h1 h2 => ?_
  have hc : c < 1024 := len ▸ h1
  obtain ⟨R, hR⟩ := flat_drop (List.finRange 4) (fun i => List.ofFn (nttOne (T i))) 256 (fun _ => List.length_ofFn)
    (k := c / 256) (by rw [List.length_finRange]; omega)
  have := congrArg (·.getD (c % 256) 0) hR
  rw [getD_drop, Nat.div_add_mod, List.getD_eq_getElem _ _ h1, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; omega),
    List.getElem_finRange, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn] at this
  rw [this]
  exact (List.getElem_ofFn h2).symm

theorem keyPoints_flat (H : Calls) (r : Rho) (x : Fin 2 → Vec) (t : List F) : keyPoints H (LockTop.rhoBytes r) (flat x) t =
    ntts (app (matrixOf H r) (x 0) + x 1) ++ List.ofFn (pack (x 0) - fun g : Fin 205 => t.getD g.val 0) := by
  have e0 : ∀ j : Fin 4, block (flat x) j.val = x 0 j := fun j => funext fun c => by
    simpa only [block, Fin.val_zero, Nat.mul_zero, Nat.zero_add] using flat_at x 0 j c
  have e1 : ∀ i : Fin 4, block (flat x) (4 + i.val) = x 1 i := fun i => funext fun c => by
    simpa only [block, Fin.val_one, Nat.mul_one] using flat_at x 1 i c
  rw [keyPoints, ← ntts_eq, show kvec (flat x) = x 0 from funext e0]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun i _ => congrArg List.ofFn ?_) rfl
  rw [Pi.add_apply, show nttOne (_ + _) = nttOne _ + nttOne _ from Locks.nttL.map_add _ _, ← convolution _ (x 0) i]
  simp only [e0, e1, matrixOf, ntt_inv]

/-! ## The list of keys -/

variable {st : setup.Setup} (H : Calls) (y : Slot (types st) → F) (ω : Fin (keys st * 44) → F)

theorem mem_ranks {r : ℕ} : r ∈ ranks y ↔ r < keys st ∧ Rooted (chunk 8224 (squaresList y) r) := by
  rw [ranks, List.mem_filter, List.mem_range, secretWith_signs, Option.isSome_ite]
  simp only [getD_drop]; rfl
/-- What rank r adds to the list, from the pair x and the tails τ. -/
def piece (r : ℕ) (x : Fin 2 → Vec) (τ : Fin 205 → F) : List F :=
  ntts (app (matrixOf H (rho (chunk 44 (List.ofFn ω) r))) (x 0) + x 1) ++ List.ofFn (pack (x 0) - τ)
theorem piece_length (r x τ) : (piece H ω r x τ).length = 1229 := by rw [piece, List.length_append, ntts_length, List.length_ofFn]
/-- The pair that the values a give at rank r. -/
def pairAt (a : Fin (keys st * 8268) → F) (r : ℕ) : Fin 2 → Vec :=
  signs (chunk 8224 (squaresList y) r) (chunk 8224 (List.ofFn a) r)
theorem keysList_eq (x) : keysList H y ω x =
    (ranks y).flatMap fun r => piece H ω r (pairAt y x.1 r) (chunk 205 (List.ofFn x.2) r) := by
  refine List.flatMap_congr fun r hr => ?_
  have e : secretWith ((List.ofFn x.1).drop (8224 * r)) ((squaresList y).drop (8224 * r)) = some (flat (pairAt y x.1 r)) := by
    rw [secretWith_signs]
    simp only [getD_drop]
    exact if_pos ((mem_ranks y).1 hr).2
  have := keyPoints_flat H (rho (chunk 44 (List.ofFn ω) r)) (pairAt y x.1 r) ((List.ofFn x.2).drop (205 * r))
  simp only [keyPoints, getD_drop] at this
  simp only [e, Option.getD_some]
  exact this
theorem listAt_keysAt (x) : listAt (keysWidth y) ((ranks y).length * 1229) (keysAt H y ω x) = keysList H y ω x := by
  have len : (keysList H y ω x).length = (ranks y).length * 1229 := by
    rw [keysList_eq, flat_length _ _ 1229 fun r _ => piece_length .., Nat.mul_comm]
  refine List.ext_getElem (by rw [len, listAt, List.length_map, List.length_range]) fun i h1 h2 => ?_
  rw [len] at h2
  have w0 : 0 < keysWidth y := Nat.div_pos (by omega) (by omega)
  have lt : i / keysWidth y < st.f.val + 1 := by
    have := Nat.lt_div_mul_add (a := (ranks y).length * 1229 + st.f.val) (b := st.f.val + 1) (by omega)
    rw [Nat.div_lt_iff_lt_mul w0, Nat.mul_comm]
    unfold keysWidth columnsOf
    omega
  simp only [listAt, List.getElem_map, List.getElem_range]
  rw [dif_pos ⟨lt, (Nat.mod_lt _ w0).trans_le (keysWidth_le y)⟩, keysAt, if_pos (Nat.mod_lt _ w0), Nat.div_add_mod',
    List.getD_eq_getElem]
theorem entry_keysAt (x) {r : ℕ} (hr : r ∈ ranks y) :
    ∃ R, entry y (keysAt H y ω x) r = piece H ω r (pairAt y x.1 r) (chunk 205 (List.ofFn x.2) r) ++ R := by
  have lt := List.idxOf_lt_length_of_mem hr
  obtain ⟨R, hR⟩ := flat_drop (ranks y) (fun r => piece H ω r (pairAt y x.1 r) (chunk 205 (List.ofFn x.2) r)) 1229
    (fun _ => piece_length ..) lt
  exact ⟨R, by rw [entry, listAt_keysAt, keysList_eq, hR, List.getElem_idxOf]⟩
theorem entry_sub (a b : Slot (types st) → F) (r i : ℕ) :
    (entry y (a - b) r).getD i 0 = (entry y a r).getD i 0 - (entry y b r).getD i 0 := by
  rw [entry, entry, entry, getD_drop, getD_drop, getD_drop]
  simp only [listAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range ((ranks y).length * 1229))[1229 * (ranks y).idxOf r + i]? with
  | none => exact (sub_zero (0 : F)).symm
  | some k =>
    simp only [Option.map_some, Option.getD_some]
    split
    · rfl
    · exact (sub_zero (0 : F)).symm
theorem lin_eq (x) : linearPart (keysAt H y ω) x = keysAt H y ω x - keysAt H y ω 0 :=
  eq_sub_of_add_eq (affine H st ⟨0, 0⟩ 0 0 y ω x)
theorem lin_add (x) : linearPart (keysAt H y ω) x + keysAt H y ω 0 = keysAt H y ω x := by rw [lin_eq, sub_add_cancel]
theorem keysAt_congr {x x'} (h : ∀ r ∈ ranks y, piece H ω r (pairAt y x.1 r) (chunk 205 (List.ofFn x.2) r) =
    piece H ω r (pairAt y x'.1 r) (chunk 205 (List.ofFn x'.2) r)) : keysAt H y ω x = keysAt H y ω x' := funext fun s => by
  rw [keysAt, keysAt, keysList_eq, keysList_eq, List.flatMap_congr h]

theorem chunk_at {n N : ℕ} (a : Fin N → F) {r : ℕ} (i : Fin n) (h : n * r + i.val < N) :
    chunk n (List.ofFn a) r i = a ⟨_, h⟩ := Session.Proof.Params.getD_of (Session.Proof.Params.ofFn_at' a ⟨_, h⟩)
theorem chunk_lt {n r K : ℕ} (hr : r < K) (i : Fin n) : n * r + i.val < K * n := by have := i.isLt; nlinarith
theorem chunk_lin {n N : ℕ} (c : F) (a b : Fin N → F) (r : ℕ) :
    chunk n (List.ofFn (c • a + b)) r = c • chunk n (List.ofFn a) r + chunk n (List.ofFn b) r := funext fun i => by
  by_cases h : n * r + i.val < N
  · simp only [Pi.add_apply, Pi.smul_apply, chunk_at _ i h]
  · have z : ∀ a : Fin N → F, chunk n (List.ofFn a) r i = 0 := fun a =>
      List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)
    simp only [Pi.add_apply, Pi.smul_apply, z, smul_zero, add_zero]
theorem chunk_zero {n N : ℕ} (r : ℕ) : chunk n (List.ofFn (0 : Fin N → F)) r = 0 := by
  have := chunk_lin (n := n) 1 (0 : Fin N → F) 0 r
  rwa [one_smul, one_smul, add_zero, left_eq_add] at this
theorem app_zero (A : Mat) : app A 0 = 0 := by simpa using app_smul A 0 0
theorem pairAt_zero (r : ℕ) : pairAt y 0 r = 0 := by
  simpa only [pairAt, chunk_zero, zero_smul] using signs_smul (chunk 8224 (squaresList y) r) 0 0

/-! ## Solver and cover -/

theorem placed_digit (z l) : placed y ω z (digit st l) = ω l := by
  rw [placed, if_neg (by simp [digit])]
  simp only [digit, Nat.add_sub_cancel_left]
  exact Session.Proof.Params.getD_of (Session.Proof.Params.ofFn_at' ω l)
theorem pair_placed (z) {r : ℕ} (hr : r ∈ ranks y) : pairAt y (placed y ω z) r = z r := by
  obtain ⟨lt, rt⟩ := (mem_ranks y).1 hr
  have e : chunk 8224 (List.ofFn (placed y ω z)) r = unsign (chunk 8224 (squaresList y) r) (z r) := funext fun i => by
    have k := chunk_lt lt i
    have := i.isLt
    rw [chunk_at _ i (k.trans_le (Nat.mul_le_mul_left _ (by norm_num))), placed, if_pos k]
    simp only [show (8224 * r + i.val) / 8224 = r by omega, if_pos hr]
    rw [show Fin.ofNat 8224 (8224 * r + i.val) = i from Fin.ext (by rw [Fin.val_ofNat]; omega)]
  obtain ⟨a, ha⟩ := rt.sq
  rw [pairAt, e, ha]
  rw [Rooted, ha] at rt
  exact signs_unsign rt.1 _

theorem solved (t) : keysAt H y ω (solve y ω (linearPart (keysAt H y ω) t)) = keysAt H y ω t := by
  refine keysAt_congr H y ω fun r hr => ?_
  obtain ⟨R, h1⟩ := entry_keysAt H y ω t hr
  obtain ⟨R', h0⟩ := entry_keysAt H y ω 0 hr
  rw [lin_eq]
  rw [Prod.fst_zero, Prod.snd_zero, pairAt_zero, chunk_zero, piece, List.append_assoc] at h0
  rw [piece, List.append_assoc] at h1
  generalize hT : app (matrixOf H (rho (chunk 44 (List.ofFn ω) r))) (pairAt y t.1 r 0) + pairAt y t.1 r 1 = T at h1
  have e1 : (fun i : Fin 4 => invNtt (block (entry y (keysAt H y ω t - keysAt H y ω 0) r) i.val)) = T := funext fun i => by
    have : block (entry y (keysAt H y ω t - keysAt H y ω 0) r) i.val =
        block (entry y (keysAt H y ω t) r) i.val - block (entry y (keysAt H y ω 0) r) i.val := funext fun k => entry_sub ..
    rw [this, h1, h0, block_ntts, block_ntts, Pi.zero_apply, Pi.zero_apply, app_zero, add_zero, Pi.zero_apply, ntt_zero,
      sub_zero, inv_ntt]
  have e2 : pack 0 - chunk 205 (List.ofFn (solve y ω (keysAt H y ω t - keysAt H y ω 0)).2) r =
      pack (pairAt y t.1 r 0) - chunk 205 (List.ofFn t.2) r := funext fun g => by
    have := g.isLt
    have at' : ∀ (T : Vec) (p : Fin 205 → F) R, (ntts T ++ (List.ofFn p ++ R)).getD (1024 + g.val) 0 = p g := fun T p R => by
      rw [List.getD_append_right _ _ _ _ (by rw [ntts_length]; omega), ntts_length, Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by rw [List.length_ofFn]; omega)]
      exact Session.Proof.Params.getD_of (Session.Proof.Params.ofFn_at' p g)
    rw [Pi.sub_apply, chunk_at _ g (chunk_lt ((mem_ranks y).1 hr).1 g)]
    simp only [solve, show (205 * r + g.val) / 205 = r by omega, show (205 * r + g.val) % 205 = g.val by omega]
    rw [entry_sub, h1, h0, at', at']
    simp only [Pi.sub_apply, Pi.zero_apply]
    ring
  have e3 : pairAt y (solve y ω (keysAt H y ω t - keysAt H y ω 0)).1 r = ![0, T] := by
    rw [← e1, solve, pair_placed y ω _ hr]
  rw [piece, piece, e3, hT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, app_zero, zero_add, e2]

theorem low_lin (c : F) (a b : Fin 205 → F) : unpackLow (c • a + b) = c • unpackLow a + unpackLow b := by
  funext i j; simp only [unpackLow, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp
theorem coverAt_lin (c : F) (a b) : coverAt H y ω (c • a + b) = c • coverAt H y ω a + coverAt H y ω b := funext fun v => by
  have e : ∀ (M : Mat) (p q : Vec), ![c • p + q, - app M (c • p + q)] = c • ![p, - app M p] + ![q, - app M q] :=
    fun M p q => by
      funext t
      fin_cases t <;> simp [app_add, app_smul, add_comm]
  have z : ∀ i, (List.ofFn (0 : Fin (keys st * 44) → F)).getD i 0 = 0 := fun i => by
    simpa only [chunk, one_mul, Fin.val_zero, add_zero, Pi.zero_apply] using congrFun (chunk_zero (n := 1) (N := keys st * 44) i) 0
  simp only [coverAt, placed, Pi.add_apply, Pi.smul_apply, chunk_lin, low_lin, e, unsign_lin, z]
  split_ifs <;> simp
theorem cover_eq (t) : cover H y ω t = coverAt H y ω t := by
  have z : coverAt H y ω 0 = 0 := by
    have := coverAt_lin H y ω 1 0 0
    rwa [one_smul, one_smul, add_zero, left_eq_add] at this
  let L : (Fin (keys st * 205) → F) →ₗ[F] (Fin (keys st * 8268) → F) :=
    ⟨⟨coverAt H y ω, fun a b => by simpa only [one_smul] using coverAt_lin H y ω 1 a b⟩,
      fun c a => by simpa only [add_zero, z, RingHom.id_apply] using coverAt_lin H y ω c a 0⟩
  have : cover H y ω = L := (Pi.basisFun F _).ext fun g => by rw [cover, Module.Basis.constr_basis, Pi.basisFun_apply]; rfl
  rw [this]; rfl
theorem covered (t) : keysAt H y ω (coverAt H y ω t, t) = keysAt H y ω 0 := by
  refine keysAt_congr H y ω fun r hr => ?_
  rw [Prod.fst_zero, Prod.snd_zero, pairAt_zero, chunk_zero, coverAt, pair_placed y 0 _ hr, piece, piece]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, app_zero, add_neg_cancel, add_zero, sub_zero]
  rw [pack_eq, packL_low, add_sub_cancel_left]

variable {H} {A : Kinds} {K Root C : Type} {w : On st A K Root} (h : Coded H w)
include h
theorem solves : Solves w := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := h
  refine ⟨fun y t => ⟨fun l => ?_, ?_⟩, fun y ω t => ⟨fun l => ?_, ?_⟩⟩
  · rw [h5, h2, solve]; dsimp only; rw [placed_digit]
  · rw [h5, h3, lin_eq H y _ (solve ..), solved, lin_eq]
  · rw [h6, h2, cover_eq, coverAt, placed_digit]; rfl
  · rw [h6, h3, cover_eq, lin_eq, covered, sub_self]
omit h in
theorem slot_of {i : ℕ} (hi : i < keys st * 8224) : ∃ s : Slot (types st), s.1.val = i / width st ∧ s.2.val = i % width st ∧
    square st s = some ⟨i, hi.trans_le (Nat.mul_le_mul_left _ (by norm_num))⟩ := by
  have w0 : 0 < width st := Nat.div_pos (by omega) (by omega)
  have lt : i / width st < st.f.val + 1 := by
    have := Nat.lt_div_mul_add (a := keys st * 8224 + st.f.val) (b := st.f.val + 1) (by omega)
    rw [Nat.div_lt_iff_lt_mul w0, Nat.mul_comm]
    unfold width columnsOf
    omega
  have e : i / width st * width st + i % width st = i := Nat.div_add_mod' ..
  refine ⟨(⟨_, lt⟩, ⟨_, Nat.mod_lt _ w0⟩), rfl, rfl, ?_⟩
  rw [square, dif_pos (by simpa only [e] using hi)]
  simp only [e]
theorem squares_chunk (a) {r : ℕ} (hr : r < keys st) :
    chunk 8224 (squaresList (w.squaresOf a)) r = chunk 8224 (List.ofFn a) r * chunk 8224 (List.ofFn a) r := funext fun i => by
  have hi := chunk_lt hr i
  obtain ⟨s, s1, s2, s3⟩ := slot_of hi
  rw [Pi.mul_apply, chunk_at a i (hi.trans_le (Nat.mul_le_mul_left _ (by norm_num))), chunk, squaresList, listAt,
    List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range,
    dif_pos ⟨s1 ▸ s.1.isLt, s2 ▸ s.2.isLt⟩]
  refine (congrArg (w.squaresOf a) (Prod.ext (Fin.ext s1.symm) (Fin.ext s2.symm) : _ = s)).trans ?_
  rw [Game.squaresOf, h.1, s3, Option.map_some, Option.getD_some, sq]

theorem gives {m : _root_.Seed.Timelock.Kem C} (hm : m.Ex = matrixOf H) : KeyForms.Gives w m := fun a τ r hr => by
  have sq := squares_chunk h a hr
  have mem := mem_ranks (w.squaresOf a) (r := r)
  rw [sq, rooted_sq, and_iff_right hr] at mem
  simp only [openedKey]
  rw [h.2.2.1, h.2.2.2.1, lin_add, Batch.keyAt]
  generalize (fun l => a (w.base.digit l)) = ω
  by_cases c : HasKey (chunk 8224 (List.ofFn a) r * chunk 8224 (List.ofFn a) r)
  · obtain ⟨R, hR⟩ := entry_keysAt H (w.squaresOf a) ω (a, τ) (mem.2 c)
    have ix : (ranks (w.squaresOf a)).idxOf? r = some ((ranks (w.squaresOf a)).idxOf r) := by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 (mem.2 c))
      rw [List.idxOf_eq_getD_idxOf?, hk, Option.getD_some]
    have e : secret (chunk 8224 (List.ofFn a) r) = some (pairAt (w.squaresOf a) a r) := by
      rw [secret_pos c, pairAt, sq, signs_pos c]; rfl
    rw [entry, piece, List.append_assoc] at hR
    rw [ix, e, Option.map_some, Option.map_some]
    dsimp only
    rw [hR, List.take_left' (ntts_length _), List.drop_left' (ntts_length _), List.take_left' List.length_ofFn, published,
      _root_.Seed.Timelock.Kem.keyOf, hm, LockTop.Proof.ekBytes_form]
    rfl
  · rw [secret_neg c, List.idxOf?_eq_none_iff.2 fun z => c (mem.1 z)]; rfl

/-! ## Fresh signs and digits -/

omit h
variable (st) in
def ix (p : Fin (keys st) × Fin 8224) : Fin (keys st * 8268) :=
  ⟨8224 * p.1.val + p.2.val, (chunk_lt p.1.isLt p.2).trans_le (Nat.mul_le_mul_left _ (by norm_num))⟩
theorem ix_inj : (ix st).Injective := fun p q e => by
  have := congrArg Fin.val e
  have := p.2.isLt; have := q.2.isLt
  simp only [ix] at *
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem digit_inj : (digit st).Injective := fun p q e => Fin.ext (by have := congrArg Fin.val e; simp only [digit] at this; omega)
theorem chunk_ix (a : Fin (keys st * 8268) → F) (r : Fin (keys st)) : chunk 8224 (List.ofFn a) r = fun x => a (ix st (r, x)) :=
  funext fun x => chunk_at a x _
variable (a : Fin (keys st * 8268) → F)
def signed (ε : Fin (keys st * 8268) → Bool) (r : Fin (keys st)) (x : Fin 8224) : F :=
  if ε (ix st (r, x)) then - a (ix st (r, x)) else a (ix st (r, x))
theorem signed_sq (ε r) : signed a ε r * signed a ε r = chunk 8224 (List.ofFn a) r * chunk 8224 (List.ofFn a) r :=
  funext fun x => by
    simp only [signed, chunk_ix, Pi.mul_apply]
    split_ifs <;> ring
/-- The flips that give the values n, where a is not 0. -/
def flipTo (ε : Fin (keys st * 8268) → Bool) (n : Fin (keys st) → Fin 8224 → F) : Fin (keys st * 8268) → Bool :=
  Function.extend (ix st) (fun p => if a (ix st p) = 0 then ε (ix st p) else decide (n p.1 p.2 ≠ a (ix st p))) ε
theorem signed_flipTo {ε n} {r : Fin (keys st)} (hn : n r * n r = chunk 8224 (List.ofFn a) r * chunk 8224 (List.ofFn a) r) :
    signed a (flipTo a ε n) r = n r := funext fun x => by
  have e : n r x = a (ix st (r, x)) ∨ n r x = - a (ix st (r, x)) :=
    mul_self_eq_mul_self_iff.1 (by simpa only [chunk_ix, Pi.mul_apply] using congrFun hn x)
  simp only [signed, flipTo, ix_inj.extend_apply]
  by_cases h0 : a (ix st (r, x)) = 0
  · simp only [h0, neg_zero, or_self, ite_self] at e ⊢
    exact e.symm
  · by_cases c : n r x = a (ix st (r, x))
    · simp [h0, c]
    · simp [h0, c, ← e.resolve_left c]
theorem flipTo_back (ε n) : flipTo a (flipTo a ε n) (signed a ε) = ε := funext fun v => by
  by_cases k : ∃ p, ix st p = v
  · obtain ⟨⟨r, x⟩, rfl⟩ := k
    simp only [flipTo, ix_inj.extend_apply, signed]
    by_cases h0 : a (ix st (r, x)) = 0
    · simp [h0]
    · cases c : ε (ix st (r, x)) <;> simp [h0, ne_neg h0]
  · simp only [flipTo, Function.extend_apply' _ _ _ k]
attribute [local irreducible] resign
/-- The signs trade places with the bits, and the fresh digits with the uniform ones. -/
def trade (z : w.Draws × (Fin (keys st) → Fin 8192 → Bool) × (Fin (keys st * 44) → F)) :
    w.Draws × (Fin (keys st) → Fin 8192 → Bool) × (Fin (keys st * 44) → F) :=
  ({ z.1 with
      flip := flipTo a z.1.flip fun r => (resign (signed a z.1.flip r, z.2.1 r)).1
      fresh := Function.extend (digit st) z.2.2 z.1.fresh },
    fun r => (resign (signed a z.1.flip r, z.2.1 r)).2, fun l => z.1.fresh (digit st l))
theorem signed_trade (z : w.Draws × _) (r) : signed a (trade a z).1.flip r = (resign (signed a z.1.flip r, z.2.1 r)).1 :=
  signed_flipTo a (n := fun r => (resign (signed a z.1.flip r, z.2.1 r)).1)
    ((resign_sq (signed a z.1.flip r, z.2.1 r)).trans (signed_sq a _ r))
theorem trade_trade (z : w.Draws × _) : trade a (trade a z) = z := by
  have e : ∀ r, resign (signed a (trade a z).1.flip r, (trade a z).2.1 r) = (signed a z.1.flip r, z.2.1 r) :=
    fun r => by rw [signed_trade]; exact resign_resign (signed a z.1.flip r, z.2.1 r)
  refine Prod.ext ?_ (Prod.ext (funext fun r => congrArg Prod.snd (e r)) (funext fun l => digit_inj.extend_apply _ _ l))
  have e1 : (trade a (trade a z)).1.flip = z.1.flip := by
    rw [trade, funext fun r => congrArg Prod.fst (e r)]
    exact flipTo_back a z.1.flip fun r => (resign (signed a z.1.flip r, z.2.1 r)).1
  have e2 : (trade a (trade a z)).1.fresh = z.1.fresh := funext fun v => by
    by_cases k : ∃ l, digit st l = v
    · obtain ⟨l, rfl⟩ := k; exact digit_inj.extend_apply _ _ l
    · exact (Function.extend_apply' _ _ _ k).trans (Function.extend_apply' _ _ _ k)
  exact (congrArg₂ (fun g k => ({ z.1 with flip := g, fresh := k } : w.Draws)) e1 e2 : _)

include h
variable [Fintype K]
omit [Fintype K] in
theorem target_chunk {a} (z : w.Draws) (r : Fin (keys st)) :
    chunk 8224 (List.ofFn (Game.target (w := w) z a)) r = signed a z.flip r := by
  rw [chunk_ix]
  funext x
  obtain ⟨s, -, -, hs⟩ := slot_of (chunk_lt r.isLt x)
  exact if_pos ⟨s, by rw [h.1]; exact hs⟩
theorem fresh : FreshKeys w := fun a D => by
  have e' : ∀ (z : w.Draws) l, Game.target (w := w) z a (w.base.digit l) = z.fresh (digit st l) := fun z l => by
    rw [h.2.1]
    refine if_neg fun ⟨s, hs⟩ => ?_
    rw [h.1] at hs
    exact absurd (square_some hs).2 (by simp [digit])
  unfold secrets
  simp only [target_chunk h, e']
  rw [← share_fst (Ω' := (Fin (keys st) → Fin 8192 → Bool) × (Fin (keys st * 44) → F)), ← share_invol (trade a) (trade_trade a),
    ← share_fst (Ω := (Fin (keys st) → Fin 8192 → Bool) × (Fin (keys st * 44) → F)) (Ω' := w.Draws),
    ← share_equiv (Equiv.prodComm w.Draws _)]
  refine congrArg share (funext fun z => congrArg₂ D (funext fun r => ?_) (funext fun l => digit_inj.extend_apply _ _ l))
  rw [signed_trade, secret_resign]
  by_cases c : HasKey (chunk 8224 (List.ofFn a) r * chunk 8224 (List.ofFn a) r)
  · rw [secret_pos c, secret_pos (a := signed a z.1.flip r) (by rw [signed_sq]; exact c)]; rfl
  · rw [secret_neg c, secret_neg (a := signed a z.1.flip r) (by rw [signed_sq]; exact c)]; rfl

omit h in
theorem share_avg {T : Type} [Fintype T] (E : T → Prop) : share E = (avg T fun t => ind (E t)).toReal := by
  simp only [share, avg, ind, sum_boole, ENNReal.toReal_div, ENNReal.toReal_natCast]
omit h in
theorem avg_top {T : Type} [Fintype T] [Nonempty T] (E : T → Prop) : (avg T fun t => ind (E t)) ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun t _ => by unfold ind; split <;> simp) (by simp)

theorem key_law {m : _root_.Seed.Timelock.Kem C} (hm : m.Ex = matrixOf H) : KeyLaw w m := fun α 𝒜 τ D => by
  let P (y) (s : Fin (keys st) → Option (Fin 2 → Vec)) (ω) := D y s ω fun r => (s r).map (published ω m τ r)
  let Q (b : Bits st) (t) := P (w.squaresOf t) (fun r => (secrets t r).map fun _ => cbd (b.1 r)) b.2
  have pay : ∀ (E : _ → Prop) (σ : w.State), ind (∃ t ∈ σ.secret.join, E t) = Play.pay (fun t => ind (E t)) σ := fun E σ => by
    unfold Play.pay
    cases σ.secret.join <;> simp [ind]
  have same : ∀ (z : w.Draws) a b, Q b (Game.target (w := w) z a) = Q b a := fun z a b => by
    refine congrArg₂ (P · · b.2) (Play.target_squares z a) (funext fun r => ?_)
    have q := signed_sq a z.flip r
    rw [secrets, secrets, target_chunk h]
    by_cases c : HasKey (chunk 8224 (List.ofFn a) r * chunk 8224 (List.ofFn a) r)
    · rw [secret_pos c, secret_pos (a := signed a z.flip r) (by rw [q]; exact c)]; rfl
    · rw [secret_neg c, secret_neg (a := signed a z.flip r) (by rw [q]; exact c)]
  have l := Play.chance_last (Play.host (w := w)) w.init 𝒜 fun _ σ =>
    ∃ t ∈ σ.secret.join, P (w.squaresOf t) (secrets t) fun l => t (w.base.digit l)
  have r := Play.chance_last (fun y : w.Draws × Bits st => Play.host y.1) w.init 𝒜 fun y σ => ∃ t ∈ σ.secret.join, Q y.2 t
  simp only [gives h hm _ τ _ (Fin.isLt _)]
  refine l.trans (Eq.trans (congrArg ENNReal.toReal ?_) (r.symm.trans ?_))
  · simp only [pay]
    rw [avg_prod, Play.same_pay (ψ := fun t => avg (Bits st) fun b => ind (Q b t)) fun e a => ?_]
    · refine avg_congr fun z => ?_
      dsimp only
      rw [Play.avg_last]
      refine congrArg (Play.last _ · _ _) (funext fun σ => ?_)
      unfold Play.pay
      cases σ.secret.join
      · exact (avg_const 0).symm
      · rfl
    · let g (z : w.Draws) := ind (P (w.squaresOf a) (secrets (Game.target (w := w) z a)) fun l => Game.target (w := w) z a (w.base.digit l))
      have law : avg w.Draws g = avg (Bits st) fun b => ind (Q b a) := by
        have := fresh h a (P (w.squaresOf a))
        rwa [share_avg, share_avg, ENNReal.toReal_eq_toReal_iff' (avg_top _) (avg_top _)] at this
      have flat : ∀ (z : w.Draws) fl fr, g (Game.redraw z fl fr) = g (Game.redraw e fl fr) := fun z fl fr => by
        unfold g
        rw [show Game.target (w := w) (Game.redraw z fl fr) a = Game.target (w := w) (Game.redraw e fl fr) a from rfl]
      rw [← avg_put (fun z : w.Draws => (z.flip, z.fresh)) (fun z c => Game.redraw z c.1 c.2) (fun _ _ => rfl) fun _ _ => rfl]
        at law
      simp only [flat, avg_const] at law
      simp only [same, avg_const, Play.target_squares]
      simp only [g] at law
      convert law using 2
  · simp only [Q, P, Option.map_map]; rfl

omit h in
theorem claim : Claim := ⟨⟨ntt_inv, inv_ntt, fun H _ => cover_eq H⟩, kem_matrix,
  fun _ _ _ _ _ _ _ h => ⟨solves h, fresh h, fun _ _ hm => ⟨gives h hm, key_law h hm⟩⟩⟩

end Refine.Seed.KeyForms.Proof
