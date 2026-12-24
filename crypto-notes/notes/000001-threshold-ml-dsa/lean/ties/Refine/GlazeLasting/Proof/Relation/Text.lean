import Refine.GlazeLasting.Proof.Relation.Fields
/-! # The parts of the text of the witness, and their words -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval many sample)
open glaze_proof.field (Fp)
open Rust.Scalar
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

section
variable (b : Block) (s : Input) (x : Leaf) (r : ℤ)
def firstT : ℕ := (x.j.1 + s.shifts.1) % 32
def shellT : ℕ := if firstT s x = 31 then 31 + (x.j.2 + s.shifts.2) % 32 else firstT s x
def kcT : List ℤ := (Mldsa.intProduct (adjoined b.kappa) s.c).toList
def roomT : ℤ := s.row.b ^ 2 - Glaze.sq (kcT b s)
def fT : List ℤ := (List.range 257).map fun t => ∑ i ∈ range 257, s.rotation[257 * t + i]! * x.a[i]!
def innerT : ℤ := ∑ t ∈ range 256, (kcT b s)[t]! * (fT s x)[t]! + (roomT b s).sqrt * (fT s x)[256]!
def n1T : ℤ := roundedUp (innerT b s x) 20
def slackT : ℤ := (s.score - x.e - (s.row.C - r * (s.row.m0 * n1T b s x + s.row.m1 * r) : ℤ)).valMinAbs
def valsT : List ℤ := [4101 ^ 2 - Glaze.sq x.a, 0, r - low[shellT s x]!, high[shellT s x]! - r, roomT b s - (roomT b s).sqrt ^ 2,
  2 * (roomT b s).sqrt - (roomT b s - (roomT b s).sqrt ^ 2), n1T b s x + s.row.N1, innerT b s x - 2 ^ 20 * n1T b s x + 2 ^ 19, slackT b s x r + s.row.slack]
def partT (m : ℕ) : List ℕ × ℤ := if m = 1 then ((List.range 63).map fun i => if i = shellT s x then 1 else 0, 0)
  else split (reachOf s.row.N1 s.row.slack m) (GlazeJoined.Prover.sizeOf m) (valsT b s x r)[m]!
def phiT (j : ℕ) : F := (eval (residues s.c.toList) (zeta j) * eval (residues ((fT s x).take 256)) (zeta j)⁻¹ +
  eval (residues s.c.toList) (zeta j)⁻¹ * eval (residues ((fT s x).take 256)) (zeta j)) / 256
def laterT : List F := (List.range 128).map (phiT s x) ++ residues [(roomT b s).sqrt, r, (fT s x)[256]!, n1T b s x, if firstT s x = 31 then 1 else 0]
def Base : Prop := x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧ InRange b.kappa
def Links : Prop := ∀ j : Fin 4, x.mu j + s.lambda j * x.e = s.link j
def Fits : Prop := Base b x r ∧ (∀ m < 9, m ≠ 1 → (partT b s x r m).2 = 0) ∧ Links s x
def valuesT : ℕ → F := placed <| leafEntries.zip x.entries ++ laterEntries.zip (laterT b s x r) ++
  (List.range' 595 215).zip ((((List.range 9).map (partT b s x r)).flatMap (·.1)).map Nat.cast)
theorem witness_eq : witness b s x r = if Fits b s x r then some (valuesT b s x r) else none := by
  unfold witness
  refine if_congr (Iff.trans (b := x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧
    InRange b.kappa ∧ (∀ p ∈ (List.range 9).map (partT b s x r), p.2 = 0) ∧ Links s x) Iff.rfl ?_) rfl rfl
  simp only [Fits, Base, and_assoc, List.forall_mem_map, List.mem_range]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' ?_))))))
  refine ⟨fun h m hm _ => h m hm, fun h m hm => ?_⟩
  by_cases c : m = 1
  · rw [c]; rfl
  · exact h m hm c
end

theorem part_length (b s x r) {m : ℕ} : (partT b s x r m).1.length = GlazeJoined.Prover.sizeOf m := by
  unfold partT; split
  · subst_vars; simp [GlazeJoined.Prover.sizeOf]
  · exact (split_length ..).1
theorem leaf_mem (p : ℕ) : p ∈ leafEntries ↔ 338 ≤ p ∧ p < 595 ∨ p = 262 ∨ p = 130 ∨ 263 ≤ p ∧ p < 268 := by
  simp only [leafEntries, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]; omega
theorem later_mem (p : ℕ) : p ∈ laterEntries ↔ 131 ≤ p ∧ p < 259 ∨ p = 128 ∨ p = 129 ∨ p = 259 ∨ p = 260 ∨ p = 261 := by
  simp only [laterEntries, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
theorem later_nodup : laterEntries.Nodup := by decide +kernel
theorem later_get : (∀ i < 128, laterEntries[i]! = 131 + i) ∧ laterEntries[128]! = 128 ∧ laterEntries[129]! = 129 ∧ laterEntries[130]! = 259 ∧
    laterEntries[131]! = 260 ∧ laterEntries[132]! = 261 := by decide +kernel
theorem leaf_get : ∀ i < 5, leafEntries[259 + i]! = 263 + i := by decide +kernel
theorem split_reach (R n : ℕ) (x : ℤ) : x ≤ (split R n x).2 + ∑ i ∈ range n, (weight R i : ℤ) := by
  induction n with
  | zero => simp [split]
  | succ n ih => rw [split_succ, sum_range_succ]; split <;> dsimp only <;> omega
/-- A kappa in its range has entries under 2^15 in size. -/
theorem range_small {κ : List ℤ} (h : InRange κ) (l : κ.length = 128) : ∀ v ∈ κ, -2 ^ 15 ≤ v ∧ v < 2 ^ 15 := by
  intro v m
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem m
  have z := h _ (List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩)
  dsimp only at z
  have a := (split_length ..).2.1 z
  have b := split_reach (2 * (reach t).2.2) (reach t).2.1 (κ[t]! + (reach t).2.2)
  have c : ∑ i ∈ range (reach t).2.1, (weight (2 * (reach t).2.2) i : ℤ) = 2 * (reach t).2.2 ∧ (reach t).2.2 ≤ 29524 := by
    unfold reach; split <;> dsimp only <;> decide +kernel
  rw [z, c.1, getElem!_pos κ t ht] at b
  rw [getElem!_pos κ t ht] at a
  omega
section
variable (b : Block) (s : Input) (x : Leaf) (r : ℤ)
theorem values_leaf (p : ℕ) (h : p ∈ leafEntries) : valuesT b s x r p = placed (leafEntries.zip x.entries) p := by
  have := (leaf_mem p).1 h
  rw [valuesT, placed_append, fold_other _ _ _ fun m => by have := List.mem_range'_1.1 (zip_fst _ _ _ m); omega, placed_append,
    fold_other _ _ _ fun m => by have := (later_mem p).1 (zip_fst _ _ _ m); omega]
theorem values_later (i : ℕ) (h : i < 133) : valuesT b s x r laterEntries[i]! = (laterT b s x r).getD i 0 := by
  have := (later_mem _).1 (List.getElem_mem (show i < laterEntries.length by rwa [later_len]))
  rw [← getElem!_pos] at this
  rw [valuesT, placed_append, fold_other _ _ _ fun m => by have := List.mem_range'_1.1 (zip_fst _ _ _ m); omega, placed_append,
    fold_zip _ _ _ later_nodup (by simp [later_len, laterT, residues]) _ (by rwa [later_len])]
theorem values_bit (m : ℕ) (hm : m < 9) (i : ℕ) (hi : i < GlazeJoined.Prover.sizeOf m) : valuesT b s x r (595 + firstOf m + i) = (partT b s x r m).1[i]! := by
  have s1 := first_succ m hm
  obtain ⟨a, g⟩ := flat_get (fun m => (partT b s x r m).1) (fun _ => part_length ..) 9 le_rfl
  have a : ((List.range 9).flatMap fun m => (partT b s x r m).1).length = 215 := a
  have := fold_zip (List.range' 595 215) (((List.range 9).flatMap fun m => (partT b s x r m).1).map Nat.cast)
    (placed (leafEntries.zip x.entries ++ laterEntries.zip (laterT b s x r))) List.nodup_range' (by rw [List.length_map, a, List.length_range'])
    (firstOf m + i) (by rw [List.length_range']; omega)
  rw [getElem!_pos _ _ (by rw [List.length_range']; omega), List.getElem_range', one_mul, ← add_assoc,
    List.getD_eq_getElem _ _ (by rw [List.length_map, a]; omega), List.getElem_map, ← getElem!_pos, g m hm i hi] at this
  rw [valuesT, placed_append, List.flatMap_map]
  exact this
end

attribute [local irreducible] shellT kcT fT
theorem fT_le (s : Input) (x : Leaf) (B : ℤ) (hs : ∀ t : ℕ, |s.rotation[t]!| ≤ 2 ^ 15) (ha : ∀ t : ℕ, |x.a[t]!| ≤ B) (t : ℕ) :
    |(fT s x)[t]!| ≤ 257 * (2 ^ 15 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0)
  unfold fT
  by_cases c : t < 257
  · rw [getElem!_pos _ t (by simpa using c), List.getElem_map]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 15 * B) fun i _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_mul (hs _) (ha _) (abs_nonneg _) (by norm_num)
  · rw [getElem!_neg _ t (by simpa using c)]; simp; positivity
theorem values_agree {b : Block} {s : Input} {x : Leaf} (hf : s.Formed) (norm lo hi room inner pad f6 n1 slack radius N S c19 nn sh : I64)
    (hN : N.val = s.row.N1 ∧ S.val = s.row.slack) (hc : c19.val = 2 ^ 19 ∧ nn.val = 4101 ^ 2) (base : Base b x radius.val) (la : x.a.length = 257)
    (hn : norm.val = Glaze.sq x.a) (hl : lo.val = low[shellT s x]! ∧ hi.val = high[shellT s x]! ∧ Low32 lo hi) (hr : room.val = roomT b s)
    (hk : Glaze.sq (kcT b s) ≤ 2 ^ 58) (hp : pad.val = room.val.sqrt) (h6 : f6.val = (fT s x)[256]!)
    (hi' : Glaze.sq (kcT b s) ≤ s.row.b ^ 2 → Glaze.sq x.a ≤ 4101 ^ 2 →
      inner.val = ∑ t ∈ range 256, (kcT b s)[t]! * (fT s x)[t]! ∧ |inner.val| ≤ 2 ^ 60 ∧ |f6.val| ≤ 2 ^ 36)
    (h1 : n1.val = (core.num.I64.wrapping_add (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) c19).val >>> (20 : ℕ))
    (hs : slack.val = (s.score - x.e - (s.row.C - radius.val * (s.row.m0 * n1.val + s.row.m1 * radius.val) : ℤ)).valMinAbs)
    (hh : sh.val = (n1.val <<< (20 : ℕ)).bmod I64.size) :
    let y := core.num.I64.wrapping_sub room (core.num.I64.wrapping_mul pad pad)
    let v := ints [core.num.I64.wrapping_sub nn norm, 0#i64, core.num.I64.wrapping_sub radius lo, core.num.I64.wrapping_sub hi radius, y,
      core.num.I64.wrapping_sub (core.num.I64.wrapping_add pad pad) y, core.num.I64.wrapping_add n1 N,
      core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) sh) c19,
      core.num.I64.wrapping_add slack S]
    v[0]! = (valsT b s x radius.val)[0]! ∧ v[4]! = (valsT b s x radius.val)[4]! ∧ (0 ≤ v[0]! → 0 ≤ v[4]! →
      v = valsT b s x radius.val ∧ (∀ m < 9, |v[m]!| < 2 ^ 62) ∧ n1.val = n1T b s x ∧ Glaze.sq x.a ≤ 4101 ^ 2) := by
  intro y v
  obtain ⟨-, -, r0, r1, ra, -⟩ := base
  obtain ⟨-, -, -, -, -, -, -, b0, b1, -, s0, s1, n0, n2, -⟩ := hf
  have sa := sq_le x.a (2 ^ 13) fun v m => by have := ra v m; rw [abs_le]; omega
  rw [la] at sa
  have sk := (sq_le (kcT b s) _ fun v m => List.single_le_sum (l := (kcT b s).map (|·|)) (by simp) _ (List.mem_map_of_mem m)).1
  have bb : 0 ≤ s.row.b ^ 2 ∧ s.row.b ^ 2 ≤ 45200 ^ 2 := ⟨sq_nonneg _, by nlinarith⟩
  have rm : room.val = s.row.b ^ 2 - Glaze.sq (kcT b s) := hr
  obtain ⟨q0, q1, q2⟩ := sqrt_facts room.val
  rw [← hp] at q0 q1 q2
  have pp : pad.val ≤ 45200 ∧ pad.val * pad.val ≤ 45200 ^ 2 := by
    rcases lt_or_ge room.val 0 with c | c
    · rw [q2 c]; norm_num
    · have := (q1 c).1; exact ⟨by nlinarith, by nlinarith⟩
  have p0 := mul_self_nonneg pad.val
  have m1 := mul64 pad pad (by rw [abs_lt]; omega)
  have vy : y.val = room.val - pad.val * pad.val := by rw [← m1]; exact sub64 _ _ (by rw [m1, abs_lt]; omega)
  have v0 := sub64 nn norm (by rw [abs_lt]; omega)
  have e0 : v[0]! = (core.num.I64.wrapping_sub nn norm).val := rfl
  have e4 : v[4]! = y.val := rfl
  refine ⟨by rw [e0, v0, hc.2, hn]; rfl, by rw [e4, vy, hp, hr, ← pow_two]; rfl, fun g0 g4 => ?_⟩
  obtain ⟨i1, i2, i3⟩ := hi' (by omega) (by omega)
  obtain ⟨l1, l2, l3, l4⟩ := hl
  have m2 := abs_le.1 (show |pad.val * f6.val| ≤ 2 ^ 52 by
    rw [abs_mul]; exact (mul_le_mul (b := 2 ^ 16) (by rw [abs_le]; omega) i3 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have i2 := abs_le.1 i2
  have m3 := mul64 pad f6 (by rw [abs_lt]; omega)
  have a1 := add64 inner (core.num.I64.wrapping_mul pad f6) (by rw [m3, abs_lt]; omega)
  have vi : (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)).val = innerT b s x := by rw [a1, m3, i1, h6, hp, hr]; rfl
  rw [add64 (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) c19 (by rw [abs_lt]; omega), shr_eq, hc.1] at h1
  have vn : n1.val = n1T b s x := by rw [h1, vi]; rfl
  rw [shl64 _ _ (by rw [abs_lt]; omega)] at hh
  have bs : |slack.val| < 2 ^ 44 := by
    rw [hs, ← Int.natCast_natAbs]; exact_mod_cast (ZMod.natAbs_valMinAbs_le _).trans_lt (by decide)
  have bs := abs_lt.1 bs
  have v2 := sub64 radius lo (by rw [abs_lt]; omega)
  have v3 := sub64 hi radius (by rw [abs_lt]; omega)
  have a5 := add64 pad pad (by rw [abs_lt]; omega)
  have v5 := sub64 (core.num.I64.wrapping_add pad pad) y (by rw [abs_lt]; omega)
  have v6 := add64 n1 N (by rw [abs_lt]; omega)
  have a7 := sub64 (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) sh (by rw [abs_lt]; omega)
  have v7 := add64 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) sh) c19 (by rw [abs_lt]; omega)
  have v8 := add64 slack S (by rw [abs_lt]; omega)
  refine ⟨?_, fun m hm => ?_, vn, by omega⟩
  · simp only [v, ints, List.map_cons, List.map_nil, valsT, v0, v2, v3, v5, v6, v7, v8, a5, a7, vy, hh, hc.1, hc.2, hn, l1, l2, ← hr, ← hp, ← vn,
      ← vi, hN.1, hN.2, slackT, ← hs, pow_two pad.val, two_mul pad.val, mul_comm n1.val (2 ^ 20)]
    rfl
  · rw [abs_lt]
    interval_cases m <;> simp only [v, ints, List.map_cons, List.getElem!_cons_succ, List.getElem!_cons_zero] <;> first | omega | decide

attribute [local irreducible] partT valsT valuesT Has leafEntries laterEntries phiT
/-- The words w hold W at the places that a proof reads. -/
def Agrees (w : List Fp) (W : ℕ → F) : Prop := ∃ g, Has w 2096 g ∧ (∀ p ∈ leafEntries, g p = W p) ∧ (∀ p ∈ laterEntries, g p = W p) ∧
  ∀ i < 215, g (595 + i) = W (595 + i)
/-- The values before the groups of bits are written. -/
def before (s : Input) (x : Leaf) (g : ℕ → F) (pad r f n : ℤ) : ℕ → F :=
  Function.update (Function.update (Function.update (Function.update (fun p => if 131 ≤ p ∧ p < 259 then phiT s x (p - 131) else
    Function.update (fun p => if 595 + 17 ≤ p ∧ p < 595 + 80 then if p - (595 + 17) = shellT s x then 1 else 0 else g p) 261
      (if firstT s x = 31 then 1 else 0) p) 128 pad) 129 r) 259 f) 260 n
theorem before_leaf {s x g pad r f n} (p : ℕ) (h : p ∈ leafEntries) : before s x g pad r f n p = g p := by
  have := (leaf_mem p).1 h
  rw [before, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    if_neg (by omega), Function.update_of_ne (by omega), if_neg (by omega)]
theorem close {b s x r} {g : ℕ → F} {w : List Fp} {off off2 : ℕ} {vals : List ℤ} {pad n : ℤ}
    (le : leafEntries.length = x.entries.length) (g1 : ∀ i < 264, g leafEntries[i]! = x.entries.getD i 0) (o2 : off2 = 0 ↔ Base b x r ∧ Links s x)
    (agree : Base b x r → pad = (roomT b s).sqrt ∧ vals[0]! = (valsT b s x r)[0]! ∧ vals[4]! = (valsT b s x r)[4]! ∧ (0 ≤ vals[0]! → 0 ≤ vals[4]! →
      vals = valsT b s x r ∧ (∀ m < 9, |vals[m]!| < 2 ^ 62) ∧ n = n1T b s x ∧ Glaze.sq x.a ≤ 4101 ^ 2))
    (k : Wrote5 s.row.N1 s.row.slack vals (before s x g pad (r % 2 ^ 15) (fT s x)[256]! n) 9 w)
    (k6 : off = 0 ↔ off2 = 0 ∧ ∀ m < 9, m ≠ 1 → (split (reachOf s.row.N1 s.row.slack m) (GlazeJoined.Prover.sizeOf m) vals[m]!).2 = 0) :
    (off = 0 ↔ Fits b s x r) ∧ (off = 0 → Agrees w (valuesT b s x r) ∧ Glaze.sq x.a ≤ 4101 ^ 2) := by
  obtain ⟨gf, k3, k4, k5⟩ := k
  have pos (v : ℕ → ℤ) (h : ∀ m < 9, m ≠ 1 → (split (reachOf s.row.N1 s.row.slack m) (GlazeJoined.Prover.sizeOf m) (v m)).2 = 0) : 0 ≤ v 0 ∧ 0 ≤ v 4 :=
    ⟨(split_length ..).2.1 (h 0 (by omega) (by omega)), (split_length ..).2.1 (h 4 (by omega) (by omega))⟩
  have part (m : ℕ) (h : m ≠ 1) : partT b s x r m = split (reachOf s.row.N1 s.row.slack m) (GlazeJoined.Prover.sizeOf m) (valsT b s x r)[m]! := by
    unfold partT; exact if_neg h
  refine ⟨?_, fun h0 => ?_⟩
  · rw [k6, o2, Fits]
    refine ⟨fun ⟨⟨p, q⟩, z⟩ => ⟨p, fun m hm m1 => ?_, q⟩, fun ⟨p, z, q⟩ => ⟨⟨p, q⟩, fun m hm m1 => ?_⟩⟩
    · have := pos (vals[·]!) z
      rw [part m m1, ← ((agree p).2.2.2 this.1 this.2).1]; exact z m hm m1
    · have := pos ((valsT b s x r)[·]!) fun m hm m1 => part m m1 ▸ z m hm m1
      rw [((agree p).2.2.2 ((agree p).2.1 ▸ this.1) ((agree p).2.2.1 ▸ this.2)).1, ← part m m1]; exact z m hm m1
  obtain ⟨⟨base, -⟩, z⟩ := (k6.1 h0).imp o2.1 id
  have := pos (vals[·]!) z
  obtain ⟨a1, a2, a3, a4⟩ := (agree base).2.2.2 this.1 this.2
  have rr : r % 2 ^ 15 = r := Int.emod_eq_of_lt base.2.2.1 base.2.2.2.1
  refine ⟨⟨gf, k3, fun p hp => ?_, fun p hp => ?_, fun i hi => ?_⟩, a4⟩
  · have := (leaf_mem p).1 hp
    rw [values_leaf _ _ _ _ p hp, k4 p (by omega), before_leaf p hp]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [← getElem!_pos, g1 i (by rwa [leaf_len] at hi), placed, fold_zip _ _ _ leaf_nodup le i hi]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have := (later_mem _).1 hp
    rw [← getElem!_pos] at this ⊢
    rw [later_len] at hi
    rw [values_later _ _ _ _ i hi, k4 _ (by omega), laterT, before]
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := later_get
    by_cases c : i < 128
    · rw [g0 i c, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), if_pos (by omega), List.getD_append _ _ _ _ (by simpa using c),
        List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_range, Nat.add_sub_cancel_left]
    · rw [List.getD_append_right _ _ _ _ (by simpa using c), List.length_map, List.length_range]
      obtain rfl | rfl | rfl | rfl | rfl : i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 := by omega
      · rw [g1]; simp [residues, (agree base).1]
      · rw [g2, rr]; simp [residues]
      · rw [g3]; simp [residues]
      · rw [g4]; simp [residues, a3]
      · rw [g5]; simp [residues]
  · obtain ⟨m, hm, m1, m2⟩ := group_of i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m1
    rw [← add_assoc, values_bit _ _ _ _ m hm j (by omega)]
    by_cases c : m = 1
    · subst c
      have f : firstOf 1 = 17 ∧ GlazeJoined.Prover.sizeOf 1 = 63 := by decide
      rw [k4 _ (by omega), before, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), if_neg (by omega), Function.update_of_ne (by omega), if_pos (by omega), f.1, Nat.add_sub_cancel_left]
      unfold partT
      rw [if_pos rfl, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      split <;> simp
    · rw [k5 m hm c (a2 m hm) j (by omega), a1, part m c]
/-- What the product of kappa and c and the rotated direction give. -/
theorem product_facts {s : relation.Statement} (hf : (input s).Formed) (b : relation.Block) (x : relation.Pre) (r : ℤ) (kc : Glaze.Ints)
    (ek : ints kc.val = kcT (blockOf b) (input s)) (base : Base (blockOf b) (leafOf x) r) (z : Glaze.Ints) (ez : ip z = adjoined (ints b.kappa.val)) :
    (∀ t : ℕ, |(ints kc.val)[t]!| ≤ 2 ^ 25) ∧ Glaze.sq (kcT (blockOf b) (input s)) ≤ 2 ^ 58 := by
  have c1 : Glaze.Small 1 (ip s.c) := fun v m => by have := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v m; omega
  obtain ⟨y, -, p, q⟩ := spec_imp_exists (Glaze.mul_sparse_small s.c z 16 (by omega) c1 (ez ▸ adjoined_small fun v m => by
    have := range_small base.2.2.2.2.2 (by simp [blockOf]) v m; rw [abs_lt]; omega))
  have e : kcT (blockOf b) (input s) = (ip y).toList := by rw [p, ez]; unfold kcT; rfl
  have k (v : ℤ) (m : v ∈ kcT (blockOf b) (input s)) : |v| ≤ 2 ^ 25 := (q v (Vector.mem_toList_iff.1 (e ▸ m))).le
  refine ⟨fun t => ?_, (sq_le _ _ k).2.trans (by rw [e, Vector.length_toList]; norm_num)⟩
  rw [ek]
  by_cases c : t < (kcT (blockOf b) (input s)).length
  · rw [getElem!_pos _ t c]; exact k _ (List.getElem_mem c)
  · rw [getElem!_neg _ t c]; simp
theorem rot_le (s : relation.Statement) (t : ℕ) : |(input s).rotation[t]!| ≤ 2 ^ 15 := by
  by_cases c : t < s.rotation.val.length
  · have := bnd16 s.rotation.val[t]; simp only [input]; rw [ints_get _ _ c, abs_le]; omega
  · simp only [input]; rw [getElem!_neg _ t (by simpa using c)]; simp
theorem f_any (s : relation.Statement) (x : relation.Pre) (t : ℕ) : |(fT (input s) (leafOf x))[t]!| < 2 ^ 62 := (fT_le _ _ (2 ^ 31) (rot_le s) (fun t => by
  by_cases c : t < x.a.val.length
  · have := bnd32 x.a.val[t]; simp only [leafOf]; rw [ints_get _ _ c, abs_le]; omega
  · simp only [leafOf]; rw [getElem!_neg _ t (by simpa using c)]; simp) t).trans_lt (by norm_num)

end Refine.GlazeLasting.Prover
