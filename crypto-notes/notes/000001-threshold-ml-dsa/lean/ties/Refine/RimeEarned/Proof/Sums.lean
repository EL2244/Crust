import Refine.RimeEarned.Statement.Sums
import Refine.Mldsa.Proof.Pack
/-! # Responses add up, and the groups of records are those of FIPS 204 -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
namespace Sums
variable {φ : Fns}

/-! ## Packed vectors -/
theorem number_bit (b : Bytes) (p : ℕ) : (Pack.number b).testBit p = (b.getD (p / 8) 0).val.testBit (p % 8) := by
  have a := getD_bits (bytesToBits b) p
  rw [bitsToInteger_bytesToBits, bytesToBits_getD] at a
  rw [Nat.testBit_eq_decide_div_mod_eq, ← a]
  cases Nat.testBit _ _ <;> simp
theorem unpack_entry (b : Bytes) (m l i : ℕ) (hi : i < 256) :
    co (simpleBitUnpack (part b (32 * m * l) (32 * m)) (2 ^ m - 1)) i = unpacked m b (256 * l + i) := by
  rw [co, getElem!_pos _ i hi, show (simpleBitUnpack _ _)[i] = _ from simpleBitUnpack_get _ _ ⟨i, hi⟩, Mldsa.bitlen_mask, unpacked,
    bitsToInteger_part]
  refine congrArg _ (Nat.eq_of_testBit_eq fun q => ?_)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, number_bit, number_bit]
  by_cases c : q < m
  · have h1 : q + m * i < 256 * m := by nlinarith
    have h2 : q + m * (256 * l + i) = 8 * (32 * m * l) + (q + m * i) := by ring
    dsimp only
    rw [h2]
    generalize q + m * i = s at h1
    simp only [part, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show s / 8 < 32 * m by omega, if_true,
      show (8 * (32 * m * l) + s) / 8 = 32 * m * l + s / 8 by omega, show (8 * (32 * m * l) + s) % 8 = s % 8 by omega]
  · simp [c]
theorem unpacked_packed_of {m n p : ℕ} {v : ℕ → ℤ} (hp : p < 256 * n) (hv : ∀ p < 256 * n, 0 ≤ v p ∧ v p < 2 ^ m) :
    unpacked m (packed m n v) p = v p := by
  have hl : p / 256 < (polys n v).toList.length := by simp; omega
  rw [← List.append_nil (packed m n v), ← Nat.div_add_mod p 256, ← unpack_entry _ m _ _ (Nat.mod_lt _ (by norm_num)), RimeCapped.packed,
    part_flatMap _ _ (32 * m) (fun w => by rw [simpleBitPack_length, Mldsa.bitlen_mask]) [] _ hl, simpleBitUnpack_pack]
  · simp [co, polys, Nat.mod_lt]
  · intro i
    rw [Mldsa.bitlen_mask]
    simp only [polys, Vector.getElem_toList, Vector.getElem_ofFn, Fin.getElem_fin]
    have := hv (256 * (p / 256) + i) (by have := i.isLt; omega)
    refine ⟨this.1, ?_⟩
    rw [Int.toNat_lt this.1]; exact_mod_cast this.2
theorem unpacked_packed {m n p : ℕ} {v : ℕ → ℤ} (hp : p < 256 * n) (hv : ∀ p, 0 ≤ v p ∧ v p < 2 ^ m) :
    unpacked m (packed m n v) p = v p := unpacked_packed_of hp fun p _ => hv p
theorem packed_length (m n : ℕ) (v : ℕ → ℤ) : (packed m n v).length = 32 * m * n := by
  rw [RimeCapped.packed, length_flatMap_const _ _ (32 * m) fun w => by rw [simpleBitPack_length, Mldsa.bitlen_mask], Vector.length_toList]

/-! ## Sums -/
theorem list_sum {S : List ℕ} (h : S.Nodup) (f : ℕ → ℤ) : (S.map f).sum = ∑ i ∈ S.toFinset, f i := (List.sum_toFinset f h).symm
/-- Masks with opposite signs at the two ends of each pair cancel. -/
theorem cancel {S : List ℕ} (h : S.Nodup) (M : ℕ → ℕ → ℤ) (hM : ∀ i ∈ S, ∀ l ∈ S, M i l = M l i) :
    (S.map fun i => ((S.erase i).map fun l => if i < l then M i l else -M i l).sum).sum = 0 := by
  have e (i : ℕ) : (S.erase i).toFinset = S.toFinset.erase i := by ext l; simp [h.mem_erase_iff]
  simp only [list_sum h, list_sum (h.erase _), e]
  have swap : ∑ i ∈ S.toFinset, ∑ l ∈ S.toFinset.erase i, (if i < l then M i l else -M i l) =
      ∑ l ∈ S.toFinset, ∑ i ∈ S.toFinset.erase l, (if i < l then M i l else -M i l) :=
    sum_comm' fun i l => by simp only [mem_erase]; tauto
  have neg : ∑ l ∈ S.toFinset, ∑ i ∈ S.toFinset.erase l, (if i < l then M i l else -M i l) =
      -∑ i ∈ S.toFinset, ∑ l ∈ S.toFinset.erase i, (if i < l then M i l else -M i l) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ne, hi⟩ := mem_erase.1 hi
    rw [hM i (List.mem_toFinset.1 hi) l (List.mem_toFinset.1 hl)]
    split_ifs <;> omega
  omega
theorem sum_emod (S : List ℕ) (f : ℕ → ℤ) (n : ℤ) : (S.map fun i => f i % n).sum % n = (S.map f).sum % n := by
  induction S with
  | nil => rfl
  | cons a S ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.emod_add_emod, Int.add_emod, ih, ← Int.add_emod]
theorem of_mapM {α β : Type} {f : α → Option β} (d : β) : ∀ {l : List α} {m}, l.mapM f = some m → m = l.map fun x => (f x).getD d
  | [], m, h => by cases h; rfl
  | x :: l, m, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, r, hr, rfl⟩ := h
    rw [List.map_cons, hy, ← of_mapM d hr]; rfl
theorem members_nodup (ρ : Row) (set : ℕ) : (ρ.members set).Nodup :=
  (List.nodup_range.filter _).map (add_left_injective _)

/-! ## Responses -/
def modulus (ρ : Row) : ℕ := if ρ.kind = .groups then prime else 2 ^ 20
theorem modulus_range (ρ : Row) : (0 : ℤ) < modulus ρ ∧ (modulus ρ : ℤ) ≤ 2 ^ 20 := by
  unfold modulus prime; split_ifs <;> norm_num
/-- A masked response packs the response plus the signed masks. -/
theorem of_responses {a : Signer} {set vw Z j x z} (hk : a.g.ρ.kind ≠ .fixed) (h : a.responses φ set vw Z [(j, x)] = some z) :
    z = packed 20 a.g.ρ.l fun p => (x.y p + times x.c Z p + ((a.others set).map fun l =>
      let v := (a.mask φ (φ.H "mask" [vw, le 2 j, x.ctilde, signs x.c]) l).getD 0 p; if a.i < l then v else -v).sum) % modulus a.g.ρ := by
  simp only [Signer.responses, if_neg hk, List.mapM_cons, List.mapM_nil, Signer.masked, Option.bind_eq_bind, Option.pure_def,
    Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, ⟨_, ⟨m, hm, rfl⟩, _, rfl, rfl⟩, rfl⟩ := h
  rw [of_mapM 0 hm, List.flatten_singleton]
  congr 1; funext p
  congr 3
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp]
  cases a.mask φ _ l <;> simp
theorem masked {g : Group} {set} {a : ℕ → Signer} {y Z : ℕ → ℕ → ℤ} {vw j c ct} {u : ℕ → ℤ} {z : ℕ → Bytes} (hk : g.ρ.kind ≠ .fixed) :
    let S := g.ρ.members set
    (∀ i ∈ S, (a i).g = g ∧ (a i).i = i ∧ (∀ l ∈ S, (a i).pair l = (a l).pair i) ∧
      (a i).responses φ set vw (Z i) [(j, ⟨y i, c, ct⟩)] = some (z i)) →
    (∀ i ∈ S, g.Framed (z i)) ∧ ∃ s ∈ g.sum u (S.map z), ∀ p < 256 * g.ρ.l,
      s p = (u p + (S.map fun i => y i p + times c (Z i) p).sum).bmod (if g.ρ.kind = .groups then prime else 2 ^ 20) := by
  intro S h
  let M (i l : ℕ) : ℕ → ℤ := ((a i).mask φ (φ.H "mask" [vw, le 2 j, ct, signs c]) l).getD 0
  let w (i p : ℕ) : ℤ := y i p + times c (Z i) p + ((S.erase i).map fun l => if i < l then M i l p else -M i l p).sum
  obtain ⟨n0, n1⟩ := modulus_range g.ρ
  have sym : ∀ i ∈ S, ∀ l ∈ S, M i l = M l i := fun i hi l hl => by
    simp only [M, Signer.mask, Signer.values, (h i hi).1, (h l hl).1, (h i hi).2.2.1 l hl]
  have pk (i) (hi : i ∈ S) : z i = packed 20 g.ρ.l fun p => w i p % modulus g.ρ := by
    obtain ⟨e1, e2, -, e⟩ := h i hi
    rw [of_responses (e1 ▸ hk) e, Signer.others, e1, e2]
  have one (i) (hi : i ∈ S) (p) (hp : p < 256 * g.ρ.l) : unpacked 20 (z i) p = w i p % modulus g.ρ := by
    rw [pk i hi]
    exact unpacked_packed (v := fun p => w i p % modulus g.ρ) hp fun p =>
      ⟨Int.emod_nonneg _ n0.ne', (Int.emod_lt_of_pos _ n0).trans_le n1⟩
  have len (i) (hi : i ∈ S) : (z i).length = 640 * g.ρ.l := by rw [pk i hi, packed_length]
  have all (p) (hp : p < 256 * g.ρ.l) : (u p + ((S.map z).map (unpacked 20 · p)).sum).bmod (modulus g.ρ) =
      (u p + (S.map fun i => y i p + times c (Z i) p).sum).bmod (modulus g.ρ) := by
    have zero := cancel (S := S) (members_nodup g.ρ set) (M · · p) fun i hi l hl => congrFun (sym i hi l hl) p
    rw [List.map_map, Function.comp_def, List.map_congr_left fun i hi => one i hi p hp, ← Int.emod_bmod, Int.add_emod, sum_emod,
      ← Int.add_emod, Int.emod_bmod, List.sum_map_add, zero, add_zero]
  unfold Group.Framed Group.sum
  unfold modulus at all one
  cases e : g.ρ.kind
  · exact absurd e hk
  · simp only [e, reduceCtorEq, if_false] at all ⊢
    exact ⟨len, _, rfl, all⟩
  · simp only [e, if_true] at all one ⊢
    exact ⟨fun i hi => ⟨len i hi, fun p hp => one i hi p hp ▸ Int.emod_lt_of_pos _ (by norm_num [prime])⟩, _, rfl, all⟩
/-- A reply in the clear is the byte 0, or the byte 1 and the packed response, which fits. -/
theorem of_clear {a : Signer} {set vw Z j x z} (hk : a.g.ρ.kind = .fixed) (h : a.responses φ set vw Z [(j, x)] = some z) :
    (a.clear Z x = none ∧ z = [0]) ∨ (∀ p < 256 * a.g.ρ.l, -2 ^ 18 ≤ x.y p + times x.c Z p ∧ x.y p + times x.c Z p < 2 ^ 18) ∧
      z = 1 :: packed 19 a.g.ρ.l fun p => x.y p + times x.c Z p + 2 ^ 18 := by
  rw [Signer.responses, if_pos hk] at h
  obtain rfl := Option.some.inj h
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Signer.clear]
  split_ifs with e
  · exact .inr ⟨e, by rw [Option.isSome_some, Option.getD_some, show le 1 (bitsToInteger [true]) = [1] by decide +kernel]; rfl⟩
  · exact .inl ⟨rfl, by rw [Option.isSome_none, show le 1 (bitsToInteger [false]) = [0] by decide +kernel]; rfl⟩
theorem adds : Adds := by
  intro φ g set a y Z vw j c ct u z _ S total h
  refine ⟨fun hk hp => masked hk fun i hi => ⟨(h i hi).1, (hp i hi).1, (hp i hi).2, (h i hi).2⟩, fun hk => ?_⟩
  have two (i) (hi : i ∈ S) := of_clear ((h i hi).1.symm ▸ hk) (h i hi).2
  unfold Group.Framed Group.sum
  simp only [hk]
  refine ⟨fun i hi => ?_, fun fit => ?_⟩
  · rcases two i hi with ⟨-, e⟩ | ⟨-, e⟩
    · exact .inr e
    · rw [e, (h i hi).1]
      exact .inl ⟨by rw [List.length_cons, packed_length]; omega, rfl⟩
  have one (i) (hi : i ∈ S) := (two i hi).resolve_left fun e => by simpa [e.1] using fit i hi
  rw [if_neg]
  · refine ⟨_, rfl, fun p hp => congrArg (u p + ·) ?_⟩
    rw [List.map_map]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    obtain ⟨b, e⟩ := one i hi
    rw [(h i hi).1] at b e
    rw [Function.comp_apply, Group.opened, e, List.drop_one, List.tail_cons, unpacked_packed_of hp fun p hp => by
      have := b p hp; dsimp only at this ⊢; omega]
    ring
  · intro m
    obtain ⟨i, hi, e⟩ := List.mem_map.1 m
    rw [(one i hi).2] at e
    exact absurd (List.cons.inj e).1 (by decide)

/-! ## Groups -/
theorem bind_ok {α β : Type} {x : Except Why α} {f : α → Except Why β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem must_ok {α : Type} {w} {o : Option α} {a} (h : must w o = .ok a) : o = some a := by
  cases o <;> cases h; rfl
theorem need_ok {q : Prop} {w u} (h : need q w = .ok u) : q := by
  by_contra c; rw [need, if_neg c] at h; cases h
theorem find_mem {n ρ} (h : Row.find n = some ρ) : ρ ∈ rows := List.mem_of_find?_eq_some h
theorem part_length {b : Bytes} {i n : ℕ} (h : i + n ≤ b.length) : (part b i n).length = n := by
  rw [part, List.length_take, List.length_drop]; omega
theorem pk_parts {P : Params} {rho : Bytes} (h : rho.length = 32) (t) :
    (pkEncode P rho t).length = P.pkLen ∧ (pkEncode P rho t).take 32 = rho := by
  refine ⟨?_, by rw [pkEncode]; exact List.take_left' h⟩
  rw [pkEncode, List.length_append, length_flatMap_const _ _ (32 * (bitlen (q - 1) - d)) fun w => by
    rw [simpleBitPack_length, Mldsa.bitlen_mask], Vector.length_toList, h, Params.pkLen]
  ring
theorem fixed_stock {d b x} (h : FixedSet.check φ d b = .ok x) : x.2.1.g.Stock := by
  obtain ⟨D, hD, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hl, h⟩ := bind_ok h
  obtain ⟨m, hm, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj h
  have row : D.ρ ∈ rows := by
    obtain ⟨_, -, e⟩ := bind_ok hD
    obtain ⟨ρ, hρ, e⟩ := bind_ok e
    iterate 4 replace e := (bind_ok e).choose_spec.2
    obtain rfl := Except.ok.inj e
    exact find_mem (must_ok hρ)
  have len := part_length (b := b) (le_of_le_of_eq (Nat.le_add_right _ _) (need_ok hl).symm)
  generalize part b _ (FixedSet.publicLen D.ρ) = pub at hm len
  obtain ⟨_, -, hm⟩ := bind_ok hm
  obtain ⟨A, hA, hm⟩ := bind_ok hm
  obtain rfl := Except.ok.inj hm
  have l : (pub.take 32).length = 32 := by rw [List.length_take, len, FixedSet.publicLen]; omega
  exact ⟨row, (pk_parts l _).1, (congrArg _ (pk_parts l _).2).trans (must_ok hA), rfl⟩
theorem pieces_stock {b d record vw sigs g} (hd : Pieces.describe φ b = .ok d) (h : d.check φ record vw sigs = .ok g) : g.Stock := by
  have row : d.ρ ∈ rows := by
    obtain ⟨_, -, e⟩ := bind_ok hd
    obtain ⟨ρ, hρ, e⟩ := bind_ok e
    iterate 5 replace e := (bind_ok e).choose_spec.2
    obtain rfl := Except.ok.inj e
    exact find_mem (must_ok hρ)
  obtain ⟨_, hl, h⟩ := bind_ok h
  iterate 2 replace h := (bind_ok h).choose_spec.2
  obtain ⟨A, hA, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj h
  refine ⟨row, part_length ?_, must_ok hA, rfl⟩
  rw [(need_ok hl).1, Pieces.Description.recordLen, Pieces.Description.saltAt, Pieces.Description.lowAt]; omega
theorem describe_row {b d} (h : Groups.describe φ b = .ok d) : d.ρ ∈ rows := by
  obtain ⟨_, -, e⟩ := bind_ok h
  obtain ⟨ρ, hρ, e⟩ := bind_ok e
  iterate 3 replace e := (bind_ok e).choose_spec.2
  have : d.ρ = ρ := by
    split at e
    · cases e
    · rw [← Except.ok.inj (bind_ok e).choose_spec.2]
  exact this ▸ find_mem (Option.filter_eq_some_iff.1 (must_ok hρ)).1
theorem read_stock {d : Groups.Description} {b x gid g} (hd : d.ρ ∈ rows) (hx : d.read b = .ok x) (h : x.group gid = .ok g) :
    g.Stock := by
  obtain ⟨_, hl, hx⟩ := bind_ok hx
  iterate 2 replace hx := (bind_ok hx).choose_spec.2
  obtain rfl := Except.ok.inj hx
  obtain ⟨A, hA, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj h
  have l : (part b 262 32).length = 32 := part_length (by rw [need_ok hl, Groups.recordLen]; omega)
  exact ⟨hd, (pk_parts l _).1, (congrArg _ (pk_parts l _).2).trans (must_ok hA), rfl⟩
theorem dealt_stock {d kid record g} (h : Groups.dealtGroup φ d kid record = .ok g) : g.Stock := by
  obtain ⟨D, hD, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨D', e, hD⟩ := bind_ok hD
  obtain rfl := Except.ok.inj (bind_ok hD).choose_spec.2
  obtain ⟨x', hx', hx⟩ := bind_ok hx
  obtain rfl := Except.ok.inj (bind_ok hx).choose_spec.2
  exact read_stock (describe_row e) hx' h
theorem run_stock {d kid record cert g} (h : Groups.runGroup φ d kid record cert = .ok g) : g.Stock := by
  obtain ⟨D, hD, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨D', e, hD⟩ := bind_ok hD
  obtain rfl := Except.ok.inj (bind_ok hD).choose_spec.2
  obtain ⟨x', hx', hx⟩ := bind_ok hx
  iterate 3 replace hx := (bind_ok hx).choose_spec.2
  obtain rfl := Except.ok.inj hx
  iterate 3 replace hx' := (bind_ok hx').choose_spec.2
  exact read_stock (describe_row e) hx' h
end Sums
theorem adds_all : Adds := Sums.adds
theorem stocks_all : Stocks := fun _ =>
  ⟨fun _ _ _ => Sums.fixed_stock, fun _ _ _ _ _ _ => Sums.pieces_stock, fun _ _ _ _ => Sums.dealt_stock, fun _ _ _ _ _ => Sums.run_stock⟩
end Refine.RimeEarned
