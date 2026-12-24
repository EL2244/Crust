import Proof.Dsa.Claims.Small
/-! # Claims for r0, z and hint -/
namespace PQ.Dsa
open Isa Spec Spec.Dsa Math.Dsa Lanes
open Spec.Keccak (little)

/-- σ is an involution of the 256 positions. -/
def Shape.swaps (S : Shape) : Bool := (List.range 256).all fun k => S.σ k < 256 && S.σ (S.σ k) == k

theorem Shape.swaps_at {S : Shape} (h : S.swaps = true) {k : Nat} (hk : k < 256) : S.σ k < 256 ∧ S.σ (S.σ k) = k := by
  simpa using List.all_eq_true.1 h k (List.mem_range.2 hk)

/-- Entry i of term j is variable base + 256 j + i. -/
def termSum (τ base i : Nat) (m : Int) : List (Int × Nat) := (List.range τ).map fun j => (m, base + 256 * j + i)

theorem termSum_lt {τ base i : Nat} {m : Int} (hi : i < 256) : ∀ t ∈ termSum τ base i m, base ≤ t.2 ∧ t.2 < base + 256 * τ := fun t ht => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  have := List.mem_range.1 hj
  dsimp only; omega

theorem sum_affine (a b : Int) (g : Nat → Int) : ∀ n, ((List.range n).map fun j => a * g j + b).sum = a * ((List.range n).map g).sum + n * b
  | 0 => by simp
  | n + 1 => by simp only [List.range_succ, List.map_append, List.sum_append, sum_affine a b g n]; simp; ring

/-! ## Terms of windows: from word w on, 16 words each -/

def nibble (w v : Nat) : Field := piece (w + 16 * (v / 256)) 4 (2 * (v % 128) + v % 256 / 128)

theorem nibbles {S : Shape} {P : Params} (hP : Valid P) {x : List W} {w : Nat} {os f}
    (h : Terms S.target P (cut (List.replicate P.τ 128) (x.drop w)) os f) {j t : Nat} (hj : j < P.τ) (ht : t < 128) :
    (piece (w + 16 * j) 4 (2 * t)).of x = sign S.windowFlip * spread f (os.getD j 0 + t) + P.η ∧
    (piece (w + 16 * j) 4 (2 * t + 1)).of x = sign S.windowFlip * spread f (os.getD j 0 + t + 128) + P.η := by
  obtain ⟨e, o1, o2⟩ := aimed_at (n := 128) h.2 hj
  rw [List.drop_drop, Nat.one_mul] at e
  replace e : bytesOf (x.drop (w + 16 * j)) 128 = bytesAt (S.target.window P.η f) (os.getD j 0) 128 := e
  have a := spread_le h.1 (t := os.getD j 0 + t) (by omega)
  have b := spread_le h.1 (t := os.getD j 0 + t + 128) (by omega)
  have d := digit_bytesAt (S.target.window P.η f) (os.getD j 0) ht
  have η : P.η ≤ 4 := by rcases hP with rfl | rfl | rfl <;> decide
  rw [piece_of x _ 128 4 _ (by omega) (by omega), piece_of x _ 128 4 _ (by omega) (by omega), e]
  rw [digit_8] at d
  have r0 := digit_lt 4 (little (bytesAt (S.target.window P.η f) (os.getD j 0) 128)) (2 * t)
  have r1 := digit_lt 4 (little (bytesAt (S.target.window P.η f) (os.getD j 0) 128)) (2 * t + 1)
  generalize little _ = N at d r0 r1 ⊢
  simp only [Shape.target, BitVec.toNat_ofInt] at d
  rcases sign_cases S.windowFlip with c | c <;> rw [c] at d ⊢ <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] at d <;> omega

theorem nibble_range {S : Shape} {P : Params} (hP : Valid P) {x : List W} {w : Nat} {os f}
    (h : Terms S.target P (cut (List.replicate P.τ 128) (x.drop w)) os f) :
    InRange x w [⟨16 * P.τ, 4, false, 0, 2 * P.η⟩] :=
  inRange_cons (r := 16) rfl (fun i hi => by
    have := nibbles hP h (j := i / 256) (t := i % 256 / 2) (by omega) (by omega)
    have o := (aimed_at h.2 (j := i / 256) (by omega)).2
    have a := spread_le h.1 (t := os.getD (i / 256) 0 + i % 256 / 2) (by omega)
    have b := spread_le h.1 (t := os.getD (i / 256) 0 + i % 256 / 2 + 128) (by omega)
    have e : piece w 4 i = piece (w + 16 * (i / 256)) 4 (i % 256) := by simp only [piece, Field.mk.injEq, and_true]; omega
    rw [e]
    rcases (show i % 256 = 2 * (i % 256 / 2) ∨ i % 256 = 2 * (i % 256 / 2) + 1 by omega) with c | c <;> rw [c] <;>
      rcases sign_cases S.windowFlip with c | c <;> rw [c] at this <;> omega) trivial

theorem nibble_sum {S : Shape} {P : Params} (hP : Valid P) {x : List W} {w base : Nat} {os f} {ν : Nat → Int}
    (h : Terms S.target P (cut (List.replicate P.τ 128) (x.drop w)) os f) (a : ∀ v < 256 * P.τ, ν (base + v) = (nibble w v).of x)
    {i : Nat} (hi : i < 256) (m : Int) :
    sumTerms ν (termSum P.τ base i m) = m * (sign S.windowFlip * (windowSum os f).at i + P.β) := by
  rw [termSum, sumTerms_each m _ (fun j => sign S.windowFlip * spread f (os.getD j 0 + i) + P.η) _ fun j hj => ?_, sum_affine,
    windowSum_at h.2.1 _ hi, Params.β, Int.natCast_mul]
  have := nibbles hP h (t := i % 128) hj (by omega)
  rw [Nat.add_assoc, a _ (by omega), nibble, show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 128 = i % 128 by omega,
    show (256 * j + i) % 256 = i by omega]
  rcases (show i / 128 = 0 ∧ i % 128 = i ∨ i / 128 = 1 ∧ i % 128 + 128 = i by omega) with c | c
  · rw [c.1, Nat.add_zero, this.1, c.2]
  · rw [c.1, this.2, Nat.add_assoc, c.2]

theorem lanes32 (x : List W) {k : Nat} (hk : k < 256) : (piece 0 32 k true).of x = (large (bytesOf x 1024)).at k := by
  rw [large, at_poly _ hk]; exact piece_field x 0 1024 32 k true (by omega) (by omega)

/-! ## r0 -/

def r0Lines (S : Shape) (P : Params) : List Line :=
  let m := sign S.lowFlip * sign S.windowFlip
  block 256 (fun i => .lin ⟨0, termSum P.τ 256 i 1⟩ true true) ++
    block 256 fun k => .lin ⟨m * P.β + S.low' P - S.low P, [(1, k), (-m, 256 + 256 * P.τ + S.σ k)]⟩ true false

def r0Claim (S : Shape) (P : Params) : Claim :=
  let n := 256 + 256 * P.τ
  claim n (fun v => if v < 256 then piece 0 32 v true else nibble 128 (v - 256)) (r0Lines S P)
    [⟨128, 32, true, S.low P - P.γ2, S.low P + P.γ2⟩, ⟨16 * P.τ, 4, false, 0, 2 * P.η⟩]
    (.within ⟨128, 0, 64, false⟩ ((List.range 256).map fun k => (n + 256 + k, S.low' P - (P.γ2 - P.β - 1), S.low' P + (P.γ2 - P.β - 1))) ::
      (List.range 256).map fun k => .is (piece 0 32 k true) (n + 256 + k))

theorem r0_gives {S : Shape} {P : Params} (s further : Nat) (hP : Valid P) (hS : S.swaps = true)
    (o : ordered (256 + 256 * P.τ) (r0Lines S P) = true) : (r0Claim S P).Gives (r0 S.target s P further) := fun x h => by
  have sz : (r0 S.target s P further).sig.inSizes = 1024 :: List.replicate P.τ 128 := by
    simp [r0, sig, Sig.inSizes, Param.both, aimed, scratch, Param.scratch, Shape.target]
  have so : (r0 S.target s P further).sig.outSizes = [1024, 8] := rfl
  have γ : P.β < P.γ2 := by rcases hP with rfl | rfl | rfl <;> decide
  rw [sz] at h ⊢; rw [so]
  obtain ⟨ν, a, d, p⟩ := claim_values (place := fun v => if v < 256 then piece 0 32 v true else nibble 128 (v - 256)) o [] x
  simp only [r0, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, Nat.reduceDiv] at h ⊢
  obtain ⟨l, os, f, hl, bl, ht⟩ := h
  refine ⟨ν, p (inRange_cons (r := 2) rfl (fun k hk => ?_) (nibble_range hP ht)) nofun, fun y hy l os f hl bl ht => ?_⟩
  · have e := hl k hk
    have := bl _ (S.swaps_at hS hk).1
    rw [lanes32 x hk, e]
    rcases sign_cases S.lowFlip with c | c <;> rw [c] <;> omega
  have R : ∀ k < 256, ν (256 + 256 * P.τ + 256 + k) =
      S.low' P + sign S.lowFlip * (Poly.map2 (· - ·) l (windowSum os f)).at (S.σ k) := fun k hk => by
    have σ := (S.swaps_at hS hk).1
    have e := hl k hk
    have e1 := d.left.at σ
    have e2 := (d.right (length_block ..)).at hk
    have e3 := a k (by omega)
    simp only [Line.eval, Lin.eval, sumTerms] at e1 e2
    rw [nibble_sum hP ht (fun v hv => by rw [a _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]) σ] at e1
    rw [ite_eq_left hk, lanes32 x hk, e] at e3
    rw [e2, e1, e3, at_map2 _ _ _ σ]
    rcases sign_cases S.lowFlip with c | c <;> rcases sign_cases S.windowFlip with c' | c' <;> rw [c, c'] <;> omega
  rw [r0Claim, claim_post, List.forall_mem_cons, List.forall_mem_map] at hy
  refine ⟨fun k hk => (lanes32 y hk).symm.trans ((hy.2 k (List.mem_range.2 hk)).trans (R k hk)), ?_⟩
  · have e := hy.1
    simp only [Fact.Holds, word_little, List.forall_mem_map, List.mem_range, Int.natCast_eq_zero] at e
    refine e.trans ⟨fun h i hi => ?_, fun h k hk => ?_⟩
    · have σ := S.swaps_at hS hi
      have := h _ σ.1
      rw [R _ σ.1, σ.2] at this
      rcases sign_cases S.lowFlip with c | c <;> rw [c] at this <;> omega
    · have := h _ (S.swaps_at hS hk).1
      rw [R k hk]
      rcases sign_cases S.lowFlip with c | c <;> rw [c] <;> omega

/-! ## z -/

/-- Fields of the mask come in r pieces of u bits. -/
def maskPieces (P : Params) : Nat × Nat := if P.γ1 = 2 ^ 17 then (2, 9) else (4, 5)

/-- The field of z, up to a constant. -/
def zSum (S : Shape) (P : Params) (i : Nat) : List (Int × Nat) :=
  joined (maskPieces P).1 (maskPieces P).2 0 i ++ termSum P.τ (256 * (maskPieces P).2) i (-sign S.windowFlip)

def zPlace (P : Params) (v : Nat) : Field :=
  let u := (maskPieces P).1; let r := (maskPieces P).2
  if v < 256 * r then piece 0 u v else nibble (4 * (u * r) + 8) (v - 256 * r)

def zLines (S : Shape) (P : Params) (cut : Bool) : List Line := block 256 fun i => .lin ⟨sign S.windowFlip * P.β, zSum S P i⟩ true cut

def zWords (P : Params) : List Words :=
  let u := (maskPieces P).1; let r := (maskPieces P).2
  [⟨4 * (u * r), u, false, 0, (2 ^ u : Nat) - 1⟩, ⟨8, 64, false, 0, (2 ^ 64 : Nat) - 1⟩, ⟨16 * P.τ, 4, false, 0, 2 * P.η⟩]

def zClaim (S : Shape) (P : Params) : Claim :=
  let n := 256 * (maskPieces P).2 + 256 * P.τ
  claim n (zPlace P) (zLines S P true) (zWords P)
    [.within ⟨4 * ((maskPieces P).1 * (maskPieces P).2), 0, 64, false⟩ ((List.range 256).map fun i => (n + i, P.β + 1, 2 * P.γ1 - P.β - 1))]

def zClaim' (S : Shape) (P : Params) : Claim :=
  let n := 256 * (maskPieces P).2 + 256 * P.τ
  let c := sign S.windowFlip * P.β
  claim n (zPlace P) (zLines S P false) (zWords P) (packed 0 ((maskPieces P).1 * (maskPieces P).2) n)
    ((List.range 256).map fun i => ((zSum S P i).map fun t => (t.1, zPlace P t.2), P.β + 1 - c, 2 * P.γ1 - P.β - 1 - c))

theorem zSum_lt (S : Shape) (P : Params) {i : Nat} (hi : i < 256) : ∀ t ∈ zSum S P i, t.2 < 256 * (maskPieces P).2 + 256 * P.τ := fun t ht => by
  rcases List.mem_append.1 ht with h | h
  · have := joined_lt hi t h; omega
  · exact (termSum_lt hi t h).2

theorem ordered_z (S : Shape) (P : Params) (c : Bool) : ordered (256 * (maskPieces P).2 + 256 * P.τ) (zLines S P c) = true :=
  ordered_block fun i hi v hv => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    exact zSum_lt S P hi t ht

theorem z_gives (S : Shape) {P : Params} (s further : Nat) (hP : Valid P) :
    Gives₂ (zClaim S P) (zClaim' S P) (z S.target s P further) := fun x h => by
  obtain ⟨u, r, hur, hc, hc', hγ, hu, k, hk⟩ : ∃ u r, maskPieces P = (u, r) ∧ bitlen (P.γ1 - 1 + P.γ1) = u * r ∧
      zBytes P.γ1 = 32 * (u * r) ∧ (2 ^ (u * r) = 2 * P.γ1 ∧ P.β < P.γ1) ∧ (∀ j, u * j % 64 + u ≤ 64) ∧
      ∃ k, u * k = 64 ∧ 4 * (u * r) * k = 256 * r := by
    rcases hP with rfl | rfl | rfl
    · exact ⟨2, 9, by decide, by decide, by decide, by decide, by omega, 32, rfl, rfl⟩
    · exact ⟨4, 5, by decide, by decide, by decide, by decide, by omega, 16, rfl, rfl⟩
    · exact ⟨4, 5, by decide, by decide, by decide, by decide, by omega, 16, rfl, rfl⟩
  have sz : (z S.target s P further).sig.inSizes = 32 * (u * r) :: 64 :: List.replicate P.τ 128 := by
    simp [z, sig, Sig.inSizes, Param.output, loose, aimed, scratch, Param.scratch, Shape.target, hc']
  have so : (z S.target s P further).sig.outSizes = [32 * (u * r), 8] := by rw [← hc']; rfl
  have w : (32 * (u * r) + 7) / 8 = 4 * (u * r) := by omega
  have dr : ∀ {os f}, Terms S.target P ((cut (32 * (u * r) :: 64 :: List.replicate P.τ 128) x).drop 2) os f →
      Terms S.target P (cut (List.replicate P.τ 128) (x.drop (4 * (u * r) + 8))) os f := fun h => by
    simpa only [cut, List.drop_succ_cons, List.drop_zero, List.drop_drop, w] using h
  rw [sz] at h ⊢; rw [so]
  obtain ⟨os, f, ht⟩ := h
  have rg : InRange x 0 (zWords P) := by
    simp only [zWords, hur]
    exact inRange_cons hk.1 (fun i _ => piece_full x 0 u i) (inRange_cons (r := 1) rfl (fun i _ => piece_full x _ 64 i)
      (by simpa using nibble_range hP (dr ht)))
  have val : ∀ (ν : Nat → Int) os f, Terms S.target P (cut (List.replicate P.τ 128) (x.drop (4 * (u * r) + 8))) os f →
      (∀ v < 256 * (maskPieces P).2 + 256 * P.τ, ν v = (zPlace P v).of x) → ∀ i < 256, sign S.windowFlip * P.β + sumTerms ν (zSum S P i) =
      P.γ1 - (Poly.map2 (· + ·) (bitUnpack (bytesOf x (32 * (u * r))) (P.γ1 - 1) P.γ1) (windowSum os f)).at i := fun ν os f ht a i hi => by
    simp only [zPlace, zSum, hur] at a ⊢
    rw [sumTerms_append, joined_eq (w := 0) (x := x) hu hi (fun j hj => by rw [Nat.zero_add, a j (by omega), ite_eq_left hj]),
      nibble_sum hP ht (fun v hv => by rw [a _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]) hi,
      at_map2 _ _ _ hi, bitUnpack_at _ _ _ hi, hc, List.drop_zero]
    rcases sign_cases S.windowFlip with c | c <;> rw [c] <;> omega
  obtain ⟨ν, a, d, p⟩ := claim_values (place := zPlace P) (ordered_z S P true) [] x
  refine ⟨ν, p rg nofun, fun y hy more os f ht => ?_⟩
  have ht := dr ht
  simp only [cut, List.getElem!_cons_zero, List.getElem!_cons_succ]
  have val := fun ν => val ν os f ht
  generalize Poly.map2 (· + ·) (bitUnpack (bytesOf x (32 * (u * r))) (P.γ1 - 1) P.γ1) (windowSum os f) = Z at *
  refine ⟨?_, fun b => ?_⟩
  · have e := hy _ (List.mem_cons_self ..)
    simp only [Fact.Holds, word_little, List.forall_mem_map, List.mem_range, Int.natCast_eq_zero] at e
    rw [w]; rw [hur] at e; refine e.trans (forall_congr' fun i => forall_congr' fun hi => ?_)
    have := d.at hi
    simp only [Line.eval, Lin.eval, val ν a i hi, hur] at this
    rw [this]; omega
  obtain ⟨ν', a', d', p'⟩ := claim_values (place := zPlace P) (ordered_z S P false) [] x
  have post := more ν' (p' rg ?_)
  · rw [bitPack_eq (x := fun i => (P.γ1 - Z.at i).toNat) fun i hi => by have := b i hi; rw [hc]; omega, hc]
    refine packed_bytes (w := 0) (fun i hi => ?_) (by simpa only [zClaim', claim, hur, Claim.Post] using post)
    have e := d'.at hi
    have := b i hi
    simp only [Line.eval, Lin.eval, val ν' a' i hi, hur] at e
    rw [e]; omega
  · simp only [List.forall_mem_map, List.mem_range]
    intro i hi
    rw [sumFields_map (ν := ν') fun t ht => a' _ (zSum_lt S P hi t ht)]
    have := val ν' a' i hi
    have := b i hi; omega

/-! ## hint -/

def w1Pieces (P : Params) : Nat × Nat := if P.γ2 = (q - 1) / 88 then (2, 3) else (4, 1)

/-- c·t₀ can reach γ₂. -/
def mayGrow (P : Params) : Bool := P.γ2 ≤ P.τ * 4096

/-- The hint for x and the high part; whether e is too large. -/
def hintSteps (γ : Nat) : List (List Step) :=
  [[.lt ⟨γ, []⟩ ⟨0, [(1, 0)]⟩, .ite ⟨0, [(1, 1)]⟩ ⟨1 - γ, []⟩ ⟨-γ, []⟩, .lt ⟨0, [(1, 0)]⟩ ⟨0, [(1, 3)]⟩, .lin ⟨0, [(1, 2), (1, 4)]⟩],
   [.lt ⟨0, [(1, 0)]⟩ ⟨γ, []⟩, .lt ⟨-γ, []⟩ ⟨0, [(1, 0)]⟩, .lin ⟨2, [(-1, 1), (-1, 2)]⟩]]

def hintPlace (P : Params) (v : Nat) : Field :=
  let u := (w1Pieces P).1; let r := (w1Pieces P).2
  if v < 256 then piece 0 32 v true else if v < 256 + 256 * r then piece 128 u (v - 256) else
    let v := v - (256 + 256 * r); piece (128 + 4 * (u * r) + 64 * (v / 256)) 16 (v % 256) true

def hintFree (P : Params) : Nat := 256 + 256 * (w1Pieces P).2 + 256 * P.τ

/-- High parts, e, x, hints, and the check on e. -/
def hintLines (S : Shape) (P : Params) : List Line :=
  let n := hintFree P
  block 256 (fun i => .lin ⟨0, joined (w1Pieces P).1 (w1Pieces P).2 256 i⟩ true false) ++
  (block 256 (fun i => .lin ⟨0, termSum P.τ (256 + 256 * (w1Pieces P).2) i (sign S.tailFlip)⟩ true false) ++
  (block 256 (fun i => .lin ⟨-sign S.lowFlip * S.low' P, [(sign S.lowFlip, S.σ i), (1, n + 256 + i)]⟩ true true) ++
  (block 256 (fun i => .fn 0 [n + 512 + i, n + i]) ++
  (block 256 (fun i => .fn 1 [n + 256 + i]) ++ [.any ((List.range 256).map (n + 1024 + ·))]))))

def hintClaim (S : Shape) (P : Params) : Claim :=
  let n := hintFree P
  let u := (w1Pieces P).1; let r := (w1Pieces P).2
  claim n (hintPlace P) (hintLines S P)
    [⟨128, 32, true, S.low' P - (P.γ2 - P.β - 1), S.low' P + (P.γ2 - P.β - 1)⟩, ⟨4 * (u * r), u, false, 0, (2 ^ u : Nat) - 1⟩,
      ⟨64 * P.τ, 16, true, -4096, 4096⟩]
    (.same [(1, ⟨4, 0, 64, false⟩)] ⟨0, ((List.range 256).map fun i => (1, n + 768 + i)) ++ if mayGrow P then [(1024, n + 1280)] else []⟩ ::
      packed 0 1 (n + 768)) [] (hintSteps P.γ2)

theorem halfwords {S : Shape} {τ : Nat} {x : List W} {w : Nat} {os f} (b : Below 4097 f)
    (h : Aimed τ 2 512 (S.target.tail f) os (cut (List.replicate τ 512) (x.drop w))) {j t : Nat} (hj : j < τ) (ht : t < 256) :
    (piece (w + 64 * j) 16 t true).of x = sign S.tailFlip * spread f (os.getD j 0 + t) ∧ (spread f (os.getD j 0 + t)).natAbs ≤ 4096 := by
  obtain ⟨e, o1, o2⟩ := aimed_at h hj
  rw [List.drop_drop] at e
  replace e : bytesOf (x.drop (w + 64 * j)) 512 = bytesAt (S.target.tail f) (2 * os.getD j 0) 512 := e
  have a := spread_le b (t := os.getD j 0 + t) (by omega)
  have u := tail_toNat S f (os.getD j 0 + t)
  rw [piece_field x _ 512 16 t true (by omega) (by omega), e, field_signed, digit_16, digit_bytesAt _ _ (by omega), digit_bytesAt _ _ (by omega),
    ← Nat.add_assoc, ← Nat.mul_add, u.1, u.2]
  rcases sign_cases S.tailFlip with c | c <;> rw [c] <;> split <;> omega

theorem count_bits (F : Nat → Nat) (p : Nat → Bool) : ∀ n, (∀ i < n, F i = if p i then 1 else 0) →
    ((List.range n).map fun i => (F i : Int)).sum = (((List.range n).filter p).length : Nat)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append, List.filter_append, List.length_append, count_bits F p n fun i hi => h i (by omega)]
    have := h n (by omega)
    cases c : p n <;> simp [c] at this ⊢ <;> omega

theorem hint_gives {S : Shape} {P : Params} (s further : Nat) (hP : Valid P) (hS : S.swaps = true)
    (o : ordered (hintFree P) (hintLines S P) = true) : (hintClaim S P).Gives (hint S.target s P further) := fun x h => by
  obtain ⟨u, r, hur, hc, hc', hγ, hu, k, hk⟩ : ∃ u r, w1Pieces P = (u, r) ∧ bitlen (w1Max P) = u * r ∧
      w1Bytes P = 32 * (u * r) ∧ P.β < P.γ2 ∧ (∀ j, u * j % 64 + u ≤ 64) ∧ ∃ k, u * k = 64 ∧ 4 * (u * r) * k = 256 * r := by
    rcases hP with rfl | rfl | rfl
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by omega, 32, rfl, rfl⟩
    · exact ⟨4, 1, by decide, by decide, by decide, by decide, by omega, 16, rfl, rfl⟩
    · exact ⟨4, 1, by decide, by decide, by decide, by decide, by omega, 16, rfl, rfl⟩
  have sz : (hint S.target s P further).sig.inSizes = 1024 :: 32 * (u * r) :: List.replicate P.τ 512 := by
    simp [hint, sig, Sig.inSizes, Param.output, Param.input, aimed, scratch, Param.scratch, hc']
  have so : (hint S.target s P further).sig.outSizes = [32, 8] := rfl
  rw [sz] at h ⊢; rw [so]
  simp only [hint, Hinting, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, List.drop_succ_cons, List.drop_zero, List.drop_drop,
    show (32 * (u * r) + 7) / 8 = 4 * (u * r) by omega, Nat.reduceAdd, Nat.reduceDiv] at h ⊢
  obtain ⟨ν, a, d, p⟩ := claim_values (place := hintPlace P) o (hintSteps P.γ2) x
  obtain ⟨l, os, f, hl, bl, bf, ht⟩ := h
  refine ⟨ν, p ?_ nofun, fun y hy l os f ⟨hl, bl, bf, ht⟩ => ?_⟩
  · simp only [hur]
    refine inRange_cons (r := 2) rfl (fun k hk => ?_) (inRange_cons hk.1 (fun i _ => piece_full x _ u i)
      (inRange_cons (r := 4) rfl (fun i hi => ?_) trivial))
    · have := bl _ (S.swaps_at hS hk).1
      rw [lanes32 x hk, hl k hk]
      rcases sign_cases S.lowFlip with c | c <;> rw [c] <;> omega
    · have := halfwords bf ht (j := i / 256) (t := i % 256) (by omega) (by omega)
      rw [show piece (0 + 128 + 4 * (u * r)) 16 i true = piece (128 + 4 * (u * r) + 64 * (i / 256)) 16 (i % 256) true by
        simp only [piece, Field.mk.injEq, and_true]; omega, this.1]
      rcases sign_cases S.tailFlip with c | c <;> rw [c] <;> omega
  simp only [hintPlace, hintFree, hur] at a
  simp only [hintLines, hur] at d
  rw [hintClaim, claim_post, List.forall_mem_cons] at hy
  generalize hintFree P = n at d hy
  generalize hH : simpleBitUnpack (bytesOf (x.drop 128) (32 * (u * r))) (w1Max P) = H
  have d1 := d.right (length_block ..)
  have d2 := d1.right (length_block ..)
  have d3 := d2.right (length_block ..)
  have d4 := d3.right (length_block ..)
  have d5 := d4.right (length_block ..) 0 _ rfl
  have v0 : ∀ i < 256, ν (n + i) = H.at i := fun i hi => by
    rw [d.left.at hi, ← hH, simpleBitUnpack_at _ _ hi, hc]
    simp only [Line.eval, Lin.eval, Int.zero_add]
    exact joined_eq hu hi fun j hj => by rw [a _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have v1 : ∀ i < 256, ν (n + 256 + i) = (windowSum os f).at i := fun i hi => by
    rw [d1.left.at hi, windowSum_at ht.1 _ hi]
    simp only [Line.eval, Lin.eval, Int.zero_add, termSum]
    rw [sumTerms_each _ _ (fun j => sign S.tailFlip * spread f (os.getD j 0 + i) + 0) _ fun j hj => ?_, sum_affine]
    · rcases sign_cases S.tailFlip with c | c <;> rw [c] <;> omega
    · rw [a _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (256 + 256 * r + 256 * j + i - (256 + 256 * r)) / 256 = j by omega,
        show (256 + 256 * r + 256 * j + i - (256 + 256 * r)) % 256 = i by omega, (halfwords bf ht hj hi).1, Int.add_zero]
  have small : ∀ i < 256, ((windowSum os f).at i).natAbs ≤ P.τ * 4096 := fun i hi => ht.1 ▸ windowSum_le bf hi os ht.2.1
  generalize windowSum os f = E at *
  have v2 : ∀ i < 256, ν (n + 512 + i) = l.at i + E.at i := fun i hi => by
    have σ := S.swaps_at hS hi
    have := d2.left.at hi
    simp only [Line.eval, Lin.eval, sumTerms, v1 i hi, a _ (show S.σ i < _ by omega), σ.1, ite_true, lanes32 x σ.1, hl _ σ.1, σ.2] at this
    rw [show n + 512 = n + 256 + 256 by omega, this]
    rcases sign_cases S.lowFlip with c | c <;> rw [c] <;> omega
  have v3 : ∀ i < 256, ν (n + 768 + i) = (hints P.γ2 l H E).at i ∧ ((hints P.γ2 l H E).at i = 0 ∨ (hints P.γ2 l H E).at i = 1) := fun i hi => by
    have := d3.left.at hi
    simp only [Line.eval, hintSteps, Small.eval, runSteps, Step.eval, Lin.eval, sumTerms, List.map_cons, List.map_nil, v0 i hi, v2 i hi,
      List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.getLastD_cons, List.getLastD_nil] at this
    rw [show n + 768 = n + 256 + 256 + 256 by omega, this, hints, at_poly _ hi]
    dsimp only
    split_ifs <;> omega
  have v4 : (Below P.γ2 E → ν (n + 1280) = 0) ∧ (¬ Below P.γ2 E → ν (n + 1280) = 1) := by
    have w : ∀ i < 256, ν (n + 1024 + i) = 0 ↔ (E.at i).natAbs < P.γ2 := fun i hi => by
      have := d4.left.at hi
      simp only [Line.eval, hintSteps, Small.eval, runSteps, Step.eval, Lin.eval, sumTerms, List.map_cons, List.map_nil, v1 i hi,
        List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.getLastD_cons, List.getLastD_nil] at this
      rw [show n + 1024 = n + 256 + 256 + 256 + 256 by omega, this]
      split_ifs <;> omega
    rw [show n + 1280 = n + 256 + 256 + 256 + 256 + 256 + 0 by omega, d5, Line.eval]
    simp only [List.all_eq_true, List.forall_mem_map, List.mem_range, beq_iff_eq]
    have : (∀ i < 256, ν (n + 1024 + i) = 0) ↔ Below P.γ2 E := forall_congr' fun i => forall_congr' fun hi => w i hi
    exact ⟨fun b => ite_eq_left (this.2 b), fun b => ite_eq_right (mt this.1 b)⟩
  have m := packed_holds (w := 0) (F := fun i => ((hints P.γ2 l H E).at i).toNat) (fun i hi => by have := v3 i hi; omega) hy.2
  rw [List.drop_zero, Nat.mul_one] at m
  have bit : ∀ i < 256, ((hints P.γ2 l H E).at i).toNat = if (little (bytesOf y 32)).testBit i then 1 else 0 := fun i hi => by
    have := digit_join (c := 1) (l := (List.range 256).map fun i => ((hints P.γ2 l H E).at i).toNat) (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      have := v3 j (List.mem_range.1 hj); omega) i
    rw [← m, digit, Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] at this
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at *
    split <;> omega
  refine ⟨poly_ext fun i hi => ?_, ?_⟩
  · have b := bit i hi
    have := (v3 i hi).2
    rw [ofMask_at _ hi]; cases c : (little (bytesOf y 32)).testBit i <;> simp only [c, ite_true, ite_false, Bool.false_eq_true] at b ⊢ <;> omega
  · have e := hy.1
    simp only [Fact.Holds, sumFields, word_little, Lin.eval, sumTerms_append] at e
    rw [sumTerms_each 1 _ (fun i => (((hints P.γ2 l H E).at i).toNat : Int)) _ (fun i hi => by have := v3 i hi; omega),
      count_bits _ _ _ bit] at e
    rw [places]
    by_cases g : mayGrow P = true
    · simp only [g, ite_true, sumTerms] at e
      split <;> rename_i c
      · have := v4.1 c; omega
      · have := v4.2 c; omega
    · have : Below P.γ2 E := fun i hi => by
        have := small i hi
        simp only [mayGrow, decide_eq_true_eq] at g; omega
      simp only [g, ite_false, sumTerms, Bool.false_eq_true] at e
      rw [ite_eq_left this]; omega

variable {S : Shape} {s further : Nat} {P : Params} {f : Fn}

deriving instance DecidableEq for Params
instance (P : Params) : Decidable (Valid P) := by unfold Math.Dsa.Valid; infer_instance

theorem r0_done (h : Valid P ∧ S.swaps = true ∧ ordered (256 + 256 * P.τ) (r0Lines S P) = true ∧ fits (r0 S.target s P further) = true)
    (m : (r0Claim S P).Met f) : Done (r0 S.target s P further) f :=
  (r0_gives s further h.1 h.2.1 h.2.2.1).use m (of_decide_eq_true h.2.2.2) _

theorem z_done (h : Valid P ∧ fits (z S.target s P further) = true) (m : (zClaim S P).Met f) (m' : (zClaim' S P).Met f) :
    Done (z S.target s P further) f := (z_gives S s further h.1).use m m' (of_decide_eq_true h.2) _

theorem hint_done (h : Valid P ∧ S.swaps = true ∧ ordered (hintFree P) (hintLines S P) = true ∧ fits (hint S.target s P further) = true)
    (m : (hintClaim S P).Met f) : Done (hint S.target s P further) f :=
  (hint_gives s further h.1 h.2.1 h.2.2.1).use m (of_decide_eq_true h.2.2.2) _

end PQ.Dsa
