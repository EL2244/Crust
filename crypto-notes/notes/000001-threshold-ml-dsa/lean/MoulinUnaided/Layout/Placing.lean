import MoulinUnaided.Layout.Rounds
/-! # The placing of the specification -/
noncomputable section
namespace MoulinUnaided.Layout
open Classical Finset MoulinUnaided.Box

/-- The kinds that tasks have. -/
def Kind.Valid : Kind → Prop | .batch nb => 1 ≤ nb ∧ nb ≤ 8 | _ => True
/-- The number of blocks. -/
def Kind.blocks : Kind → ℕ | .batch nb => nb | _ => 0
variable (k : Kind)

/-- The stacks before the last one that holds the row of an attempt. -/
def Kind.full : ℕ := (4 * k.blocks + 2) / 12
/-- Place number `w` among those that the rows with fixed places leave. -/
def Kind.gap (w : ℕ) : ℕ := match k with
  | .keygen => 6551 + w
  | .reshare => 9412 + w
  | .batch nb => if w < 1143 then 2946 + w else if w - 1143 < 28 * k.full then
      16384 * ((w - 1143) / 28) + 16356 + (w - 1143) % 28
    else 16384 * k.full + 1363 * (4 * nb + 3 - 12 * k.full) + (w - 1143 - 28 * k.full)
/-- The number of such places. -/
def Kind.gaps : ℕ := match k with
  | .keygen => 16384 - 6551
  | .reshare => 16384 - 9412
  | .batch nb => 1143 + 28 * k.full + (16384 - 1363 * (4 * nb + 3 - 12 * k.full))
/-- The places that the tag row and the cover rows take among them. -/
def Kind.rowed : ℕ := 2946 / k.c + 429 * (4 * k.blocks)
/-- The further stacks for cover rows. -/
def Kind.covers : ℕ := (k.rowed - k.gaps + 16383) / 16384
/-- The number of stacks. -/
def Kind.stacks : ℕ := k.full + 1 + k.covers
/-- The first ciphertext of stack `s`. -/
def Kind.first (s : ℕ) : ℕ := (3 + k.c) * min s (k.full + 1) + 4 * (s - (k.full + 1))
/-- The masks at each place of stack `s`. -/
def Kind.width (s : ℕ) : ℕ := if s ≤ k.full then k.c else 1
/-- The address of place `v` in ciphertext `j` of its stack. The keys come first, and the masks follow. -/
def Kind.atPlace (v j : ℕ) : ℕ := 16384 * (k.first (v / 16384) + j) + v % 16384
/-- The first place of the attempt's row. -/
def Tn.start (i : Tn) : ℕ := 16384 * ((Tn.no i + 3) / 12) + 1363 * ((Tn.no i + 3) % 12)
/-- The place of each row. -/
def Kind.rowAt : RowId → ℕ → ℕ
  | .tag, u => k.gap u
  | .cover i g, u => k.gap (2946 / k.c + 429 * Tn.no i + g + u)
  | .key b, u => if k = .reshare then 4502 + 5 * b + u else 3 * b + u
  | .tie g, u => 642 * g + u
  | .omega g, u => 4494 + 2 * g + u
  | .bits, u => 4502 + u
  | .tz x, u => 4503 + 4 * (2 * x.1 + x.2) + u
  | .gate i, u => Tn.start i + u
  | .cell i, u => Tn.start i + 1067 + u
  | .digit i g, u => Tn.start i + 1107 + g + u

/-- The first ciphertext of the copies. -/
def Kind.copies : ℕ := k.first k.stacks
/-- The first ciphertext of the pairs of masks. -/
def Kind.twinsAt : ℕ := k.copies + if k.blocks = 0 then 0 else 3
/-- The number of pairs whose left factor is no sign. -/
def Kind.blind : ℕ := match k with | .keygen => 7040 | _ => 11264 * k.blocks
/-- The pairs at each place that no row takes. -/
def Kind.each : ℕ := if k.rowed ≤ k.gaps then k.c else 1
/-- The pairs that such places hold. -/
def Kind.spare : ℕ := min k.blind (k.each * (k.gaps + 16384 * k.covers - k.rowed))
/-- The pairs of ciphertexts for the other pairs of masks. -/
def Kind.twins : ℕ := (k.blind - k.spare + 11264 * k.blocks + 16383) / 16384
/-- The address of a factor of pair number `t`. -/
def Kind.twinAt (t side : ℕ) : ℕ := if t < k.spare then k.atPlace (k.gap (k.rowed + t / k.each)) (t % k.each + 3 * side)
  else 16384 * (k.twinsAt + 2 * ((t - k.spare) / 16384) + side) + (t - k.spare) % 16384
/-- The number of a pair of masks. -/
def Factors.no : Factors → ℕ | .gm b i => 128 * b + i | .lc b g => 11264 * b + g
/-- The addresses that a formula gives. -/
def Kind.fixed : Name → Option ℕ
  | .mask (.key r u l) => k.atPlace (k.rowAt r u) l
  | .mask (.mask r i) => k.atPlace (k.rowAt r (i / k.c)) (3 + i % k.c)
  | .mask (.left τ) => k.twinAt τ.no 0
  | .mask (.right τ) => k.twinAt τ.no 1
  | .sign (.sg b g) => k.twinAt (k.blind + 11264 * b + g) 0
  | .mask (.sg b g) => k.twinAt (k.blind + 11264 * b + g) 1
  | .mask (.tw i) => k.twinAt (1408 + tritNo i) 0
  | .source i => k.twinAt (1408 + tritNo i) 1
  | .mask (.copy σ x) => some (16384 * (k.copies + x % 3) + (1363 * σ + x / 3))
  | _ => none

/-- The squared ciphertexts, and the number of new ones. -/
def Kind.squares : List ℕ × ℕ := match k with
  | .keygen => ([2, 3, 4], 1) | .reshare => ([], 0)
  | .batch 1 => ([6, 7, 8, 9], 13)
  | .batch 2 => ([7, 8, 10, 11, 12, 13, 15], 27)
  | .batch 3 => ([15, 17, 19], 45)
  | .batch 4 => ([11, 19, 21, 23, 25, 26], 59)
  | .batch 5 => ([13, 14, 23, 25, 27, 29, 31, 32], 73)
  | .batch 6 => ([16, 17, 27, 29, 31, 33, 35], 89)
  | .batch 7 => ([17, 19, 20, 33, 35, 37, 39, 41], 103)
  | .batch 8 => ([35, 37, 39, 41, 43, 45], 120)
  | .batch _ => ([], 0)
/-- The first new ciphertext after them. -/
def Kind.plainAt : ℕ := k.twinsAt + 2 * k.twins
/-- The number of ciphertexts. -/
def Kind.cts : ℕ := k.plainAt + k.squares.2
/-- The squared ciphertexts. -/
def Kind.squared : List ℕ := k.squares.1 ++ List.range' k.plainAt k.squares.2
/-- No formula gives this address to a name. -/
def Kind.Empty (a : ℕ) : Prop := ∀ x, x.Uses k → k.fixed x ≠ some a
/-- The number of values with no square and no row. -/
def Kind.plains : ℕ := match k with | .keygen => 5901 | .batch _ => 2946 | .reshare => 2952
/-- The number of such a value. -/
def Kind.plainNo : Place → ℕ
  | .inl p => if k = .keygen then spotNo p else if k = .reshare then spotNo p - 2943 else spotNo p - 2949
  | .inr l => if k = .keygen then 5895 + l else l
/-- An empty slot of a squared ciphertext that no such value takes. -/
def Kind.Free (a : ℕ) : Prop := a / 16384 ∈ k.squared ∧ k.Empty a ∧ k.plains ≤ Nat.count k.Empty a
/-- The first free slot of attempt `i`. -/
def Kind.tryAt (i : Tn) : ℕ := 21 * 11264 * k.blocks + 1929 * Tn.no i
/-- The number of the free slot of a sign. -/
def Kind.signNo : Sign → ℕ
  | .e b g j => 11264 * (21 * b + j) + g
  | .lc b g j => 11264 * (21 * b + 14 + j) + g
  | .bit (.U i j) p a => k.tryAt i + 46 * j + 2 * p + a
  | .nb i j => k.tryAt i + 552 + j
  | .bit (.cand (.try i c)) p a => k.tryAt i + 676 + 44 * c + 2 * p + a
  | .qm i j => 20 * i + j
  | .bit (.cand (.key c)) p a => 30720 + 44 * c + 2 * p + a
  | .sg .. => 0
/-- The place of a join's product among those of its level. -/
def joinNo (T : Finset (Fin 7)) : ℕ := let t := bitsOf T
  if Joins {5, 6} {3, 4} T then 3 * (t / 32 - 1) + (t % 32 / 8 - 1) else if Joins {1, 2} {0} T then 9 + (t / 2 - 1)
  else 7 * (t / 8 - 1) + (t % 8 - 1)
/-- The number of the free slot of a square mask, in the order of the openings. -/
def Kind.blindNo : Blind → ℕ
  | .pair (.U i j) p => k.tryAt i + 764 + 23 * j + p
  | .pair (.cand (.try i c)) p => k.tryAt i + 764 + 276 + 22 * c + p
  | .round (.th i j) r u s => k.tryAt i + 764 + ![320, 672, 1045, 1120, 1150] r + ![22, 11, 5, 2, 1] r * j + 2 * u + s
  | .round (.good (.try i c)) r u s =>
    k.tryAt i + 764 + ![606, 815, 1110, 1146, 1163] r + ![21, 10, 5, 2, 1] r * c + 2 * u + s
  | .join i c T => k.tryAt i + 764 + if Joins {3, 4, 5, 6} {0, 1, 2} T then 835 + 105 * c + joinNo T else 648 + 12 * c + joinNo T
  | .pair (.cand (.key c)) p => 30984 + 22 * c + p
  | .gram i => 30984 + 318 + i
  | .round (.good (.key c)) r u s => 30984 + ![132, 258, 445, 475, 487] r + ![21, 10, 5, 2, 1] r * c + 2 * u + s
  | .round (.cap x y) r u s => 30984 + ![493, 577, 617, 637, 645] r + ![21, 10, 5, 2, 1] r * (2 * x + y) + 2 * u + s
/-- The address `16384 k + c` of slot `c` of ciphertext `k`, for each name. -/
def Kind.address : Name → ℕ
  | .plain p => Nat.nth k.Empty (k.plainNo p)
  | .mask (.blind β) => Nat.nth k.Free (k.blindNo β)
  | .sign s => (k.fixed (.sign s)).getD (Nat.nth k.Free (k.signNo s))
  | x => (k.fixed x).getD 0

/-- The list of pairs. -/
def Kind.pairs : List (ℕ × ℕ) :=
  ((List.range k.stacks).flatMap fun s => (List.range (k.width s)).flatMap fun j =>
    (List.range 3).map fun l => (k.first s + l, k.first s + 3 + j)) ++
  (if k.blocks = 0 then [] else (List.range (k.full + 1)).flatMap fun s =>
    (List.range 3).map fun j => (k.first s + 3 + j, k.copies + j)) ++
  ((List.range k.twins).map fun g => (k.twinsAt + 2 * g, k.twinsAt + 2 * g + 1)) ++ k.squared.map fun j => (j, j)
/-- The placing of section 5.3 of specs/moulin-unaided-engine.md. -/
def placing : Placing where
  cts := k.cts
  pairs := k.pairs.map fun p => (.ofNat 176 p.1, .ofNat 176 p.2)
  spot x := (.ofNat 176 (k.address x / 16384), .ofNat 16384 (k.address x))
  pair p := .ofNat 192 (k.pairs.idxOf (k.address (p.sides k).1 / 16384, k.address (p.sides k).2 / 16384))
/-- The placing is sound for key generation, resharing and batches of 4 to 32 attempts. -/
def PlacingOk : Prop := ∀ k : Kind, k.Valid → (placing k).Ok k
end MoulinUnaided.Layout
