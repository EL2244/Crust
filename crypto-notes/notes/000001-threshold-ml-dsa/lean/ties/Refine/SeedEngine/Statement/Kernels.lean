import Refine.SeedEngine.Statement.Readings
import Rust.SeedEngineDraw.Funs
/-! # The kernels that sum numbers times weights

A kernel adds, for each lane and each coordinate c under M, the numbers of eight seeds times coordinate c of their weights. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset

/-- The calls on numbers of one size compute modulo this size. -/
structure Numbers {ty : UScalarTy} (inst : draw.kernels.Number (UScalar ty)) : Prop where
  zero : ∃ x, inst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default = ok x ∧ x.val = 0
  clone : ∀ x, inst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x
  cut : ∀ x, inst.cut x ⦃ r => r.val = x.val % 2 ^ ty.numBits ⦄
  wide : ∀ x, inst.wide x ⦃ r => r.val = x.val ⦄
  times_plus : ∀ x w s, inst.times_plus x w s ⦃ r => r.val = (s.val + x.val * w.val) % 2 ^ ty.numBits ⦄

/-- Coordinate c of the weight of seed g. -/
def weightAt (w : Array (Array U64 8#usize) 8#usize) (g c : ℕ) : ℕ := (w.val[g]!.val[c]!).val
/-- The place of the sum of lane i and coordinate c, in blocks of W lanes. -/
def blockAt (M W c i : ℕ) : ℕ := M * W * (i / W) + W * c + i % W

/-- **narrow** adds to the sums of all lanes of the blocks that count lanes meet, and leaves the later sums. Seed g has its numbers from
place g room on. -/
def Narrow : Prop := Numbers U16.Insts.Seed_engineDrawKernelsNumber ∧ Numbers U32.Insts.Seed_engineDrawKernelsNumber ∧
  Numbers U64.Insts.Seed_engineDrawKernelsNumber ∧
  ∀ {ty : UScalarTy} (inst : draw.kernels.Number (UScalar ty)), Numbers inst → ∀ (M W room count : Usize) (sums x : Slice (UScalar ty)) w,
    let lanes := W.val * ((count.val + W.val - 1) / W.val)
    0 < W.val → W.val ∣ room.val → M.val ≤ 8 → count.val ≤ room.val → M.val * W.val ≤ Usize.max → 8 * room.val ≤ x.val.length →
    M.val * room.val ≤ sums.val.length → draw.kernels.narrow M W inst sums x room w count ⦃ r => r.val.length = sums.val.length ∧
      (∀ c < M.val, ∀ i < lanes, (nats r.val)[blockAt M.val W.val c i]! = ((nats sums.val)[blockAt M.val W.val c i]! +
        ∑ g ∈ range 8, (nats x.val)[g * room.val + i]! * weightAt w g c) % 2 ^ ty.numBits) ∧
      ∀ j, M.val * lanes ≤ j → r.val[j]! = sums.val[j]! ⦄

/-- The place of the short parts of lane l. -/
def quarter (l : ℕ) : ℕ := 4 * (l % 4) + l / 4
/-- The short parts of a cell are bits 0 to 15 and bits 32 to 47 of its numbers. -/
def IsCell (c : draw.kernels.Cell) : Prop := ∀ l < 16, (nats c.low.val)[quarter l]! = (nats c.all.val)[l]! % 2 ^ 16 ∧
  (nats c.high.val)[quarter l]! = (nats c.all.val)[l]! / 2 ^ 32 % 2 ^ 16
/-- The sum of lane l. -/
def totalAt (t : draw.kernels.Total) (l : ℕ) : ℕ := (nats t.all.val)[l]! + 2 ^ 32 * (nats t.high.val)[quarter l]!
instance : Inhabited draw.kernels.Cell := ⟨⟨default, default, default⟩⟩
instance : Inhabited draw.kernels.Total := ⟨⟨default, default⟩⟩

/-- **The kernel for numbers of eight bytes** works modulo 2^48 on blocks of 16 lanes, two blocks at a time. split writes the cells of one
seed and leaves all others. -/
def WideSums : Prop := draw.kernels.Cell.Insts.CoreDefaultDefault.default ⦃ IsCell ⦄ ∧
  draw.kernels.Total.Insts.CoreDefaultDefault.default ⦃ t => ∀ l, totalAt t l = 0 ⦄ ∧
  (∀ t (l : Usize), l.val < 16 → draw.kernels.Total.lane t l ⦃ r => r.val = totalAt t l.val % 2 ^ 64 ⦄) ∧
  ∀ (cells : Slice (Array draw.kernels.Cell 8#usize)) (count : Usize),
    (∀ (g : Usize) (x : Slice U64), let blocks := (count.val + 15) / 16
      g.val < 8 → blocks ≤ cells.val.length → 16 * blocks ≤ x.val.length → draw.kernels.split cells g x count ⦃ r =>
        r.val.length = cells.val.length ∧ ∀ b < cells.val.length, ∀ k < 8, if b < blocks ∧ k = g.val then
          IsCell r.val[b]!.val[k]! ∧ r.val[b]!.val[k]!.all.val = (x.val.drop (16 * b)).take 16 else r.val[b]!.val[k]! = cells.val[b]!.val[k]! ⦄) ∧
    ∀ (M : Usize) (sums : Slice draw.kernels.Total) w, let blocks := 2 * ((count.val + 31) / 32)
      M.val ≤ 8 → blocks ≤ cells.val.length → M.val * blocks ≤ sums.val.length → (∀ b < blocks, ∀ g < 8, IsCell cells.val[b]!.val[g]!) →
      draw.kernels.wide M sums cells w count ⦃ r => r.val.length = sums.val.length ∧
        (∀ b < blocks, ∀ c < M.val, ∀ l < 16, totalAt r.val[M.val * b + c]! l ≡ totalAt sums.val[M.val * b + c]! l +
          ∑ g ∈ range 8, (nats cells.val[b]!.val[g]!.all.val)[l]! * weightAt w g c [MOD 2 ^ 48]) ∧
        ∀ j, M.val * blocks ≤ j → r.val[j]! = sums.val[j]! ⦄

end Refine.SeedEngine
