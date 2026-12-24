import RecursiveNode.PlainLeafFrame
/-! The glue of lk and ra around their regions, for one cell of two rows: kw = H_kt(kd_0, kd_1), kd_n = BLAKE3(tag block, 320 words t1_n); cd, ct = chaining values after the tag blocks. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
section
variable {α : Type} (f : Nat → Nat → Nat → D α → D α → D α → D α) (iv cd ct : D α) (m : Nat → D α)
def ck1 (t : Nat) : Nat → Nat → Nat → D α → D α
  | 0, a, s, k => f t 64 (s + 2) k (m a) (m (a + 1))
  | n + 1, a, s, k => ck1 t n (a + 2) 0 (f t 64 s k (m a) (m (a + 1)))
def kdG (a : Nat) : D α := f 0 64 12 iv (f 0 64 4 iv (ck1 f m 0 14 a 0 cd) (ck1 f m 1 15 (a + 30) 1 iv)) (ck1 f m 2 8 (a + 62) 1 iv)
def kwG : D α := f 0 64 10 ct (kdG f iv cd m 0) (kdG f iv cd m 80)
/-- kw, t1_0, t1_1; ra: for each row kd, its number, f; lk: the words h twice (region, file) -/
def tieP (c : Nat → α) (row : Bool) : List α := (kwG f iv cd ct m :: (List.range 160).map m).flatMap D.l ++
  if row then [0, 1].flatMap fun n => (kdG f iv cd m (80 * n)).l ++ c ((n + 1) * 65536) :: (m 160).l else let h := ((List.range' 160 192).map m).flatMap D.l; h ++ h
end
def tieS (cd ct : Dg) (row : Bool) : Stm := ⟨[], [], tieP fT (mapD cs (LedgerRules.ChainCircuits.encW LedgerRules.ChainCircuits.ByteBridge.IV)) (mapD cs cd) (mapD cs ct) (fun i => v4 (4 * i)) (fun x => cs (n64 x)) row⟩
end CompiledCircuits.FrameRows
