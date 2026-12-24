import Witnesses.Shard
/-! The data of the pruned chain, and the facts about its hashes that the kernel evaluates. -/
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
deriving instance DecidableEq for Shd
def C : CEnv := env 48 0
def s0 : List Nat := [0, 0, 0, 0, 0]
def N : List Dg := table.map (·.2)
def key (i : Nat) : Dg := N.getD i Z
theorem N_good : N.length = 258 ∧ N.Nodup ∧ ∀ x ∈ N, x ≠ Z ∧ shd 5 x = s0 := by decide +kernel

def leafOf (nf : Dg) : Dg := ev C.G (leafQ (outCm 48 0 nf) 0 0 0 0)
def closeN : Nat → Nat → Shd → Shd | 0, _, x => x | n+1, t, x => closeN n (t + 1) (x.close t)
/-- transaction i, with two zero-value notes -/
def sp (i h : Nat) (rt : Dg) : Spec :=
  ⟨48, (table.getD (2 * i) (0, Z)).1, (table.getD (2 * i + 1) (0, Z)).1, h, 0, false, fun _ => (false, Z), rt, key (2 * i), key (2 * i + 1)⟩
def zl : Dg := Zl C.G
def early (i : Nat) : Shd := ⟨0, zl, [(zl, 0, 8), (zl, 0, 0)], 0, (N.take (2 * i)).map (·, 11)⟩
fast_copies zl leafOf hN hL lvI
theorem empty_clean : ∀ d < 8, ∀ a ∈ lfI (Z, Z, Z) :: lvI C.G d (Z, Z, Z) (hL C.G (Z, Z, Z)), ∀ b ∈ hon C.G 80 5 d [], ¬ Clash C.G a b := by
  unfold Clash; fast_hash; decide +kernel
theorem zl_ne : zl ≠ Z := by fast_hash; decide +kernel
def ZZZ : Lvl := (Z, Z, Z)
/-- the path of y in the trie of L -/
def pathOf (L : List Dg) (y : Dg) : XW :=
  let n := ((List.range 81).find? fun j => (sub 5 y L j).length ≤ 3).getD 0
  ⟨n, ((sub 5 y L n).getD 0 Z, (sub 5 y L n).getD 1 Z, (sub 5 y L n).getD 2 Z),
    fun i => if 5 ≤ i ∧ i < 5 + n then sibs C.G (kids C.G (85 - i) i (sub 5 y L (i - 5))) (digit y i) else ZZZ⟩
def rs (i : Nat) : Dg := RR C 5 (N.take i)
def ws (i : Nat) : XW := pathOf (N.take i) (key i)
fast_copies rs ws E
def item : CItem := ⟨s0, 16, rs 16, 5, 80, 16, rs, key, ws⟩
def aged : Shd := ⟨0, zl, [200, 192, 184, 176, 168, 160, 152, 144].map fun h => (zl, 0, h), 0, (N.take 256).map (·, 11)⟩
theorem aged_eq : closeN 192 11 (early 128) = aged := by fast_hash; decide +kernel
/-- insertion i is a step, and its inputs collide neither with those of the trie nor with those of an empty node -/
def Good (i : Nat) : Prop := X C.G 5 80 (rs i) (key i) (ws i) ∧
  rs (i + 1) = reroot C.G 5 (ws i).n (key i) (ws i).p (newSub C.G (5 + (ws i).n) (ws i).leaf (key i)) (ws i).n ∧
  ¬ CollL C.G 5 (key i) (N.take i) (ws i) ∧ ∀ j < 85, ¬ (5 ≤ j ∧ j < 5 + (ws i).n) ∨
    ∀ a ∈ lvI C.G (digit (key i) j) ((ws i).p j) (Zl C.G), ∀ n < 3, ¬ Clash C.G a ((E C.G n).l ++ (E C.G n).l)
theorem g0 : Good 0 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g1 : Good 1 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g2 : Good 2 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g3 : Good 3 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g4 : Good 4 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g5 : Good 5 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g6 : Good 6 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g7 : Good 7 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g8 : Good 8 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g9 : Good 9 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g10 : Good 10 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g11 : Good 11 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g12 : Good 12 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g13 : Good 13 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g14 : Good 14 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem g15 : Good 15 := by unfold Good X PathOk CollL Clash; fast_hash; decide +kernel
theorem unused_clean : ∀ d < 8, ∀ a ∈ lvI C.G d ZZZ (Zl C.G), ∀ n < 3, ¬ Clash C.G a ((E C.G n).l ++ (E C.G n).l) := by
  unfold Clash; fast_hash; decide +kernel
theorem item_facts : aged.root = rs 0 ∧ rs 16 ≠ Z ∧ keys aged.key 16 = keys key 16 := by fast_hash; decide +kernel
def late : Shd := ⟨16, rs 16, [264, 256, 248, 240, 232, 224, 216, 208].map fun h => (rs 16, 16, h), 16, ((N.take 256).drop 16).map (·, 11)⟩
theorem late_eq : closeN 67 203 { aged with F := 16, root := rs 16 } = late := by fast_hash; decide +kernel
/-- the root of the note tree, from the 16 subtrees of depth 4 that hold its leaves -/
def R1' : Dg := pad C (tree C 4 (subroots.getD · Z) 0) 8 40
def Sub (i : Nat) : Prop := tree C 4 (((N.take 256).map leafOf).getD · (ev C.G emptyQ)) (2 ^ 4 * i) = subroots.getD i Z
theorem t0 : Sub 0 := by unfold Sub; fast_hash; decide +kernel
theorem t1 : Sub 1 := by unfold Sub; fast_hash; decide +kernel
theorem t2 : Sub 2 := by unfold Sub; fast_hash; decide +kernel
theorem t3 : Sub 3 := by unfold Sub; fast_hash; decide +kernel
theorem t4 : Sub 4 := by unfold Sub; fast_hash; decide +kernel
theorem t5 : Sub 5 := by unfold Sub; fast_hash; decide +kernel
theorem t6 : Sub 6 := by unfold Sub; fast_hash; decide +kernel
theorem t7 : Sub 7 := by unfold Sub; fast_hash; decide +kernel
theorem t8 : Sub 8 := by unfold Sub; fast_hash; decide +kernel
theorem t9 : Sub 9 := by unfold Sub; fast_hash; decide +kernel
theorem t10 : Sub 10 := by unfold Sub; fast_hash; decide +kernel
theorem t11 : Sub 11 := by unfold Sub; fast_hash; decide +kernel
theorem t12 : Sub 12 := by unfold Sub; fast_hash; decide +kernel
theorem t13 : Sub 13 := by unfold Sub; fast_hash; decide +kernel
theorem t14 : Sub 14 := by unfold Sub; fast_hash; decide +kernel
theorem t15 : Sub 15 := by unfold Sub; fast_hash; decide +kernel
def last : Spec := sp 128 208 R1'
def u0 : XW := pathOf (N.take 16) (key 256)
def u1 : XW := pathOf (N.take 16) (key 257)
def clr : Clr := ⟨true, false, 5, key 256, rs 16, key 257, Z, u0, u00⟩
def evid : CE := ⟨some clr, rs 16, rs 16, 16, 16, .node last.cell clr, .raw u1⟩
fast_copies last u0 u1 tdQ clM
theorem paths : X C.G 5 17 (rs 16) (key 256) u0 ∧ X C.G 5 80 (rs 16) (key 257) u1 ∧ ¬ CollL C.G 5 (key 256) (N.take 16) u0 ∧
    ¬ CollL C.G 5 (key 257) (N.take 16) u1 ∧ 0 < u0.n ∧ 0 < u1.n := by unfold X PathOk CollL Clash; fast_hash; decide +kernel
theorem digests : Cell.H C.G "st" last.x.l ≠ Cell.H C.G "st" (clM 5 (Cell.H C.G "st" last.x.l) (key 256) (rs 16) (key 257) Z) ∧
    ev C.G (tdQ last.u) ≠ Z := by fast_hash; decide +kernel
end Link.Witness
