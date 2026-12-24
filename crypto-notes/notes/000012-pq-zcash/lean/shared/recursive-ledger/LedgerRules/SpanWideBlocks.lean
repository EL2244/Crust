import LedgerRules.SpanNarrowBlocks
/-! The wide (carry) block matrices that the decider reads and the key binds: a block that satisfies them is a true BLAKE3 compression with both output halves, and a selector. No adder. -/
set_option maxRecDepth 20000
namespace LedgerRules.BackendDecider.CarryBlocks
open Bits GeneratorSemantics BlakeCompression
/-- 32 column masks -/
abbrev M := List Nat
def mk (f : Nat → Nat) : M := (List.range 32).map f
def xr (a b : M) : M := mk fun i => a.getD i 0 ^^^ b.getD i 0
def ror (a : M) (n : Nat) : M := mk fun i => a.getD ((n % 32 + i) % 32) 0
def ofE (e : E) : M := mk (sym e)
/-- first gate, then A, B, C -/
abbrev Rw := Nat × M × M × M
/-- the carry word of addition j in column c of half-round h -/
def cy (h j c : Nat) : E := .var (4 * (if 6 * h + j = 83 then 94 else 6 * h + j) + c)
def sm (h j c : Nat) (x y : M) : M × Rw := let o := cy h j c; let s := ofE (.shl o); let a := xr x s; (xr a y, 1024 * h + 128 * j + 32 * c, a, xr y s, ofE (.xor o (.shl o)))
def step (r : Nat) (m : List M) (x : List M × List Rw) (u : St × Nat) : List M × List Rw := let t := u.1; let h := 2 * r + u.2 / 8; let c := u.2 / 2 % 4; let j := 3 * (u.2 % 2); let s := x.1
  let p := sm h j c (s.getD t.a []) (s.getD t.b []); let q := sm h (j + 1) c p.1 (m.getD t.x []); let s := s.set t.a q.1
  let s := s.set t.d (ror (xr (s.getD t.d []) (s.getD t.a [])) t.r1); let v := sm h (j + 2) c (s.getD t.c []) (s.getD t.d []); let s := s.set t.c v.1
  (s.set t.b (ror (xr (s.getD t.b []) (s.getD t.c [])) t.r2), p.2 :: q.2 :: v.2 :: x.2)
def run : Nat → Nat → List M → List M × List Rw → List M × List Rw
  | 0, _, _, x => x
  | n + 1, r, m, x => run n (r + 1) (wordOrder.map (m.getD · [])) (tab.zipIdx.foldl (step r m) x)
def selR (v : Nat) : Rw := (14336 + 32 * v, ofE (.bc (ix 167 (57 + v / 4))), ofE (.xor (.var (360 + v % 8)) (.var (2 * child (v / 2) + v % 2))), [])
def outR (s : List M) (i : Nat) : List Rw := [(15360 + 32 * i, [], [], xr (ofE (.var (368 + i))) (xr (s.getD i []) (s.getD (i + 8) []))), (15616 + 32 * i, [], [], xr (ofE (.var (380 + i))) (xr (s.getD (i + 8) []) (ofE (.var (352 + i)))))]
def rows (_ : Unit) : List Rw := let x := run 7 0 (m0.map ofE) (s0.map ofE, []); x.2 ++ ((List.range 24).map selR ++ (List.range 8).flatMap (outR x.1))
variable (k : ByteArray)
/-- row g of the three wide matrices, g = gate index -/
def SatW (z : Nat → BitVec 64) : Prop := let O := ko k; ∀ g < 16384, (Bits.ev z (kl k O[3]! g) && Bits.ev z (kl k O[4]! g)) = Bits.ev z (kl k O[5]! g)
def okR (O : Array Nat) (r : Rw) : Bool := r.1 + 32 ≤ 16384 && (List.range 32).all fun i => ok (kl k O[3]! (r.1 + i)) (r.2.1.getD i 0) && ok (kl k O[4]! (r.1 + i)) (r.2.2.1.getD i 0) && ok (kl k O[5]! (r.1 + i)) (r.2.2.2.getD i 0)
def wideEq : Bool := let O := ko k; (par (okR k O) (rows ()).toArray).all id
/-- all other rows are empty (for fullness; no theorem reads it) -/
def wideRest : Bool := let O := ko k; let u := (rows ()).map (·.1 / 32); (List.range 512).all fun b => u.contains b || [3, 4, 5].all fun q => kw k (O[q]! + 32 * b) = kw k (O[q]! + 32 * b + 32)
/-- the lists in the form of RecursiveVerifier.RowsW, and the test of its two side conditions -/
def klW (q g : Nat) : List Nat := if q < 3 ∧ g < 16384 then kl k (ko k)[3 + q]! g else []
def wideLt : Bool := let O := ko k; (par (fun y => (List.range 64).all fun i => let g := y % 256 * 64 + i; let l := kl k O[3 + y / 256]! g; l.all (· < 16384) && (g / 128 % 8 < 6 || l.isEmpty)) (List.range 768).toArray).all id
variable (z : Nat → BitVec 64)
def vl (a : M) : W := (BitVec.ofBoolListLE ((List.range 32).map fun i => phi z (a.getD i 0) 16384)).setWidth 32
def Hd (r : Rw) : Prop := vl z r.2.1 &&& vl z r.2.2.1 = vl z r.2.2.2
/-- words 190..193 hold the second half, when bit 56 of word 167 is set -/
def HiW : Prop := (z 167).getLsbD 56 = true → halves z 380 8 = (List.range 8).map fun i => BlakeCompression.rd (rounds 7 (halves z 352 8 ++ IV.take 4 ++ [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16)) (i + 8) ^^^ BlakeCompression.rd (halves z 352 8) i
def WB : Prop := Block.HashRel z ∧ Block.SelRel z ∧ HiW z
variable {z k}
attribute [local irreducible] phi
theorem vl_bit (a) {i} (h : i < 32) : (vl z a).getLsbD i = phi z (a.getD i 0) 16384 := by
  simp [vl, BitVec.getLsbD_ofBoolListLE, h, -BitVec.getLsbD_eq_getElem]
attribute [local irreducible] vl
theorem mk_get (f) {i} (h : i < 32) : (mk f).getD i 0 = f i := by simp [mk, h]
theorem vl_nil : vl z [] = 0#32 := BitVec.eq_of_getLsbD_eq fun i h => by rw [vl_bit _ h]; simp [phi_zero]
theorem vl_xr (a b) : vl z (xr a b) = vl z a ^^^ vl z b := BitVec.eq_of_getLsbD_eq fun i h => by rw [BitVec.getLsbD_xor, vl_bit _ h, vl_bit _ h, vl_bit _ h, xr, mk_get _ h, phi_xor]
theorem vl_E (e) : vl z (ofE e) = val z e := BitVec.eq_of_getLsbD_eq fun i h => by rw [vl_bit _ h, ofE, mk_get _ h, sym_val z e i h]
theorem vl_ror (a n) : vl z (ror a n) = (vl z a).rotateRight n := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [vl_bit _ hi, ror, mk_get _ hi, ← vl_bit _ (by omega), BitVec.getLsbD_rotateRight]
  by_cases h : i < 32 - n % 32
  · simp [h, Nat.mod_eq_of_lt (show n % 32 + i < 32 by omega)]
  · simp only [h, hi, decide_true, Bool.true_and]; congr 1; omega
theorem vl_rd (s : List M) (i) : vl z (s.getD i []) = BlakeCompression.rd (s.map (vl z)) i := by
  simp only [BlakeCompression.rd, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s[i]?; exact vl_nil; rfl
theorem carry {x y o : W} (h : (x ^^^ o <<< 1) &&& (y ^^^ o <<< 1) = o ^^^ o <<< 1) : x ^^^ o <<< 1 ^^^ y = x + y := by
  let c : Nat → Bool := fun | 0 => false | i + 1 => o.getLsbD i
  have e : ∀ i < 32, (o <<< 1).getLsbD i = c i := fun i l => by cases i <;> simp [c, l, -BitVec.getLsbD_eq_getElem]
  have := (Word.carry_iff x y false c 32).1 ⟨rfl, fun i l => by
    have := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, e i l] at this; rw [this, Bool.xor_comm]⟩
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  rw [BitVec.getLsbD_add l, BitVec.getLsbD_xor, BitVec.getLsbD_xor, e i l, this i l.le, Bool.xor_assoc, Bool.xor_comm (y.getLsbD i)]
theorem sm_ok {h j c x y} (u : Hd z (sm h j c x y).2) : vl z (sm h j c x y).1 = vl z x + vl z y := by
  simp only [Hd, sm, vl_xr, vl_E, val] at u ⊢; exact carry u
def stV (m s : List W) (t : St) : List W := let s := s.set t.a (BlakeCompression.rd s t.a + BlakeCompression.rd s t.b + BlakeCompression.rd m t.x); let s := s.set t.d ((BlakeCompression.rd s t.d ^^^ BlakeCompression.rd s t.a).rotateRight t.r1)
  let s := s.set t.c (BlakeCompression.rd s t.c + BlakeCompression.rd s t.d); s.set t.b ((BlakeCompression.rd s t.b ^^^ BlakeCompression.rd s t.c).rotateRight t.r2)
attribute [local irreducible] sm ror xr ofE
theorem step_ok {r m x u} (h : ∀ y ∈ (step r m x u).2, Hd z y) : (∀ y ∈ x.2, Hd z y) ∧ (step r m x u).1.map (vl z) = stV (m.map (vl z)) (x.1.map (vl z)) u.1 := by
  simp only [step, List.forall_mem_cons] at h
  exact ⟨h.2.2.2, by simp only [step, stV, List.map_set, vl_ror, vl_xr, sm_ok h.1, sm_ok h.2.1, sm_ok h.2.2.1, vl_rd]⟩
theorem g_eq (m s a b c d x y) : g s a b c d (BlakeCompression.rd m x) (BlakeCompression.rd m y) = stV m (stV m s ⟨a, b, c, d, x, 16, 12⟩) ⟨a, b, c, d, y, 8, 7⟩ := rfl
attribute [local irreducible] step stV g
theorem round_eq (m s) : tab.foldl (stV m) s = BlakeCompression.round s m := by simp only [BlakeCompression.round, g_eq, tab, List.foldl]
theorem fold_ok {r m} : ∀ (l : List (St × Nat)) x, (∀ y ∈ (l.foldl (step r m) x).2, Hd z y) → (∀ y ∈ x.2, Hd z y) ∧ (l.foldl (step r m) x).1.map (vl z) = (l.map (·.1)).foldl (stV (m.map (vl z))) (x.1.map (vl z))
  | [], _, h => ⟨h, rfl⟩
  | _ :: l, _, h => have a := fold_ok l _ h; have b := step_ok a.1; ⟨b.1, by rw [List.foldl_cons, a.2, b.2]; rfl⟩
theorem run_ok : ∀ n r m x, (∀ y ∈ (run n r m x).2, Hd z y) → (∀ y ∈ x.2, Hd z y) ∧ (run n r m x).1.map (vl z) = rounds n (x.1.map (vl z)) (m.map (vl z))
  | 0, _, _, _, h => ⟨h, rfl⟩
  | n + 1, _, m, _, h => have a := run_ok n _ _ _ h; have b := fold_ok _ _ a.1; ⟨b.1, by
    rw [run, a.2, b.2, List.zipIdx_map_fst, List.map_map, show vl z ∘ (m.getD · []) = BlakeCompression.rd (m.map (vl z)) from funext (vl_rd m), round_eq]; rfl⟩
attribute [local irreducible] kl ko ok run
theorem okR_hd (s : SatW k z) {r} (c : okR k (ko k) r = true) : Hd z r := BitVec.eq_of_getLsbD_eq fun i l => by
  simp only [okR, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at c
  have := s (r.1 + i) (by omega); obtain ⟨⟨a, b⟩, d⟩ := c.2 i l
  rwa [ok_ev z a, ok_ev z b, ok_ev z d, ← vl_bit _ l, ← vl_bit _ l, ← vl_bit _ l, ← BitVec.getLsbD_and] at this
theorem of_halves {a b : BitVec 64} (h : ∀ p < 2, a.extractLsb' (32 * p) 32 = b.extractLsb' (32 * p) 32) : a = b := BitVec.eq_of_getLsbD_eq fun i l => by
  have := congrArg (·.getLsbD (i % 32)) (h (i / 32) (by omega))
  simpa only [BitVec.getLsbD_extractLsb', show i % 32 < 32 by omega, decide_true, Bool.true_and, Nat.div_add_mod] using this
/-- ROWS => CALL -/
theorem wide_wb (e : wideEq k = true) (s : SatW k z) : WB z := by
  simp only [wideEq, par, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, List.all_eq_true, Function.comp, id] at e
  replace e := fun r m => okR_hd s (e r m)
  simp only [rows, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, outR, List.forall_mem_cons] at e
  obtain ⟨e1, e2, e3⟩ := e; have f := (run_ok _ _ _ _ e1).2
  rw [List.map_map, List.map_map, show vl z ∘ ofE = val z from funext vl_E, Block.m0_val, Block.s0_val] at f
  have x (a b : W) : (0#32 &&& 0#32 = a ^^^ b) ↔ a = b := by rw [BitVec.and_self, eq_comm, BitVec.xor_eq_zero_iff]
  simp only [Hd, vl_nil, vl_xr, vl_E, vl_rd, val, x, f, selR] at e2 e3
  refine ⟨List.map_inj_left (f := fun i => hv z (368 + i)) |>.2 fun i m => (e3 i (List.mem_range.1 m)).1, fun u l b => of_halves fun p q => ?_, fun b => ?_⟩
  · have := e2 (2 * u + p) (by omega); have c : child u < 256 := by unfold child; split <;> omega
    rw [Nat.mod_eq_of_lt (by unfold ix; omega), Block.col_ix z _ _ (by omega), show (2 * u + p) / 4 = u / 2 by omega, b, Block.ones_and, ite_eq_left rfl, BitVec.xor_eq_zero_iff, show (2 * u + p) / 2 = u by omega, hv, hv,
      show (360 + (2 * u + p) % 8) / 2 % 256 = 180 + u % 4 by omega, show (360 + (2 * u + p) % 8) % 2 = p by omega, show (2 * child u + (2 * u + p) % 2) / 2 % 256 = child u by omega, show (2 * child u + (2 * u + p) % 2) % 2 = p by omega] at this
    exact this
  · have iv : Block.iv z = IV := by unfold Block.iv Block.oneBit; simp [b]
    rw [iv] at e3
    refine List.map_inj_left (f := fun i => hv z (380 + i)) |>.2 fun i m => have m := List.mem_range.1 m; (e3 i m).2.1.trans ?_
    congr 1; match i, m with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem satW (h : ∀ g < 16384, (Bits.ev z (klW k 0 g) && Bits.ev z (klW k 1 g)) = Bits.ev z (klW k 2 g)) : SatW k z := fun g l => by simpa [klW, l] using h g l
theorem klW_ok (e : wideLt k = true) (q g) : (∀ c ∈ klW k q g, c < 16384) ∧ (6 ≤ g / 128 % 8 → klW k q g = []) := by
  simp only [wideLt, par, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, List.all_eq_true, Function.comp, id, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at e
  unfold klW; split; swap; exact ⟨nofun, fun _ => rfl⟩
  have := e (256 * q + g / 64) (by omega) (g % 64) (by omega)
  rw [show (256 * q + g / 64) / 256 = q by omega, show (256 * q + g / 64) % 256 * 64 + g % 64 = g by omega] at this
  exact ⟨this.1, fun l => this.2.resolve_left (by omega)⟩
#print axioms wide_wb
#print axioms klW_ok
end LedgerRules.BackendDecider.CarryBlocks
