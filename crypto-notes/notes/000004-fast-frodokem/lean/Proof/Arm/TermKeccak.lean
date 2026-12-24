import Proof.Arm.TermLanes
import Proof.Arm.TermSeg
import Proof.Frodo.Contracts
import Proof.Frodo.KeccakTerm

/-!
# Rounds of Keccak in a symbolic run

`kx` and `kq` read a term of a run as a term of `Proof/Frodo/KeccakTerm.lean`: the word of a
general register, and either half of a vector register. A table gives the terms at which the
reading stops. `lazy` is a state in general registers with the rotations of a round put off, and
`paired` a state in one half of the vector registers, with the parities of its columns.
`roundOk`, and `pairOk` or `lowOk`, check that a block is a round of either.
-/

namespace FrodoAsm.Arm.Term

open Keccak FrodoAsm.Frodo

/-! ## Terms as terms of Keccak -/

/-- The entry of a term in a table. -/
def entry (t : T) : List (T × KT) → Option KT
  | [] => none
  | p :: ps => cond (t.beq p.1) (some p.2) (entry t ps)

/-- A function of two optional terms. -/
def both (f : KT → KT → KT) (a b : Option KT) : Option KT :=
  match a with
  | some x => match b with | some y => some (f x y) | none => none
  | none => none

/-- The term of a word of 64 bits. -/
def kx (tb : List (T × KT)) : T → Option KT
  | .opx .eor k a b => both (fun x y => .xor x (y.ror k)) (kx tb a) (kx tb b)
  | .opx .bic k a b => both (fun x y => .bic x (y.ror k)) (kx tb a) (kx tb b)
  | .opx .ror k a _ => (kx tb a).map fun x => x.ror k
  | t => entry t tb

/-- Whether `d` is `n` shifted left by `64 - k` in each half. -/
def shifted (k : Nat) (d n : T) : Bool :=
  match d with
  | .opq .shl64 j a _ _ => Nat.blt 0 j && Nat.blt j 64 && Nat.beq k (64 - j) && a.beq n
  | .opq .add64 _ a b _ => Nat.beq k 63 && a.beq n && b.beq n
  | _ => false

/-- The term of a half of a word of 128 bits. -/
def kq (tx tq : List (T × KT)) : T → Option KT
  | .opq .eor _ a b _ => both .xor (kq tx tq a) (kq tx tq b)
  | .opq .bic _ a b _ => both .bic (kq tx tq a) (kq tx tq b)
  | .opq .bcax _ a b c => both .xor (kq tx tq a) (both .bic (kq tx tq b) (kq tx tq c))
  | .opq .eor3 _ a b c => both .xor (both .xor (kq tx tq a) (kq tx tq b)) (kq tx tq c)
  | .opq .rax1 _ a b _ => both (fun x y => .xor x (.rol y 1)) (kq tx tq a) (kq tx tq b)
  | .opq .xar k a b _ => both (fun x y => (KT.xor x y).ror k) (kq tx tq a) (kq tx tq b)
  | .opq .sri64 k d n _ => cond (shifted k d n) ((kq tx tq n).map fun x => x.ror k) none
  | .opq .dupxd _ a _ _ => kx tx a
  | t => entry t tq

/-- A part of the value of each term of a table is the word of its entry. -/
def Says (e : Env) (rho : Nat → BitVec 64) (f : V → BitVec 64) (tb : List (T × KT)) : Prop :=
  ∀ p, p ∈ tb → f (p.1.eval e) = p.2.eval rho

variable {e : Env} {rho : Nat → BitVec 64} {L : List Region} {σ : Sym} {s' : St}

private theorem entry_sound {f : V → BitVec 64} {tb : List (T × KT)} (h : Says e rho f tb) {t : T}
    {k : KT} (hk : entry t tb = some k) : f (t.eval e) = k.eval rho := by
  induction tb with
  | nil => cases hk
  | cons p ps ih =>
    rw [entry, cond_eq_ite] at hk
    split at hk
    next hb =>
      cases hk
      rw [T.eq_of_beq hb]
      exact h p List.mem_cons_self
    next => exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hk

private theorem of_both {f : KT → KT → KT} {a b : Option KT} {k : KT} (h : both f a b = some k) :
    ∃ x y, a = some x ∧ b = some y ∧ k = f x y := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- The word of a term is the word of its reading. -/
theorem kx_sound {tb : List (T × KT)} (h : Says e rho V.x tb) {t : T} {k : KT}
    (hk : kx tb t = some k) : (t.eval e).x = k.eval rho := by
  fun_induction kx tb t generalizing k with
  | case1 j a b iha ihb | case2 j a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := of_both hk
    simp only [T.eval, FX.eval, KT.eval, KT.eval_ror, iha hx, ihb hy]
  | case3 j a b iha =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
    simp only [T.eval, FX.eval, KT.eval_ror, iha hx]
  | case4 t => exact entry_sound h hk

private theorem rol_eq_ror (v : BitVec 64) {j : Nat} (h0 : 0 < j) (hj : j < 64) :
    v.rotateLeft j = v.rotateRight (64 - j) := by
  have := KT.eval_ror (fun _ => v) (.atom 0) (64 - j)
  rw [KT.ror, show 64 - (64 - j) % 64 = j by omega] at this
  exact this

private theorem shifted_sound {k h : Nat} {d n : T} (hh : h < 2) (hs : shifted k d n = true) :
    shift_in k (laneD (n.eval e).q h) (laneD (d.eval e).q h) =
      (laneD (n.eval e).q h).rotateRight k := by
  unfold shifted at hs
  split at hs
  next j a _ _ =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hs
    obtain ⟨⟨⟨h0, hj⟩, rfl⟩, ha⟩ := hs
    rw [← T.eq_of_beq ha, T.eval, FQ.laneD_shl64 _ _ _ _ _ hh, ← rol_eq_ror _ h0 hj]
    exact shift_in_shl _ j h0 hj
  next a b _ =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hs
    obtain ⟨⟨rfl, ha⟩, hb⟩ := hs
    rw [T.eq_of_beq ha, T.eq_of_beq hb, T.eval, FQ.laneD_add64 _ _ _ _ _ hh, shift_in_add]
    exact rol_eq_ror _ (by decide) (by decide)
  next => cases hs

/-- A half of a term is the word of its reading. -/
theorem kq_sound {tx tq : List (T × KT)} {h : Nat} (hh : h < 2) (hx : Says e rho V.x tx)
    (hq : Says e rho (fun v => laneD v.q h) tq) {t : T} {k : KT} (hk : kq tx tq t = some k) :
    laneD (t.eval e).q h = k.eval rho := by
  fun_induction kq tx tq t generalizing k with
  | case1 j a b c iha ihb =>
    obtain ⟨x, y, h1, h2, rfl⟩ := of_both hk
    rw [T.eval, FQ.laneD_eor, iha h1, ihb h2, KT.eval]
  | case2 j a b c iha ihb =>
    obtain ⟨x, y, h1, h2, rfl⟩ := of_both hk
    rw [T.eval, FQ.laneD_bic _ _ _ _ _ hh, iha h1, ihb h2, KT.eval]
  | case3 j a b c iha ihb ihc =>
    obtain ⟨x, w, h1, h2, rfl⟩ := of_both hk
    obtain ⟨y, z, h4, h3, rfl⟩ := of_both h2
    rw [T.eval, FQ.laneD_bcax _ _ _ _ _ hh, iha h1, ihb h4, ihc h3, KT.eval, KT.eval]
  | case4 j a b c iha ihb ihc =>
    obtain ⟨w, z, h1, h3, rfl⟩ := of_both hk
    obtain ⟨x, y, h4, h2, rfl⟩ := of_both h1
    rw [T.eval, FQ.laneD_eor3, iha h4, ihb h2, ihc h3, KT.eval, KT.eval]
  | case5 j a b c iha ihb =>
    obtain ⟨x, y, h1, h2, rfl⟩ := of_both hk
    rw [T.eval, FQ.laneD_rax1 _ _ _ _ _ hh, iha h1, ihb h2, KT.eval, KT.eval]
  | case6 j a b c iha ihb =>
    obtain ⟨x, y, h1, h2, rfl⟩ := of_both hk
    rw [T.eval, FQ.laneD_xar _ _ _ _ _ hh, iha h1, ihb h2, KT.eval_ror, KT.eval]
  | case7 j d n c hs ih =>
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 hk
    rw [T.eval, FQ.laneD_sri64 _ _ _ _ _ hh, shifted_sound hh hs, ih h1, KT.eval_ror]
  | case8 => cases hk
  | case9 j a b c =>
    rw [T.eval, FQ.laneD_dupxd _ _ _ _ _ hh]
    exact kx_sound hx hk
  | case10 t => exact entry_sound hq hk

/-- The readings of a list of terms. -/
def readAll (f : T → Option KT) : List T → Option (List KT)
  | [] => some []
  | t :: ts =>
    match f t with
    | some k => match readAll f ts with | some ks => some (k :: ks) | none => none
    | none => none

/-- The readings of the terms are the words of `ks`. -/
def reads (f : T → Option KT) (ts : List T) (ks : List KT) : Bool :=
  match readAll f ts with
  | some out => KT.eqvAllAt 32 128 out ks
  | none => false

/-- The values of terms that pass `reads`. -/
theorem reads_sound {f : T → Option KT} {g : T → BitVec 64}
    (h : ∀ t k, f t = some k → g t = k.eval rho) {ts : List T} {ks : List KT}
    (hr : reads f ts ks = true) : ts.map g = ks.map (KT.eval rho) := by
  unfold reads at hr
  split at hr
  next out ho =>
    rw [← KT.eqvAllAt_sound hr rho]
    clear hr
    induction ts generalizing out with
    | nil => cases ho; rfl
    | cons t ts ih =>
      unfold readAll at ho
      split at ho
      next k hk =>
        split at ho
        next ks' hks => cases ho; rw [List.map_cons, List.map_cons, h t k hk, ih _ hks]
        next => cases ho
      next => cases ho
  next => cases hr

/-! ## A state in general registers -/

/-- The register of each lane. -/
def LANE : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26]

/-- The rotation to the right that each lane waits for. -/
def ROT : List Nat :=
  [0, 20, 41, 33, 5, 26, 63, 59, 19, 23, 63, 14, 29, 11, 44, 56, 26, 54, 5, 62, 22, 63, 44, 21, 62]

/-- The words `f 0` to `f 24`, each rotated right, are the lanes of `A`. -/
def waits (A : List (BitVec 64)) (f : Nat → BitVec 64) : Prop :=
  (lanes fun i => (f i).rotateRight (ROT.getD i 0)) = A

/-- The registers of the lanes, each rotated right, are the lanes of `A`. -/
def lazy (A : List (BitVec 64)) (regs : BitVec 5 → BitVec 64) : Prop :=
  waits A fun i => regs (BitVec.ofNat 5 (LANE.getD i 0))

private theorem LANE_lt : ∀ i, i < 25 → LANE.getD i 0 < 32 := by decide

/-- The lanes as atoms, and the term of the round constant as atom 25. -/
def laneTable (rc : T) : List (T × KT) :=
  (List.range 25).map (fun i => (.x (LANE.getD i 0), .atom i)) ++ [(rc, .atom 25)]

/-- The block is a round, with the constant `rc`, of the state in general registers. -/
def roundOk (rc : T) (σ : Sym) : Bool :=
  reads (kx (laneTable rc))
    ((List.range 25).map fun i => .opx .ror (ROT.getD i 0) (σ.x (LANE.getD i 0)) (.c 0))
    ((List.range 25).map (roundT (fun i => (KT.atom i).ror (ROT.getD i 0)) (.atom 25)))

/-- The state after a block that passes `roundOk`. -/
theorem lazy_round {rc : T} {A : List (BitVec 64)} {ir : Nat} (h : After e L σ s')
    (hok : roundOk rc σ = true) (hA : lazy A e.regs)
    (hrc : (rc.eval e).x = round_constant ir) : lazy (keccak_round A ir) s'.regs := by
  let rho : Nat → BitVec 64 := fun n =>
    if n = 25 then round_constant ir else e.regs (BitVec.ofNat 5 (LANE.getD n 0))
  have hs : Says e rho V.x (laneTable rc) := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact (ite_eq_right (Nat.ne_of_lt (List.mem_range.1 hi))).symm
    · rw [List.mem_singleton.1 hp]
      exact hrc
  have := reads_sound (g := fun t => (t.eval e).x) (fun _ _ => kx_sound hs) hok
  rw [List.map_map, List.map_map] at this
  rw [← hA]
  refine Eq.trans (lanes_congr fun i hi => ?_) (this.trans ((eval_roundT rho _ rfl).trans
    (congrArg (keccak_round · ir) (lanes_congr fun i hi => ?_))))
  · exact congrArg (BitVec.rotateRight · _) (h.x _ (LANE_lt i hi))
  · rw [KT.eval_ror]
    exact congrArg (BitVec.rotateRight · _) (ite_eq_right (Nat.ne_of_lt hi))

/-- A rotation right by `k`, or the term itself where `k` is a multiple of 64. -/
def rorT (t : T) (k : Nat) : T := cond (Nat.beq (k % 64) 0) t (.opx .ror k t (.c 0))

private theorem eval_rorT (t : T) (k : Nat) :
    ((rorT t k).eval e).x = (t.eval e).x.rotateRight k := by
  rw [rorT, cond_eq_ite]
  split
  next h =>
    rw [← BitVec.rotateRight_mod_eq_rotateRight, Nat.eq_of_beq_eq_true h]
    simp [BitVec.rotateRight_def]
  next => rfl

private theorem ror_ror (v : BitVec 64) {k : Nat} (hk : k < 64) :
    (v.rotateRight (64 - k)).rotateRight k = v := by
  have h1 := KT.eval_ror (fun _ => v) (KT.ror (.atom 0) (64 - k)) k
  refine ((congrArg (BitVec.rotateRight · k) (KT.eval_ror (fun _ => v) (.atom 0) _)).symm.trans
    h1.symm).trans ((KT.rol_rol v (n := 0) ?_).trans (KT.rol_zero v))
  omega

/-- The state at offset `off` of region `i`, as the terms of its lanes before their rotations. -/
def loadT (i off j : Nat) : T := rorT (.ld false i (off + 8 * j)) (64 - ROT.getD j 0)

/-- The words of `loadT`. -/
theorem waits_loadT (i off : Nat) :
    waits (memory_words (place e.addrs i off) 25 e.mem) fun j => ((loadT i off j).eval e).x := by
  rw [memory_words_eq_lanes]
  refine lanes_congr fun j hj => ?_
  have hr : ∀ i, i < 25 → ROT.getD i 0 < 64 := by decide
  show ((loadT i off j).eval e).x.rotateRight _ = _
  rw [loadT, eval_rorT, ror_ror _ (hr j hj), place, add_ofNat_add_ofNat]
  rfl

/-- The registers of the lanes have these terms. -/
def laneW (t : Nat → T) : Want := { xs := (List.range 25).map fun j => (LANE.getD j 0, t j) }

/-- The registers after a block that leaves `laneW`. -/
theorem lazy_laneW {t : Nat → T} {A : List (BitVec 64)} (h : (laneW t).got e s')
    (hA : waits A fun j => ((t j).eval e).x) : lazy A s'.regs := by
  rw [← hA]
  refine lanes_congr fun j hj => ?_
  exact congrArg (BitVec.rotateRight · _)
    (h.x (_, t j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

/-- The load of the state at the start of region `i`. -/
def loadW (i : Nat) : Want := laneW (loadT i 0)

/-- The registers after the load of a state. -/
theorem lazy_load {i : Nat} (h : (loadW i).got e s') :
    lazy (memory_words (place e.addrs i 0) 25 e.mem) s'.regs :=
  lazy_laneW h (waits_loadT i 0)

/-- The store of the first `n` lanes at the start of region `i`. -/
def storeN (i n : Nat) : Want :=
  { cx := (List.range n).map fun j => (i, 8 * j, rorT (.x (LANE.getD j 0)) (ROT.getD j 0)) }

/-- The memory after the store of the first `n` lanes. -/
theorem lazy_storeN {i n : Nat} {A : List (BitVec 64)} (h : (storeN i n).got e s')
    (hA : lazy A e.regs) {j : Nat} (hj : j < n) (hn : n ≤ 25) :
    load64 (place e.addrs i (8 * j)) s'.mem = nth j A := by
  rw [h.cx (i, 8 * j, _) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), eval_rorT, ← hA,
    nth_lanes _ (by omega)]
  rfl

/-- The store of the state at the start of region `i`. -/
def storeW (i : Nat) : Want := storeN i 25

/-- The memory after the store of a state. -/
theorem lazy_store {i : Nat} {A : List (BitVec 64)} (h : (storeW i).got e s')
    (hA : lazy A e.regs) : memory_words (place e.addrs i 0) 25 s'.mem = A := by
  rw [← lanes_nth (s := A) (by rw [← hA, length_lanes]), memory_words_eq_lanes]
  refine lanes_congr fun j hj => ?_
  rw [← lazy_storeN h hA hj (Nat.le_refl 25), place, place, BitVec.add_zero]

/-- A block that keeps the registers of the lanes keeps the state. -/
theorem lazy_kept {A : List (BitVec 64)} (h : (laneW fun j => .x (LANE.getD j 0)).got e s')
    (hA : lazy A e.regs) : lazy A s'.regs :=
  lazy_laneW h hA

/-! ## A state in a half of the vector registers -/

/-- The register of the parity of column `x`: `loc[25 + x]`, or `25 + x` if `loc` ends before. -/
def sumAt (loc : List Nat) (x : Nat) : Nat := loc.getD (25 + x) (25 + x)

/-- Half `h` of register `loc[i]` is lane `i` of `A`, and of register `sumAt loc x` the parity of
column `x`. -/
structure paired (loc : List Nat) (h : Nat) (A : List (BitVec 64))
    (simd : BitVec 5 → BitVec 128) : Prop where
  state : (lanes fun i => laneD (simd (BitVec.ofNat 5 (loc.getD i 0))) h) = A
  sums : ∀ x, x < 5 → laneD (simd (BitVec.ofNat 5 (sumAt loc x))) h = theta_c A x

/-- The word of `cT` is the parity of the column. -/
theorem eval_cT (a : Nat → KT) {x : Nat} (hx : x < 5) :
    (KT.cT a x).eval rho = theta_c (lanes fun j => (a j).eval rho) x := by
  simp only [theta_c, KT.cT, KT.force_eq, KT.eval]
  rw [nth_lanes _ (by omega), nth_lanes _ (by omega), nth_lanes _ (by omega),
    nth_lanes _ (by omega), nth_lanes _ (by omega)]

/-- The registers of `loc` read as the lanes `a` and the parities of their columns. -/
def pairIs (f : T → Option KT) (loc : List Nat) (a : Nat → KT) (σ : Sym) : Bool :=
  (List.range 25).all (fun i => Nat.blt (loc.getD i 0) 32) &&
    reads f ((List.range 25).map fun i => σ.q (loc.getD i 0)) ((List.range 25).map a) &&
    reads f ((List.range 5).map fun x => σ.q (sumAt loc x)) ((List.range 5).map (KT.cT a)) &&
    (List.range 5).all fun x => Nat.blt (sumAt loc x) 32

/-- The state after a block that passes `pairIs`. -/
theorem paired_of_pairIs {f : T → Option KT} {loc : List Nat} {a : Nat → KT} {h : Nat}
    (hf : ∀ t k, f t = some k → laneD (t.eval e).q h = k.eval rho) (ha : After e L σ s')
    (hok : pairIs f loc a σ = true) : paired loc h (lanes fun j => (a j).eval rho) s'.simd := by
  simp only [pairIs, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at hok
  have h1 := reads_sound hf hok.1.1.2
  have h2 := reads_sound hf hok.1.2
  rw [List.map_map, List.map_map] at h1 h2
  refine ⟨Eq.trans (lanes_congr fun i hi => ?_) h1, fun x hx => ?_⟩
  · rw [ha.q _ (hok.1.1.1 i hi)]
    rfl
  · rw [ha.q _ (hok.2 x hx), ← eval_cT a hx]
    exact List.map_inj_left.1 h2 x (List.mem_range.2 hx)

/-- The lanes as atoms, and the registers `sumAt loc` as the parities of their columns. -/
def pairTable (loc : List Nat) : List (T × KT) :=
  (List.range 25).map (fun i => (.q (loc.getD i 0), .atom i)) ++
    (List.range 5).map fun x => (.q (sumAt loc x), KT.cT .atom x)

private theorem says_pairTable {loc : List Nat} {h : Nat} {A : List (BitVec 64)}
    (hA : paired loc h A e.simd) (hr : ∀ n, n < 25 → rho n = nth n A) :
    Says e rho (fun v => laneD v.q h) (pairTable loc) := by
  have hl : (lanes fun j => (KT.atom j).eval rho) = A :=
    (lanes_congr hr).trans (lanes_nth (by rw [← hA.state, length_lanes]))
  intro p hp
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp <;>
    have hi := List.mem_range.1 hi
  · show _ = rho i
    rw [hr i hi, ← hA.state, nth_lanes _ hi]
    rfl
  · rw [eval_cT _ hi, hl]
    exact hA.sums i hi

/-- The block is a round, with the constant `rc`, of the states in the vector registers, which
move from `loc` to `loc'`. -/
def pairOk (loc loc' : List Nat) (rc : T) (σ : Sym) : Bool :=
  pairIs (kq [(rc, .atom 25)] (pairTable loc)) loc' (roundT .atom (.atom 25)) σ

/-- The state after a block that passes `pairOk`. -/
theorem paired_round {loc loc' : List Nat} {rc : T} {A : List (BitVec 64)} {h ir : Nat}
    (hh : h < 2) (ha : After e L σ s') (hok : pairOk loc loc' rc σ = true)
    (hA : paired loc h A e.simd) (hrc : (rc.eval e).x = round_constant ir) :
    paired loc' h (keccak_round A ir) s'.simd := by
  let rho : Nat → BitVec 64 := fun n => if n = 25 then round_constant ir else nth n A
  have hr : ∀ n, n < 25 → rho n = nth n A := fun n hn => ite_eq_right (Nat.ne_of_lt hn)
  have hx : Says e rho V.x [(rc, .atom 25)] := fun p hp => by
    rw [List.mem_singleton.1 hp]
    exact hrc
  have := paired_of_pairIs (fun _ _ => kq_sound hh hx (says_pairTable hA hr)) ha hok
  have hl : (lanes fun j => (KT.atom j).eval rho) = A :=
    (lanes_congr hr).trans (lanes_nth (by rw [← hA.state, length_lanes]))
  rwa [show (lanes fun j => (roundT .atom (.atom 25) j).eval rho) = keccak_round A ir from
    (eval_roundT rho .atom rfl).trans (by rw [hl])] at this

/-- A word in the low half of a vector. -/
abbrev wide (t : T) : T := .opq .zx 0 t (.c 0) (.c 0)

theorem laneD_wide (t : T) : laneD ((wide t).eval e).q 0 = (t.eval e).x := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp [T.eval, FQ.eval, laneD, bits_at, zero_ext, hz, show z < 128 by omega]

/-- As `pairOk` for the low halves, with the constant loaded into a low half. -/
def lowOk (loc loc' : List Nat) (rc : T) (σ : Sym) : Bool :=
  pairIs (kq [] ((wide rc, .atom 25) :: pairTable loc)) loc' (roundT .atom (.atom 25)) σ

/-- The state after a block that passes `lowOk`. -/
theorem low_round {loc loc' : List Nat} {rc : T} {A : List (BitVec 64)} {ir : Nat}
    (ha : After e L σ s') (hok : lowOk loc loc' rc σ = true)
    (hA : paired loc 0 A e.simd) (hrc : (rc.eval e).x = round_constant ir) :
    paired loc' 0 (keccak_round A ir) s'.simd := by
  let rho : Nat → BitVec 64 := fun n => if n = 25 then round_constant ir else nth n A
  have hr : ∀ n, n < 25 → rho n = nth n A := fun n hn => ite_eq_right (Nat.ne_of_lt hn)
  have hq : Says e rho (fun v => laneD v.q 0) ((wide rc, .atom 25) :: pairTable loc) :=
    List.forall_mem_cons.2 ⟨(laneD_wide rc).trans hrc, says_pairTable hA hr⟩
  have := paired_of_pairIs
    (fun _ _ => kq_sound (by decide) (fun _ hp => absurd hp List.not_mem_nil) hq) ha hok
  have hl : (lanes fun j => (KT.atom j).eval rho) = A :=
    (lanes_congr hr).trans (lanes_nth (by rw [← hA.state, length_lanes]))
  rwa [show (lanes fun j => (roundT .atom (.atom 25) j).eval rho) = keccak_round A ir from
    (eval_roundT rho .atom rfl).trans (by rw [hl])] at this

end FrodoAsm.Arm.Term
