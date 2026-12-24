import Model.Batch.PackedCoins
import Model.Batch.Index
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

/-- The result of masked relation i, or mixed_p. -/
inductive Atom where
  | res (i : Nat)
  | mres (p : Nat)

abbrev Form (F : Type) := List (F × Atom) × F

structure RelSpec (F : Type) where
  sg : List (F × Nat)
  pr : List (Form F × Form F)
  lin : Form F

/-- A nonce share nc_(p,h) or a coefficient of ŝ. -/
inductive WAtom where
  | nc (p g : Nat)
  | sh (j : Nat)

namespace Lay
variable (T : Task)
def PM : Nat := 3 * T.b + 1642 * T.G
def base : Nat := T.n0 - 12
def baseW : Nat := T.n1 - 12
def a0 : Nat := cdiv T.n0 T.wd
def a1 : Nat := cdiv T.n1 T.wd
def nD : Nat := T.nmx + T.nun + T.nzr
abbrev A := Fin (a0 T) ⊕ Fin (a1 T)
abbrev D := Fin (nD T)

theorem n0_eq : T.n0 = T.wd * T.nmx + T.R + PM T + 36 := rfl
theorem a0_pos : 0 < a0 T := Nat.lt_of_le_of_lt (Nat.zero_le _) (div_lt_cdiv (u := 0) T.wd_pos (by rw [n0_eq]; omega))
theorem a1_pos : 0 < a1 T := Nat.lt_of_le_of_lt (Nat.zero_le _) (div_lt_cdiv (u := 0) T.wd_pos (by unfold Task.n1; omega))
theorem st12 : T.st 12 = T.R + PM T + 2 * T.G := by have := T.st_vals; unfold PM; omega
theorem b_pos : 0 < T.b := by
  have := T.c_pos; rw [T.b_eq]; omega
theorem nD_pos : 0 < nD T := by
  have := div_lt_cdiv (u := 0) (a := T.st 12) T.wd_pos (by have := T.c_pos; rw [st12]; unfold Task.R; omega)
  rw [Nat.zero_div] at this
  unfold nD Task.nzr; omega

def A0 (x : Nat) : A T := .inl ⟨x % a0 T, Nat.mod_lt _ (a0_pos T)⟩
def A1 (x : Nat) : A T := .inr ⟨x % a1 T, Nat.mod_lt _ (a1_pos T)⟩
def D0 (x : Nat) : D T := ⟨x % nD T, Nat.mod_lt _ (nD_pos T)⟩
/-- Value number wd · ι + h of deal 0 and of deal 1. -/
def pl0 (v : Nat) : A T × Fin T.wd := (A0 T (v / T.wd), ⟨v % T.wd, Nat.mod_lt _ T.wd_pos⟩)
def pl1 (v : Nat) : A T × Fin T.wd := (A1 T (v / T.wd), ⟨v % T.wd, Nat.mod_lt _ T.wd_pos⟩)

/-- Places among the values of Comb on S: roots, inverse roots, returned shares. -/
def iρ (n : Nat) : Nat := base T + n
def iρb (n : Nat) : Nat := base T + T.R + n
def iret (i : Nat) : Nat := base T + 2 * T.R + if i < T.zr 4 then i else T.b + i
def iretM (p : Nat) : Nat := base T + 2 * T.R + T.zr 4 + p
def nS : Nat := base T + 2 * T.R + T.b + PM T
def isrc (n : Nat) : Nat := T.wd * T.nmx + n
def imask (i : Nat) : Nat := T.wd * T.nmx + T.R + i
def oS : Nat := T.wd * T.κ * T.nun
def oU : Nat := oS T + 2816
def oX : Nat := oU T + 648 * T.K
def oE : Nat := oU T + 648 * T.K + nExt T.K T.w
def nW : Nat := baseW T + T.κ * T.b

theorem nS_comb : nS T = T.combS := by
  have := T.st_vals
  simp only [nS, base, PM, Task.combS, Task.retS, Task.cnt, Task.zr]; omega
theorem nW_comb : nW T = T.combW := rfl
theorem zr4_le : T.zr 4 ≤ PM T := by simp only [Task.zr, PM]; omega
end Lay

open Lay in
/-- What is fixed beside the task: points, open sets, the pairs of the attempts, the relations, and the public data of one
transcript (fitting shifts of dealt values, returned polynomials, the Word of round 11, sums, coins). -/
structure Layout (F E ι : Type) [Field F] [Field E] (T : Task) where
  pt : ι → F
  sl : Nat → F
  S : List ι
  B : A T → List ι
  c0 : F
  live : Nat → Nat
  att : Nat → Option Nat
  rm : Nat → Nat
  msk : Nat → RelSpec F
  mxd : Nat → RelSpec F
  non : Nat → RelSpec F
  fin : Nat → RelSpec F
  usp : Nat → List (List (F × WAtom) × List (F × WAtom))
  pb : Nat → F → F
  pbW : Nat → F → F
  word : Nat → Nat → F
  us : Nat → F
  Xe : Ext F E
  Φ : Fold E
  CS : List ι
  CW : List ι
  ς : E
  γ : E
  γ1 : E
  γ2 : E
  s1 : Nat → E
  s2 : Nat → E

namespace Layout
open Lay
variable {T : Task} (L : Layout F E ι T)

def X : Sys F ι (A T) (D T) where
  pt := L.pt
  sl := L.sl
  S := L.S
  κ := T.κ
  G a := match a with | .inl _ => L.S | .inr _ => L.S.take T.w
  B := L.B
  dg a := match a with | .inl _ => T.fb | .inr _ => T.f
  T d g p := if d.1 < T.nmx then mix 8 L.c0 (unit L.sl T.c (fun r => A0 T (T.c * (d.1 / T.c) + r)) p) (T.c * g + d.1 % T.c)
    else if d.1 < T.nmx + T.nun then p (A1 T (T.κ * (d.1 - T.nmx) + g)) (L.sl 0) else 0

def atom (T : Task) (c : F) : Atom → List (F × Nat)
  | .res i => [(c, imask T i), (c, iret T i)]
  | .mres p => [(c, T.mx p), (c, iretM T p)]
def form (T : Task) (φ : Form F) : Aff F := ⟨φ.1.flatMap fun t => atom T t.1 t.2, φ.2⟩
def prodsOf (T : Task) (s : RelSpec F) : List (Aff F × Aff F) :=
  s.sg.map (fun t => (⟨[(t.1, isrc T t.2)], 0⟩, ⟨[(1, iρb T t.2)], 0⟩)) ++ s.pr.map fun t => (form T t.1, form T t.2)
def none' : RelSpec F := ⟨[], [], ([], 0)⟩

/-- Unpacking mask n is opened in round 6 (for the polynomial p of an attempt), in round 11 (value j), or never. -/
def unpUse (n : Nat) : Option (Nat × RelSpec F) :=
  if n < 11 * T.c * T.Kc then (L.att (n / (11 * T.c))).map fun i => (6, L.non (11 * T.c * i + n % (11 * T.c)))
  else if n < 11 * T.c * T.Kc + 246 * T.G then some (11, L.fin (2 * T.G + (n - 11 * T.c * T.Kc))) else none

/-- Kind, round and relation of mask number wd · d + h. -/
def use (d h : Nat) : Kind (A T) (D T) × Nat × RelSpec F :=
  if d < T.nmx then
    if T.wd * (d / T.c) + h < 11 * T.K then (.mix (fun r => D0 T (T.c * (d / T.c) + r)) (fun r => A0 T (T.c * (d / T.c) + r))
      (d % T.c), 5, L.mxd (T.c * (T.wd * (d / T.c) + h) + d % T.c)) else (.unused, 99, none')
  else if d < T.nmx + T.nun then
    match L.unpUse (T.wd * (d - T.nmx) + h) with
    | some u => (.unp fun g => A1 T (T.κ * (d - T.nmx) + g), u.1, u.2)
    | none => (.unused, 99, none')
  else
    let z := T.wd * (d - (T.nmx + T.nun)) + h
    if z < T.R then (.sq (isrc T z), 3, none')
    else if z < T.R + PM T then (.prod (isrc T z), L.rm (z - T.R), L.msk (z - T.R))
    else if z < T.R + PM T + 2 * T.G then (.bit, 11, L.fin (z - (T.R + PM T))) else (.unused, 99, none')
def use' (d : D T) (h : Nat) : Kind (A T) (D T) × Nat × RelSpec F := if h < T.wd then L.use d h else (.unused, 99, none')

/-- Role, role in the check, and level of value number v of deal 0. -/
def val0 (v : Nat) : Role (D T) × Role2 × Nat :=
  if v < T.wd * T.nmx then
    if T.wd * (v / T.wd / T.c) + v % T.wd < 11 * T.K then
      (.mix (fun r => D0 T (T.c * (v / T.wd / T.c) + r)) (v / T.wd % T.c), .keep, 5) else (.other, .keep, 0)
  else if v < T.wd * T.nmx + T.R then (.source v, .keep, 0)
  else if v < T.wd * T.nmx + T.R + PM T then
    (.prod (D0 T (T.nmx + T.nun + (v - T.wd * T.nmx) / T.wd)) ((v - T.wd * T.nmx) % T.wd) v, .keep, L.rm (v - (T.wd * T.nmx + T.R)))
  else if v < T.n0 - 24 then (.other, .x0 (v - (T.n0 - 36)), 12)
  else if v < T.n0 - 12 then (.other, .y0 (v - (T.n0 - 24)), 12)
  else if v < T.n0 then (.other, .blS (v - (T.n0 - 12)), 14) else (.other, .keep, 0)

/-- The same for deal 1. Elements: γ_c, ς, γ'_c, γ''_c; 2 M1 - 2 masks; x'_0, y'_0; 2 M2 masks; the blind. -/
def el (T : Task) (e x : Nat) : Role2 × Nat :=
  if e < 4 then (.keep, 0) else if e < 2 * T.M1 + 2 then (.h1 (e - 3) x, 12)
  else if e = 2 * T.M1 + 2 then (.x0' x, 12) else if e = 2 * T.M1 + 3 then (.y0' x, 12)
  else if e = 2 * T.M1 + 4 then (.h2 0 x, 13) else if e < 2 * T.M1 + 4 + 2 * T.M2 then (.h2 (e - (2 * T.M1 + 3)) x, 13)
  else if e = 2 * T.M1 + 4 + 2 * T.M2 then (.blW x, 14) else (.keep, 0)
def val1 (v : Nat) : Role (D T) × Role2 × Nat :=
  if v < oS T then
    match L.unpUse (T.wd * (v / T.wd / T.κ) + v % T.wd) with
    | some u => (.unp (D0 T (T.nmx + v / T.wd / T.κ)) (v / T.wd % T.κ), .keep, u.1)
    | none => (.other, .keep, 0)
  else if v < oU T then (.key, .keep, 0)
  else if v < oE T then (.other, .up (v - oU T), 7)
  else (.other, el T ((v - oE T) / 12) ((v - oE T) % 12))
def valq (a : A T) (h : Fin T.wd) : Role (D T) × Role2 × Nat :=
  match a with | .inl a => L.val0 (T.wd * a + h) | .inr a => L.val1 (T.wd * a + h)

def srcN (T : Task) (n : Nat) : Option Nat :=
  if n < base T then some n else if n < nS T then none else some (base T + (n - nS T))

def Q : Send L.X T.wd where
  fb := T.fb
  c := T.c
  lg := 8
  c0 := L.c0
  nS := nS T + 12
  src n := (srcN T n).map (pl0 T)
  pub := L.pb
  prods d h := prodsOf T (L.use' d h).2.2
  lin d h := form T (L.use' d h).2.2.lin
  kind d h := (L.use' d h).1
  role a h := (L.valq a h).1
  lvl a h := (L.valq a h).2.2

def AtomOk (r : Nat) : Atom → Prop
  | .res i => i < PM T ∧ L.rm i < r
  | .mres p => p < T.b ∧ 5 < r
def FormOk (r : Nat) (φ : Form F) : Prop := ∀ t ∈ φ.1, L.AtomOk r t.2
def SpecOk (r : Nat) (s : RelSpec F) : Prop :=
  (∀ t ∈ s.sg, t.2 < T.R) ∧ (∀ t ∈ s.pr, L.FormOk r t.1 ∧ L.FormOk r t.2) ∧ L.FormOk r s.lin

structure Ok (H : List ι) : Prop where
  sep : Sep L.pt L.sl L.S T.κ
  len : L.S.length = T.m
  opn : ∀ a, Open (L.X.G a) (L.B a) (L.X.dg a)
  sl0 : L.sl 0 = 0
  inv : L.c0 * (2 : F) ^ 8 = 1
  live : T.Live L.live
  att : ∀ v i, L.att v = some i ↔ i < T.K ∧ L.live i = v
  rm : ∀ i, 4 ≤ L.rm i ∧ L.rm i ≤ 10
  msk : ∀ i, L.SpecOk (L.rm i) (L.msk i)
  mxd : ∀ p, L.SpecOk 5 (L.mxd p)
  non : ∀ p, L.SpecOk 6 (L.non p)
  fin : ∀ j, L.SpecOk 11 (L.fin j)
  usp : ∀ t, ∀ p ∈ L.usp t, ∀ x ∈ p.1 ++ p.2, match x.2 with | .nc p g => p < T.b ∧ g < T.κ | .sh j => j < 2816
  pb : ∀ n, IsPoly (T.fb + 1) (L.pb n)
  pbW : ∀ n, IsPoly (T.f + 1) (L.pbW n)
  dim : L.Xe.dim = 12
  fold : L.Φ.Ok ∧ L.Φ.M1 = T.M1 ∧ L.Φ.M2 = T.M2
  cs : L.CS.Nodup ∧ Sep L.pt L.sl L.CS T.κ ∧ L.CS.length = T.f ∧ ∀ j ∈ L.S, j ∉ H → j ∈ L.CS
  cw : L.CW.Nodup ∧ Sep L.pt L.sl L.CW T.κ ∧ L.CW.length = T.f ∧ ∀ j ∈ L.S.take T.w, j ∉ H → j ∈ L.CW
  hς : L.ς ≠ 0
  hγ : ∀ j, 1 ≤ j → j ≤ L.Φ.M2 → L.γ2 ≠ L.Φ.e2 j

variable {L} {H : List ι}

theorem X_ok (h : L.Ok H) : L.X.Ok where
  sep := h.sep
  kpos := T.κ_pos
  sub a := by cases a; exact fun _ h => h; exact List.take_subset _ _
  opn := h.opn
  lin d g := by
    simp only [X]
    split
    · exact lin_mix _ _ _ _ _ _
    · split
      · exact lin_unpack _ _
      · exact lin_zero

theorem valq_pl0 {v : Nat} (hv : v < T.n0) : L.valq (pl0 T v).1 (pl0 T v).2 = L.val0 v := by
  simp only [valq, pl0, A0, Nat.mod_eq_of_lt (show v / T.wd < a0 T from div_lt_cdiv T.wd_pos hv), Nat.div_add_mod]
theorem valq_pl1 {v : Nat} (hv : v < T.n1) : L.valq (pl1 T v).1 (pl1 T v).2 = L.val1 v := by
  simp only [valq, pl1, A1, Nat.mod_eq_of_lt (show v / T.wd < a1 T from div_lt_cdiv T.wd_pos hv), Nat.div_add_mod]

theorem val0_src {n : Nat} (hn : n < T.R) : L.val0 (isrc T n) = (.source (isrc T n), .keep, 0) := by
  unfold val0 isrc; rw [if_neg (by omega), if_pos (by omega)]
theorem val0_mask {i : Nat} (hi : i < PM T) : (L.val0 (imask T i)).2.2 = L.rm i := by
  unfold val0 imask; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp
theorem val0_mx {p : Nat} (hp : p < T.b) : L.val0 (T.mx p)
    = (.mix (fun r => D0 T (T.c * (p / T.c / T.wd) + r)) (p % T.c), .keep, 5) := by
  have hr : p % T.c < T.c := Nat.mod_lt _ T.c_pos
  have e := T.mx_dealing (u := p / T.c) hr
  rw [Nat.div_add_mod] at e
  have hu : p / T.c < 11 * T.K := div_lt_of_lt_mul' (T.b_eqc ▸ hp)
  unfold val0
  rw [if_pos (T.mx_lt hp), e.1, e.2, divmod_div _ hr, divmod_mod _ hr, Nat.div_add_mod, if_pos hu]

theorem src_lt {n : Nat} (hn : n < base T) : L.Q.src n = some (pl0 T n) := by simp only [Q, srcN, if_pos hn, Option.map_some]
theorem src_ret {n : Nat} (h1 : base T ≤ n) (h2 : n < nS T) : L.Q.src n = none := by
  simp only [Q, srcN, if_neg (show ¬ n < base T by omega), if_pos h2, Option.map_none]

theorem idx {i p n : Nat} (hi : i < PM T) (hp : p < T.b) (hn : n < T.R) :
    imask T i < base T ∧ T.mx p < base T ∧ isrc T n < base T ∧ base T ≤ iret T i ∧ iret T i < nS T ∧
    base T ≤ iretM T p ∧ iretM T p < nS T ∧ base T ≤ iρb T n ∧ iρb T n < nS T ∧ base T ≤ iρ T n ∧ iρ T n < nS T ∧
    base T < T.n0 ∧ base T ≤ nS T := by
  have := T.mx_lt hp
  have := n0_eq T
  have := zr4_le T
  simp only [imask, isrc, iret, iretM, iρb, iρ, nS, base]
  split <;> omega

theorem PM_pos : 0 < PM T := by have := b_pos T; unfold PM; omega
theorem R_pos : 0 < T.R := by have := T.c_pos; unfold Task.R; omega

theorem form_on {r : Nat} {φ : Form F} (hφ : L.FormOk r φ) :
    (form T φ).on fun n => n < nS T ∧ ∀ q, L.Q.src n = some q → L.Q.lvl q.1 q.2 < r := by
  intro p hp
  simp only [form, List.mem_flatMap] at hp
  obtain ⟨t, ht, hp⟩ := hp
  have ok := hφ t ht
  cases e : t.2 with
  | res i =>
    rw [e] at ok hp
    have x := idx ok.1 (b_pos T) (R_pos (T := T))
    simp only [atom, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by omega, fun q hq => ?_⟩
      rw [src_lt x.1] at hq; cases hq
      simp only [Q, valq_pl0 (show imask T i < T.n0 by omega), val0_mask ok.1]; exact ok.2
    · exact ⟨x.2.2.2.2.1, fun q hq => by rw [src_ret x.2.2.2.1 x.2.2.2.2.1] at hq; cases hq⟩
  | mres p' =>
    rw [e] at ok hp
    have x := idx (PM_pos (T := T)) ok.1 (R_pos (T := T))
    simp only [atom, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by omega, fun q hq => ?_⟩
      rw [src_lt x.2.1] at hq; cases hq
      simp only [Q, valq_pl0 (show T.mx p' < T.n0 by omega), val0_mx ok.1]; exact ok.2
    · exact ⟨x.2.2.2.2.2.2.1, fun q hq => by rw [src_ret x.2.2.2.2.2.1 x.2.2.2.2.2.2.1] at hq; cases hq⟩

theorem spec_on {r : Nat} (hr : 0 < r) {s : RelSpec F} (hs : L.SpecOk r s) :
    (∀ p ∈ prodsOf T s, (p.1.on fun n => n < nS T ∧ ∀ q, L.Q.src n = some q → L.Q.lvl q.1 q.2 < r) ∧
      p.2.on fun n => n < nS T ∧ ∀ q, L.Q.src n = some q → L.Q.lvl q.1 q.2 < r) ∧
    (form T s.lin).on fun n => n < nS T ∧ ∀ q, L.Q.src n = some q → L.Q.lvl q.1 q.2 < r := by
  refine ⟨fun p hp => ?_, form_on hs.2.2⟩
  simp only [prodsOf, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have x := idx (PM_pos (T := T)) (b_pos T) (hs.1 t ht)
    constructor <;> intro p hp <;> obtain rfl := List.mem_singleton.1 hp
    · refine ⟨by simp only; omega, fun q hq => ?_⟩
      rw [src_lt x.2.2.1] at hq; cases hq
      simp only [Q, valq_pl0 (show isrc T t.2 < T.n0 by omega), val0_src (hs.1 t ht)]; exact hr
    · exact ⟨by simp only; omega, fun q hq => by rw [src_ret (by simp only; omega) (by simp only; omega)] at hq; cases hq⟩
  · exact ⟨form_on (hs.2.1 t ht).1, form_on (hs.2.1 t ht).2⟩

theorem none_ok (r : Nat) : L.SpecOk r none' :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => by cases h⟩

theorem D0_val {x : Nat} (hx : x < nD T) : (D0 T x).1 = x := Nat.mod_eq_of_lt hx
theorem D0_self (d : D T) : D0 T d.1 = d := Fin.ext (Nat.mod_eq_of_lt d.2)
theorem unit_lt {U x r : Nat} (hu : T.wd * U + x < 11 * T.K) (hr : r < T.c) : T.c * U + r < T.nmx :=
  divmod_lt hr (Nat.lt_of_le_of_lt (by
    rw [Nat.le_div_iff_mul_le T.wd_pos, Nat.mul_comm]; omega) (div_lt_cdiv T.wd_pos hu))

theorem oS_lt : oS T < oU T ∧ oU T ≤ oE T ∧ oE T + 12 * (2 * T.M1 + 5 + 2 * T.M2) = T.n1 := by
  have : 0 < T.M1 := m1_pos _
  simp only [oS, oU, oE, Task.n1]; omega

end Layout
end MM.Packed
