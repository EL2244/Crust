import Model.Batch.PackedLayout
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

namespace Layout
open Lay
variable {T : Task} (L : Layout F E ι T)

def nA (T : Task) : Nat := T.n4 + T.b + 159 * T.G
def nB (T : Task) : Nat := T.nrel - 248 * T.G
theorem nums (T : Task) : T.n4 = 2 * T.R + T.zr 4 ∧ nB T = 2 * T.R + PM T + 2 * T.b ∧ T.nrel = nB T + 248 * T.G ∧
    T.zr 4 + 159 * T.G ≤ PM T := by
  refine ⟨rfl, ?_⟩
  simp only [nB, Task.nrel, Task.items, PM, Task.zr, List.sum_cons, List.sum_nil]; omega

def em (φ : Aff F) : Aff E := ⟨φ.terms.map fun p => (L.Xe.emb p.1, p.2), L.Xe.emb φ.const⟩
def zr0 : Aff E := ⟨[], 0⟩
def elt (ix : Nat → Nat) : Aff E := ⟨(List.range L.Xe.dim).map fun k => (L.Xe.Z ^ k, ix k), 0⟩
def plain (T : Task) (s : RelSpec F) (extra : List (F × Nat)) : List (Aff F × Aff F) × Aff F :=
  (prodsOf T s, ⟨(form T s.lin).terms ++ extra, (form T s.lin).const⟩)
def masked (i : Nat) : List (Aff F × Aff F) × Aff F := plain T (L.msk i) [(-1, imask T i), (-1, iret T i)]

/-- The list of specs/moulin-majority-bytes.md, section 7.4: relation k has the number k + 1. -/
def relOf (k : Nat) : List (Aff F × Aff F) × Aff F :=
  if k < 2 * T.R then
    if k % 2 = 0 then ([(⟨[(1, isrc T (k / 2)), (-1, iρ T (k / 2))], 0⟩, ⟨[(1, isrc T (k / 2)), (1, iρ T (k / 2))], 0⟩)], ⟨[], 0⟩)
    else ([(⟨[(1, iρb T (k / 2))], 0⟩, ⟨[(1, iρ T (k / 2))], 0⟩)], ⟨[], -1⟩)
  else if k < T.n4 then L.masked (k - 2 * T.R)
  else if k < T.n4 + T.b then plain T (L.mxd (k - T.n4)) []
  else if k < nA T then L.masked (k - 2 * T.R - T.b)
  else if k < nA T + T.b then plain T (L.non (k - nA T)) []
  else if k < nB T then L.masked (k - 2 * T.R - 2 * T.b)
  else plain T (L.fin (k - nB T)) []

def mxA (T : Task) (p : Nat) : Aff F := ⟨[(1, T.mx p), (1, iretM T p)], 0⟩
def ncA (p g : Nat) : Aff F := ⟨[(1, T.un (T.n6 L.live p) g), (1, baseW T + T.κ * p + g)], 0⟩
def tdA (j g : Nat) : Aff F := if j < 2 * T.G then ⟨[], L.word j g⟩ else ⟨[(1, T.un (T.n11 j) g)], L.word j g⟩
def watom (c : F) : WAtom → List (F × Nat)
  | .nc p g => [(c, T.un (T.n6 L.live p) g), (c, baseW T + T.κ * p + g)]
  | .sh j => [(c, oS T + j)]
def wform (l : List (F × WAtom)) : Aff F := ⟨l.flatMap fun t => L.watom t.1 t.2, 0⟩
def uprods (t : Nat) : List (Aff F × Aff F) := (L.usp t).map fun p => (L.wform p.1, L.wform p.2)
def iel (T : Task) (e x : Nat) : Nat := oE T + (8 * e + x)
def e2 (T : Task) (j : Nat) : Nat := if j = 0 then 2 * T.M1 + 4 else 2 * T.M1 + 3 + j

def P : Prog E where
  κ := T.κ
  c := T.c
  U := 11 * T.K
  lg := 8
  c0 := L.Xe.emb L.c0
  sl g := L.Xe.emb (L.sl g)
  n1 := T.nrel
  n4 := T.n4
  nA := nA T
  nB := nB T
  J := 248 * T.G
  n2 := 648 * T.K
  nS := nS T
  nW := nW T
  prods k := (L.relOf k).1.map fun p => (L.em p.1, L.em p.2)
  lin k := L.em (L.relOf k).2
  mixed p := if p < T.b then L.em (mxA T p) else zr0
  x0 := L.elt fun x => T.n0 - 24 + x
  y0 := L.elt fun x => T.n0 - 16 + x
  nc p g := if p < T.b ∧ g < T.κ then L.em (L.ncA p g) else zr0
  td j g := if j < 248 * T.G ∧ g < T.κ then L.em (L.tdA j g) else zr0
  prods' t := (L.uprods t).map fun p => (L.em p.1, L.em p.2)
  up t := if t < 648 * T.K then L.em ⟨[(1, oU T + t)], L.us t⟩ else zr0
  x0' := L.elt (iel T (2 * T.M1 + 2))
  y0' := L.elt (iel T (2 * T.M1 + 3))
  h1 j := if 1 ≤ j ∧ j < 2 * T.M1 - 1 then L.elt (iel T (3 + j)) else zr0
  h2 j := if j ≠ 1 ∧ j < 2 * T.M2 + 1 then L.elt (iel T (e2 T j)) else zr0

def srcWN (T : Task) (n : Nat) : Option Nat :=
  if n < baseW T then some n else if n < nW T then none else some (baseW T + (n - nW T))

def C : Chk L.Q E where
  Xe := L.Xe
  P := L.P
  Φ := L.Φ
  f := T.f
  Dl := L.S.take (2 * T.f + 1)
  CS := L.CS
  CW := L.CW
  nW := nW T + 8
  srcW n := (srcWN T n).map (pl1 T)
  pubW := L.pbW
  ix x := T.n0 - 24 + x
  iy x := T.n0 - 16 + x
  ix' := iel T (2 * T.M1 + 2)
  iy' := iel T (2 * T.M1 + 3)
  ibS x := nS T + x
  ibW x := nW T + x
  ih1 j := iel T (3 + j)
  ih2 j := iel T (e2 T j)
  nu := 648 * T.K
  uprods := L.uprods
  umask t := oU T + t
  role2 a h := (L.valq a h).2.1
  ς := L.ς
  γ := L.γ
  γ1 := L.γ1
  γ2 := L.γ2
  s1 := L.s1
  s2 := L.s2

variable {L} {H : List ι}

theorem em_on {φ : Aff F} {p : Nat → Prop} (h : φ.on p) : (L.em φ).on p := by
  intro q hq
  simp only [em, List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact h t ht
theorem zr0_on (p : Nat → Prop) : (zr0 : Aff E).on p := fun _ h => by cases h
theorem elt_on (h : L.Ok H) {ix : Nat → Nat} {p : Nat → Prop} (e : ∀ x, x < 8 → p (ix x)) : (L.elt ix).on p := by
  intro q hq
  simp only [elt, List.mem_map, List.mem_range, h.dim] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact e x hx

theorem unpUse_n6 (h : L.Ok H) {p : Nat} (hp : p < T.b) : L.unpUse (T.n6 L.live p) = some (6, L.non p) := by
  have r : p % (11 * T.c) < 11 * T.c := Nat.mod_lt _ T.c11_pos
  unfold unpUse
  rw [if_pos (T.n6_lt h.live hp)]
  unfold Task.n6
  rw [divmod_div _ r, divmod_mod _ r, (h.att _ _).2 ⟨T.att_lt hp, rfl⟩, Option.map_some, Nat.div_add_mod]
theorem n6_lt' (h : L.Ok H) {p : Nat} (hp : p < T.b) : T.n6 L.live p < T.wd * T.nun := by
  have := T.n6_lt h.live hp; have := T.nun_cover; omega
theorem n11_lt' {j : Nat} (h1 : 2 * T.G ≤ j) (h2 : j < 248 * T.G) : T.n11 j < T.wd * T.nun := by
  have := T.nun_cover; unfold Task.n11; omega

theorem un_divmod (n : Nat) {g : Nat} : T.un n g / T.wd = T.κ * (n / T.wd) + g ∧ T.un n g % T.wd = n % T.wd :=
  ⟨spread_div T.wd_pos _ _ _, spread_mod T.wd_pos _ _ _⟩

theorem val1_un {n g : Nat} (hn : n < T.wd * T.nun) (hg : g < T.κ) {u : Nat × RelSpec F} (e : L.unpUse n = some u) :
    (L.val1 (T.un n g)).2.2 = u.1 := by
  unfold val1
  rw [if_pos (show T.un n g < oS T from T.un_lt hn hg), (un_divmod n).1, (un_divmod n).2, divmod_div _ hg, Nat.div_add_mod, e]

theorem srcW_lt {n : Nat} (hn : n < baseW T) : L.C.srcW n = some (pl1 T n) := by simp only [C, srcWN, if_pos hn, Option.map_some]
theorem srcW_ret {n : Nat} (h1 : baseW T ≤ n) (h2 : n < nW T) : L.C.srcW n = none := by
  simp only [C, srcWN, if_neg (show ¬ n < baseW T by omega), if_pos h2, Option.map_none]
theorem baseW_eq : baseW T = oE T + 8 * (2 * T.M1 + 4 + 2 * T.M2) ∧ baseW T + 8 = T.n1 ∧ baseW T ≤ nW T := by
  have := oS_lt (T := T); simp only [baseW, nW]; omega

def lo (l n : Nat) : Prop := n < nS T ∧ Chk.low L.Q l n
def loW (l n : Nat) : Prop := n < nW T ∧ L.C.lowW l n

theorem lo_val {v l : Nat} (hv : v < base T) (e : (L.val0 v).2.2 < l) : L.lo l v :=
  ⟨by unfold nS; omega, fun q hq => by
    rw [src_lt hv] at hq; cases hq; simp only [Q, valq_pl0 (show v < T.n0 by unfold base at hv; omega)]; exact e⟩
theorem lo_ret {v : Nat} (l : Nat) (h1 : base T ≤ v) (h2 : v < nS T) : L.lo l v :=
  ⟨h2, fun q hq => by rw [src_ret h1 h2] at hq; cases hq⟩
theorem loW_val {v l : Nat} (hv : v < baseW T) (e : (L.val1 v).2.2 < l) : L.loW l v :=
  ⟨by have := baseW_eq (T := T); omega, fun q hq => by
    rw [srcW_lt hv] at hq; cases hq; simp only [Q, valq_pl1 (show v < T.n1 by unfold baseW at hv; omega)]; exact e⟩
theorem loW_ret {v : Nat} (l : Nat) (h1 : baseW T ≤ v) (h2 : v < nW T) : L.loW l v :=
  ⟨h2, fun q hq => by rw [srcW_ret h1 h2] at hq; cases hq⟩

theorem plain_on {r l : Nat} (hr : 0 < r) (hl : r ≤ l) {s : RelSpec F} (hs : L.SpecOk r s) {extra : List (F × Nat)}
    (he : ∀ t ∈ extra, L.lo l t.2) :
    (∀ p ∈ (plain T s extra).1, p.1.on (L.lo l) ∧ p.2.on (L.lo l)) ∧ (plain T s extra).2.on (L.lo l) := by
  have s := spec_on hr hs
  have w : ∀ n, (n < nS T ∧ ∀ q, L.Q.src n = some q → L.Q.lvl q.1 q.2 < r) → L.lo l n := fun n hn =>
    ⟨hn.1, fun q hq => Nat.lt_of_lt_of_le (hn.2 q hq) hl⟩
  refine ⟨fun p hp => ⟨fun t ht => w _ ((s.1 p hp).1 t ht), fun t ht => w _ ((s.1 p hp).2 t ht)⟩, fun t ht => ?_⟩
  rcases List.mem_append.1 ht with ht | ht
  · exact w _ (s.2 t ht)
  · exact he t ht

theorem relOf_on (h : L.Ok H) {l : Nat} (hl : 12 ≤ l) (k : Nat) :
    (∀ p ∈ (L.relOf k).1, p.1.on (L.lo l) ∧ p.2.on (L.lo l)) ∧ (L.relOf k).2.on (L.lo l) := by
  have nu := nums T
  have m : ∀ i, i < PM T → (∀ p ∈ (L.masked i).1, p.1.on (L.lo l) ∧ p.2.on (L.lo l)) ∧ (L.masked i).2.on (L.lo l) := fun i hi => by
    have r := h.rm i
    have x := idx hi (b_pos T) (R_pos (T := T))
    refine plain_on (by omega) (by omega) (h.msk i) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact lo_val x.1 (by rw [val0_mask hi]; omega)
    · exact lo_ret _ x.2.2.2.1 x.2.2.2.2.1
  unfold relOf
  split
  · rename_i hk
    have x := idx (PM_pos (T := T)) (b_pos T) (show k / 2 < T.R by omega)
    have a : L.lo l (isrc T (k / 2)) := lo_val x.2.2.1 (by rw [val0_src (by omega)]; simp only; omega)
    have b : L.lo l (iρ T (k / 2)) := lo_ret _ (by omega) (by omega)
    have c : L.lo l (iρb T (k / 2)) := lo_ret _ (by omega) (by omega)
    split
    · refine ⟨fun p hp => ?_, fun _ h => by cases h⟩
      obtain rfl := List.mem_singleton.1 hp
      constructor <;> intro t ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
        rcases ht with rfl | rfl <;> assumption
    · simp [Aff.on, b, c]
  · unfold nA
    repeat' split
    · exact m _ (by omega)
    · exact plain_on (by omega) (by omega) (h.mxd _) fun _ h => by cases h
    · exact m _ (by omega)
    · exact plain_on (by omega) (by omega) (h.non _) fun _ h => by cases h
    · exact m _ (by omega)
    · exact plain_on (by omega) (by omega) (h.fin _) fun _ h => by cases h

theorem readsS (h : L.Ok H) {l : Nat} (hl : 12 ≤ l) : L.P.ReadsS (L.lo l) := by
  refine ⟨fun k q hq => ?_, fun k => ⟨em_on (relOf_on h hl k).2, ?_⟩⟩
  · simp only [P, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨em_on ((relOf_on h hl k).1 p hp).1, em_on ((relOf_on h hl k).1 p hp).2⟩
  · simp only [P]
    split
    · rename_i hk
      have x := idx (PM_pos (T := T)) hk (R_pos (T := T))
      refine em_on fun t ht => ?_
      simp only [mxA, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact lo_val x.2.1 (by rw [val0_mx hk]; simp only; omega)
      · exact lo_ret _ (by simp only; omega) (by simp only; omega)
    · exact zr0_on _

theorem nc_lo (h : L.Ok H) {p g l : Nat} (hp : p < T.b) (hg : g < T.κ) (hl : 7 ≤ l) :
    L.loW l (T.un (T.n6 L.live p) g) ∧ L.loW l (baseW T + T.κ * p + g) := by
  have o := oS_lt (T := T)
  have b := baseW_eq (T := T)
  have u := T.un_lt (n6_lt' h hp) hg
  have w := divmod_lt hg hp
  exact ⟨loW_val (by unfold oS at o; omega) (by rw [val1_un (n6_lt' h hp) hg (unpUse_n6 h hp)]; simp only; omega),
    loW_ret _ (by omega) (by unfold nW; omega)⟩

theorem uprods_on (h : L.Ok H) {l : Nat} (hl : 7 ≤ l) (t : Nat) : ∀ p ∈ L.uprods t, p.1.on (L.loW l) ∧ p.2.on (L.loW l) := by
  intro p hp
  simp only [uprods, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have w : ∀ lst : List (F × WAtom), lst ⊆ q.1 ++ q.2 → (L.wform lst).on (L.loW l) := fun lst hs y hy => by
    simp only [wform, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    have ok := h.usp t q hq x (hs hx)
    cases e : x.2 with
    | nc p g =>
      rw [e] at ok hy
      simp only [watom, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (nc_lo h ok.1 ok.2 hl).1
      · exact (nc_lo h ok.1 ok.2 hl).2
    | sh j =>
      rw [e] at ok hy
      obtain rfl := List.mem_singleton.1 hy
      have o := oS_lt (T := T)
      have b := baseW_eq (T := T)
      refine loW_val (by simp only [oU] at o ⊢; omega) ?_
      unfold val1
      rw [if_neg (by simp only; omega), if_pos (by simp only [oU]; omega)]; simp only; omega
  exact ⟨w _ (List.subset_append_left _ _), w _ (List.subset_append_right _ _)⟩

theorem readsW (h : L.Ok H) {l : Nat} (hl : 7 ≤ l) : L.P.ReadsW (L.loW l) := fun t q hq => by
  simp only [P, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact ⟨em_on (uprods_on h hl t p hp).1, em_on (uprods_on h hl t p hp).2⟩

theorem val1_el (e : Nat) {x : Nat} (hx : x < 8) : L.val1 (iel T e x) = (.other, el T e x) := by
  have o := oS_lt (T := T)
  unfold val1 iel
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, divmod_div _ hx, divmod_mod _ hx]

theorem Aff.on_mono {φ : Aff E} {p q : Nat → Prop} (h : φ.on p) (e : ∀ n, p n → q n) : φ.on q := fun t ht => e _ (h t ht)
theorem readsS_mono {P : Prog E} {p q : Nat → Prop} (h : P.ReadsS p) (e : ∀ n, p n → q n) : P.ReadsS q :=
  ⟨fun k t ht => ⟨Aff.on_mono (h.1 k t ht).1 e, Aff.on_mono (h.1 k t ht).2 e⟩,
   fun k => ⟨Aff.on_mono (h.2 k).1 e, Aff.on_mono (h.2 k).2 e⟩⟩
theorem readsW_mono {P : Prog E} {p q : Nat → Prop} (h : P.ReadsW p) (e : ∀ n, p n → q n) : P.ReadsW q :=
  fun k t ht => ⟨Aff.on_mono (h k t ht).1 e, Aff.on_mono (h k t ht).2 e⟩

theorem x0_on (h : L.Ok H) : L.P.x0.on (L.lo 13) ∧ L.P.y0.on (L.lo 13) ∧ L.P.x0'.on (L.loW 13) ∧ L.P.y0'.on (L.loW 13) := by
  have n0 := n0_eq T
  have b := baseW_eq (T := T)
  have m2 : 0 < T.M2 := h.fold.2.2 ▸ h.fold.1.p2
  have m1 : 0 < T.M1 := m1_pos _
  refine ⟨elt_on h fun x hx => lo_val (by unfold base; omega) ?_, elt_on h fun x hx => lo_val (by unfold base; omega) ?_,
    elt_on h fun x hx => loW_val (by unfold iel; omega) ?_, elt_on h fun x hx => loW_val (by unfold iel; omega) ?_⟩
  · unfold val0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp only; omega
  · unfold val0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp only; omega
  · rw [val1_el _ hx]; unfold el; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; simp only; omega
  · rw [val1_el _ hx]; unfold el; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; simp only; omega

theorem P_ok (h : L.Ok H) (l1 : L.P.len1 ≤ T.M) (l2 : L.P.len2 ≤ T.M) : L.P.Ok L.Φ := by
  have nu := nums T
  have o := oS_lt (T := T)
  have b := baseW_eq (T := T)
  have M : T.M ≤ L.Φ.M2 * L.Φ.M1 := by rw [h.fold.2.1, h.fold.2.2, Nat.mul_comm]; exact le_m1_m2 _
  have rS := readsS_mono (readsS h (Nat.le_refl _)) fun _ hn => hn.1
  have x := x0_on h
  have m2 : 0 < T.M2 := h.fold.2.2 ▸ h.fold.1.p2
  refine ⟨fun a ha c hc e => h.sep.slot a ha c hc (L.Xe.hom.inj e), by have := T.cover; simp only [P]; rw [Nat.mul_comm]; omega,
    by simp only [P, ← T.b_eqc]; omega, by simp only [P, ← T.b_eqc, nA]; omega, by simp only [P]; omega, rS.1, rS.2,
    ⟨Aff.on_mono x.1 fun _ hn => hn.1, Aff.on_mono x.2.1 fun _ hn => hn.1⟩, fun j g => ⟨?_, ?_⟩,
    readsW_mono (readsW h (Nat.le_refl _)) fun _ hn => hn.1, fun j => ⟨?_, ?_, ?_⟩,
    ⟨Aff.on_mono x.2.2.1 fun _ hn => hn.1, Aff.on_mono x.2.2.2 fun _ hn => hn.1⟩, h.fold.1, by omega, by omega⟩
  all_goals simp only [P]; split <;> first | exact zr0_on (· < nW T) | skip
  · rename_i c
    refine em_on (p := (· < nW T)) fun t ht => ?_
    simp only [ncA, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (nc_lo h c.1 c.2 (Nat.le_refl _)).1.1
    · exact (nc_lo h c.1 c.2 (Nat.le_refl _)).2.1
  · rename_i c
    refine em_on (p := (· < nW T)) fun t ht => ?_
    unfold tdA at ht
    split at ht
    · cases ht
    · obtain rfl := List.mem_singleton.1 ht
      have := T.un_lt (n11_lt' (by omega) c.1) c.2
      simp only [oS] at o ⊢; omega
  · exact em_on (p := (· < nW T)) fun t ht => by obtain rfl := List.mem_singleton.1 ht; simp only [oE] at b ⊢; omega
  · exact elt_on (p := (· < nW T)) h fun x hx => by unfold iel; omega
  · exact elt_on (p := (· < nW T)) h fun x hx => by unfold iel e2; split <;> omega

end Layout
end MM.Packed
