import Model.Batch.PackedLess
set_option linter.unusedSectionVars false
namespace E2E.PP.Val
open MM.Index hiding nA base
open Lean.Grind MM MM.Packed MM.Packed.Lay MM.Packed.Layout

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι] {T : Task} (L : Layout F E ι T)
  (a : Nat → Nat → F) (b : Nat → F)

def sg (T : Task) (a : Nat → Nat → F) (z g : Nat) : F := a (isrc T z) g * a (iρb T z) g
def av (T : Task) (a : Nat → Nat → F) (g : Nat) : Atom → F
  | .res i => a (imask T i) g + a (iret T i) g
  | .mres p => a (T.mx p) g + a (iretM T p) g
def rel (T : Task) (a : Nat → Nat → F) (s : RelSpec F) (g : Nat) : F := evalS (fun z => sg T a z g) (av T a g) s
def unitAt (T : Task) (a : Nat → Nat → F) (u e : Nat) : F := av T a (e / T.c) (.mres (T.c * u + e % T.c))
def ncV (p g : Nat) : F := b (T.un (T.n6 L.live p) g) + b (baseW T + T.κ * p + g)
def tdV (j g : Nat) : F := if j < 2 * T.G then L.word j g else b (T.un (T.n11 j) g) + L.word j g
def uV (t : Nat) : F := L.C.uval t (fun n _ => b n) 0

structure Eqs : Prop where
  sq : ∀ n, n < T.R → ∀ g, g < T.κ → (a (isrc T n) g - a (iρ T n) g) * (a (isrc T n) g + a (iρ T n) g) = 0
  inv : ∀ n, n < T.R → ∀ g, g < T.κ → a (iρb T n) g * a (iρ T n) g = 1
  msk : ∀ i, i < PM T → ∀ g, g < T.κ → rel T a (L.msk i) g = av T a g (.res i)
  mxd : ∀ p, p < T.b → ∀ g, g < T.κ → rel T a (L.mxd p) g = mix 8 L.c0 (unitAt T a (p / T.c)) (T.c * g + p % T.c)
  non : ∀ p, p < T.b → ∀ g, g < T.κ → rel T a (L.non p) g = ncV L b p g
  fin : ∀ j, j < 248 * T.G → ∀ g, g < T.κ → rel T a (L.fin j) g = tdV L b j g
  u : ∀ t, t < 648 * T.K → uV L b t = b (oU T + t) + L.us t

def ev (a : Nat → Nat → F) (g : Nat) (φ : Aff F) : F := φ.fn (fun n _ => a n g) 0
def lhs (k g : Nat) : F := lsum (L.relOf k).1 (fun p => ev a g p.1 * ev a g p.2) + ev a g (L.relOf k).2
def tgtF (k g : Nat) : F :=
  (if T.n4 ≤ k ∧ k < T.n4 + T.b then mix 8 L.c0 (unitAt T a ((k - T.n4) / T.c)) (T.c * g + (k - T.n4) % T.c) else 0)
  + (if nA T ≤ k ∧ k < nA T + T.b then ncV L b (k - nA T) g else 0)
  + if nB T ≤ k ∧ k < nB T + 248 * T.G then tdV L b (k - nB T) g else 0

theorem form_ev (g : Nat) (φ : Form F) : ev a g (form T φ) = evalF (av T a g) φ := by
  simp only [ev, form, Aff.fn, evalF, lsum_flatMap]
  congr 1
  refine lsum_congr fun t _ => ?_
  cases t.2 <;> simp only [atom, av, lsum_cons, lsum_nil] <;> grind

theorem plain_ev (s : RelSpec F) (ex : List (F × Nat)) (g : Nat) :
    lsum (plain T s ex).1 (fun p => ev a g p.1 * ev a g p.2) + ev a g (plain T s ex).2
      = rel T a s g + lsum ex fun p => p.1 * a p.2 g := by
  have e1 : ev a g (plain T s ex).2 = ev a g (form T s.lin) + lsum ex fun p => p.1 * a p.2 g := by
    simp only [ev, plain, Aff.fn, lsum_append]; grind
  have e2 : lsum s.sg (fun t => ev a g ⟨[(t.1, isrc T t.2)], 0⟩ * ev a g ⟨[(1, iρb T t.2)], 0⟩) = lsum s.sg fun t => t.1 * sg T a t.2 g :=
    lsum_congr fun t _ => by simp only [ev, Aff.fn, lsum_cons, lsum_nil, sg]; grind
  have e3 : lsum s.pr (fun t => ev a g (form T t.1) * ev a g (form T t.2))
      = lsum s.pr fun t => evalF (av T a g) t.1 * evalF (av T a g) t.2 := lsum_congr fun t _ => by rw [form_ev, form_ev]
  rw [e1, form_ev]
  simp only [plain, prodsOf, lsum_append, lsum_map, e2, e3, rel, evalS]; grind

variable {L a b} {A B : Nat → E → E} (hA : ∀ n g, g < T.κ → A n (L.Xe.emb (L.sl g)) = L.Xe.emb (a n g))
  (hB : ∀ n x, B n x = L.Xe.emb (b n))

theorem em_fn {A : Nat → E → E} {x : E} {c : Nat → F} (e : ∀ n, A n x = L.Xe.emb (c n)) (φ : Aff F) :
    (L.em φ).fn A x = L.Xe.emb (φ.fn (fun n _ => c n) 0) := L.C.embA_fn (b := fun n _ => c n) (y := 0) e

include hA hB in
theorem err_eq (k : Nat) {g : Nat} (hg : g < T.κ) : (L.P.log A B).err k g = L.Xe.emb (lhs L a k g - tgtF L a b k g) := by
  have hm := L.Xe.hom
  have f := fun φ => em_fn (L := L) (A := A) (c := fun n => a n g) (fun n => hA n g hg) φ
  have t : (L.P.log A B).tgt k g = L.Xe.emb (tgtF L a b k g) := by
    rw [tgt_eq, tgtF, hm.add, hm.add]
    congr 1
    congr 1
    · split
      · rename_i c
        have hr : (k - T.n4) % T.c < T.c := Nat.mod_lt _ T.c_pos
        have hu : (k - T.n4) / T.c < 11 * T.K := div_lt_of_lt_mul' (by rw [← T.b_eqc]; omega)
        rw [show L.Xe.emb (mix 8 L.c0 _ _) = mix 8 (L.Xe.emb L.c0) _ _ from L.C.emb_mix 8 _ _ _]
        refine mix_congr cover' _ (fun e he => ?_) (divmod_lt hr hg)
        have h1 : T.c * ((k - T.n4) / T.c) + e % T.c < T.b := by rw [T.b_eqc]; exact divmod_lt (Nat.mod_lt _ T.c_pos) hu
        have h2 : e / T.c < T.κ := div_lt_of_lt_mul' he
        show (if T.c * ((k - T.n4) / T.c) + e % T.c < T.b then L.em (mxA T (T.c * ((k - T.n4) / T.c) + e % T.c)) else zr0).fn A (L.Xe.emb (L.sl (e / T.c))) = L.Xe.emb _
        rw [if_pos h1, em_fn (c := fun n => a n (e / T.c)) fun n => hA n _ h2]
        congr 1; simp only [mxA, Aff.fn, lsum_cons, lsum_nil, unitAt, av]; grind
      · exact hm.zero.symm
    · split
      · rename_i c
        show (if _ < T.b ∧ g < T.κ then L.em (L.ncA _ g) else zr0).fn B 0 = _
        rw [if_pos ⟨by omega, hg⟩, em_fn (c := b) fun n => hB n 0]
        congr 1; simp only [ncA, Aff.fn, lsum_cons, lsum_nil, ncV]; grind
      · exact hm.zero.symm
    · split
      · rename_i c
        show (if _ < 248 * T.G ∧ g < T.κ then L.em (L.tdA _ g) else zr0).fn B 0 = _
        rw [if_pos ⟨by omega, hg⟩, em_fn (c := b) fun n => hB n 0]
        congr 1; unfold tdA tdV
        split <;> simp only [Aff.fn, lsum_cons, lsum_nil] <;> grind
      · exact hm.zero.symm
  unfold Log.err
  rw [t, hm.sub, lhs, hm.add, hm.lsum]
  congr 2
  · show lsum (((L.relOf k).1.map fun p => (L.em p.1, L.em p.2)).map _) _ = _
    rw [lsum_map, lsum_map]
    exact lsum_congr fun p _ => by rw [hm.mul]; exact congr (congrArg _ (f p.1)) (f p.2)
  · exact f _

include hB in
theorem err_up {t : Nat} (ht : t < 648 * T.K) : (L.P.log A B).err' t = L.Xe.emb (uV L b t - (b (oU T + t) + L.us t)) := by
  have hm := L.Xe.hom
  have f := fun φ => em_fn (L := L) (A := B) (x := 0) (c := b) (fun n => hB n 0) φ
  unfold Log.err'
  rw [hm.sub]
  congr 1
  · show lsum (((L.uprods t).map fun p => (L.em p.1, L.em p.2)).map _) _ = L.Xe.emb (lsum (L.uprods t) _)
    rw [lsum_map, lsum_map, hm.lsum]
    exact lsum_congr fun p _ => by rw [hm.mul]; exact congr (congrArg _ (f p.1)) (f p.2)
  · show (if t < 648 * T.K then L.em ⟨[(1, oU T + t)], L.us t⟩ else zr0).fn B 0 = _
    rw [if_pos ht, f]; congr 1; simp only [Aff.fn, lsum_cons, lsum_nil]; grind

theorem tgt0 {k : Nat} (g : Nat) (c1 : ¬ (T.n4 ≤ k ∧ k < T.n4 + T.b)) (c2 : ¬ (nA T ≤ k ∧ k < nA T + T.b)) (c3 : ¬ nB T ≤ k) :
    tgtF L a b k g = 0 := by
  rw [tgtF, if_neg c1, if_neg c2, if_neg fun c => c3 c.1]; grind

theorem d_sq {n : Nat} (hn : n < T.R) (g : Nat) : lhs L a (2 * n) g - tgtF L a b (2 * n) g
      = (a (isrc T n) g - a (iρ T n) g) * (a (isrc T n) g + a (iρ T n) g) ∧
    lhs L a (2 * n + 1) g - tgtF L a b (2 * n + 1) g = a (iρb T n) g * a (iρ T n) g - 1 := by
  have nu := nums T
  have e0 : 2 * n / 2 = n ∧ (2 * n + 1) / 2 = n := by omega
  rw [tgt0 g (by omega) (by unfold nA; omega) (by omega), tgt0 g (by omega) (by unfold nA; omega) (by omega)]
  simp only [lhs, relOf, if_pos (show 2 * n < 2 * T.R by omega), if_pos (show 2 * n % 2 = 0 by omega), e0,
    if_pos (show 2 * n + 1 < 2 * T.R by omega), if_neg (show ¬ (2 * n + 1) % 2 = 0 by omega), ev, Aff.fn, lsum_cons, lsum_nil]
  constructor <;> grind

theorem d_msk {i : Nat} (hi : i < PM T) (g : Nat) : jm T i < T.nrel ∧
    lhs L a (jm T i) g - tgtF L a b (jm T i) g = rel T a (L.msk i) g - av T a g (.res i) := by
  have nu := nums T
  have e : L.relOf (jm T i) = L.masked i := by
    unfold relOf jm nA
    repeat' split
    all_goals first | omega | (congr 1; omega)
  refine ⟨by unfold jm; (repeat' split) <;> omega, ?_⟩
  rw [tgt0 g ?_ ?_ ?_, lhs, e, masked, plain_ev]
  · simp only [lsum_cons, lsum_nil, av]; grind
  all_goals unfold jm; (try unfold nA); repeat' split
  all_goals omega

theorem d_mix {p : Nat} (hp : p < T.b) (g : Nat) : lhs L a (T.n4 + p) g - tgtF L a b (T.n4 + p) g
    = rel T a (L.mxd p) g - mix 8 L.c0 (unitAt T a (p / T.c)) (T.c * g + p % T.c) := by
  have nu := nums T
  have e : L.relOf (T.n4 + p) = plain T (L.mxd p) [] := by
    unfold relOf; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [lhs, e, plain_ev, tgtF, if_pos (by omega), if_neg (by unfold nA; omega), if_neg (by omega), Nat.add_sub_cancel_left, lsum_nil]
  grind

theorem d_non {p : Nat} (hp : p < T.b) (g : Nat) :
    lhs L a (nA T + p) g - tgtF L a b (nA T + p) g = rel T a (L.non p) g - ncV L b p g := by
  have nu := nums T
  have z : nA T = T.n4 + T.b + 159 * T.G := rfl
  have e : L.relOf (nA T + p) = plain T (L.non p) [] := by
    unfold relOf
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [lhs, e, plain_ev, tgtF, if_neg (by omega), if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left, lsum_nil]
  grind

theorem d_fin {j : Nat} (hj : j < 248 * T.G) (g : Nat) :
    lhs L a (nB T + j) g - tgtF L a b (nB T + j) g = rel T a (L.fin j) g - tdV L b j g := by
  have nu := nums T
  have z : nA T = T.n4 + T.b + 159 * T.G := rfl
  have e : L.relOf (nB T + j) = plain T (L.fin j) [] := by
    unfold relOf
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
  rw [lhs, e, plain_ev, tgtF, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, lsum_nil]
  grind

theorem cases_k {k : Nat} (hk : k < T.nrel) : (∃ n, n < T.R ∧ (k = 2 * n ∨ k = 2 * n + 1)) ∨ (∃ i, i < PM T ∧ k = jm T i) ∨
    (∃ p, p < T.b ∧ (k = T.n4 + p ∨ k = nA T + p)) ∨ ∃ j, j < 248 * T.G ∧ k = nB T + j := by
  have nu := nums T
  have z : nA T = T.n4 + T.b + 159 * T.G := rfl
  by_cases c1 : k < 2 * T.R
  · exact .inl ⟨k / 2, by omega, by omega⟩
  by_cases c2 : k < T.n4
  · exact .inr (.inl ⟨k - 2 * T.R, by omega, by unfold jm; rw [if_pos (by omega)]; omega⟩)
  by_cases c3 : k < T.n4 + T.b
  · exact .inr (.inr (.inl ⟨k - T.n4, by omega, .inl (by omega)⟩))
  by_cases c4 : k < nA T
  · exact .inr (.inl ⟨k - 2 * T.R - T.b, by omega, by unfold jm; rw [if_neg (by omega), if_pos (by omega)]; omega⟩)
  by_cases c5 : k < nA T + T.b
  · exact .inr (.inr (.inl ⟨k - nA T, by omega, .inr (by omega)⟩))
  by_cases c6 : k < nB T
  · exact .inr (.inl ⟨k - 2 * T.R - 2 * T.b, by omega, by unfold jm; rw [if_neg (by omega), if_neg (by omega)]; omega⟩)
  · exact .inr (.inr (.inr ⟨k - nB T, by omega, by omega⟩))

include hA hB in
theorem true_iff : ((∀ k, k < T.nrel → ∀ g, g < T.κ → (L.P.log A B).err k g = 0) ∧
    ∀ t, t < 648 * T.K → (L.P.log A B).err' t = 0) ↔ Eqs L a b := by
  have nu := nums T
  have zA : nA T = T.n4 + T.b + 159 * T.G := rfl
  have z : ∀ y : F, L.Xe.emb y = 0 ↔ y = 0 := fun y =>
    ⟨fun e => L.Xe.hom.inj (e.trans L.Xe.hom.zero.symm), fun e => e ▸ L.Xe.hom.zero⟩
  have s : ∀ x y : F, x - y = 0 ↔ x = y := fun x y => by grind
  constructor
  · rintro ⟨h1, h2⟩
    have d : ∀ k, k < T.nrel → ∀ g, g < T.κ → lhs L a k g - tgtF L a b k g = 0 := fun k hk g hg =>
      (z _).1 ((err_eq hA hB k hg).symm.trans (h1 k hk g hg))
    exact ⟨fun n hn g hg => (d_sq hn g).1.symm.trans (d _ (by omega) g hg),
      fun n hn g hg => (s _ _).1 ((d_sq hn g).2.symm.trans (d _ (by omega) g hg)),
      fun i hi g hg => (s _ _).1 ((d_msk hi g).2.symm.trans (d _ (d_msk (L := L) (a := a) (b := b) hi g).1 g hg)),
      fun p hp g hg => (s _ _).1 ((d_mix hp g).symm.trans (d _ (by omega) g hg)),
      fun p hp g hg => (s _ _).1 ((d_non hp g).symm.trans (d _ (by omega) g hg)),
      fun j hj g hg => (s _ _).1 ((d_fin hj g).symm.trans (d _ (by omega) g hg)),
      fun t ht => (s _ _).1 ((z _).1 ((err_up (A := A) hB ht).symm.trans (h2 t ht)))⟩
  · intro e
    refine ⟨fun k hk g hg => ?_, fun t ht => by rw [err_up hB ht, z, s]; exact e.u t ht⟩
    rw [err_eq hA hB k hg, z]
    rcases cases_k hk with ⟨n, hn, rfl | rfl⟩ | ⟨i, hi, rfl⟩ | ⟨p, hp, rfl | rfl⟩ | ⟨j, hj, rfl⟩
    · rw [(d_sq hn g).1]; exact e.sq n hn g hg
    · rw [(d_sq hn g).2, s]; exact e.inv n hn g hg
    · rw [(d_msk hi g).2, s]; exact e.msk i hi g hg
    · rw [d_mix hp, s]; exact e.mxd p hp g hg
    · rw [d_non hp, s]; exact e.non p hp g hg
    · rw [d_fin hj, s]; exact e.fin j hj g hg

end E2E.PP.Val
