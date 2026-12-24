import Model.PF2.BlkAt
import Model.LF.LinkC
/-! Rows of the two sides of a phase. -/
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog E2E.LF
open Lighter.Row (pick)
attribute [local instance] Semiring.natCast Ring.intCast

theorem pairs_get {α β : Type} (l : List α) (f g : α → β) (i : Nat) :
    (l.flatMap fun x => [f x, g x])[i]? = (l[i / 2]?).map fun x => if i % 2 = 0 then f x else g x := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rcases i with _ | _ | i
    · simp
    · simp
    · rw [List.flatMap_cons, show (i + 1 + 1) / 2 = i / 2 + 1 by omega, show (i + 1 + 1) % 2 = i % 2 by omega]
      simpa using ih i
theorem pairs_len {α β : Type} (l : List α) (f g : α → β) : (l.flatMap fun x => [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
def bitF (b : Bool) : FP := if b then 1 else 0
def flatB (p : List (Bool × Bool)) : List FP := p.flatMap fun x => [bitF x.1, bitF x.2]
/-- The first place with an outcome, and which of its two challenges. -/
def chalIxOf (o : List (Option Bool)) : Option (Nat × Bool) := (o.getD (o.findIdx (·.isSome)) none).map (o.findIdx (·.isSome), ·)
def outs (p : List (Bool × Bool)) : List (Option Bool) := p.map fun x => pick x.1 x.2
def marks (n : Nat) (γ : Option (Nat × Bool)) : List (Bool × Bool) := (List.range n).map fun j => (decide (γ = some (j, false)), decide (γ = some (j, true)))
def fgC (bs : List FP) : Option Nat := (List.range 6).find? fun g => (1 + nuOf bs g).val == 0
theorem fg_eq (bs : List FP) : firstChalIx bs = fgC bs := by
  unfold firstChalIx fgC
  congr 1; funext g
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => Zp.ext h⟩
def Fg (p : List (Bool × Bool)) : Prop := fgC (flatB p) = (chalIxOf (outs p)).map (fun x => 2 * x.1 + x.2.toNat) ∧
  fgC (flatB (marks p.length (chalIxOf (outs p)))) = fgC (flatB p)
instance (p) : Decidable (Fg p) := by unfold Fg; infer_instance
theorem fg1 : ∀ a b : Bool, Fg [(a, b)] := by decide +kernel
theorem fg2 : ∀ a b c d : Bool, Fg [(a, b), (c, d)] := by decide +kernel
theorem fg3 : ∀ a b c d e f : Bool, Fg [(a, b), (c, d), (e, f)] := by decide +kernel
theorem fg_all {p : List (Bool × Bool)} (h1 : 1 ≤ p.length) (h3 : p.length ≤ 3) : Fg p := by
  match p, h1, h3 with
  | [(a, b)], _, _ => exact fg1 a b
  | [(a, b), (c, d)], _, _ => exact fg2 a b c d
  | [(a, b), (c, d), (e, f)], _, _ => exact fg3 a b c d e f
theorem chalIx_lt {o : List (Option Bool)} {j s} (h : chalIxOf o = some (j, s)) : j = o.findIdx (·.isSome) ∧ o[j]? = some (some s) := by
  unfold chalIxOf at h
  obtain ⟨x, a, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  rw [List.getD_eq_getElem?_getD] at a
  refine ⟨rfl, ?_⟩
  cases c : o[o.findIdx (·.isSome)]? with
  | none => rw [c] at a; cases a
  | some z => rw [c] at a; cases a; rfl

/-- A place: nonce, pair of challenges and kit. -/
abbrev Pn := Nat × (Sig.NP Int × Sig.NP Int) × KitDraw
variable (k : FKey) (B : HBat)
def ex (x : Pn) (s : Nat) : Int := rowL.expo k.s (B.d.nonce x.1) (if s = 0 then x.2.1.1 else x.2.1.2)
noncomputable def rowAt (x : Pn) (s : Nat) : Row :=
  (nat (sc (ex k B x s) x.2.2 s), bitF (bt (ex k B x s) x.2.2 s), B.z k x.1 (if s = 0 then x.2.1.1 else x.2.1.2))
def outAt (x : Pn) : (Nat × Nat) × Option Bool :=
  ((sc (ex k B x 0) x.2.2 0, sc (ex k B x 1) x.2.2 1), pick (bt (ex k B x 0) x.2.2 0) (bt (ex k B x 1) x.2.2 1))
theorem zip_get {α β γ : Type} {as : List α} {cs : List β} {er : List γ} {j : Nat} (h1 : cs.length = as.length) (h2 : er.length = as.length)
    (hj : j < cs.length) : (as.zip (cs.zip er))[j]? = some (as[j]'(by omega), cs[j], er[j]'(by omega)) := by
  rw [List.getElem?_eq_getElem (by simp; omega)]; simp
theorem rowsOf_eq {I ts : List Nat} {er : List KitDraw} {cs : List (Sig.NP Int × Sig.NP Int)} (h1 : cs.length = (nonces I).length)
    (h2 : er.length = (nonces I).length) (h3 : ts.length = (nonces I).length) (hn : ts.Nodup) :
    rowsOf k B I ts er (flatP cs) = ((nonces I).zip (cs.zip er)).flatMap fun x => [rowAt k B x 0, rowAt k B x 1] := by
  apply List.ext_getElem?
  intro i
  rw [pairs_get]
  unfold rowsOf withKits flatP
  simp only [List.getElem?_map, List.getElem?_zipIdx, pairs_get, Nat.zero_add, Option.map_map]
  by_cases c : i / 2 < cs.length
  · rw [zip_get h1 h2 c, List.getElem?_eq_getElem c]
    have a1 : (nonces I).getD (i / 2) 0 = (nonces I)[i / 2]'(by omega) := by simp [List.getD_eq_getElem?_getD, show i / 2 < (nonces I).length by omega]
    have a2 : ts.getD (i / 2) 0 = ts[i / 2]'(by omega) := by simp [List.getD_eq_getElem?_getD, show i / 2 < ts.length by omega]
    have a3 : setKit B.d.nonceKit ts er (ts[i / 2]'(by omega)) = er[i / 2]'(by omega) := by
      unfold setKit
      rw [if_pos (List.getElem_mem _), hn.idxOf_getElem]
      simp [List.getD_eq_getElem?_getD, show i / 2 < er.length by omega]
    have a4 : ∀ t, (2 * t + i % 2) / 2 = t ∧ (2 * t + i % 2) % 2 = i % 2 := fun t => by omega
    simp only [Option.map_some, Function.comp, a1, a2, HBat.v, HBat.bit, (a4 _).1, (a4 _).2, a3, val_cast, Option.some.injEq]
    have two : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases two with e | e <;> simp only [e, rowAt, ex, sc, bt, bitF, cast_sc, Sig.iv, BatchDraw.nonce, if_true, Nat.one_ne_zero, if_false,
      decide_eq_true_eq, reduceCtorEq] <;> rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
def tl (o : Option (Nat × Bool × Lighter.Vq)) (i : Nat) (s : Bool) : FP × (Nat → Fq) :=
  match o with
  | some (j, s', z) => if j = i ∧ s' = s then (1, fun m => (z (m / 256)).coeff (m % 256)) else (0, fun _ => 0)
  | none => (0, fun _ => 0)
theorem rowsW_get (v : List (Nat × Nat)) (o) (i : Nat) :
    (rowsW v o)[i]? = (v[i / 2]?).map fun x => (nat (if i % 2 = 0 then x.1 else x.2), tl o (i / 2) (decide (i % 2 = 1))) := by
  have e : rowsW v o = v.zipIdx.flatMap fun x => [((nat x.1.1, tl o x.2 false) : Row), (nat x.1.2, tl o x.2 true)] := by
    rcases o with _ | ⟨j, s, z⟩ <;> rfl
  rw [e, pairs_get, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
  have two : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases two with e | e <;> simp only [e] <;> rfl
theorem rows_rel {I : List Nat} (X : List Pn) (hX : X.length = (nonces I).length) (h1 : 1 ≤ X.length) (h3 : X.length ≤ 3)
    (o : Option (Nat × Bool × Lighter.Vq)) (ho : o.map (fun x => (x.1, x.2.1)) = chalIxOf ((X.map (outAt k B)).map (·.2)))
    (hz : ∀ j s z x, o = some (j, s, z) → X[j]? = some x → ∀ m, m < 1792 →
      B.z k x.1 (if s then x.2.1.2 else x.2.1.1) m = (z (m / 256)).coeff (m % 256)) :
    RowsRel I (some (X.flatMap fun x => [rowAt k B x 0, rowAt k B x 1])) (some (rowsW ((X.map (outAt k B)).map (·.1)) o)) ∧
    ∀ g, firstChalIx (bits (X.flatMap fun x => [rowAt k B x 0, rowAt k B x 1])) = some g →
      g / 2 = ((X.map (outAt k B)).map (·.2)).findIdx (·.isSome) := by
  let p : List (Bool × Bool) := X.map fun x => (bt (ex k B x 0) x.2.2 0, bt (ex k B x 1) x.2.2 1)
  have pl : p.length = X.length := List.length_map _
  have po : outs p = (X.map (outAt k B)).map (·.2) := by simp only [outs, p, List.map_map]; rfl
  have F := fg_all (p := p) (by omega) (by omega)
  have b1 : bits (X.flatMap fun x => [rowAt k B x 0, rowAt k B x 1]) = flatB p := by
    simp only [bits, flatB, p, List.map_flatMap, List.flatMap_map]; rfl
  have get : ∀ i, (rowsW ((X.map (outAt k B)).map (·.1)) o)[i]? =
      (X[i / 2]?).map fun x => ((rowAt k B x (i % 2)).1, tl o (i / 2) (decide (i % 2 = 1))) := fun i => by
    rw [rowsW_get, List.getElem?_map, List.getElem?_map, Option.map_map, Option.map_map]
    have two : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases two with e | e <;> simp only [e, rowAt, outAt, Function.comp_def, if_true, Nat.one_ne_zero, if_false]
  have tb : ∀ j s, (tl o j s).1 = bitF (decide (o.map (fun x => (x.1, x.2.1)) = some (j, s))) := fun j s => by
    clear ho hz get
    rcases o with _ | ⟨j', s', z⟩
    · rfl
    · simp only [tl, bitF, Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq]
      split <;> rfl
  have b2 : bits (rowsW ((X.map (outAt k B)).map (·.1)) o) = flatB (marks p.length (chalIxOf (outs p))) := by
    apply List.ext_getElem?
    intro i
    unfold bits flatB marks
    rw [List.getElem?_map, get, pairs_get, po, ← ho, pl]
    by_cases c : i / 2 < X.length
    · rw [List.getElem?_eq_getElem c, List.getElem?_map, List.getElem?_range c]
      have two : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases two with e | e <;> simp only [e, Option.map_some, tb] <;> rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
  have g1 : ∀ g, firstChalIx (bits (X.flatMap fun x => [rowAt k B x 0, rowAt k B x 1])) = some g →
      ∃ j s, chalIxOf ((X.map (outAt k B)).map (·.2)) = some (j, s) ∧ g = 2 * j + s.toNat := fun g hg => by
    rw [fg_eq, b1, F.1, po] at hg
    obtain ⟨⟨j, s⟩, a, e⟩ := Option.map_eq_some_iff.1 hg
    exact ⟨j, s, a, e.symm⟩
  refine ⟨⟨by rw [pairs_len, hX], ?_, by rw [fg_eq, fg_eq, b1, b2, F.2], fun g x x' hg e e' m hm => ?_⟩, fun g hg => ?_⟩
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, get, pairs_get, Option.map_map, Option.map_map]
    have two : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases two with e | e <;> simp only [e, Function.comp_def, if_true, Nat.one_ne_zero, if_false]
  · obtain ⟨j0, s0, a, rfl⟩ := g1 g hg
    rw [← ho] at a
    obtain ⟨⟨j, s, z⟩, rfl, q⟩ := Option.map_eq_some_iff.1 a
    have q1 : j = j0 := congrArg Prod.fst q
    have q2 : s = s0 := congrArg Prod.snd q
    subst q1 q2
    have d : (2 * j + s.toNat) / 2 = j ∧ (2 * j + s.toNat) % 2 = s.toNat := by cases s <;> simp <;> omega
    rw [pairs_get, d.1, d.2] at e
    rw [get, d.1, d.2] at e'
    obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [y1, Option.map_some] at e'
    have e'' := Option.some.inj e'
    subst e''
    have := hz j s z y rfl y1 m hm
    have t : tl (some (j, s, z)) j (decide (s.toNat = 1)) = (1, fun m => (z (m / 256)).coeff (m % 256)) := if_pos ⟨rfl, by cases s <;> rfl⟩
    dsimp only
    rw [t]
    refine Eq.trans ?_ this
    cases s <;> simp only [rowAt, Bool.toNat_false, Bool.toNat_true, if_true, Nat.one_ne_zero, if_false, Bool.false_eq_true]
  · obtain ⟨j, s, a, rfl⟩ := g1 g hg
    rw [← (chalIx_lt a).1]
    cases s <;> simp <;> omega

end E2E.PF2.Bk
