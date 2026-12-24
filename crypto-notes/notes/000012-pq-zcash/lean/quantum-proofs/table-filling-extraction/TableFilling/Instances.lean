import TableFilling.Binding
/-! Two formats, one with a binary Merkle tree and one without a tree, and provers for them. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

abbrev Bits (d : ℕ) := Fin d → Bool
def bit {d : ℕ} (p : Bits d) (i : ℕ) : Bool := if h : i < d then p ⟨i, h⟩ else false
def flip' {d : ℕ} (p : Bits d) (i : ℕ) (b : Bool) : Bits d := fun j => if j.1 = i then b else p j

section merkle
variable (d g : ℕ) (Dg N Dd : Type) [Fintype Dg] [Inhabited Dg] [Fintype N] [Fintype Dd] (rd : Dg × Dg → Bits d)
/-- One round and one binary tree of depth d.  The direct datum is the root and a nonce, a hash input is a pair of
digests, and rd reads the symbol from the leaf. -/
@[reducible] def merkle : Fmt where
  X := Bool
  Dat := Dg × N
  Ch := Bits d
  Pos := Bits d
  Sym := Bits d
  Str := Dg × Dg
  Dg := Dg
  Dd := Dd
  Y := Fin 1 × Bool × (Fin 1 → Option Dd)
  Wit := Bits d → Bits d
  r := 1
  g := g
  k := d + 1
  t _ := 1
  pl j := if j = 0 then univ else ∅
  enc := _root_.id
  len _ _ := d + 1
  top _ μ _ := (μ 0).elim default (·.1)
  sel _ p l u := if bit p (l - 1) then u.2 else u.1
  sym _ _ v := rd (v (Fin.last d))
  pad := default
  dflt _ := false
theorem merkle_hyp : (merkle d g Dg N Dd rd).Hyp := ⟨le_rfl, Function.injective_id, fun _ _ => le_rfl⟩
variable {d g Dg N Dd rd}
/-- On the statement true, read the position ρ and accept the all-ones symbol; a witness has two such positions.  On
false, which has no witness, read position 0 and accept the symbol ρ.  The extra predicate names the statement. -/
def twoIop (x : Bool) : Iop (merkle d g Dg N Dd rd) where
  ver ω := .ask 0 (if ω.1 then ω.2.2.2 0 else fun _ => false) fun s =>
    .leaf (s = if ω.1 then fun _ => true else ω.2.2.2 0)
  extra τ := τ.1.1 = x
  rel x w := x = true ∧ 2 ≤ #{p | w p = fun _ => true}
  Bad _ v π := if v.1 then (if 2 ≤ #{p | π 0 p = fun _ => true} then ∅ else univ.filter fun p : Bits d => π 0 p = fun _ => true)
    else {π 0 fun _ => false}
  Ext _ π := π 0
theorem two_hyp (x : Bool) : (twoIop (d := d) (g := g) (N := N) (Dd := Dd) (rd := rd) x).Hyp fun _ => 1 / 2 ^ d where
  reads ω f j p h := by
    obtain ⟨rfl, -⟩ | h := h
    exacts [⟨one_pos, mem_univ _⟩, h.elim]
  card ω f j := card_le_one.2 fun a x b y => by
    obtain ⟨-, rfl⟩ | x := (mem_filter.1 x).2
    · obtain ⟨-, rfl⟩ | y := (mem_filter.1 y).2
      exacts [rfl, y.elim]
    · exact x.elim
  past j v π π' h := by simp only [twoIop, h 0 (Nat.zero_le _)]
  dens j v π := by
    rw [show (1 / 2 ^ d : ℝ) * Fintype.card (Bits d) = 1 by simp, Nat.cast_le_one]
    simp only [twoIop]
    split_ifs with a b
    exacts [by simp, by omega, by simp]
  sound ω π a b := by
    have b := b 0
    obtain ⟨x', m, l, ρ⟩ := ω
    cases x' <;> simp only [twoIop, DTree.run, view, if_true, Bool.false_eq_true, if_false, decide_eq_true_eq] at a b ⊢
    · exact (b (mem_singleton.2 a.symm)).elim
    · refine ⟨trivial, by_contra fun c => b ?_⟩
      rw [if_neg c]; exact mem_filter.2 ⟨mem_univ _, a⟩

variable (h : Dg × Dg → Dg) (lf : Bits d → Dg × Dg)
/-- The hash input at height m above the leaf p. -/
def node : ℕ → Bits d → Dg × Dg
  | 0, p => lf p
  | m + 1, p => (h (node m (flip' p (d - 1 - m) false)), h (node m (flip' p (d - 1 - m) true)))
theorem node_congr : ∀ m (p p' : Bits d), (∀ i : Fin d, i.1 + m < d → p i = p' i) → node h lf m p = node h lf m p'
  | 0, p, p', e => congrArg lf (funext fun i => e i i.2)
  | m + 1, p, p', e => by
    have : ∀ b, node h lf m (flip' p (d - 1 - m) b) = node h lf m (flip' p' (d - 1 - m) b) := fun b =>
      node_congr m _ _ fun i hi => by
        simp only [flip']; split_ifs with c
        exacts [rfl, e i (by omega)]
    rw [node, node, this, this]
def root : Dg := h (node h lf d fun _ => false)
def paths (p : Bits d) : Fin (d + 1) → Dg × Dg := fun l => node h lf (d - l) p
variable {A : Type} [Fintype A]
theorem paths_valid (u : Run (merkle d g Dg N Dd rd) A) (μ : (merkle d g Dg N Dd rd).Mu) {c : N}
    (hμ : μ 0 = some (root u.h lf, c)) (p : Bits d) : u.path 0 μ p (paths u.h lf p) := by
  refine ⟨fun l hl => ?_, fun l hl => dif_neg (not_lt.2 hl)⟩
  have k : ∀ l < d + 1, lk (F := merkle d g Dg N Dd rd) (paths u.h lf p) l = node u.h lf (d - l) p := fun l hl => dif_pos hl
  cases l with
  | zero =>
    rw [k 0 hl]
    show _ = (μ 0).elim default (·.1)
    rw [hμ]; exact congrArg u.h (node_congr _ _ _ _ _ fun i hi => by omega)
  | succ l =>
    have hl : l < d := Nat.lt_of_succ_lt_succ hl
    show _ = if bit p l then (lk (F := merkle d g Dg N Dd rd) (paths u.h lf p) l).2
      else (lk (F := merkle d g Dg N Dd rd) (paths u.h lf p) l).1
    rw [k _ (by omega), k _ (by omega), show d - l = d - (l + 1) + 1 by omega, node,
      show d - 1 - (d - (l + 1)) = l by omega]
    have : ∀ b, bit p l = b → flip' p l b = p := fun b e => funext fun i => by
      simp only [flip']; split_ifs with c
      · rw [← e, bit, dif_pos hl]; exact congrArg p (Fin.ext c.symm)
      · rfl
    cases e : bit p l <;> simp [this _ e]
end merkle

/-- The checks of Π with check i left out: 0 is grinding, 1 the digests, 2 the paths. -/
def Run.accBut {F : Fmt} {A : Type} [Fintype A] (u : Run F A) (V : Iop F) (i : ℕ) (τ : F.Tr) : Prop :=
  (i ≠ 0 → ∀ j, τ.2 j ∈ F.valid) ∧ (i ≠ 1 → ∀ j : Fin F.r, τ.1.2.2.2.1 j = u.hd (mu j τ)) ∧
  (i ≠ 2 → ∀ j p, (V.ver (it τ)).reads (syms τ) j p → u.path j (mu j τ) p (op τ j p)) ∧
  (V.ver (it τ)).run (syms τ) = true ∧ V.extra τ
theorem Run.accBut_three {F : Fmt} {A : Type} [Fintype A] (u : Run F A) (V : Iop F) : u.accBut V 3 = u.acc V := by
  funext τ; simp [Run.accBut, Run.acc]

section provers
variable {d g : ℕ} {Dg N Dd : Type} [Fintype Dg] [Inhabited Dg] [Fintype N] [Fintype Dd] {rd : Dg × Dg → Bits d}
/-- A proof with the statement x, the datum m, the digest z and the paths v. -/
def prf (x : Bool) (m : Dg × N) (z : Dd) (v : Bits d → Fin (d + 1) → Dg × Dg) : (merkle d g Dg N Dd rd).Prf :=
  (x, fun _ => m, m, fun _ => z, fun _ => v)
def point (x : Bool) (z : Dd) : (merkle d g Dg N Dd rd).Y := (0, x, fun _ => some z)
theorem cut_one {α : Type} (a : α) : cut 1 (fun _ : Fin 1 => a) = fun _ => some a := funext fun i => if_pos i.2
variable {A : Type} [Fintype A] (u : Run (merkle d g Dg N Dd rd) A)
theorem prf_acc (i : ℕ) (x : Bool) (m : Dg × N) (z : Dd) (v) (out : A → (merkle d g Dg N Dd rd).Prf) {a : A}
    (e : out a = prf x m z v) (G) : u.accBut (twoIop x) i (tr out (a, G)) ↔ (i ≠ 0 → G (point x z) ∈ Fmt.valid _) ∧
      (i ≠ 1 → z = u.hd fun _ => some m) ∧
      (i ≠ 2 → u.path 0 (fun _ => some m) (if x then (G (point x z)).2 else fun _ => false)
        (v (if x then (G (point x z)).2 else fun _ => false))) ∧
      rd (v (if x then (G (point x z)).2 else fun _ => false) (Fin.last d)) = if x then fun _ => true else (G (point x z)).2 := by
  have t : tr out (a, G) = (prf x m z v, fun _ => G (point x z)) := by
    rw [tr, e]; congr 1; funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact congrArg (fun c => G (0, x, c)) (cut_one z)
  have μ : mu 0 ((prf x m z v, fun _ => G (point x z)) : (merkle d g Dg N Dd rd).Tr) = fun _ => some m := cut_one m
  rw [t, Run.accBut]
  refine and_congr (imp_congr_right fun _ => ⟨fun k => k 0, fun k _ => k⟩) (and_congr (imp_congr_right fun _ =>
    ⟨fun k => μ ▸ k 0, fun k j => ?_⟩) (and_congr (imp_congr_right fun _ => ⟨fun k => μ ▸ k 0 _ (Or.inl ⟨rfl, rfl⟩), ?_⟩) ?_))
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact k.trans (congrArg u.hd μ.symm)
  · rintro k j p (⟨rfl, rfl⟩ | c)
    exacts [μ ▸ k, c.elim]
  · exact ⟨fun k => of_decide_eq_true k.1, fun k => ⟨decide_eq_true k, rfl⟩⟩

variable {n : ℕ} (h : Dg × Dg → Dg) (hd : (Fin 1 → Option (Dg × Fin (n + 1))) → Dd) (lf : Bits d → Dg × Dg) (x : Bool)
/-- The digest for the nonce t. -/
def dig (t : Fin (n + 1)) : Dd := hd fun _ => some (root h lf, t)
def pick {α : Type} (S : Finset α) (a : Fin (n + 1) → α) : Fin (n + 1) := if c : ∃ t, a t ∈ S then c.choose else 0
theorem pick_mem {α : Type} {S : Finset α} {a : Fin (n + 1) → α} (c : ∃ t, a t ∈ S) : a (pick S a) ∈ S := by
  rw [pick, dif_pos c]; exact c.choose_spec
/-- Commit to the leaves lf, read the answers for n + 1 nonces, and send a nonce whose answer lies in S. -/
def grind (S : Finset (merkle d g Dg (Fin (n + 1)) Dd rd).Ans) (a : Fin (n + 1) → (merkle d g Dg (Fin (n + 1)) Dd rd).Ans) :
    (merkle d g Dg (Fin (n + 1)) Dd rd).Prf :=
  prf x (root h lf, pick S a) (dig h hd lf (pick S a)) (paths h lf)
def points (t : Fin (n + 1)) : (merkle d g Dg (Fin (n + 1)) Dd rd).Y := point x (dig h hd lf t)
theorem grind_prob (inj : Function.Injective (dig h hd lf)) (i : ℕ) (S : Finset (merkle d g Dg (Fin (n + 1)) Dd rd).Ans)
    (hS : ∀ v, v ∈ S ↔ (i ≠ 0 → v ∈ Fmt.valid _) ∧
      rd (lf (if x then v.2 else fun _ => false)) = if x then fun _ => true else v.2) :
    readProb (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd (points h hd lf x) (grind h hd lf x S)
      ((reader (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd (points h hd lf x)).accBut (twoIop x) i)
      = 1 - (1 - share S) ^ (n + 1) := by
  have y : Function.Injective (points (g := g) (rd := rd) h hd lf x) :=
    fun a b e => inj (Option.some.inj (congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 0))
  refine reader_hit (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd _ y S _ _ fun G => ?_
  rw [prf_acc _ i x (root h lf, pick S fun t => G (points h hd lf x t)) (dig h hd lf (pick S fun t => G (points h hd lf x t)))
    (paths h lf) (grind h hd lf x S) rfl]
  have k : ∀ t, G (point x (dig h hd lf t)) ∈ S ↔ _ := fun t => hS _
  have l : ∀ p, paths h lf p (Fin.last d) = lf p := fun p => by simp [paths, node]
  simp only [l]
  constructor
  · exact fun c => ⟨_, (k _).2 ⟨c.1, c.2.2.2⟩⟩
  · intro c
    have := (k _).1 (pick_mem c)
    exact ⟨this.1, fun _ => rfl, fun _ => paths_valid lf (reader (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd (points h hd lf x)) _ rfl _, this.2⟩
end provers

section plain
variable (d : ℕ)
/-- One round without a tree and without grinding.  The direct datum is a guess of the challenge. -/
@[reducible] def plain (Dd : Type) [Fintype Dd] : Fmt where
  X := Unit
  Dat := Bits d
  Ch := Bits d
  Pos := Unit
  Sym := Unit
  Str := Unit
  Dg := Unit
  Dd := Dd
  Y := Fin 1 × Unit × (Fin 1 → Option Dd)
  Wit := Unit
  r := 1
  g := 0
  k := 0
  t _ := 0
  pl _ := ∅
  enc := _root_.id
  len _ _ := 0
  top _ _ _ := ()
  sel _ _ _ _ := ()
  sym _ _ _ := ()
  pad := ()
  dflt := ()
theorem plain_hyp (Dd : Type) [Fintype Dd] : (plain d Dd).Hyp := ⟨le_rfl, Function.injective_id, fun _ _ => le_rfl⟩
def guessIop (Dd : Type) [Fintype Dd] : Iop (plain d Dd) where
  ver ω := .leaf (ω.2.1 0 = ω.2.2.2 0)
  extra _ := True
  rel _ _ := False
  Bad _ v _ := (v.2.1 0).toFinset
  Ext _ _ := ()
theorem guess_hyp (Dd : Type) [Fintype Dd] : (guessIop d Dd).Hyp fun _ => 1 / 2 ^ d where
  reads _ _ _ _ h := h.elim
  card _ _ _ := by simp [guessIop, DTree.reads]
  past _ _ _ _ _ := rfl
  dens j v π := by
    rw [show (1 / 2 ^ d : ℝ) * Fintype.card (Bits d) = 1 by simp, Nat.cast_le_one]
    simp only [guessIop]; cases v.2.1 0 <;> simp
  sound ω π a b := b 0 (by
    have := of_decide_eq_true a
    simp [guessIop, view, cut, this])
/-- Read the challenge, then send it as the guess. -/
def echo (a : Fin 1 → (plain d Unit).Ans) : (plain d Unit).Prf :=
  ((), fun _ => (a 0).2, (a 0).2, fun _ => (), fun _ _ => Fin.elim0)
end plain
theorem one_tree {d g : ℕ} {Dg N Dd : Type} [Fintype Dg] [Inhabited Dg] [Fintype N] [Fintype Dd] (rd : Dg × Dg → Bits d) :
    ∀ j < (merkle d g Dg N Dd rd).r, (merkle d g Dg N Dd rd).pl j ≠ ∅ → 1 ≤ (merkle d g Dg N Dd rd).t j ∧
      (merkle d g Dg N Dd rd).t j ≤ #((merkle d g Dg N Dd rd).pl j) ∧ (merkle d g Dg N Dd rd).t j ≤ 1 :=
  fun _ _ c => ⟨le_rfl, card_pos.2 (nonempty_iff_ne_empty.2 c), le_rfl⟩
theorem one_fields (F : Fmt) (T0 T q b) : (Par.one F T0 T q b).T0 = T0 ∧ (Par.one F T0 T q b).T = T ∧ (Par.one F T0 T q b).q = q :=
  ⟨rfl, rfl, rfl⟩

end TableFilling
