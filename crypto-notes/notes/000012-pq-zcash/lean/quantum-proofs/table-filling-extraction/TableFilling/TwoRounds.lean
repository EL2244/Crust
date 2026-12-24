import TableFilling.Instances
/-! A format with two rounds, one tree and t openings, and its honest prover. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

section format
variable (d g t n : ℕ) (X Dg Dd : Type) [Fintype X] [Fintype Dg] [Inhabited Dg] [Fintype Dd]
/-- Two rounds, with a binary tree of depth d in round 0.  A direct datum is a root, a bit and a nonce, a challenge lists
t positions, a statement is in X, and a symbol is a leaf. -/
@[reducible] def spot : Fmt where
  X := X
  Dat := Dg × Bool × Fin (n + 1)
  Ch := Fin t → Bits d
  Pos := Bits d
  Sym := Option (Dg × Dg)
  Str := Dg × Dg
  Dg := Dg
  Dd := Dd
  Y := Fin 2 × X × (Fin 2 → Option Dd)
  Wit := Bits d → Option (Dg × Dg)
  r := 2
  g := g
  k := d + 1
  t _ := t
  pl j := if j = 0 then univ else ∅
  enc := _root_.id
  len _ _ := d + 1
  top _ μ _ := (μ 0).elim default (·.1)
  sel _ p l u := if bit p (l - 1) then u.2 else u.1
  sym _ _ v := some (v (Fin.last d))
  pad := default
  dflt := none
theorem spot_hyp : (spot d g t n X Dg Dd).Hyp := ⟨one_le_two, Function.injective_id, fun _ _ => le_rfl⟩
variable {d}
/-- Read the listed positions and demand that each symbol passes the test c. -/
def asks {S : Type} (c : Bits d → S → Bool) : List (Bits d) → DTree (Bits d) S
  | [] => .leaf true
  | p :: l => .ask 0 p fun s => if c p s then asks c l else .leaf false
theorem asks_run {S : Type} (c : Bits d → S → Bool) (f) :
    ∀ l : List (Bits d), (asks c l).run f = true ↔ ∀ p ∈ l, c p (f 0 p) = true
  | [] => by simp [asks, DTree.run]
  | p :: l => by
    rw [asks, DTree.run, List.forall_mem_cons, ← asks_run c f l]
    split_ifs with a <;> simp [a, DTree.run]
theorem asks_reads {S : Type} (c : Bits d → S → Bool) (f j q) : ∀ l : List (Bits d), (asks c l).reads f j q → j = 0 ∧ q ∈ l
  | [], a => a.elim
  | p :: l, a => by
    rcases a with ⟨rfl, rfl⟩ | a
    · exact ⟨rfl, List.mem_cons_self⟩
    · beta_reduce at a
      split_ifs at a
      exacts [(asks_reads c f j q l a).imp_right (List.mem_cons_of_mem _), a.elim]
variable {g t n X Dg Dd} (chk : X → Bool → Bits d → Dg × Dg → Bool) (β : (Fin t → Bits d) → Bool) (θ : ℕ)
/-- The symbol is a leaf, and passes test c of the statement x at position p. -/
def good (x : X) (c : Bool) (p : Bits d) (s : Option (Dg × Dg)) : Bool := s.elim false (chk x c p)
/-- The second message must repeat the bit β of the first challenge, and the leaves at the positions of the second
challenge must pass the test with that bit.  A witness passes one of the two tests at more than θ positions. -/
def spotIop : Iop (spot d g t n X Dg Dd) where
  ver ω := if (ω.2.1 1).2.1 = β (ω.2.2.2 0) then asks (good chk ω.1 (β (ω.2.2.2 0))) (List.ofFn (ω.2.2.2 1))
    else .leaf false
  extra _ := True
  rel x w := ∃ c, θ < #{p | good chk x c p (w p) = true}
  Bad j v π := if j = 1 ∧ #{p | good chk v.1 ((v.2.2 0).elim false β) p (π 0 p) = true} ≤ θ then
    Fintype.piFinset fun _ => univ.filter fun p : Bits d => good chk v.1 ((v.2.2 0).elim false β) p (π 0 p) = true else ∅
  Ext _ π := π 0
theorem spot_reads (ω f j p) (a : ((spotIop (g := g) (n := n) (Dd := Dd) chk β θ).ver ω).reads f j p) :
    j = 0 ∧ p ∈ List.ofFn (ω.2.2.2 1) := by
  simp only [spotIop] at a
  split_ifs at a
  exacts [asks_reads _ _ _ _ _ a, a.elim]
theorem spotIop_hyp : (spotIop (g := g) (n := n) (Dd := Dd) chk β θ).Hyp
    fun j => if j = 1 then (θ / 2 ^ d) ^ t else 0 where
  reads ω f j p a := by obtain ⟨rfl, -⟩ := spot_reads chk β θ ω f j p a; exact ⟨two_pos, mem_univ _⟩
  card ω f j := (card_le_card (t := (List.ofFn (ω.2.2.2 1)).toFinset) fun p a =>
    List.mem_toFinset.2 (spot_reads chk β θ ω f j p (mem_filter.1 a).2).2).trans
      ((List.toFinset_card_le _).trans_eq List.length_ofFn)
  past j v π π' h := by simp only [spotIop, h 0 (Nat.zero_le _)]
  dens j v π := by
    simp only [spotIop]
    split_ifs with a b b
    · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast a.2) _
    · exact absurd a.1 b
    · rw [card_empty, Nat.cast_zero]; positivity
    · simp
  sound ω π a b := by
    have b := b 1
    simp only [spotIop] at a b ⊢
    split_ifs at a with c
    swap; · cases a
    refine ⟨β (ω.2.2.2 0), by_contra fun k => b ?_⟩
    have v : (view (F := spot d g t n X Dg Dd) ((1 : Fin 2) : ℕ) ω).2.2 0 = some (ω.2.2.2 0) := rfl
    rw [v, if_pos ⟨trivial, not_lt.1 k⟩]
    exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, (asks_run _ _ _).1 a _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩
/-- A false statement and a string that passes both tests at θ positions force this error on any bad sets and extractor. -/
theorem spot_error {x : X} (hx : ∀ w, ¬ (spotIop (g := g) (n := n) (Dd := Dd) chk β θ).rel x w) (π : Bits d → Option (Dg × Dg))
    (hπ : ∀ c, θ ≤ #{p | good chk x c p (π p) = true}) {V : Iop (spot d g t n X Dg Dd)} {e : Fin 2 → ℝ}
    (ver : V.ver = (spotIop chk β θ).ver) (rel : V.rel = (spotIop chk β θ).rel) (hV : V.Hyp e) :
    (θ / 2 ^ d) ^ t ≤ e 0 + e 1 := by
  have cc : (Fintype.card (Fin t → Bits d) : ℝ) = (2 ^ d) ^ t := by simp
  have c0 : (0 : ℝ) < (2 ^ d) ^ t := by positivity
  let ω : (Fin t → Bits d) → (Fin t → Bits d) → (spot d g t n X Dg Dd).IT := fun a b =>
    (x, ![(default, false, 0), (default, β a, 0)], (default, false, 0), ![a, b])
  have dens : ∀ (j : Fin 2) v, (#(V.Bad j v fun _ => π) : ℝ) ≤ e j * (2 ^ d) ^ t := fun j v => cc ▸ hV.dens j v _
  have pos : ∀ j : Fin 2, 0 ≤ e j := fun j =>
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (dens j (view 0 (ω default default)))) c0
  have v0 : ∀ a b, view ((0 : Fin 2) : ℕ) (ω a b) = view 0 (ω default default) := fun a b =>
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))
  have v1 : ∀ a b, view ((1 : Fin 2) : ℕ) (ω a b) = view 1 (ω a default) := fun a b =>
    Prod.ext rfl (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
  rw [div_pow, div_le_iff₀ c0, add_mul]
  by_cases all : ∀ a, a ∈ V.Bad (0 : Fin 2) (view 0 (ω default default)) fun _ => π
  · have k := dens 0 (view 0 (ω default default))
    rw [eq_univ_iff_forall.2 all, card_univ, cc] at k
    have : (θ : ℝ) ≤ 2 ^ d := by exact_mod_cast (hπ false).trans ((card_le_univ _).trans_eq (by simp))
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg θ) this t, mul_nonneg (pos 1) c0.le]
  · obtain ⟨a, ha⟩ := not_forall.1 all
    have sub : (Fintype.piFinset fun _ : Fin t => univ.filter fun p => good chk x (β a) p (π p) = true)
        ⊆ V.Bad (1 : Fin 2) (view 1 (ω a default)) fun _ => π := fun b hb => by
      by_contra k
      refine hx _ (rel ▸ hV.sound (ω a b) (fun _ => π) ?_ fun j => ?_)
      · rw [ver]
        refine (congrArg (DTree.run _) (if_pos rfl)).trans ((asks_run _ _ _).2 fun q hq => ?_)
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact (mem_filter.1 (Fintype.mem_piFinset.1 hb i)).2
      · fin_cases j
        exacts [fun m => ha (v0 a b ▸ m), fun m => k (v1 a b ▸ m)]
    have k := ((Nat.cast_le (α := ℝ)).2 (card_le_card sub)).trans (dens 1 _)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow] at k
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg θ) ((Nat.cast_le (α := ℝ)).2 (hπ (β a))) t, mul_nonneg (pos 0) c0.le]
end format

section prover
variable {d g t n : ℕ} {X Dg Dd : Type} [Fintype X] [Fintype Dg] [Inhabited Dg] [Fintype Dd]
  (chk : X → Bool → Bits d → Dg × Dg → Bool)
  (β : (Fin t → Bits d) → Bool) (θ : ℕ) (h : Dg × Dg → Dg) (hd : (Fin 2 → Option (Dg × Bool × Fin (n + 1))) → Dd)
  (lf : Bits d → Dg × Dg) (st : X)
/-- The first nonce, the repeated bit and the second nonce. -/
abbrev Try (n : ℕ) := Fin (n + 1) × Bool × Fin (n + 1)
def msg (x : Try n) : Fin 2 → Dg × Bool × Fin (n + 1) := ![(root h lf, false, x.1), (root h lf, x.2)]
def dgs (x : Try n) (j : Fin 2) : Dd := hd (cut (j + 1) (msg h lf x))
/-- The points of round 0 for every nonce, and of round 1 for every try. -/
def spots : Fin (n + 1) ⊕ Try n → Fin 2 × X × (Fin 2 → Option Dd)
  | .inl a => (0, st, cut 1 (dgs h hd lf (a, false, 0)))
  | .inr x => (1, st, cut 2 (dgs h hd lf x))
variable (g) in
/-- Grind in round 0, repeat the bit of the challenge, grind in round 1. -/
def chosen (a : Fin (n + 1) ⊕ Try n → (spot d g t n X Dg Dd).Ans) : Try n :=
  let x := pick (Fmt.valid _) fun s => a (.inl s)
  (x, β (a (.inl x)).2, pick (Fmt.valid _) fun s => a (.inr (x, β (a (.inl x)).2, s)))
def spotPrf (x : Try n) : (spot d g t n X Dg Dd).Prf :=
  (st, msg h lf x, msg h lf x 0, dgs h hd lf x, fun _ => paths h lf)
variable (g) in
/-- The experiment with the honest prover, which reads all these points. -/
def spotExp := readExp (F := spot d g t n X Dg Dd) h hd (fun i => spots h hd lf st ((Fintype.equivFin _).symm i))
  (spotIop_hyp chk β θ) fun a => spotPrf h hd lf st (chosen (X := X) (Dg := Dg) (Dd := Dd) g β fun z => a (Fintype.equivFin _ z))
/-- Among the prover's own messages, different ones have different digests. -/
def Distinct : Prop := ∀ (j : Fin 2) x x', dgs h hd lf x j = dgs h hd lf x' j →
  cut (j + 1) (msg h lf x) = cut (j + 1) (msg h lf x')
theorem first_dg (x : Try n) : cut 1 (dgs h hd lf x) = cut 1 (dgs h hd lf (x.1, false, 0)) := cut_eq.2 fun i hi => by
  obtain rfl : i = 0 := Fin.ext (by omega)
  exact congrArg hd (cut_eq.2 fun i hi => by obtain rfl : i = 0 := Fin.ext (by simpa using hi); rfl)
theorem spot_acc {A : Type} [Fintype A] (u : Run (spot d g t n X Dg Dd) A) (e1 : u.h = h) (e2 : u.hd = hd)
    (ok : ∀ c p, chk st c p (lf p) = true) (G : (spot d g t n X Dg Dd).Y → (spot d g t n X Dg Dd).Ans)
    (a : ∃ s, G (spots h hd lf st (.inl s)) ∈ Fmt.valid _) (b : ∀ x c, ∃ s, G (spots h hd lf st (.inr (x, c, s))) ∈ Fmt.valid _)
    (out : A → (spot d g t n X Dg Dd).Prf) {w : A} (e : out w = spotPrf h hd lf st (chosen (X := X) (Dg := Dg) (Dd := Dd) g β fun z => G (spots h hd lf st z))) :
    u.acc (spotIop chk β θ) (tr out (w, G)) := by
  subst e1 e2
  obtain ⟨x, hx⟩ : ∃ x, x = chosen (X := X) (Dg := Dg) (Dd := Dd) g β fun z => G (spots u.h u.hd lf st z) := ⟨_, rfl⟩
  have t0 : (tr out (w, G)).2 0 = G (spots u.h u.hd lf st (.inl x.1)) := by
    simp only [tr, e, ← hx]; exact congrArg (fun c => G (0, st, c)) (first_dg u.h u.hd lf x)
  have t1 : (tr out (w, G)).2 1 = G (spots u.h u.hd lf st (.inr x)) := by simp only [tr, e, ← hx]; rfl
  have p : (tr out (w, G)).1 = spotPrf u.h u.hd lf st x := e.trans (by rw [hx])
  generalize tr out (w, G) = τ at *
  obtain ⟨π, ρ⟩ := τ
  obtain rfl : π = _ := p
  refine ⟨fun j => ?_, fun _ => rfl, fun j q r => ?_, ?_, trivial⟩
  · fin_cases j
    · exact t0 ▸ hx ▸ pick_mem a
    · exact t1 ▸ hx ▸ pick_mem (b _ _)
  · obtain ⟨rfl, -⟩ := spot_reads chk β θ _ _ j q r
    exact paths_valid (g := g) (N := Bool × Fin (n + 1)) (Dd := Unit) (rd := fun _ _ => false) lf
      (reader (F := merkle d g Dg (Bool × Fin (n + 1)) Unit fun _ _ => false) u.h (fun _ => ()) Fin.elim0)
      (fun _ => some (root u.h lf, false, x.1)) rfl q
  · have c : x.2.1 = β (ρ 0).2 := by rw [show ρ 0 = _ from t0, hx]; rfl
    refine (congrArg (DTree.run _) (if_pos c)).trans ((asks_run _ _ _).2 fun q _ => ?_)
    show chk st _ q (paths u.h lf q (Fin.last d)) = true
    simp [paths, node, ok]
theorem miss {Y R : Type} [Fintype Y] [Fintype R] [Nonempty R] {y : Fin n → Y} (hy : Function.Injective y) (S : Finset R) :
    (#{G : Y → R | ¬ ∃ t, G (y t) ∈ S} : ℝ) = (1 - #S / Fintype.card R) ^ n * Fintype.card (Y → R) := by
  have c : (0 : ℝ) < Fintype.card (Y → R) := by exact_mod_cast Fintype.card_pos
  have a := hit_count hy S
  have b := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := univ) fun G : Y → R => ∃ t, G (y t) ∈ S)
  rw [div_eq_iff c.ne'] at a
  rw [Nat.cast_add, card_univ] at b
  linarith
theorem reader_union {F : Fmt} (h : F.Str → F.Dg) (hd : F.Mu → F.Dd) {m : ℕ} (y : Fin m → F.Y) {ι : Type} [Fintype ι]
    (z : ι → Fin n → F.Y) (hz : ∀ i, Function.Injective (z i)) (out : (Fin m → F.Ans) → F.Prf) (p : F.Tr → Prop)
    (e : ∀ G : F.Y → F.Ans, (∀ i, ∃ s, G (z i s) ∈ F.valid) → p (tr out (fun t => G (y t), G))) :
    1 - Fintype.card ι * (1 - 1 / 2 ^ F.g) ^ n ≤ readProb h hd y out p := by
  have c : (0 : ℝ) < Fintype.card (F.Y → F.Ans) := by exact_mod_cast Fintype.card_pos
  have v : (#F.valid : ℝ) / Fintype.card F.Ans = 1 / 2 ^ F.g := by
    have := share_valid (F := F) univ
    rwa [card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero), mul_one,
      show hits _ univ = Fmt.valid _ from filter_true_of_mem fun _ _ => mem_univ _] at this
  have m1 : ∀ i, (#{G : F.Y → F.Ans | ¬ ∃ s, G (z i s) ∈ F.valid} : ℝ)
      = (1 - 1 / 2 ^ F.g) ^ n * Fintype.card (F.Y → F.Ans) := fun i => by rw [← v]; convert miss (hz i) F.valid
  rw [readProb, on, reader_prob, le_div_iff₀ c]
  have k : univ ⊆ (univ.filter fun G : F.Y → F.Ans => p (tr out (fun t => G (y t), G))) ∪ univ.biUnion fun i => {G : F.Y → F.Ans | ¬ ∃ s, G (z i s) ∈ F.valid} := fun G _ => by
    by_cases b : ∀ i, ∃ s, G (z i s) ∈ F.valid
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ G, e G b⟩)
    · obtain ⟨i, b⟩ := not_forall.1 b
      exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ G, b⟩⟩)
  have k := (Nat.cast_le (α := ℝ)).2 ((card_le_card k).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add, Nat.cast_sum, sum_congr rfl fun x _ => m1 x, sum_const, card_univ, card_univ, nsmul_eq_mul] at k
  linarith
variable (inj : Distinct h hd lf) (ok : ∀ c p, chk st c p (lf p) = true) {P : Par}
  (hP : P.T0 = Fintype.card (Fin (n + 1) ⊕ Try n))
include inj ok hP in
theorem spot_accept : 1 - (2 * n + 3) * (1 - 1 / 2 ^ g) ^ (n + 1) ≤ (spotExp g chk β θ h hd lf st).accept P := by
  rw [spotExp, readExp_accept _ _ _ _ _ hP]
  refine le_of_eq_of_le ?_ (reader_union (F := spot d g t n X Dg Dd) h hd _ (ι := Option (Fin (n + 1) × Bool))
    (fun o s => spots h hd lf st (o.elim (.inl s) fun x => .inr (x.1, x.2, s))) (fun o a b e => ?_) _ _ fun G k => ?_)
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  · cases o
    · exact congrArg (·.2.2) (cut_eq.1 (inj 0 _ _ (cut_eq.1 (congrArg (·.2.2) e) 0 one_pos)) 0 one_pos)
    · exact congrArg (·.2.2) (cut_eq.1 (inj 1 _ _ (cut_eq.1 (congrArg (·.2.2) e) 1 one_lt_two)) 1 one_lt_two)
  · refine spot_acc chk β θ h hd lf st _ rfl rfl ok G (k none) (fun x c => k (some (x, c))) _ ?_
    simp only [Equiv.symm_apply_apply]
theorem many_tries {m : ℕ} (hm : m = 2 ^ 17) : (2 * m + 1 : ℝ) * (1 - 1 / 2 ^ 12) ^ m ≤ 0.55 := by
  have a := pow_le_pow_left₀ (by norm_num) (show (1 - 1 / 2 ^ 12 : ℝ) ≤ Real.exp (-(1 / 2 ^ 12)) by
    linarith [Real.add_one_le_exp (-(1 / 2 ^ 12))]) m
  have m' : (m : ℝ) = 2 ^ 17 := by rw [hm]; norm_num
  rw [← Real.exp_nat_mul, m', show (2 ^ 17 * -(1 / 2 ^ 12) : ℝ) = -((32 : ℕ) * 1) by norm_num, Real.exp_neg,
    Real.exp_nat_mul] at a
  have b : (2 : ℝ) ^ 32 ≤ Real.exp 1 ^ 32 := pow_le_pow_left₀ two_pos.le (by linarith [Real.exp_one_gt_d9]) _
  have c := a.trans (inv_anti₀ (by norm_num) b)
  generalize (1 - 1 / 2 ^ 12 : ℝ) ^ m = z at c
  rw [m']; norm_num at c ⊢; linarith
end prover

end TableFilling
