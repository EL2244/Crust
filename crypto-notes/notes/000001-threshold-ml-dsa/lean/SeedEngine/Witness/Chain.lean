import SeedEngine.Proof.Chain
import Common.Tools.Calls

/-! # Coins from a chain of digests: witnesses and controls

The premise on the check of one ring can be met. The coins must read the replies: under an oracle that leaves the reply out,
a program learns the coins first, fits its replies to them and wins with chance one. A true statement passes the tests and never
counts as a win. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Hashing Proof Proof.Chain
open scoped ENNReal

/-! ## An oracle that leaves the reply out -/
section Blind
variable {Name Dg Str Coins : Type}

/-- The program with the reply left out of each step, so that coins and digests do not read the replies. -/
def blind {α : Type} (p : Prog (Hashing Name Dg Str) (Ans Coins) α) : Prog (Hashing Name Dg Unit) (Ans Coins) α :=
  p.via fun
    | .name x => (call (Hashing.name x) : Prog (Hashing Name Dg Unit) (Ans Coins) Dg)
    | .step r g _ => (call (Hashing.step r g ()) : Prog (Hashing Name Dg Unit) (Ans Coins) (Dg × Coins))

/-- The coins of `n` steps from the digest `g` after `r` steps. -/
private def coins (f : (z : Hashing Name Dg Unit) → Ans Coins z) : ℕ → Dg → ℕ → List Coins
  | 0, _, _ => []
  | n + 1, g, r => (f (.step (r + 1) g ())).2 :: coins f n (f (.step (r + 1) g ())).1 (r + 1)

private theorem length_coins (f : (z : Hashing Name Dg Unit) → Ans Coins z) (n g r) : (coins f n g r).length = n := by
  induction n generalizing g r with
  | zero => rfl
  | succ n ih => simp [coins, ih]

private theorem fixed_walk {α : Type} (f : (z : Hashing Name Dg Unit) → Ans Coins z) (es : List Str) (g : Dg) (t : List (Str × Coins))
    (k : List (Str × Coins) → Prog (Hashing Name Dg Str) (Ans Coins) α) :
    fixed f (blind (walk Coins es g t >>= k)) = fixed f (blind (k (t ++ es.zip (coins f es.length g t.length)))) := by
  induction es generalizing g t with
  | nil => simp [walk]
  | cons e es ih => exact (ih (f (.step (t.length + 1) g ())).1 (t ++ [(e, (f (.step (t.length + 1) g ())).2)])).trans (by simp [coins])

/-- **Replies fitted to the coins.** If for all coins of `n` steps some replies are not caught, a program with `2n + 2` calls wins
with chance one when the oracle leaves the reply out. -/
theorem blind_wins [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins] (Caught : Name → Dg → List (Str × Coins) → Prop)
    (x : Name) (e₀ : Str) (n : ℕ)
    (h : ∀ g (cs : List Coins), cs.length = n → ∃ es : List Str, es.length = n ∧ ¬ Caught x g (es.zip cs)) :
    ∃ A, (cheats Coins Caught A).Calls (fun _ => true) (2 * n + 2) ∧
      (oracle Coins).law (blind (cheats Coins Caught A)) True = 1 := by
  choose! fit len win using h
  let fit' : Dg → List Coins → List Str := fun g cs => if cs.length = n then fit g cs else List.replicate n e₀
  have len' : ∀ g cs, (fit' g cs).length = n := fun g cs => by
    simp only [fit']; split_ifs with k; exacts [len g cs k, List.length_replicate]
  let A : Prog (Hashing Name Dg Str) (Ans Coins) (Name × List Str) := do
    let g : Dg ← call (Hashing.name x)
    let t ← walk Coins (List.replicate n e₀) g []
    pure (x, fit' g (t.map Prod.snd))
  refine ⟨A, ?_, law_eq_one _ _ fun f b hb => ?_⟩
  · simp only [cheats, A, bind_assoc, pure_bind]
    refine (Prog.Calls.call_one _).bind_le (b := n + (1 + (n + 0))) (fun g => ?_) (by omega)
    refine Prog.Calls.bind (by simpa using walk_calls (List.replicate n e₀) g []) fun t => (Prog.Calls.call_one _).bind fun g' => ?_
    exact Prog.Calls.bind (by simpa [len'] using walk_calls (fit' g (t.map Prod.snd)) g' []) fun _ => trivial
  · have c : (coins f n (f (.name x)) 0).length ≤ (List.replicate n e₀).length := by simp [length_coins]
    have e : fixed f (blind (cheats Coins Caught A)) = PMF.pure (¬ Caught x (f (.name x))
        ((fit' (f (.name x)) (coins f n (f (.name x)) 0)).zip (coins f n (f (.name x)) 0))) := by
      simp only [cheats, A, bind_assoc, pure_bind]
      refine (fixed_walk f (List.replicate n e₀) (f (.name x)) [] fun t => call (Hashing.name x) >>= fun g : Dg =>
        walk Coins (fit' (f (.name x)) (t.map Prod.snd)) g [] >>= fun t => pure (¬ Caught x g t)).trans ?_
      refine (fixed_walk f _ (f (.name x)) [] fun t => pure (¬ Caught x (f (.name x)) t)).trans ?_
      simp only [List.nil_append, List.length_replicate, List.length_nil, List.map_snd_zip c, len']
      rfl
    rw [e, PMF.mem_support_pure_iff] at hb
    rw [hb]
    simpa only [fit', length_coins, if_true] using win _ _ (length_coins ..)

private theorem not_le_of_eq_one {p : ℝ≥0∞} (h : p = 1) {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (lt : (a : ℝ) / b + c / d < 1) :
    ¬ p ≤ a / b + c / d := by
  have e : (a : ℝ≥0∞) / b + c / d = ENNReal.ofReal (a / b + c / d) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [ENNReal.ofReal_natCast]
  rw [h, e, not_le]
  exact ENNReal.ofReal_lt_one.2 lt
end Blind

/-- The claim from rounds to calls, under an oracle that leaves the reply out. -/
def HashedBlind : Prop := ∀ (Name Dg Str Coins : Type) [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins]
  (Caught : Name → Dg → List (Str × Coins) → Prop) (ε : ℝ≥0∞), (∀ x g, Caught x g []) →
  (∀ x g t e, Caught x g t → mean (unif Coins) (fun c => ind (¬ Caught x g (t ++ [(e, c)]))) ≤ ε) →
  ∀ (A : Prog _ (Hashing.Ans Coins) (Name × List Str)) (Q : ℕ), (Hashing.cheats Coins Caught A).Calls (fun _ => true) Q →
    (Hashing.oracle Coins).law (blind (Hashing.cheats Coins Caught A)) True ≤ Q * ε + 2 * Q ^ 2 / Fintype.card Dg

/-- **Control.** The bound from rounds to calls fails if the coins do not read the reply. A first reply that guesses its coin
among 16 has the chance `1 / 16` in a round, and a program with four calls always wins. -/
theorem not_hashedBlind : ¬ HashedBlind := fun h => by
  obtain ⟨A, calls, win⟩ := blind_wins (Dg := Fin 256) (fun (_ : Unit) _ (t : List (Fin 16 × Fin 16)) => ∀ r ∈ t.head?, r.1 ≠ r.2)
    () 0 1 fun _ cs hc => ⟨cs, hc, by
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hc
      simp⟩
  refine not_le_of_eq_one win (a := 4) (b := 16) (c := 32) (d := 256) (by norm_num) (by norm_num) (by norm_num)
    ((h _ _ _ _ _ 16⁻¹ (by simp) (fun _ _ t e ht => ?_) A _ calls).trans (le_of_eq ?_))
  · cases t with
    | nil => exact (mean_ind_mono _ (E' := (· = e)) fun c _ k => by simpa [eq_comm] using k).trans ((mean_ind_eq _ _).trans_le (by simp))
    | cons r t => exact mean_le _ fun c _ => (ind_neg fun k => k (by simpa using ht)).le.trans zero_le
  · norm_num [div_eq_mul_inv]

/-! ## A level -/
section Level
variable {σ Λ : Type} [Fintype σ]

variable [Field Λ] {ν : ℕ → Λ}

private theorem lag_eq_zero (hν : Nodes ν) {n m : ℕ} (hn : n ≤ 15) (hm : m < n) (z : Λ) :
    lag ν n m z = 0 ↔ ∃ k < n, k ≠ m ∧ z = ν k := by
  rw [lag, prod_eq_zero_iff]
  refine ⟨fun ⟨k, hk, e⟩ => ?_, fun ⟨k, lt, ne, e⟩ => ⟨k, by simp [lt, ne], by simp [e]⟩⟩
  obtain ⟨ne, lt⟩ := mem_erase.1 hk
  have lt := mem_range.1 lt
  refine ⟨k, lt, ne, sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right ?_)⟩
  rw [Ring.inverse_eq_inv]
  exact inv_ne_zero (hν m (by omega) k (by omega) ne.symm).ne_zero

/-- **The coin of a level known before its reply.** Over a field, for each claim and each coin, some kept values leave the
error zero after a level with at least two blocks. -/
theorem level_fitted (hν : Nodes ν) {b : ℕ} (h2 : 2 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (s₀ : σ) (z : Λ) :
    ∃ g, (c.next ν b B s₀ g z).error B = 0 := by
  have zero := fun m hm => lag_eq_zero hν (n := 2 * b - 1) (m := m) (by omega) hm z
  have apart : ∀ m < 15, ∀ k < 15, ν m = ν k → m = k := fun m hm k hk e => by
    by_contra ne; exact (hν m hm k hk ne).ne_zero (sub_eq_zero.2 e)
  obtain ⟨m, m1, m2, ne⟩ : ∃ m, 1 ≤ m ∧ m < 2 * b - 1 ∧
      lag ν (2 * b - 1) m z - lag ν (2 * b - 1) 0 z * (if m < b then 1 else 0) ≠ 0 := by
    by_cases top : lag ν (2 * b - 1) (2 * b - 2) z = 0
    · obtain ⟨k, lt, -, rfl⟩ := (zero _ (by omega)).1 top
      have own : lag ν (2 * b - 1) k (ν k) ≠ 0 := fun e => by
        obtain ⟨k', lt', ne, e⟩ := (zero _ lt).1 e
        exact ne (apart _ (by omega) _ (by omega) e).symm
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · exact ⟨1, le_rfl, by omega, by
          rw [(zero 1 (by omega)).2 ⟨0, lt, by omega, rfl⟩, if_pos (by omega), mul_one, zero_sub]; exact neg_ne_zero.2 own⟩
      · exact ⟨k, pos, lt, by rwa [(zero 0 (by omega)).2 ⟨k, lt, by omega, rfl⟩, zero_mul, sub_zero]⟩
    · exact ⟨2 * b - 2, by omega, by omega, by rwa [if_neg (by omega), mul_zero, sub_zero]⟩
  refine ⟨Pi.single m ((∑ s, (c.part ν b B z s - lag ν (2 * b - 1) 0 z * c.Z s)) /
    (lag ν (2 * b - 1) m z - lag ν (2 * b - 1) 0 z * if m < b then 1 else 0)), ?_⟩
  rw [error_next, sub_eq_zero, eq_comm]
  simp only [Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_Ico, m1, m2, true_and, if_true, mul_one] at ne ⊢
  split_ifs at ne ⊢
  · rw [← sub_mul, mul_div_cancel₀ _ ne]
  · rw [sub_zero] at ne ⊢; rw [sub_zero, mul_div_cancel₀ _ ne]

/-- **Control.** A reply that may read the coin of its level clears each error with chance one. -/
theorem level_chance_one [Fintype Λ] (hν : Nodes ν) {b : ℕ} (h2 : 2 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (s₀ : σ) :
    ∃ g : Λ → ℕ → Λ, mean (unif Λ) (fun z => ind ((c.next ν b B s₀ (g z) z).error B = 0)) = 1 := by
  choose g hg using level_fitted hν h2 h8 B c s₀
  exact ⟨g, (mean_congr _ fun z _ => ind_pos (hg z)).trans (mean_const _ 1)⟩
end Level

/-- The check of rows `a_p b_p - c_p`, one for each entry of the vectors, with strings that hold their values by position. -/
def products {Name Dg Λ A B : Type} [CommRing Λ] (ν : ℕ → Λ) (bs : List ℕ) (pair : Fin bs.prod ↪ A × B)
    (a b c : Name → Dg → (ℕ → Λ) → ℕ → Λ) (mask : Name → Dg → ℕ → ℕ → Λ) :
    Folding Name Dg (ℕ → Λ) Unit Λ A B (Fin bs.prod) where
  node := ν
  base := ()
  blocks := bs
  pair := pair
  rows x g e p := a x g e p * b x g e p - c x g e p
  start x g e ω := ⟨fun _ i => (if h : i < bs.prod then ω ⟨i, h⟩ else 0) * a x g e i, fun _ => b x g e, fun _ => ∑ p, ω p * c x g e p⟩
  mask := mask
  kept e := e
  opened e _ := e 0

/-- **The premise can be met.** Rows of products meet the premise for all nodes, block counts, values and masks. -/
theorem products_ok {Name Dg Λ A B : Type} [CommRing Λ] {ν : ℕ → Λ} (hν : Nodes ν) {bs : List ℕ} (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8)
    (pair : Fin bs.prod ↪ A × B) (a b c : Name → Dg → (ℕ → Λ) → ℕ → Λ) (mask) : (products ν bs pair a b c mask).Ok := by
  refine ⟨hν, hb, fun x g e ω => ?_⟩
  simp [products, Triple.error, inner, sum_range, mul_sub, mul_assoc]

local instance primeModulus : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- The numbers 0 to 14 are nodes modulo 8380417. -/
theorem numbers_are_nodes : Nodes (Nat.cast : ℕ → ZMod 8380417) := fun m hm m' hm' ne =>
  (sub_ne_zero.2 fun e => ne (by have := (ZMod.natCast_eq_natCast_iff' ..).1 e; omega)).isUnit

private theorem residues_field (Λ : Type) [Field Λ] : residues Λ = Nat.card Λ :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨(IsLocalRing.residue Λ).injective, IsLocalRing.residue_surjective⟩)).symm

/-- **Folds with coins that do not read the replies.** Over a field, with one level of at least two blocks, a false row and
strings that hold any values, a program with eight calls wins with chance one. -/
theorem folds_blind {Name Dg Str σ Λ A B R : Type} [Fintype Dg] [Nonempty Dg] [Field Λ] [Fintype Λ] [Fintype σ] [Fintype A]
    [Fintype B] (F : Folding Name Dg Str σ Λ A B R) (hν : Nodes F.node) {b : ℕ} (hb : F.blocks = [b]) (h2 : 2 ≤ b) (h8 : b ≤ 8)
    (hk : Surjective F.kept) (ho : Surjective F.opened) (x : Name) (e : Str) (row : ∀ g, F.rows x g e ≠ 0) :
    ∃ P, (cheats _ (fun x g t => ¬ F.Fooled x g t) P).Calls (fun _ => true) 8 ∧
      (oracle _).law (blind (cheats _ (fun x g t => ¬ F.Fooled x g t) P)) True = 1 := by
  refine blind_wins _ x e 3 fun g cs hc => ?_
  obtain ⟨⟨α, z₀⟩, ⟨β, z⟩, c₃, rfl⟩ := List.length_eq_three.1 hc
  obtain ⟨k, hk'⟩ := level_fitted hν h2 h8 1 (F.start x g e fun p => α.1 (F.pair p).1 * α.2 (F.pair p).2) F.base z
  obtain ⟨e₁, h₁⟩ := hk (k - F.mask x g 0)
  obtain ⟨e₂, h₂⟩ := ho fun s => ((F.start x g e fun p => α.1 (F.pair p).1 * α.2 (F.pair p).2).next F.node b 1 F.base k z).X s 0
  refine ⟨[e, e₁, e₂], rfl, not_not.2 ⟨e, α, z₀, [(e₁, β, z)], (e₂, c₃), rfl, by simp [hb], row g, fun i => ?_⟩⟩
  have : (fun m => F.mask x g 0 m + F.kept e₁ m) = k := by funext m; simp [h₁]
  simpa [hb, Triple.levels, this, h₂] using tested_of_error _ hk' i

/-- The claim on folds, under an oracle that leaves the reply out. -/
def FoldsBlind : Prop := ∀ (Name Dg Str σ Λ A B R : Type) [Fintype Dg] [Nonempty Dg] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ]
  [Fintype σ] [Fintype A] [Fintype B] [Fintype R] (F : Folding Name Dg Str σ Λ A B R), F.Ok →
  ∀ (P : Prog _ (Hashing.Ans (((A → Λ) × (B → Λ)) × Λ)) (Name × List Str)) (Q : ℕ),
    (Hashing.cheats _ (fun x g t => ¬ F.Fooled x g t) P).Calls (fun _ => true) Q →
      (Hashing.oracle _).law (blind (Hashing.cheats _ (fun x g t => ¬ F.Fooled x g t) P)) True ≤
        14 * Q / residues Λ + 2 * Q ^ 2 / Fintype.card Dg

/-- **Control.** The bound on folds fails if the coins do not read the replies. -/
theorem not_foldsBlind : ¬ FoldsBlind := fun h => by
  let F := products (Name := Unit) (Dg := Fin 256) (Nat.cast : ℕ → ZMod 8380417) [2] (Equiv.prodPUnit _).symm.toEmbedding 1 1 0 0
  obtain ⟨P, calls, win⟩ := folds_blind F numbers_are_nodes rfl le_rfl (by norm_num) surjective_id (fun y => ⟨fun _ => y (), rfl⟩) () 0
    fun g k => by simpa [F, products] using congrFun k ⟨0, by simp⟩
  refine not_le_of_eq_one win (a := 112) (b := 8380417) (c := 128) (d := 256) (by norm_num) (by norm_num) (by norm_num)
    ((h _ _ _ _ _ _ _ _ F (products_ok numbers_are_nodes (by simp) ..) P _ calls).trans (le_of_eq ?_))
  norm_num [residues_field]

/-- **No fold, with weights that do not read the reply.** If some reply fits false rows to each choice of weights, a program with
four calls wins with chance one. -/
theorem atOnce_blind {Name Dg Str σ Λ A B R : Type} [Fintype Dg] [Nonempty Dg] [CommRing Λ] [Fintype Λ] [Fintype A] [Fintype B]
    [Fintype R] (F : Folding Name Dg Str σ Λ A B R) (x : Name) (e₀ : Str) (h : ∀ g (α : (A → Λ) × (B → Λ)), ∃ e,
      F.rows x g e ≠ 0 ∧ ∑ p, α.1 (F.pair p).1 * α.2 (F.pair p).2 * F.rows x g e p = 0) :
    ∃ P, (cheats _ (fun x g t => ¬ F.FooledAtOnce x g t) P).Calls (fun _ => true) 4 ∧
      (oracle _).law (blind (cheats _ (fun x g t => ¬ F.FooledAtOnce x g t) P)) True = 1 := by
  refine blind_wins _ x e₀ 1 fun g cs hc => ?_
  obtain ⟨⟨α, z⟩, rfl⟩ := List.length_eq_one_iff.1 hc
  obtain ⟨e, he⟩ := h g α
  exact ⟨[e], rfl, not_not.2 ⟨e, α, z, rfl, he⟩⟩

/-- The claim with no fold, under an oracle that leaves the reply out. -/
def AtOnceBlind : Prop := ∀ (Name Dg Str σ Λ A B R : Type) [Fintype Dg] [Nonempty Dg] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ]
  [Fintype A] [Fintype B] [Fintype R] (F : Folding Name Dg Str σ Λ A B R)
  (P : Prog _ (Hashing.Ans (((A → Λ) × (B → Λ)) × Λ)) (Name × List Str)) (Q : ℕ),
    (Hashing.cheats _ (fun x g t => ¬ F.FooledAtOnce x g t) P).Calls (fun _ => true) Q →
      (Hashing.oracle _).law (blind (Hashing.cheats _ (fun x g t => ¬ F.FooledAtOnce x g t) P)) True ≤
        2 * Q / residues Λ + 2 * Q ^ 2 / Fintype.card Dg

/-- **Control.** The bound with no fold fails if the weights do not read the reply. Two rows that the reply moves are fitted
to their weights. -/
theorem not_atOnceBlind : ¬ AtOnceBlind := fun h => by
  let F := products (Name := Unit) (Dg := Fin 256) (Nat.cast : ℕ → ZMod 8380417) [2] (Equiv.prodPUnit _).symm.toEmbedding
    1 (fun _ _ e => e) 0 0
  obtain ⟨P, calls, win⟩ := atOnce_blind F () 0 fun g α => by
    obtain ⟨e, ne, he⟩ : ∃ e : ℕ → ZMod 8380417, (e 0 ≠ 0 ∨ e 1 ≠ 0) ∧
        α.1 (0 : Fin 2) * α.2 () * e 0 + α.1 (1 : Fin 2) * α.2 () * e 1 = 0 := by
      by_cases k : α.1 (0 : Fin 2) = 0
      · exact ⟨Pi.single 0 1, by simp, by simp [k]⟩
      · exact ⟨fun i => if i = 0 then α.1 (1 : Fin 2) else -α.1 (0 : Fin 2), .inr (by simpa using k), by simp; ring⟩
    refine ⟨e, fun k => ?_, (Fin.sum_univ_two _).trans ?_⟩
    · have k0 : 1 * e 0 - 0 = 0 := congrFun k (0 : Fin 2)
      have k1 : 1 * e 1 - 0 = 0 := congrFun k (1 : Fin 2)
      simp_all
    · show α.1 (0 : Fin 2) * α.2 () * (1 * e 0 - 0) + α.1 (1 : Fin 2) * α.2 () * (1 * e 1 - 0) = 0
      simpa using he
  refine not_le_of_eq_one win (a := 8) (b := 8380417) (c := 32) (d := 256) (by norm_num) (by norm_num) (by norm_num)
    ((h _ _ _ _ _ _ _ _ F P _ calls).trans (le_of_eq ?_))
  norm_num [residues_field]

/-! ## A step of the tree -/
section Tree
variable {K : Type} [Field K]

/-- **The coin of a step known before its part.** Inside a layer, at a point with `u_i + u_i² ≠ 0`, some part makes the next
claimed value true. At the end of a layer with the claimed value zero, some part does so and meets `A B = c`. -/
theorem step_fitted (V : List Bool → K) (d : ℕ) (t : Stage K)
    (h : if t.Ends then t.c = 0 else t.u.getD t.s.length 0 + t.u.getD t.s.length 0 ^ 2 ≠ 0) (z : K) :
    ∃ part : K × K, (t.Ends → part.1 * part.2 = t.c) ∧ (t.step part z).c = (t.step part z).truth V d := by
  have same : ∀ part, (t.step part z).truth V d = (t.step 0 z).truth V d := fun part => by
    unfold Stage.step; split_ifs <;> rfl
  simp only [same]
  generalize (t.step 0 z).truth V d = v
  unfold Stage.step
  split_ifs at h ⊢ with e
  · by_cases k : z = 0
    · exact ⟨(v, 0), fun _ => by simp [h], by simp [k]⟩
    · exact ⟨(0, v / z), fun _ => by simp [h], by simp [mul_div_cancel₀ _ k]⟩
  · generalize t.u.getD t.s.length 0 = u at h
    by_cases k : u + z = 0
    · obtain rfl : z = -u := eq_neg_of_add_eq_zero_right k
      exact ⟨(0, (v - t.c) / (u + u ^ 2)), fun k => absurd k e, by linear_combination mul_div_cancel₀ (v - t.c) h⟩
    · exact ⟨((v - t.c) / (u + z), 0), fun k => absurd k e, by linear_combination mul_div_cancel₀ (v - t.c) k⟩

/-- **Control.** A part that may read the coin of its step makes such a claimed value true with chance one. -/
theorem step_chance_one [Fintype K] (V : List Bool → K) (d : ℕ) (t : Stage K)
    (h : if t.Ends then t.c = 0 else t.u.getD t.s.length 0 + t.u.getD t.s.length 0 ^ 2 ≠ 0) :
    ∃ part : K → K × K, (∀ z, t.Ends → (part z).1 * (part z).2 = t.c) ∧
      mean (unif K) (fun z => ind ((t.step (part z) z).c = (t.step (part z) z).truth V d)) = 1 := by
  choose part own hp using step_fitted V d t h
  exact ⟨part, own, (mean_congr _ fun z _ => ind_pos (hp z)).trans (mean_const _ 1)⟩

/-- **The tree with coins that do not read the parts.** With one layer, the first claim zero, leaves whose product is not zero and
strings that hold any part, a program with four calls wins with chance one. -/
theorem tree_blind {Name Dg Str : Type} [Fintype Dg] [Nonempty Dg] [Fintype K] (L : Listing Name Dg Str K) (hd : L.depth = 1)
    (hr : Surjective L.read) (x : Name) (h0 : ∀ g, L.first x g = 0)
    (ne : ∀ g, ∏ y : List.Vector Bool L.depth, L.leaves x g y.toList ≠ 0) :
    ∃ P, (cheats _ (fun x g t => ¬ L.Fooled x g t) P).Calls (fun _ => true) 4 ∧
      (oracle _).law (blind (cheats _ (fun x g t => ¬ L.Fooled x g t) P)) True = 1 := by
  refine blind_wins _ x (hr 0).choose 1 fun g cs hc => ?_
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 hc
  have ends : (⟨[], [], L.first x g⟩ : Stage K).Ends := le_rfl
  obtain ⟨part, own, last⟩ := step_fitted (L.leaves x g) 1 ⟨[], [], L.first x g⟩ (by rw [if_pos ends]; exact h0 g) z
  obtain ⟨e, he⟩ := hr (part - L.mask x g 0)
  refine ⟨[e], rfl, not_not.2 ⟨by simp [hd, parts], by rw [h0]; exact ne g, ?_⟩⟩
  rw [hd]
  refine ⟨fun i hi _ => ?_, ?_⟩
  · obtain rfl : i = 0 := by simpa [parts] using hi
    simpa [he, Stage.after] using own ends
  · simpa [parts, Stage.after, he, Stage.step, ends, Stage.truth] using last
end Tree

/-- The claim on the tree, under an oracle that leaves the reply out. -/
def TreeBlind : Prop := ∀ (Name Dg Str K : Type) [Fintype Dg] [Nonempty Dg] [Field K] [CharP K 2] [Fintype K]
  (L : Listing Name Dg Str K) (P : Prog _ (Hashing.Ans K) (Name × List Str)) (Q : ℕ),
    (Hashing.cheats _ (fun x g t => ¬ L.Fooled x g t) P).Calls (fun _ => true) Q →
      (Hashing.oracle _).law (blind (Hashing.cheats _ (fun x g t => ¬ L.Fooled x g t) P)) True ≤
        2 * Q / Fintype.card K + 2 * Q ^ 2 / Fintype.card Dg

/-- **Control.** The bound on the tree fails if the coins do not read the parts. -/
theorem not_treeBlind : ¬ TreeBlind := fun h => by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  let L : Listing Unit (Fin 256) (GaloisField 2 8 × GaloisField 2 8) (GaloisField 2 8) := ⟨1, 1, 0, 0, id⟩
  obtain ⟨P, calls, win⟩ := tree_blind L rfl surjective_id () (fun _ => rfl) fun _ => by simp [L]
  refine not_le_of_eq_one win (a := 8) (b := 256) (c := 32) (d := 256) (by norm_num) (by norm_num) (by norm_num)
    ((h _ _ _ _ L P _ calls).trans (le_of_eq ?_))
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]
  norm_num

/-! ## True statements -/

/-- A transcript whose first reply leaves all rows true does not count as a win, with folds or with none. -/
theorem true_rows_not_fooled {Name Dg Str σ Λ A B R : Type} [CommRing Λ] [Fintype σ] [Fintype R] (F : Folding Name Dg Str σ Λ A B R)
    (x : Name) (g : Dg) (r : Str × ((A → Λ) × (B → Λ)) × Λ) (t) (h : F.rows x g r.1 = 0) :
    ¬ F.Fooled x g (r :: t) ∧ ¬ F.FooledAtOnce x g (r :: t) :=
  ⟨fun ⟨_, _, _, _, _, e, _, k, _⟩ => k (by rw [(List.cons.inj e).1] at h; exact h),
    fun ⟨_, _, _, e, k, _⟩ => k (by rw [(List.cons.inj e).1] at h; exact h)⟩

/-- If the leaves multiply to the first claim, no transcript counts as a win. -/
theorem true_product_not_fooled {Name Dg Str K : Type} [CommRing K] (L : Listing Name Dg Str K) (x : Name) (g : Dg)
    (h : ∏ y : List.Vector Bool L.depth, L.leaves x g y.toList = L.first x g) (t) : ¬ L.Fooled x g t := fun k => k.2.1 h

/-- The kept values of each level are the true ones. -/
def KeptTrue {σ Λ : Type} [CommRing Λ] [Fintype σ] (ν : ℕ → Λ) (s₀ : σ) : (bs : List ℕ) → Triple σ Λ → (ℕ → (ℕ → Λ) × Λ) → Prop
  | [], _, _ => True
  | b :: bs, c, st => (∀ m, (st 0).1 m = ∑ s, c.part ν b bs.prod (ν m) s) ∧
      KeptTrue ν s₀ bs (c.next ν b bs.prod s₀ (st 0).1 (st 0).2) fun i => st (i + 1)

/-- **A true claim passes.** For all coins, true kept values exist at each level. With them and with the true replies at Open, all
tested wires are zero. -/
theorem true_folds_pass {σ Λ : Type} [CommRing Λ] [Fintype σ] {ν : ℕ → Λ} (hν : Nodes ν) (s₀ : σ) (bs : List ℕ)
    (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8) (c : Triple σ Λ) (h0 : c.error bs.prod = 0) (z : ℕ → Λ) :
    (∃ g : ℕ → ℕ → Λ, KeptTrue ν s₀ bs c fun i => (g i, z i)) ∧
    ∀ g : ℕ → ℕ → Λ, KeptTrue ν s₀ bs c (fun i => (g i, z i)) →
      let d := Triple.levels ν s₀ bs c fun i => (g i, z i)
      ∀ i, ∑ s, d.tested (fun s => d.X s 0) i s = 0 := by
  induction bs generalizing c z with
  | nil => exact ⟨⟨0, trivial⟩, fun _ _ => tested_of_error c h0⟩
  | cons b bs ih =>
    have next : ∀ g : ℕ → Λ, (∀ m, g m = ∑ s, c.part ν b bs.prod (ν m) s) → (c.next ν b bs.prod s₀ g (z 0)).error bs.prod = 0 :=
      fun g hg => by simpa [hg, ← List.prod_cons, h0] using levelError σ Λ ν hν b bs.prod (hb b (by simp)).1 (hb b (by simp)).2 c s₀ g (z 0)
    have ih := fun g hg => ih (fun b h => hb b (by simp [h])) _ (next g hg) fun i => z (i + 1)
    obtain ⟨g, hg⟩ := (ih _ fun _ => rfl).1
    exact ⟨⟨fun i => Nat.casesOn i (fun m => ∑ s, c.part ν b bs.prod (ν m) s) g, fun _ => rfl, hg⟩,
      fun g hg => (ih _ hg.1).2 (fun i => g (i + 1)) hg.2⟩

/-- **A true product passes.** For all coins, the honest parts exist, and with them all own claims hold. -/
theorem true_tree_passes {K : Type} [CommRing K] [CharP K 2] (V : List Bool → K) (d : ℕ)
    (z : ℕ → K) :
    let c₀ := ∏ x : List.Vector Bool d, V x.toList
    (∃ part : ℕ → K × K, ∀ i, part i = (Stage.after c₀ part z i).part V d) ∧
    ∀ part : ℕ → K × K, (∀ i, part i = (Stage.after c₀ part z i).part V d) → Accepts V d c₀ part z := by
  intro c₀
  refine ⟨?_, fun part hp => ?_⟩
  · let s : ℕ → Stage K := fun i => Nat.rec ⟨[], [], c₀⟩ (fun i t => t.step (t.part V d) (z i)) i
    have : ∀ i, Stage.after c₀ (fun i => (s i).part V d) z i = s i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Stage.after, ih]
    exact ⟨fun i => (s i).part V d, fun i => by rw [this]⟩
  · obtain ⟨-, inside, last, first, -⟩ := treeShape K V d c₀ c₀ part part z
    have true : ∀ i ≤ parts d, (Stage.after c₀ part z i).c = (Stage.after c₀ part z i).truth V d := fun i hi => by
      induction i with
      | zero => exact first.symm
      | succ i ih => rw [Stage.after, hp i]; exact (treeComplete K V d _ (inside i hi).1 (inside i hi).2 (ih (by omega))).2 _
    refine ⟨fun i hi e => ?_, ?_⟩
    · rw [hp i]; exact (treeComplete K V d _ (inside i hi).1 (inside i hi).2 (true i hi.le)).1 e
    · rw [true _ le_rfl, Stage.truth, if_neg (by rw [last.1]; exact lt_irrefl _)]

end SeedEngine.Witness
