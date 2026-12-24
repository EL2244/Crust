import Selection.Proof.Seeds.Core
import Selection.Proof.Seeds.Zk
/-! The bound for the tree, for a simulator and for the game with many keys. -/
namespace Selection.Seeds
open Faest Selection.Ratio Core
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {α : Type}

theorem coinsOnly_bind {β : Type} (p : P0 α) (k : α → P0 β) :
    (coinsOnly (p.bind k) : Prog O β) = (coinsOnly p).bind fun a => coinsOnly (k a) := lift_bind (S := Sig.empty) ..
theorem coinsOnly_mapList {β : Type} (g : α → P0 β) (l) :
    (coinsOnly (mapList g l) : Prog O _) = mapList (fun a => coinsOnly (g a)) l := lift_mapList (S := Sig.empty) ..
theorem coinsOnly_pure (a : α) : (coinsOnly (.pure a) : Prog O α) = .pure a := rfl
theorem coinsOnly_bits (n : Nat) : (coinsOnly (bits n) : Prog O _) = bits n := rfl
theorem coinsOnly_vec (n k : Nat) : (coinsOnly (vec (bits n) k) : Prog O _) = vec (bits n) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vec, coinsOnly_bind, coinsOnly_pure, coinsOnly_bits, ih]

theorem expect_logged_coins (C : CipherIn O lam lam) (E) (p : P0 α) (L) (g) :
    (withFns (C.fns E) (loggedFrom C (coinsOnly p) L)).expect g = p.expect fun a => g (a, L) := by
  simp [loggedFrom_coinsOnly, expect_bind]

theorem coinsOnly_treeIdeal (t : Paths) :
    (treeIdeal t : Prog O (BitVec s × Opening lam m)) = coinsOnly (treeIdeal t) := by
  simp only [treeIdeal, uniformOpening, bind_eq, pure_eq, coinsOnly_bind, coinsOnly_mapList, coinsOnly_pure,
    coinsOnly_bits, coinsOnly_vec]

/-- A value that is taken with probability at most `2 ^ -lam'` has at least `lam'` bits. -/
theorem le_of_spread {lab : Labels lam s 2} {lam' : Nat} (h : Spread lab lam') : lam' ≤ lam := by
  have h1 : (bits s : P0 _).expect (fun salt => lsum Enum.elems fun x => ind ((lab salt 0)[0] = x)) = 1 := by
    have (a : BitVec lam) : lsum Enum.elems (fun x => ind (a = x)) = 1 := by simpa using lsum_answer a fun _ => 1
    simp only [this, expect_const]
  rw [expect_lsum] at h1
  have h2 := lsum_le_length_mul (l := Enum.elems) (c := 1 / 2 ^ lam')
    (f := fun x => (bits s : P0 _).expect fun salt => ind ((lab salt 0)[0] = x)) fun x _ => by
      simpa [prob_eq, expect_bind] using h 0 0 x
  rw [h1, show (Enum.elems : List (BitVec lam)).length = 2 ^ lam from card_bitVec lam] at h2
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (two_pow_pos lam'))
  rw [Rat.mul_assoc, two_pow_mul_inv, Rat.one_mul, Rat.mul_one] at h3
  have h4 : ((2 ^ lam' : Nat) : Rat) ≤ ((2 ^ lam : Nat) : Rat) := by simpa using h3
  exact (Nat.pow_le_pow_iff_right (by decide)).1 (Rat.natCast_le_natCast.1 h4)

theorem treeIdealBound : TreeIdeal := by
  intro O lam s m C T Λ labT labΛ lam' τ D ν₀ ν qp B hT hΛ sT sΛ h₀ h₁ hB
  refine ideal_core (labT := labT) (shape := id) (read := id) ⟨fun _ _ _ => rfl, fun E q L g => ?_⟩ hΛ h₀ h₁
    (all_of_forall (fun _ _ _ _ => hT) _) ((always_iff.1 hB).mono fun r hr => ?_)
  · rw [coinsOnly_treeIdeal, expect_logged_coins]; rfl
  · rw [List.map_id]
    exact ⟨le_of_spread sT, hr.1, fun t h => (hr.2 t h).1, fun t h => (hr.2 t h).2.1, fun t h => (hr.2 t h).2.2,
      fun _ _ _ => sT, sΛ⟩

theorem length_inner_le (t : Paths) {D : Nat} (h : t.depth ≤ D) :
    t.inner.length ≤ ((List.range D).map fun j => (t.level j).length).sum := by
  have add (n : Nat) (f g : Nat → Nat) : ((List.range n).map fun j => f j + g j).sum =
      ((List.range n).map f).sum + ((List.range n).map g).sum := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega
  induction t generalizing D with
  | opened v => simp [Paths.inner]
  | leaf v => simp [Paths.inner]
  | node v l r il ir =>
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by simp only [Paths.depth] at h; omega⟩
    simp only [Paths.depth] at h
    have := il (D := D) (by omega); have := ir (D := D) (by omega)
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, Paths.level,
      Paths.inner, List.length_append, List.length_cons, add]
    omega
  | free l r il ir =>
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by simp only [Paths.depth] at h; omega⟩
    simp only [Paths.depth] at h
    have := il (D := D) (by omega); have := ir (D := D) (by omega)
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, Paths.level,
      Paths.inner, List.length_append, add]
    omega

theorem inner_le {t : Paths} {τ D : Nat} (h : t.depth ≤ D) (hl : ∀ j, (t.level j).length ≤ τ) :
    t.inner.length ≤ τ * D := by
  refine Nat.le_trans (length_inner_le t h) ?_
  clear h
  induction D with
  | zero => simp
  | succ D ih => have := hl D; simp only [List.range_succ, List.map_append, List.sum_append, Nat.mul_succ]; simp; omega

theorem zkIdeal : ZkIdeal := by
  intro S lam s m X C sim labT labΛ lam' τ D ν₀ ν qp Dist hf hs hT hΛ sT sΛ h₀ h₁ ha
  have : (icm fun E => S.advZk (C.fns E) sim qp Dist) = idealAdv C (X.treeAdv qp Dist) (treeReal X.T X.Λ) treeIdeal :=
    expect_congr_on (all_valid lam lam) fun E hE => zkIsTree S lam s m X _ sim qp Dist (hf E hE)
  rw [this]
  exact treeIdealBound _ _ _ _ C _ _ labT labΛ _ _ _ _ _ _ _ hT hΛ sT sΛ h₀ h₁
    (treeAdv_names X qp Dist fun i => ⟨inner_le (hs i).1 (hs i).2.1, (hs i).2.2.1, ha i⟩)

/-- A list of nodes as leaves with independent keys. -/
def chain : List Nat → Paths
  | [] => .opened 0
  | v :: l => .free (.leaf v) (chain l)

theorem chain_inner (l : List Nat) : (chain l).inner = [] := by induction l <;> simp [chain, Paths.inner, *]
theorem chain_leaves (l : List Nat) : (chain l).leaves = l := by induction l <;> simp [chain, Paths.leaves, *]

theorem walk_chain (f) (T : Keyed O lam s 2) (F : Keyed O lam s m) (salt l k) (g : List (Blocks lam m) → Rat) :
    (withFns f (walk T F salt (chain l) k)).expect (fun o => g (o.outs.map (·.2))) =
      (withFns f (mapList (fun v => (bits lam).bind fun k => F k salt v) l)).expect g := by
  induction l generalizing g k with
  | nil => rfl
  | cons v l ih =>
    simp only [chain, walk, mapList, bind_eq, pure_eq, withFns_bind, withFns_bits, withFns_pure, expect_bind,
      expect_pure]
    congr 1; funext k; congr 1; funext c
    exact (congrArg _ (funext fun b => ih b fun bs => g (c :: bs))).trans (expect_const ..)

theorem prfIdeal : PrfIdeal := by
  intro O lam s m C F lab lam' τ ν₀ ν qp B hF sF hl h₀ h₁ hB
  refine ideal_core (T := .uniform) (labT := fun _ _ => .replicate 2 0) (shape := chain)
    (read := fun a => (a.1, a.2.outs.map (·.2))) ⟨fun E q g => ?_, fun E q L g => ?_⟩ hF h₀ h₁
    (all_of_forall (fun _ t ht h => ?_) _) ((always_iff.1 hB).mono fun r hr => ?_)
  · simp only [prfWorld, treeReal, bind_eq, pure_eq, withFns_bind, withFns_bits, withFns_pure, expect_bind, expect_pure]
    congr 1; funext salt
    simp only [fun k => walk_chain (C.fns E) .uniform F salt q k fun x => g (salt, x), expect_const]
  · have : (prfWorld .uniform q : Prog O (BitVec s × List (Blocks lam m))) = coinsOnly (prfWorld .uniform q) := by
      simp only [prfWorld, Keyed.uniform, bind_eq, pure_eq, coinsOnly_bind, coinsOnly_mapList, coinsOnly_pure,
        coinsOnly_bits, coinsOnly_vec]
    rw [this, expect_logged_coins]
    simp only [prfWorld, treeIdeal, uniformOpening, Keyed.uniform, bind_eq, pure_eq, expect_bind, expect_pure,
      expect_const, chain_leaves]
    congr 1; funext salt
    suffices ∀ G : List (Blocks lam m) → Rat, (mapList (fun _ => (bits lam).bind fun _ => vec (bits lam) m) q).expect G =
        (mapList (fun v => (vec (bits lam) m).bind fun o => .pure (v, o)) q).expect fun o => G (o.map (·.2)) from
      this fun x => g ((salt, x), L)
    clear this
    induction q with
    | nil => exact fun _ => rfl
    | cons v q ih => intro G; simp only [mapList, expect_bind, expect_pure, expect_const, ih, List.map_cons]
  · obtain ⟨l, _, rfl⟩ := List.mem_map.1 ht
    exact absurd (chain_inner l) h
  · have all {P : Paths → Prop} (h : ∀ l ∈ r.1, P (chain l)) : ∀ t ∈ r.1.map chain, P t := fun t ht => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht; exact h l hl
    refine ⟨hl, by simpa using hr.1, all fun l _ => by simp [chain_inner], all fun l h => ?_, all fun l h salt => ?_,
      all fun l _ h => absurd (chain_inner l) h, sF⟩
    · rw [chain_leaves]; exact (hr.2 l h).1
    · simpa [nodeLabels, chain_inner, chain_leaves, labelsOf] using (hr.2 l h).2 salt

end Selection.Seeds
