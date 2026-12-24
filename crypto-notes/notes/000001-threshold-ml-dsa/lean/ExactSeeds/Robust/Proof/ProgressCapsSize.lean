import ExactSeeds.Robust.Proof.ProgressCapsLists
/-! Progress: the number of rows and of products in the statement of an account. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Caps
open Classical Finset Function Common Engine
open RobustTools (Quad Claim)
open Shares (Rg Seat Place)

variable {Γ : Profile} {G : Engine Γ} (A : Mat) (t : Vec 6 Fq) (u : G.Sight) (c : Rg)
theorem count_le : ∀ (c : Rg) (x : Place Γ.σ c), Seen.count c x ≤ 64
  | .two, .mark _ => by simp [Seen.count]
  | .two, .top .. => by simp [Seen.count]
  | .short, .fetch x _ => by rcases x with ⟨_ | _ | _, _⟩ <;> simp [Seen.count, Part.width]
  | .short, .shift x => by rcases x with ⟨_ | _ | _, _⟩ <;> simp [Seen.count, Part.height]
  | .long, _ => by simp [Seen.count]
theorem prods_len (s : G.Seen) {η : Type} (get : η → G.Store) (x : Place Γ.σ c) (k wire) : (s.prods get c x k wire).length = Seen.count c x := by
  rw [Seen.prods, List.length_map, List.length_range]
/-- The number of inner places of a place. -/
def tall {σ : Slots} : (c : Rg) → Place σ c → ℕ | .short, .shift x => x.1.height | _, _ => 0
variable (G) in
/-- What an item takes: places, a kept value of a level, a place of Open, or a position of blinds. -/
abbrev Mark := Place Γ.σ c ⊕ (Bool × Fin G.deep × Fin 14) ⊕ (Bool × G.Sl) ⊕ Fin 4
def Marks (e : Option (G.Elem c)) : Mark G c → Prop
  | .inl x => ∃ d ∈ e, ∃ a, (a, x) ∈ u.places t d
  | .inr (.inl y) => e = some (.level y.2.1 y.2.2) ∧ y.1 = u.au
  | .inr (.inr (.inl y)) => e = some (.opened y.2) ∧ y.1 = u.au
  | .inr (.inr (.inr k)) => e = none ∧ ∃ x ∈ u.check t, x.use = k
def marks (e : Option (G.Elem c)) : Finset (Mark G c) := {b | Marks t u c e b}
/-- The round has the element, or a commit. -/
def Bears : Option (G.Elem c) → Prop | some e => u.Sends t e | none => ∃ x, u.check t = some x
/-- The weights for rows and for products, where `b` bounds the products of a slot after each level. -/
def rowsAt : Mark G c → ℕ | .inl x => 1 + tall c x | .inr (.inr (.inr _)) => Γ.f + 2 | _ => 1
def prodsAt (b : ℕ → ℕ) : Mark G c → ℕ
  | .inl x => Seen.count c x + 64 * tall c x
  | .inr (.inl y) => (Γ.f + 1) * b y.2.1
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => (Γ.f + 2) * (Γ.f + 1) + ∑ x : Place Γ.σ c, Seen.count c x

variable {t u c} {v : G.Sight} {e e' : Option (G.Elem c)}
theorem mem_marks {b} : b ∈ marks t u c e ↔ Marks t u c e b := by simp [marks]
theorem marks_clash (s : u.Single) (s' : v.Single) (h : Bears t u c e) (h' : Bears t v c e') {b} (k : Marks t u c e b) (k' : Marks t v c e' b) :
    u.Clash t v ∧ (u = v → e = e') := by
  have both {a a' x} (p : u.Holds t a x) (p' : v.Holds t a' x) : u.Clash t v :=
    .inl ⟨0, x, holds_zero s p ▸ p, holds_zero s' p' ▸ p'⟩
  rcases b with x | y | y | n
  · obtain ⟨d, rfl, a, p⟩ := k
    obtain ⟨d', rfl, a', p'⟩ := k'
    have i := holds_of_mem p
    have i' := holds_of_mem p'
    refine ⟨both i i', fun q => ?_⟩
    subst q
    obtain rfl : a = a' := Fin.ext ((holds_zero s i).trans (holds_zero s i').symm)
    rw [elem_unique p p']
  · obtain ⟨rfl, a⟩ := k
    obtain ⟨rfl, a'⟩ := k'
    obtain ⟨_, p⟩ := h
    obtain ⟨_, p'⟩ := h'
    exact ⟨both (a ▸ p) (a' ▸ p'), fun _ => rfl⟩
  · obtain ⟨rfl, a⟩ := k
    obtain ⟨rfl, a'⟩ := k'
    obtain ⟨_, p⟩ := h
    obtain ⟨_, p'⟩ := h'
    exact ⟨both (a ▸ p) (a' ▸ p'), fun _ => rfl⟩
  · obtain ⟨rfl, x, p, a⟩ := k
    obtain ⟨rfl, x', p', a'⟩ := k'
    exact ⟨.inr ⟨x, p, x', p', a.trans a'.symm⟩, fun _ => rfl⟩
theorem one_le (w : Mark G c → ℕ) {b} (k : Marks t u c e b) : w b ≤ ∑ b ∈ marks t u c e, w b :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_marks.2 k)
theorem plain_le (s : u.Single) (w : Mark G c → ℕ) (d : G.Elem c) : ∑ y ∈ u.places t d, w (.inl y.2) ≤ ∑ b ∈ marks t u c (some d), w b :=
  sum_into _ _ (fun y : Fin G.most × Place Γ.σ c => (.inl y.2 : Mark G c)) w
    (fun _ p _ p' q => Prod.ext (Fin.ext ((holds_zero s (holds_of_mem p)).trans (holds_zero s (holds_of_mem p')).symm)) (Sum.inl.inj q))
    fun y p => mem_marks.2 ⟨d, rfl, y.1, p⟩
theorem needs_le (d : G.Elem c) : (u.needs t c (some d)).length ≤ ∑ y ∈ u.places t d, tall c y.2 := by
  rw [Sight.needs]
  split_ifs
  · rw [toList_len]
    refine sum_le_sum fun y _ => ?_
    obtain ⟨a, x⟩ := y
    cases c <;> cases x
    case short.shift => exact (List.length_filterMap_le ..).trans (List.length_range ..).le
    all_goals simp [Seen.inner, tall]
  · exact Nat.zero_le _
theorem inner_le (d : G.Elem c) : ((u.needs t c (some d)).map fun z => (u.innerForm A t c z).prods.length).sum ≤
    ∑ y ∈ u.places t d, 64 * tall c y.2 := by
  refine (List.sum_le_card_nsmul _ 64 fun n hn => ?_).trans ?_
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn
    rw [Sight.needs] at hz
    split_ifs at hz
    · obtain ⟨y, -, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨i, -, hz⟩ := List.mem_filterMap.1 hz
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact (prods_len c _ _ _ _ _).trans_le (count_le c x)
    · cases hz
  · rw [List.length_map, smul_eq_mul, ← mul_sum, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (needs_le d)
theorem entry_inner (s : u.Single) {x} (q : u.check t = some x) :
    ((u.needs t c none).map fun z => (u.innerForm A t c z).prods.length).sum ≤ ∑ y : Place Γ.σ c, Seen.count c y := by
  rw [Sight.needs]
  split_ifs
  · rw [List.map_map, sum_map_toList, ← sum_fiberwise univ ((x.seen 0).home c)]
    refine sum_le_sum fun i _ => ?_
    simp only [comp, Sight.innerForm, q, Option.map_some, Option.getD_some, Test.summed, toList_len, prods_len]
    refine sum_into _ _ Prod.snd (Seen.count c) (fun p hp p' hp' k => Prod.ext ?_ k) fun p hp => ?_
    · exact (covers_zero s q (mem_filter.1 hp).2.1).trans (covers_zero s q (mem_filter.1 hp').2.1).symm
    · have k := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, covers_zero s q k.1 ▸ k.2⟩
  · exact Nat.zero_le _
/-- The rows of one item. -/
theorem rows_le (s : u.Single) (h : Bears t u c e) : (u.needs t c e).length + 1 ≤ ∑ b ∈ marks t u c e, rowsAt c b := by
  have plain (d : G.Elem c) (n : (u.places t d).Nonempty) : (u.needs t c (some d)).length + 1 ≤ ∑ b ∈ marks t u c (some d), rowsAt c b := by
    refine le_trans ?_ (plain_le s _ d)
    have := needs_le (t := t) (u := u) d
    have := card_pos.2 n
    simp only [rowsAt, sum_add_distrib, sum_const, smul_eq_mul]
    omega
  rcases e with _ | n | n | n | ⟨n, i⟩ | n
  · obtain ⟨x, q⟩ := h
    refine le_trans ?_ (one_le _ (b := .inr (.inr (.inr x.use))) ⟨rfl, x, q, rfl⟩)
    rw [Sight.needs, rowsAt]
    split_ifs <;> simp
  · exact plain _ h
  · exact plain _ h
  · exact plain _ h
  · exact le_trans (Nat.succ_le_succ (needs_le _)) (one_le (rowsAt c) (b := .inr (.inl (u.au, n, i))) ⟨rfl, rfl⟩)
  · exact le_trans (Nat.succ_le_succ (needs_le _)) (one_le (rowsAt c) (b := .inr (.inr (.inl (u.au, n)))) ⟨rfl, rfl⟩)
/-- The products of an element. -/
theorem prods_le (s : u.Single) {b : ℕ → ℕ} (hb : ∀ T mode k, ((G.blocks T mode c).drop (k + 1)).prod ≤ b k) {η : Type} (get : η → G.Store)
    (wire j m) (d : G.Elem c) : ((u.needs t c (some d)).map fun z => (u.innerForm A t c z).prods.length).sum +
      (u.row A t get wire j m d).prods.length ≤ ∑ y ∈ marks t u c (some d), prodsAt c b y := by
  have inner := inner_le A (t := t) (u := u) d
  have plain {n} (k : n = ∑ y ∈ u.places t d, Seen.count c y.2) :
      ((u.needs t c (some d)).map fun z => (u.innerForm A t c z).prods.length).sum + n ≤ ∑ y ∈ marks t u c (some d), prodsAt c b y := by
    refine le_trans ?_ (plain_le s _ d)
    simp only [prodsAt, sum_add_distrib]
    omega
  cases d with
  | packed | summed | bare => exact plain ((toList_len ..).trans (sum_congr rfl fun _ _ => prods_len c _ _ _ _ _))
  | level n i =>
    refine le_trans (Nat.add_le_add inner (le_of_eq (toList_len ..))) (le_trans ?_ (one_le _ (b := .inr (.inl (u.au, n, i))) ⟨rfl, rfl⟩))
    simp only [Sight.places, sum_empty, List.length_map, List.length_range, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, prodsAt,
      Nat.zero_add]
    exact Nat.mul_le_mul_left _ (hb ..)
  | opened n => exact (Nat.add_le_add_right inner _).trans (Nat.zero_le _)
theorem entry_len {η : Type} (get : η → G.Store) (wire j x m) :
    (u.entryRow A t get (c := c) wire j x m).prods.length = (Γ.f + 2) * (Γ.f + 1) := by
  simp [Sight.entryRow]
variable (t c) in
/-- The rows and the products of a statement on items that the coordinator forms. -/
theorem claim_le {b : ℕ → ℕ} (hb : ∀ T mode k, ((G.blocks T mode c).drop (k + 1)).prod ≤ b k) {ρ : Rule} {m : G.Mem ρ} {j n} {l : G.Items ℕ}
    (F : m.Forms t j n l) :
    (m.claim A t j l c).all.length ≤ ∑ y : Mark G c, rowsAt c y ∧ (m.claim A t j l c).products.length ≤ ∑ y : Mark G c, prodsAt c b y := by
  obtain ⟨nd, -, F⟩ := F c
  have fact (y) (hy : y ∈ l c) (z) (hz : (m.trail j)[y.1]? = some z) : z.u.Single ∧ Bears t z.u c y.2 := by
    obtain ⟨⟨z', hz', k⟩, o⟩ := F y hy
    obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
    refine ⟨(o _ hz).1, ?_⟩
    obtain ⟨i, _ | d⟩ := y
    exacts [let ⟨_, x, q, _⟩ := k; ⟨x, q⟩, k]
  have all (w : Mark G c → ℕ) (g : ℕ × G.Said × Option (G.Elem c) → ℕ)
      (h : ∀ y, y.2.1.u.Single → Bears t y.2.1.u c y.2.2 → g y ≤ ∑ b ∈ marks t y.2.1.u c y.2.2, w b) :
      (((l c).filterMap fun y => (m.trail j)[y.1]?.map (y.1, ·, y.2)).map g).sum ≤ ∑ y, w y := by
    refine sum_le (fun y => marks t y.2.1.u c y.2.2) w g _ _ (List.pairwise_filterMap.2 (List.Pairwise.imp_of_mem ?_ nd)) fun y hy => ?_
    · intro y y' hy hy' ne p hp p' hp'
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hp'
      refine disjoint_left.2 fun i k k' => ne ?_
      obtain ⟨cl, same⟩ := marks_clash (fact y hy z hz).1 (fact y' hy' z' hz').1 (fact y hy z hz).2 (fact y' hy' z' hz').2
        (mem_marks.1 k) (mem_marks.1 k')
      have e := ((F y hy).2 z hz).2 y' hy' z' hz' cl
      obtain rfl : z = z' := Option.some.inj (hz.symm.trans (e ▸ hz'))
      exact Prod.ext e (same rfl)
    · obtain ⟨y', hy', hp⟩ := List.mem_filterMap.1 hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨subset_univ _, h _ (fact y' hy' z hz).1 (fact y' hy' z hz).2⟩
  constructor
  · rw [all_length, len_sum, len_sum (Claim.rows _)]
    unfold Mem.claim
    dsimp only
    rw [inner_sum _ _ (fun z => by cases z <;> simp), List.map_map, ← List.sum_map_add]
    refine all _ _ fun y s h => ?_
    rw [← len_sum]
    exact rows_le s h
  · rw [products_length]
    unfold Mem.claim
    dsimp only
    rw [inner_sum _ _ (fun z => by cases z <;> simp), List.map_map, ← List.sum_map_add]
    refine all _ _ fun ⟨i, z, d⟩ s h => ?_
    rcases d with _ | d
    · obtain ⟨x, q⟩ := h
      refine le_trans ?_ (one_le _ (b := .inr (.inr (.inr x.use))) ⟨rfl, x, q, rfl⟩)
      have := entry_inner A (c := c) s q
      simp only [comp, Option.elim, q, Option.map_some, Option.getD_some, entry_len, prodsAt] at this ⊢
      omega
    · dsimp only [comp, Option.elim] at s ⊢
      exact prods_le A (u := z.u) s hb Prod.fst _ j z.msg d
end ExactSeeds.Robust.Proof.Caps
