import Pingo.Game.Wire.Potential

/-! # Pingo: four events of a record are rare

For each program over the calls of the mirror: a clash of digests, equal bytes, equal heads of FIPS 204's hash, and a coin 0 or 1. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common
open scoped ENNReal
variable {Γ : Family} {α : Type} {p : Common.Prog (Cal Γ) Cal.Ans α} {L : Rec Γ} {n : ℕ}

/-- The calls of oracles, the draws of bytes, and the number of noted digests. -/
def Cal.asks : Cal Γ → Bool | .fips _ | .mint _ => true | _ => false
def Cal.salts : Cal Γ → Bool | .bytes => true | _ => false
def Cal.noted : Cal Γ → ℕ | .note d => d.length | _ => 0

theorem encard_list_le {Y : Type} (l : List Y) : {y | y ∈ l}.encard ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [show {y | y ∈ a :: l} = insert a {y | y ∈ l} by ext; simp, List.length_cons, Nat.cast_succ]
    exact (Set.encard_insert_le _ _).trans (by gcongr)
theorem length_filterMap_le {Y : Type} {f : (Σ c : Cal Γ, c.Ans) → Option Y} {o : Cal Γ → Bool} (h : ∀ e, o e.1 = false → f e = none)
    (L : Rec Γ) : (L.filterMap f).length ≤ L.weight fun c => (o c).toNat := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [Rec.weight_cons, List.filterMap_cons]
    cases ho : o e.1
    · rw [h e ho]; exact ih.trans le_add_self
    · split <;> simp only [List.length_cons, Bool.toNat_true] <;> omega
theorem half_eq (k m : ℕ) : ((2 * k : ℕ) : ℝ≥0∞) * (2 ^ (m + 1))⁻¹ = k / 2 ^ m := by
  rw [pow_succ, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat]
  calc (2 : ℝ≥0∞) * k * ((2 ^ m)⁻¹ * 2⁻¹) = k * (2 ^ m)⁻¹ * (2 * 2⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem mem_of_calls {z : Ora Γ} {a : z.Ans} (h : ⟨z, a⟩ ∈ L.calls) : L.Has z a ∨ ∃ y, z = .other (.fips y) := by
  obtain ⟨⟨c, b⟩, he, e⟩ := List.mem_filterMap.1 h
  cases c <;> simp only [Option.some.injEq, reduceCtorEq] at e
  · exact .inr ⟨_, (congrArg Sigma.fst e).symm⟩
  · cases e; exact .inl he

/-! ## Coins -/
theorem flat_rare (hp : Law.Calls Cal.asks p n) : chance p (fun _ => Rec.Flat) ≤ n * (2 / (prime : ℝ≥0∞)) := by
  refine chance_le_calls (by simp [Rec.Flat, Rec.Has]) (fun c L hL => ?_) (fun c a L hk ⟨l, h, v, b, hb, e⟩ => ?_) hp
  · by_cases hc : ∃ l h v, c = .mint (.level l h v)
    · obtain ⟨l, h, v, rfl⟩ := hc
      calc _ ≤ mean (lawOf (Γ := Γ) (.level l h v)) (fun a : Dig × F => ind (a.2 ∈ ({0, 1} : Set F))) :=
            mean_ind_mono _ fun a _ ⟨l', h', v', b, hb, e⟩ => by
              rcases List.mem_cons.1 hb with hb | hb
              · cases hb; exact e
              · exact absurd ⟨_, _, _, b, hb, e⟩ hL
        _ = mean (unif F) (fun a => ind (a ∈ ({0, 1} : Set F))) := by
            show mean ((unif Dig).bind fun d => (unif F).bind fun s => PMF.pure (d, s)) _ = _
            simp only [mean_bind, mean_pure, mean_const]
        _ ≤ (2 : ℕ) / Fintype.card F := mean_unif_set _ 2 ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl))
        _ = _ := by simp [Cal.asks, ZMod.card]
    · refine (mean_le _ fun a _ => (ind_neg fun ⟨l, h, v, b, hb, e⟩ => ?_).le).trans zero_le
      rcases List.mem_cons.1 hb with hb | hb
      · exact hc ⟨_, _, _, (congrArg Sigma.fst hb).symm⟩
      · exact hL ⟨_, _, _, b, hb, e⟩
  · rcases List.mem_cons.1 hb with hb | hb
    · cases hb
      rcases mem_of_calls hk with hb | ⟨y, hy⟩
      · exact ⟨_, _, _, _, hb, e⟩
      · cases hy
    · exact ⟨_, _, _, b, hb, e⟩

/-! ## Equal bytes -/
theorem card_Salt : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Salt = 256 ^ 32 := by simp [Salt]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem twice_rare (hp : Law.Calls Cal.salts p n) : chance p (fun _ => Rec.Twice) ≤ n ^ 2 * (2 ^ 257)⁻¹ := by
  refine chance_le_square (by simp [Rec.Twice]) (fun c L hL => ?_) (fun c a L hk ⟨A, x, hA, e⟩ => ?_) hp
  · by_cases hc : c = .bytes
    · subst hc
      let f : (Σ c : Cal Γ, c.Ans) → Option Salt := fun | ⟨.bytes, x⟩ => some x | _ => none
      calc _ ≤ mean (unif Salt) (fun a => ind (a ∈ {y | y ∈ L.filterMap f})) :=
            mean_ind_mono _ fun a _ ⟨A, x, hA, e⟩ => by
              rcases List.suffix_cons_iff.1 hA with hA | hA
              · cases hA; exact List.mem_filterMap.2 ⟨_, e, rfl⟩
              · exact absurd ⟨A, x, hA, e⟩ hL
        _ ≤ (Rec.weight (fun c => c.salts.toNat) L : ℕ) / Fintype.card Salt := mean_unif_set _ _ ((encard_list_le _).trans
            (Nat.cast_le.2 (length_filterMap_le (fun ⟨c, _⟩ h => by cases c <;> first | rfl | cases h) L)))
        _ = _ := by rw [card_Salt, ← half_eq]; simp [Cal.salts]
    · refine (mean_le _ fun a _ => (ind_neg fun ⟨A, x, hA, e⟩ => ?_).le).trans zero_le
      rcases List.suffix_cons_iff.1 hA with hA | hA
      · exact hc (congrArg Sigma.fst (List.cons.inj hA).1).symm
      · exact hL ⟨A, x, hA, e⟩
  · rcases List.suffix_cons_iff.1 hA with hA | hA
    · cases hA; exact hk.elim
    · exact ⟨A, x, hA, e⟩

/-! ## Equal heads -/
/-- The input and answer of FIPS 204's hash in an entry. -/
def hashCall : (Σ c : Cal Γ, c.Ans) → Option (Bytes × Out)
  | ⟨.fips y, a⟩ | ⟨.mint (.other (.fips y)), a⟩ => some (y, a)
  | _ => none
def Heads (L : Rec Γ) : Prop := ∃ x ∈ L.filterMap hashCall, ∃ x' ∈ L.filterMap hashCall, x.1 ≠ x'.1 ∧ take 64 x.2 = take 64 x'.2
theorem hashed_cases {c : Cal Γ} (P : (c : Cal Γ) → Prop) (h₁ : ∀ y, P (.fips y)) (h₂ : ∀ y, P (.mint (.other (.fips y))))
    (h₃ : ∀ c, (∀ a, hashCall ⟨c, a⟩ = none) → P c) : P c := by
  rcases c with y | (_ | _ | _ | _ | (_ | _ | _ | _ | _ | y)) | _ | _
  all_goals first | exact h₁ _ | exact h₂ _ | exact h₃ _ fun _ => rfl
theorem hashed_of_calls {y : Bytes} {a : Out} (h : ⟨.other (.fips y), a⟩ ∈ L.calls) : (y, a) ∈ L.filterMap hashCall := by
  obtain ⟨⟨c, b⟩, he, e⟩ := List.mem_filterMap.1 h
  cases c <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> cases e <;> exact List.mem_filterMap.2 ⟨_, he, rfl⟩
theorem heads_rare (hp : Law.Calls Cal.asks p n) : chance p (fun _ => Heads) ≤ n ^ 2 * (2 ^ 513)⁻¹ := by
  refine chance_le_square (by simp [Heads]) (fun c L hL => ?_) (fun c a L hk => ?_) hp
  · have key : ∀ y, mean (unif Out) (fun a => ind (∃ x ∈ (y, a) :: L.filterMap hashCall, ∃ x' ∈ (y, a) :: L.filterMap hashCall,
        x.1 ≠ x'.1 ∧ take 64 x.2 = take 64 x'.2)) ≤ (1 * (2 * Rec.weight (fun c => c.asks.toNat) L) : ℕ) * (2 ^ 513)⁻¹ := fun y =>
      calc _ ≤ mean (unif Out) (fun a => ind (take 64 a ∈ {y | y ∈ (L.filterMap hashCall).map fun x => take 64 x.2})) :=
            mean_ind_mono _ fun a _ ⟨x, hx, x', hx', ne, e⟩ => by
              rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hx' with rfl | hx'
              · exact absurd rfl ne
              · exact List.mem_map.2 ⟨_, hx', e.symm⟩
              · exact List.mem_map.2 ⟨_, hx, e⟩
              · exact absurd ⟨x, hx, x', hx', ne, e⟩ hL
        _ ≤ (Rec.weight (fun c => c.asks.toNat) L : ℕ) / 2 ^ (8 * 64) := mean_take_set 64 (by norm_num) _ _ ((encard_list_le _).trans
            (Nat.cast_le.2 ((List.length_map _).le.trans
              (length_filterMap_le (fun ⟨c, _⟩ h => by cases c <;> first | rfl | cases h) L))))
        _ = _ := by rw [one_mul, ← half_eq]
    revert c
    exact fun c => hashed_cases (c := c) (fun c => mean c.law (fun a => ind (Heads (⟨c, a⟩ :: L))) ≤
      (c.asks.toNat * (2 * Rec.weight (fun c => c.asks.toNat) L) : ℕ) * (2 ^ 513)⁻¹) key key fun c h =>
        (mean_le _ fun a _ => (ind_neg (by rwa [Heads, List.filterMap_cons_none (h a)])).le).trans zero_le
  · have key : ∀ x ∈ L.filterMap hashCall, (∃ y ∈ x :: L.filterMap hashCall, ∃ y' ∈ x :: L.filterMap hashCall,
        y.1 ≠ y'.1 ∧ take 64 y.2 = take 64 y'.2) → Heads L := fun x hx ⟨y, hy, y', hy', e⟩ =>
      ⟨y, (List.mem_cons.1 hy).elim (· ▸ hx) id, y', (List.mem_cons.1 hy').elim (· ▸ hx) id, e⟩
    revert a
    exact hashed_cases (c := c) (fun c => ∀ a, L.Knows c a → Heads (⟨c, a⟩ :: L) → Heads L)
      (fun y a h => key _ (hashed_of_calls h)) (fun y a h => key _ (hashed_of_calls h)) fun c h a _ => by
        rw [Heads, List.filterMap_cons_none (h a)]; exact id
theorem alike_rare (hp : Law.Calls Cal.asks p n) : chance p (fun _ => Rec.Alike) ≤ n ^ 2 * (2 ^ 513)⁻¹ :=
  le_trans (mean_ind_mono _ fun _ _ ⟨_, _, _, _, ne, h, h', e⟩ =>
    ⟨_, List.mem_filterMap.2 ⟨_, h, rfl⟩, _, List.mem_filterMap.2 ⟨_, h', rfl⟩, ne, e⟩) (heads_rare hp)

/-! ## Clashes -/
/-- All digests that the calls of a record returned or held. -/
def digests (L : Rec Γ) : List Dig := L.flatMap fun e => (Rec.gives e).toList ++ Rec.holds e.1
theorem length_holds (c : Cal Γ) : (Rec.holds c).length ≤ 2 * c.asks.toNat + c.noted := by
  rcases c with y | (_ | _ | _ | _ | (d | _ | _ | _ | _ | y)) | _ | _
  any_goals cases d
  all_goals simp [Rec.holds, Cal.asks, Cal.noted]
theorem length_gives (e : Σ c : Cal Γ, c.Ans) : (Rec.gives e).toList.length ≤ e.1.asks.toNat := by
  rcases e with ⟨y | (_ | _ | _ | _ | (d | _ | _ | _ | _ | y)) | _ | _, a⟩
  all_goals simp [Rec.gives, Cal.asks]
theorem length_digests (L : Rec Γ) : (digests L).length ≤ 3 * L.weight (fun c => c.asks.toNat) + L.weight Cal.noted := by
  induction L with
  | nil => simp [digests]
  | cons e L ih =>
    have := length_holds e.1; have := length_gives e
    simp only [digests, List.flatMap_cons, List.length_append, Rec.weight_cons] at *
    omega
theorem mean_gives (c : Cal Γ) (S : Set Dig) (k : ℕ) (h : S.encard ≤ k) :
    mean c.law (fun a => ind (∃ d ∈ S, Rec.gives ⟨c, a⟩ = some d)) ≤ c.asks.toNat * (k / 2 ^ 512) := by
  have key : mean (unif Dig) (fun d => ind (∃ d' ∈ S, some d = some d')) ≤ (1 : ℕ) * (k / 2 ^ 512) := by
    simpa [← card_Dig] using mean_unif_set S k h
  have pair : ∀ {Y : Type} (ν : PMF Y), mean ((unif Dig).bind fun d => ν.bind fun s => PMF.pure (d, s))
      (fun a => ind (∃ d' ∈ S, some a.1 = some d')) ≤ (1 : ℕ) * (k / 2 ^ 512) := fun ν => by
    simpa only [mean_bind, mean_pure, mean_const] using key
  rcases c with y | (_ | _ | _ | _ | (d | _ | _ | _ | _ | y)) | _ | _
  case mint.first | mint.level | mint.view => exact pair _
  case mint.other.digest => exact key
  all_goals exact (mean_le _ fun a _ => (ind_neg fun ⟨_, _, e⟩ => nomatch e).le).trans zero_le
theorem clash_small (B : ℕ) (hp : Law.Calls Cal.asks p n) :
    chance p (fun _ L => L.Clash ∧ (digests L).length ≤ B) ≤ n * (B / 2 ^ 512) := by
  have len : ∀ e (L : Rec Γ), (Rec.holds e.1 ++ digests L).length ≤ (digests (e :: L)).length := fun e L => by
    simp only [digests, List.flatMap_cons, List.length_append]; omega
  have old : ∀ e (L : Rec Γ), (digests (e :: L)).length ≤ B → (digests L).length ≤ B := fun e L h =>
    le_trans (by simp) ((len e L).trans h)
  refine chance_le_calls (by simp [Rec.Clash]) (fun c L hL => ?_) (fun c a L hk ⟨⟨A, e, d, hA, new, hd, h⟩, hB⟩ => ⟨?_, old _ _ hB⟩) hp
  · by_cases hB : (Rec.holds c ++ digests L).length ≤ B
    · refine le_trans (mean_ind_mono _ fun a _ ⟨⟨A, e, d, hA, new, hd, h⟩, hB⟩ => ?_)
        (mean_gives c {d | d ∈ Rec.holds c ++ digests L} B ((encard_list_le _).trans (Nat.cast_le.2 hB)))
      rcases List.suffix_cons_iff.1 hA with hA | hA
      · cases hA
        refine ⟨d, List.mem_append.2 (h.imp_right fun ⟨e', he', h⟩ => List.mem_flatMap.2 ⟨e', he', List.mem_append.2 ?_⟩), hd⟩
        exact h.imp_left fun h => by simp [h]
      · exact absurd ⟨⟨A, e, d, hA, new, hd, h⟩, old _ _ hB⟩ hL
    · exact (mean_le _ fun a _ => (ind_neg fun h => hB ((len ⟨c, a⟩ L).trans h.2)).le).trans zero_le
  · rcases List.suffix_cons_iff.1 hA with hA | hA
    · cases hA
      cases c with
      | mint z =>
        rcases mem_of_calls hk with hb | ⟨y, rfl⟩
        · exact absurd rfl (new _ hb)
        · cases hd
      | _ => cases hd
    · exact ⟨A, e, d, hA, new, hd, h⟩
theorem clash_rare {H : ℕ} (hp : Law.Calls Cal.asks p n) (hH : Weighs Cal.noted p H) :
    chance p (fun _ => Rec.Clash) ≤ n * ((3 * n + H : ℕ) / 2 ^ 512) :=
  calc _ ≤ chance p fun _ L => (L.Clash ∧ (digests L).length ≤ 3 * n + H) ∨ n < L.weight (fun c => c.asks.toNat) ∨
          H < L.weight Cal.noted := mean_ind_mono _ fun r _ h => by
        have := length_digests r.2.1
        by_cases h' : (digests r.2.1).length ≤ 3 * n + H
        · exact .inl ⟨h, h'⟩
        · exact .inr (by omega)
    _ ≤ n * ((3 * n + H : ℕ) / 2 ^ 512) + (0 + 0) := (mean_ind_or_le _ _ _).trans (add_le_add (clash_small _ hp)
        ((mean_ind_or_le _ _ _).trans (add_le_add (chance_weight (weighs_of_calls hp)) (chance_weight hH))))
    _ = _ := by simp
end Pingo.Game
