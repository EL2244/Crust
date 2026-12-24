import Seed.Proof.EpochSeededGames
/-! # Hashed seeds and drawn seeds trade places -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Grow
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open Session.Real (anyOf anyOf_some anyOf_none anyOf_eq)
open scoped ENNReal
variable {w : World} {Φ : Type}

/-- The values v at the addresses ad trade places with the table's. -/
def trade {I A V : Type} [Fintype I] (ad : I → A) (v : I → V) (t : A → V) : (I → V) × (A → V) :=
  (fun i => t (ad i), fun a => ((anyOf (ad · = a)).map v).getD (t a))
theorem trade_trade {I A V : Type} [Fintype I] {ad : I → A} (h : ad.Injective) (v : I → V) (t : A → V) :
    trade ad (trade ad v t).1 (trade ad v t).2 = (v, t) := by
  refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
  · simp only [trade, anyOf_eq (E := (ad · = ad i)) rfl fun j e => h e, Option.map_some, Option.getD_some]
  · simp only [trade]
    cases e : anyOf (ad · = a) with
    | none => rfl
    | some i => obtain rfl := anyOf_some e; rfl
def addr {G : Type} (g : w.Pr → G) (π : w.Pr) : w.S × Zp × G := (w.seed.attempt π, w.seed.point π, g π)
/-- Unless a call holds an unread seed, the table answers as the search among the read seeds. -/
theorem trade_seek {G V : Type} {g : w.Pr → G} (B : Finset w.Pr) (v : w.Pr → V) (t : w.S × Zp × G → V) {a}
    (h : ¬ ∃ π, addr g π = a ∧ π ∉ B) :
    t a = ((seek B g a).map (trade (addr g) v t).1).getD ((trade (addr g) v t).2 a) := by
  cases e : seek B g a with
  | some π => exact congrArg t (seek_some e).1.symm
  | none =>
    rw [trade, Option.map_none, Option.getD_none]
    dsimp only
    rw [Session.Real.anyOf_not fun ⟨π, c⟩ => h ⟨π, c, seek_none e π c⟩]
    rfl
def swapP (ω : All w Φ) : All w Φ := if (addr ω.1.1.2.2.1).Injective then
  let p := trade (addr ω.1.1.2.2.1) ω.2.1 ω.2.2.2.1; (ω.1, p.1, ω.2.2.1, p.2, ω.2.2.2.2) else ω
def swapG (ω : All w Φ) : All w Φ := if (addr ω.2.1).Injective then
  let p := trade (addr ω.2.1) (fun π => (ω.1.1.1 π, ω.2.2.1 π)) ω.2.2.2.2
  (((fun π => (p.1 π).1, ω.1.1.2), ω.1.2), ω.2.1, fun π => (p.1 π).2, ω.2.2.2.1, p.2) else ω
theorem swapP_invol : (swapP (w := w) (Φ := Φ)).Involutive := fun ω => by
  by_cases h : (addr ω.1.1.2.2.1).Injective
  · rw [swapP, swapP, if_pos h, if_pos (by exact h)]
    dsimp only
    rw [trade_trade h]
  · simp only [swapP, h, if_false]
theorem swapG_invol : (swapG (w := w) (Φ := Φ)).Involutive := fun ω => by
  by_cases h : (addr ω.2.1).Injective
  · rw [swapG, swapG, if_pos h, if_pos (by exact h)]
    dsimp only
    rw [show (fun π => ((trade (addr ω.2.1) (fun π => (ω.1.1.1 π, ω.2.2.1 π)) ω.2.2.2.2).1 π)) = _ from rfl,
      trade_trade h]
  · simp only [swapG, h, if_false]
def turn : All w Φ ≃ All w Φ := swapP_invol.toPerm.trans swapG_invol.toPerm

variable (seeds : Bool)
def HitG (ω : All w Φ) (xs : List (w.Seeded Φ)) : w.Seeded Φ → Prop
  | .phase s i u => ∃ π, addr ω.1.1.2.2.1 π = (s, i, u) ∧ π ∉ (midBook seeds ω xs).exposed
  | _ => False
def HitP (ω : All w Φ) (xs : List (w.Seeded Φ)) : w.Seeded Φ → Prop
  | .key s i v | .batch s i v _ => ∃ π, addr ω.2.1 π = (s, i, v) ∧ π ∉ (midBook seeds ω xs).exposedTail
  | _ => False
def BadG (ω : All w Φ) (xs : List (w.Seeded Φ)) : Prop :=
  ¬ (addr ω.1.1.2.2.1).Injective ∨ ∃ x ys, x :: ys <:+ xs ∧ HitG seeds ω ys x
def BadP (ω : All w Φ) (xs : List (w.Seeded Φ)) : Prop :=
  ¬ (addr ω.2.1).Injective ∨ ∃ x ys, x :: ys <:+ xs ∧ HitP seeds ω ys x
theorem good_of {ω : All w Φ} {xs} (h : ¬ (BadG seeds ω xs ∨ BadP seeds ω xs)) : (addr ω.1.1.2.2.1).Injective ∧
    (addr ω.2.1).Injective ∧ ∀ x ys, x :: ys <:+ xs → ¬ HitG seeds ω ys x ∧ ¬ HitP seeds ω ys x :=
  ⟨not_not.1 fun c => h (.inl (.inl c)), not_not.1 fun c => h (.inr (.inl c)), fun x ys a =>
    ⟨fun c => h (.inl (.inr ⟨x, ys, a, c⟩)), fun c => h (.inr (.inr ⟨x, ys, a, c⟩))⟩⟩
theorem turn_eq {ω : All w Φ} (h1 : (addr (turn ω).1.1.2.2.1).Injective) (h2 : (addr (turn ω).2.1).Injective) :
    turn ω = (((fun π => (fruit ω.1.1.2 ω.2.2.2 π).1, ω.1.1.2), ω.1.2), phaseSeeds ω.1.1.2 ω.2.2.2,
      fun π => (fruit ω.1.1.2 ω.2.2.2 π).2, (trade (addr ω.1.1.2.2.1) ω.2.1 ω.2.2.2.1).2,
      (trade (addr (phaseSeeds ω.1.1.2 ω.2.2.2)) (fun π => (ω.1.1.1 π, ω.2.2.1 π)) ω.2.2.2.2).2) := by
  change (addr (swapG (swapP ω)).1.1.2.2.1).Injective at h1
  change (addr (swapG (swapP ω)).2.1).Injective at h2
  have a : ∀ ω : All w Φ, (swapG ω).1.1.2 = ω.1.1.2 ∧ (swapG ω).2.1 = ω.2.1 := fun ω => by
    unfold swapG; split_ifs <;> exact ⟨rfl, rfl⟩
  have b : (swapP ω).1 = ω.1 := by unfold swapP; split_ifs <;> rfl
  rw [(a _).1, b] at h1
  rw [(a _).2] at h2
  change swapG (swapP ω) = _
  rw [swapG, if_pos h2, swapP, if_pos h1]
  rfl

variable [Fintype Φ] [Nonempty Φ]
theorem real_close (𝒜 : w.SAdversary Φ) (E) : |sPlay seeds 𝒜 E - (Tree.prob (midRep seeds) 𝒜
    fun a ω xs => E a ω.1.2 (midSt seeds ω xs).2.2).toReal| ≤
      (Tree.prob (midRep seeds) 𝒜 fun _ ω xs => BadG seeds ω xs ∨ BadP seeds ω xs).toReal := by
  let cut : All w Φ ≃ ((w.Seeds × w.KeysDraws) × w.Oracles Φ) × (w.Pr → Φ) × (w.Pr → w.Name → w.Bs) :=
    ⟨fun ω => ((ω.1, ω.2.2.2), ω.2.1, ω.2.2.1), fun a => (a.1.1, a.2.1, a.2.2, a.1.2), fun _ => rfl, fun _ => rfl⟩
  rw [sPlay_eq, ← Tree.prob_comp cut]
  have up : ∀ {D : w.Seeded Φ → List (w.Seeded Φ) → Prop} {x xs}, (∃ y ys, y :: ys <:+ xs ∧ D y ys) →
      ∃ y ys, y :: ys <:+ x :: xs ∧ D y ys := fun ⟨y, ys, a, b⟩ => ⟨y, ys, a.trans (List.suffix_cons _ _), b⟩
  refine Tree.close_until turn _ _ (fun ω xs => BadG seeds ω xs ∨ BadP seeds ω xs)
    (fun _ _ _ => Or.imp (Or.imp_right up) (Or.imp_right up))
    (fun ω xs x hb => ?_) _ _ (fun a ω xs hb => ?_) 𝒜
  all_goals
    obtain ⟨a1, a2, a3⟩ := good_of seeds hb
    have e := turn_eq a1 a2
  · obtain ⟨g1, g2⟩ := a3 x xs List.suffix_rfl
    rw [e] at g1 g2 ⊢
    cases x with
    | phase s i u => exact trade_seek _ ω.2.1 _ g1
    | key s i v => exact congrArg Prod.fst (trade_seek _ (fun π => (ω.1.1.1 π, ω.2.2.1 π)) _ g2)
    | batch s i v n =>
      exact ite_congr rfl (fun _ => rfl) fun _ =>
        congrArg (fun o => some (o.2 n)) (trade_seek _ (fun π => (ω.1.1.1 π, ω.2.2.1 π)) ω.2.2.2.2 g2)
    | _ => rfl
  · rw [e]; rfl

/-! ## Guesses of phase seeds -/
theorem few_at {L : ℕ} (hL : Session.Real.Restarts w.seed L) (a : w.S) (i : Zp) :
    #(univ.filter fun π => w.seed.attempt π = a ∧ w.seed.point π = i) ≤ L := by convert hL.2 a i
omit [Fintype Φ] [Nonempty Φ] in
theorem mid_grows (ω : All w Φ) {xs ys} (h : ys <:+ xs) : (midBook seeds ω ys).Grows (midBook seeds ω xs) :=
  bk_grows (stAt_suffix (fun _ => host_suffix) h)
/-- Two processes at one address have one seed. -/
theorem twins_le {G Ω : Type} [Fintype G] [Nonempty G] [Fintype Ω] [Nonempty Ω] {L : ℕ}
    (hL : Session.Real.Restarts w.seed L) (rep : Tree.Rep Ω (w.Seeded Φ) Seeded.Reply) (𝒜 : w.SAdversary Φ)
    (get : Ω → w.Pr → G) (put : Ω → w.Pr → G → Ω) (h1 : ∀ ω i g, get (put ω i g) = Function.update (get ω) i g)
    (h2 : ∀ ω i, put ω i (get ω i) = ω) (h3 : ∀ ω i g g', put (put ω i g) i g' = put ω i g') :
    Tree.prob rep 𝒜 (fun _ ω _ => ¬ (addr (get ω)).Injective) ≤
      Fintype.card w.Pr * (L * (Fintype.card G : ℝ≥0∞)⁻¹) := by
  have sum : ∀ (s : Finset w.Pr) (E : w.Pr → Bool → Ω → _ → Prop) (c : ℝ≥0∞) (n : ℕ), #s ≤ n →
      (∀ i, Tree.prob rep 𝒜 (E i) ≤ c) → Tree.prob rep 𝒜 (fun a z xs => ∃ i ∈ s, E i a z xs) ≤ n * c :=
    fun s E c n hn h => (Tree.prob_exists_le rep 𝒜 s E).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans
      (by rw [nsmul_eq_mul]; gcongr))
  refine (Tree.prob_mono rep 𝒜 fun _ z _ h => ?_).trans (sum univ _ _ _ card_univ.le fun π =>
    sum _ _ _ L (few_at hL (w.seed.attempt π) (w.seed.point π)) fun ρ => Tree.pair_le rep 𝒜 get put h1 h2 h3 ρ π)
  obtain ⟨π, ρ, e, n⟩ := Function.not_injective_iff.1 h
  simp only [addr, Prod.mk.injEq] at e
  exact ⟨π, mem_univ _, ρ, mem_filter.2 ⟨mem_univ _, e.1.symm, e.2.1.symm⟩, Ne.symm n, e.2.2.symm⟩
theorem badP_le {L q : ℕ} (hL : Session.Real.Restarts w.seed L) (𝒜 : w.SAdversary Φ) (hq : 𝒜.Calls (fun _ => true) q) :
    Tree.prob (midRep seeds) 𝒜 (fun _ ω xs => BadP seeds ω xs) ≤
      (Fintype.card w.Pr + q) * (L * (Fintype.card Φ : ℝ≥0∞)⁻¹) := by
  let put (ω : All w Φ) (π : w.Pr) (v : Φ) : All w Φ := (ω.1, Function.update ω.2.1 π v, ω.2.2)
  rw [add_mul]
  refine (Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add (twins_le hL _ 𝒜 (·.2.1) put (fun _ _ _ => rfl)
    (fun _ _ => by simp [put]) fun _ _ _ _ => by simp [put]) ?_)
  have h2 := Tree.hits_le (midRep seeds) (fun ω xs x => HitP seeds ω xs x) (fun _ _ => False) (fun _ => 0)
    (fun _ => true) (L * (Fintype.card Φ : ℝ≥0∞)⁻¹) (fun xs x A hA => ?_) (fun _ _ _ => by simp) 𝒜 q hq
  · exact (Tree.prob_mono _ 𝒜 fun _ z xs h => .inr h).trans (h2.trans_eq (zero_add _))
  have one : ∀ π v, Tree.size A (fun ω => π ∉ (midBook seeds ω xs).exposedTail ∧ ω.2.1 π = v) ≤
      (Fintype.card Φ : ℝ≥0∞)⁻¹ * #A := fun π v => Tree.size_meets (fun ω : All w Φ => ω.2.1 π) (put · π)
    (fun _ _ => by simp [put]) (fun _ => by simp [put]) (fun _ _ _ => by simp [put]) A _ (fun ω hω hs g =>
      ⟨hA ω hω _ fun y ys hy => by
        have off : ∀ ρ ∈ (midBook seeds ω ys).exposedTail, Function.update ω.2.1 π g ρ = ω.2.1 ρ := fun ρ a =>
          Function.update_of_ne (fun e : ρ = π => hs ((mid_grows seeds ω ((List.suffix_cons y ys).trans hy)).1
            (e ▸ a))) _ _
        have s1 := seek_congr off
        cases y with
        | play y => rfl
        | phase s i u =>
          change (Option.map _ (seek (midBook seeds ω ys).exposed ω.1.1.2.2.1 _)).getD _ = (Option.map _ _).getD _
          cases e : seek (midBook seeds ω ys).exposed ω.1.1.2.2.1 (s, i, u) with
          | none => rfl
          | some ρ => exact off ρ ((bk_kept _).sub (seek_some e).2)
        | key s i u => exact congrArg (fun o => ((Option.map _ o).getD _ : _ × _).1) (s1 _)
        | batch s i u n =>
          exact ite_congr rfl (fun _ => rfl) fun _ =>
            congrArg (fun o => some (((Option.map _ o).getD _ : _ × (w.Name → w.Bs)).2 n)) (s1 _)
        | seedOf ρ => exact ite_congr rfl (fun a => congrArg some (off ρ a)) fun _ => rfl, hs⟩) v
  have at1 : ∀ s i v, Tree.size A (fun ω => ∃ π, addr ω.2.1 π = (s, i, v) ∧ π ∉ (midBook seeds ω xs).exposedTail) ≤
      L * (Fintype.card Φ : ℝ≥0∞)⁻¹ * #A := fun s i v => Tree.size_cover _ (few_at hL s i) (one · v)
    fun ω ⟨π, a, b⟩ => by
      simp only [addr, Prod.mk.injEq] at a
      exact ⟨π, mem_filter.2 ⟨mem_univ _, a.1, a.2.1⟩, b, a.2.2⟩
  rw [zero_mul, add_zero, zero_add, Bool.toNat_true, Nat.cast_one, one_mul]
  cases x with
  | key s i v => exact at1 s i v
  | batch s i v n => exact at1 s i v
  | _ => exact le_of_eq_of_le (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz =>
      (mem_filter.1 hz).2))) zero_le
end Seed.EpochReal.World.Grow
