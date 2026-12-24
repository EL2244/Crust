import Seed.Proof.SessionKemHit
import Seed.Proof.LockTree
/-! # General steps for the layer with signatures: pure hosts along paths, served programs, and one fact on rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω D Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The state of a pure host after a path. -/
def run (h : (x : Q) → σ → R x × σ) (s₀ : σ) (xs : List Q) : σ := xs.foldr (fun x s => (h x s).2) s₀

theorem law_joined (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (C : (x : Q) → σ × τ → R x × σ × τ)
    (hC : ∀ x s t, lawWith (fun y t => .pure (H y t)) (hd x s) t =
      .pure (((C x (s, t)).1, (C x (s, t)).2.1), (C x (s, t)).2.2))
    (E : α → σ × τ → Prop) (u₀ : σ × τ) (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun y t => .pure (H y t)) (p.serve hd (run C u₀ xs).1) (run C u₀ xs).2).map
        fun r => E r.1.1 (r.1.2, r.2)) True =
      val (fun xs x => (C x (run C u₀ xs)).1) (fun a ys => if E a (run C u₀ ys) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [Prog.serve, lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (run C u₀ xs) <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, val, PMF.map_bind, PMF.bind_apply, ih _ xs]
  | ask x k ih =>
    have hb := lawWith_seq (h := fun y t => PMF.pure (H y t)) (hd x (run C u₀ xs).1)
      (fun r => (k r.1).serve hd r.2) (run C u₀ xs).2
    rw [hC, PMF.pure_bind] at hb
    show ((lawWith _ (hd x (run C u₀ xs).1 >>= fun r => (k r.1).serve hd r.2) (run C u₀ xs).2).map _) True = _
    rw [hb, val]
    exact ih _ (x :: xs)

/-- A program that acts as one that draws e, serves 𝒜 and gives out a result, as a game on the draws of both. -/
theorem chance_joined [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D] (I : Fintype (Ω × D)) {σ : D → Type}
    (H : Ω → (y : Q') → τ → R' y × τ) (t₀ : τ) (hd : Ω → (e : D) → (x : Q) → σ e → Prog Q' R' (R x × σ e))
    (s₀ : (e : D) → σ e) (out : (e : D) → α × σ e → β) (C : (z : Ω × D) → (x : Q) → σ z.2 × τ → R x × σ z.2 × τ)
    (hC : ∀ z x s t, lawWith (fun y t => .pure (H z.1 y t)) (hd z.1 z.2 x s) t =
      .pure (((C z x (s, t)).1, (C z x (s, t)).2.1), (C z x (s, t)).2.2))
    (𝒜 : Prog Q R α) (B : Prog Q' R' β) (hB : ∀ ω, lawWith (fun y t => .pure (H ω y t)) B t₀ = (unif D).bind fun e =>
      lawWith (fun y t => .pure (H ω y t)) (𝒜.serve (hd ω e) (s₀ e) >>= fun r => pure (out e r)) t₀)
    (E : β → Ω → τ → Prop) :
    chance H t₀ B E = (@prob _ _ _ _ I (fun z xs x => (C z x (run (C z) (s₀ z.2, t₀) xs)).1) 𝒜 fun a z xs =>
      E (out z.2 (a, (run (C z) (s₀ z.2, t₀) xs).1)) z.1 (run (C z) (s₀ z.2, t₀) xs).2).toReal := by
  obtain rfl : I = instFintypeProd _ _ := Subsingleton.elim _ _
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [hB, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_seq, PMF.map_bind]
  have := law_joined (H ω) (hd ω e) (C (ω, e)) (hC (ω, e)) (fun a u => E (out e (a, u.1)) ω u.2) (s₀ e, t₀) 𝒜 []
  rw [← this]
  congr 1
  simp only [lawWith_pure, PMF.pure_map]
  rfl

/-- A game whose state is the list of calls. -/
theorem chance_list [Fintype Ω] [Nonempty Ω] (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) :
    chance (fun ω x xs => (rep ω xs x, x :: xs)) [] 𝒜 E = (prob rep 𝒜 E).toReal := by
  unfold chance
  rw [PMF.bind_apply, toReal_unif _ fun _ => PMF.apply_ne_top _ _, prob_toReal]
  refine mean_congr fun y => congrArg _ ?_
  have := law_before List.cons [] (rep y) (fun a xs => E a y xs) 𝒜 []
  simp only [List.foldr_cons_nil] at this
  exact this

/-- Two games that answer alike and agree on an event along good paths. -/
theorem close_along [Fintype Ω] [Nonempty Ω] {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop}
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep ω ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, good ω xs → (E₁ a ω xs ↔ E₂ a ω xs)) (𝒜 : Prog Q R α) :
    |(prob ideal 𝒜 E₂).toReal - (prob rep 𝒜 E₁).toReal| ≤ (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have r := fun {a b : ℝ≥0∞} (hb : b ≠ ∞) (h : a ≤ b) => ENNReal.toReal_mono hb h
  have h1 := r (prob_ne_top _ _ _) (good_le (rep := rep) (ideal := ideal) (good := good) (fun _ y => y)
    (fun _ => Set.injOn_id _) h (E₁ := E₁) (E₂ := E₂) (fun a xs y g e => (hE a xs y g).2 e) 𝒜)
  have h2 := r (prob_ne_top _ _ _) (good_le (rep := rep) (ideal := ideal) (good := good) (fun _ y => y)
    (fun _ => Set.injOn_id _) h (E₁ := fun a y xs => ¬ E₁ a y xs) (E₂ := fun a y xs => ¬ E₂ a y xs)
    (fun a xs y g e e' => e ((hE a xs y g).1 e')) 𝒜)
  have cut : ∀ D : α → _ → _ → Prop, (prob ideal 𝒜 D).toReal ≤
      (prob ideal 𝒜 fun a y xs => D a y xs ∧ good y xs).toReal +
        (prob ideal 𝒜 fun _ y xs => ¬ good y xs).toReal := fun D =>
    (r (prob_ne_top _ _ _) (prob_mono _ _ fun _ y xs h => (Classical.em (good y xs)).imp_left (⟨h, ·⟩))).trans
      (Session.Real.toReal_or ..)
  have h3 := cut E₂
  have h4 := cut fun a y xs => ¬ E₂ a y xs
  rw [toReal_not] at h2 h4
  rw [abs_le]
  constructor <;> linarith
end Seed.Tree

namespace Seed.Session
open Classical Finset
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} {q : Plan p τ} {e : Env p τ}
  {m m' : Member p τ} {x : Inbox p τ} {y : Post p τ}
/-- What a post shows of the member that made it. -/
structure Tells (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) (m' : Member p τ) (y : Post p τ) :
    Prop where
  ctx : y.1 = context q e m'
  join : (y.2.1 matches .join ..) = decide (m'.last = some .join)
  joins : m'.joins = if y.2.1 matches .deal _ then listIn e.s x else m.joins
  key : ∀ ek v, y.2.1 = .join ek v → v = e.vk
  sid : ∀ s, y.1 = .sid s → s = e.s
theorem settle_tells {m₀ : Member p τ} (h : settle q e m = some (m', y)) (h0 : m.joins = m₀.joins) :
    Tells q e m₀ x m' y := by
  unfold settle at h
  dsimp only at h
  split_ifs at h <;> cases h <;> exact ⟨rfl, by simp, h0, nofun, nofun⟩
theorem round_tells (h : round q e m x = some (m', y)) : Tells q e m x m' y := by
  unfold round at h
  split at h
  · cases h
    exact ⟨rfl, by simp, rfl, fun _ _ a => by cases a; rfl, fun _ a => by cases a; rfl⟩
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · cases h
    exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · exact settle_tells h rfl
    · cases h
      exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · exact settle_tells h rfl
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h
    exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · unfold coin at h
    split_ifs at h <;> cases h <;> exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨rfl, by simp, rfl, nofun, nofun⟩
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨rfl, by simp, rfl, nofun, fun _ a => by cases a; rfl⟩
  · cases h
theorem context_env {e' : Env p τ} (h : e.s = e'.s) : context q e m = context q e' m := by
  simp only [context, echoCtx, countedCtx, runOf, h]
end Seed.Session
