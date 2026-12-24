import LowerBounds.Aggregate.Sets.Witness
/-! # Two sets, one honest call each: the count is met with equality

Two sets share one key, which fixes the value `w` that the verifier's check asks for, and the signed string names the set.
The corrupt side computes both digests. The honest party makes one challenge call for each set, at the point
`(μ(s, m), w)`, and so signs both. The corrupt side then verifies both outputs. The premises of `Late` hold with the forger's
error `1/|D| + 1/|C|`, and for every choice of coins two sets are completed while the honest side makes exactly two calls.
So the second claim of `Late`, that no more sets are completed than the honest side makes calls, cannot be improved.

In the control the corrupt side signs the second set alone. The forger then wins whenever its message is new, and two sets
are completed beside one honest call. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets.Pair
open Classical Function Finset
variable (M D W C : Type) [Fintype W] [Nonempty W]

/-- The honest party signs the first set, and the second set too if `b` holds; otherwise the corrupt side signs it. Then
the corrupt side verifies both outputs. -/
def pair (b : Bool) : Combining Bool M D W C where
  Ω := W
  St := W
  Out := ((W × C) × (W × C)) × M
  Sig := W × C
  before w := .ret w
  session w m :=
    .digest false (false, m) fun d0 => .hash true (d0, w) fun c0 =>
    .digest false (true, m) fun d1 => .hash b (d1, w) fun c1 =>
    .digest false (false, m) fun d0' => .hash false (d0', w) fun _ =>
    .digest false (true, m) fun d1' => .hash false (d1', w) fun _ =>
    .ret (((w, c0), (w, c1)), m)
  output o s := some (if s then o.1.2 else o.1.1)
  joined o := [o.2]
  reads w _ σ := if σ.1 = w then some σ else none

variable {M} {F : Type} (m : M) (pick : F → M) [Fintype M] [Fintype D] [Fintype C] [Fintype F] [Nonempty D] [Nonempty C]
  [Nonempty F]

omit [Fintype M] [Fintype D] [Fintype C] [Fintype F] [Nonempty D] [Nonempty C] [Nonempty F] in
/-- Both sets are completed, at the secret value. -/
theorem completed (b : Bool) (z : Coins (pair M D W C b).Ω (Bool × M) D W C Unit F) (s : Bool) :
    (pair M D W C b).Completed (fun _ => m) z s z.ω := by
  cases s <;> simp [Combining.Completed, Combining.Lands, pair, Combining.run, Combining.st, Run.eval]

omit [Fintype M] [Fintype D] [Fintype C] [Fintype F] [Nonempty D] [Nonempty C] [Nonempty F] in
/-- The honest side makes two calls if it signs both sets, and one otherwise. -/
theorem honest_calls (b : Bool) (z : Coins (pair M D W C b).Ω (Bool × M) D W C Unit F) :
    (((pair M D W C b).run (fun _ => m) z).calls z.H z.μ).countP (·.1) = if b then 2 else 1 := by
  cases b <;> simp [pair, Combining.run, Combining.st, Run.calls, Run.eval]

omit [Fintype M] [Fintype D] [Fintype C] [Fintype F] [Nonempty D] [Nonempty C] [Nonempty F] in
theorem card_completed (b : Bool) (z : Coins (pair M D W C b).Ω (Bool × M) D W C Unit F) :
    #{s | ∃ w, (pair M D W C b).Completed (fun _ => m) z s w} = 2 := by
  rw [Finset.filter_true_of_mem fun s _ => ⟨z.ω, completed D W C m b z s⟩]
  rfl

omit [Nonempty D] [Nonempty C] [Nonempty F] in
theorem premises (b : Bool) {q : ℕ} (hq : (if b then 2 else 3) ≤ q) {ε : ℝ}
    (h : ∀ t < q, (Pr fun z : Coins (pair M D W C b).Ω (Bool × M) D W C Unit F =>
      (pair M D W C b).Forges (fun _ => m) pick z t) ≤ ε) :
    (pair M D W C b).Premises (fun _ : Unit => m) pick 0 8 q 1 ε where
  before _ := trivial
  session _ _ := by simp [pair, Run.Within]
  corrupt _ _ _ _ := le_trans (by cases b <;> simp [pair, Run.calls]) hq
  joined _ := le_rfl
  verified z s w := by
    rintro ⟨σ, -, h2⟩
    have hw : w = z.ω := by
      simp [pair, Combining.st, Run.eval] at h2
      exact (congrArg Prod.fst (Option.some.inj h2.2)).symm.trans h2.1
    subst hw
    cases s <;> cases b <;> simp [pair, Combining.st, Combining.run, Run.eval, Run.calls]
  unforged := h

/-- The forger wins only if the honest answer at a set's point under `m` equals the oracle's answer under the forger's
message. -/
def Collide (s : Bool) (z : Coins W (Bool × M) D W C Unit F) : Prop :=
  pick z.f ≠ m ∧ z.H (z.μ (s, m), z.ω) = z.H (z.μ (s, pick z.f), z.ω)

theorem Pr_collide (s : Bool) : (Pr (Collide D W C m pick s)) ≤ 1 / Fintype.card D + 1 / Fintype.card C := by
  let lμ : Lens (Coins W (Bool × M) D W C Unit F) D :=
    ⟨fun z => z.μ (s, pick z.f), fun z d => { z with μ := update z.μ (s, pick z.f) d }, by simp, by simp, by simp⟩
  let lH : Lens (Coins W (Bool × M) D W C Unit F) C := ⟨fun z => z.H (z.μ (s, pick z.f), z.ω),
    fun z c => { z with H := update z.H (z.μ (s, pick z.f), z.ω) c }, by simp, by simp, by simp⟩
  have h1 : (Pr fun z : Coins W (Bool × M) D W C Unit F => pick z.f ≠ m ∧ z.μ (s, m) = z.μ (s, pick z.f)) ≤
      1 / Fintype.card D := lμ.Pr_le fun z => Pr_le_inv fun a b ha hb => by
    simp only [lμ, update_self] at ha hb
    rw [update_of_ne (by simpa using ha.1.symm)] at ha hb
    rw [← ha.2, ← hb.2]
  have h2 : (Pr fun z : Coins W (Bool × M) D W C Unit F => z.μ (s, m) ≠ z.μ (s, pick z.f) ∧
      z.H (z.μ (s, m), z.ω) = z.H (z.μ (s, pick z.f), z.ω)) ≤ 1 / Fintype.card C :=
    lH.Pr_le fun z => Pr_le_inv fun a b ha hb => by
      simp only [lH, update_self] at ha hb
      rw [update_of_ne (by simpa using ha.1)] at ha hb
      rw [← ha.2, ← hb.2]
  refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add h1 h2))
  by_cases c : z.μ (s, m) = z.μ (s, pick z.f)
  · exact .inl ⟨hz.1, c⟩
  · exact .inr ⟨c, hz.2⟩

omit [Fintype M] [Fintype D] [Fintype C] [Fintype F] [Nonempty D] [Nonempty C] [Nonempty F] in
/-- The forger's guess `t` redirects the corrupt side's check of set `t`, and wins only by a collision there. -/
theorem forges_collide (t : ℕ) (z : Coins (pair M D W C true).Ω (Bool × M) D W C Unit F)
    (h : (pair M D W C true).Forges (fun _ => m) pick z t) : Collide D W C m pick (decide (t = 1)) z := by
  obtain ⟨s, w, e1, ⟨σ, e2, e3⟩, e4⟩ := h
  match t with
  | 0 =>
    simp [pair, Combining.run, Combining.st, Run.eval, redirect, Run.pinned] at e1 e2 e3 e4
    obtain ⟨rfl, rfl⟩ := e1
    exact ⟨e4, congrArg Prod.snd (Option.some.inj (e2.trans e3.2))⟩
  | 1 =>
    simp [pair, Combining.run, Combining.st, Run.eval, redirect, Run.pinned] at e1 e2 e3 e4
    obtain ⟨rfl, rfl⟩ := e1
    exact ⟨e4, congrArg Prod.snd (Option.some.inj (e2.trans e3.2))⟩
  | t + 2 => simp [pair, Combining.run, redirect] at e1

/-- **Witness.** With the honest party signing both sets, the premises of `Late` hold with two corrupt challenge calls and
the error `1/|D| + 1/|C|`. For every choice of coins both sets are completed and the honest side makes exactly two calls. -/
theorem two_sets : (pair M D W C true).Premises (fun _ : Unit => m) pick 0 8 2 1
      (1 / Fintype.card D + 1 / Fintype.card C) ∧
    ∀ z : Coins (pair M D W C true).Ω (Bool × M) D W C Unit F,
      (((pair M D W C true).run (fun _ => m) z).calls z.H z.μ).countP (·.1) = 2 ∧
      #{s | ∃ w, (pair M D W C true).Completed (fun _ => m) z s w} = 2 :=
  ⟨premises D W C m pick true le_rfl fun t _ =>
    (Pr_mono fun z hz => forges_collide D W C m pick t z hz).trans (Pr_collide D W C m pick _),
   fun z => ⟨honest_calls D W C m true z, card_completed D W C m true z⟩⟩

set_option exponentiation.threshold 600 in
/-- At 32 random bytes in the forger's message, digests of 64 bytes and answers of 48 bytes, the error of `Late` for this
scheme is below `2^-252`. -/
theorem error_small : error 0 8 2 1 1 (2 ^ 256) (2 ^ 512) (1 / 2 ^ 512 + 1 / 2 ^ 384) ≤ 1 / 2 ^ 252 := by
  norm_num [error]

omit [Nonempty D] [Nonempty C] [Nonempty F] in
/-- **Control.** If the corrupt side signs the second set alone, only unforgeability fails: the forger with guess `0` wins
whenever its message is new. More sets are then completed than the honest side makes calls. -/
theorem control : (pair M D W C false).Premises (fun _ : Unit => m) pick 0 8 3 1 1 ∧
    (∀ z : Coins (pair M D W C false).Ω (Bool × M) D W C Unit F,
      pick z.f ≠ m → (pair M D W C false).Forges (fun _ => m) pick z 0) ∧
    ∀ z : Coins (pair M D W C false).Ω (Bool × M) D W C Unit F,
      (((pair M D W C false).run (fun _ => m) z).calls z.H z.μ).countP (·.1) <
        #{s | ∃ w, (pair M D W C false).Completed (fun _ => m) z s w} :=
  ⟨premises D W C m pick false le_rfl fun _ _ => Pr_le_one _,
    fun z h => ⟨true, z.ω, by simp [pair, Combining.run, Combining.st, Run.eval, redirect],
      ⟨(z.ω, z.H (z.μ (true, pick z.f), z.ω)),
        by simp [pair, Combining.run, Combining.st, Run.eval, redirect, Run.pinned],
        by simp [pair, Combining.st, Run.eval]⟩,
      by simpa [pair, Combining.run, Combining.st, Run.eval, redirect, Run.pinned] using h⟩,
    fun z => by rw [honest_calls, card_completed]; decide⟩
end LowerBounds.Aggregate.Sets.Pair
