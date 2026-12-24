import GyreHelped.Engine.Proof.Luck.EarlyCheck
import GyreHelped.Engine.Proof.Luck.EarlyShape
import GyreHelped.Engine.Proof.Check.Bind
import GyreHelped.Engine.Proof.PlanMap
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Key.Counts
/-! # A move of the tapes that hides a coin

For a view `W` after whose echo a coin opens, a `Shift` moves the random sharings that the opening shows by any polynomials, and
for the coin of the test of form moves the mask of batch 1's degree test too. `Cert` says what a helper's plan does under it: up
to `W` it sends the same values, after the echo it opens the moved sharings, and each dealing along `W` deals the moved places.
The shift is the same for all helpers, since their plans have one shape. -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Common Polynomial

variable {κ : ℕ} {S α β γ δ : Type}

/-- A move of the tapes, by take and place, from the moves `P` of the `m` sharings of take `k₀` from place `i`; take `k` moves below
place `B k` alone. -/
structure Shift where
  (k₀ i m : ℕ) (mv : (ℕ → Fq[X]) → ℕ → ℕ → Fq[X]) (B : ℕ → ℕ)
/-- The rules of a shift for the view `W`. -/
structure Shift.Ok (σ : Shift) (W : List (Input κ)) : Prop where
  own : ∀ P e, e < σ.m → σ.mv P σ.k₀ (σ.i + e) = P e
  small : ∀ P k x, σ.B k ≤ x → σ.mv P k x = 0
  bound : ∀ k, σ.B k ≤ 2 ^ 24
  first : σ.B 0 = 0
  few : ∀ k, 8 ≤ k → σ.B k = 0
  span : ∀ (N : Submodule Fq Fq[X]) P, (∀ e, P e ∈ N) → ∀ k x, σ.mv P k x ∈ N
  took : σ.k₀ < takesIn W
  many : 16 ≤ σ.m * κ
/-- The move at the point `x` of the takes made in the view `V`. -/
def cut (V : List (Input κ)) (Δ : ℕ → ℕ → Fq[X]) (x : Fq) : ℕ → ℕ → Fq :=
  fun k i => if k < takesIn V then (Δ k i).eval x else 0
/-- What the plan `Φ` of the helper at the point `x`, a function of its tapes by take, does under the shift. -/
structure Cert (σ : Shift) (W : List (Input κ)) (x : Fq) (Φ : (ℕ → ℕ → Fq) → Plan κ Fq α) : Prop where
  same : ∀ P τ V, V <+: W → Same ((Φ (τ + cut V (σ.mv P) x)).run V) ((Φ τ).run V)
  opens : ∀ τ, ∃ d k, (Φ τ).run (W ++ [.echoed]) = .list ((List.range σ.m).map fun e => (τ σ.k₀ (σ.i + e), d)) k
  deals : ∀ τ V r n k, V <+: W → (Φ τ).run V = .deal r n k → σ.B (dealsIn V) ≤ r

theorem not_passed {c : Plan κ S α} {V U : List (Input κ)} {e : Input κ} (h : c.run (V ++ e :: U) ≠ .stop) (a : α) :
    c.run V ≠ .pass a := fun e' => h (by rw [Plan.run_append, e', pass_run_cons])
theorem no_pass_before {c : Plan κ S α} {V : List (Input κ)} (h : c.run V ≠ .stop) (V₀ : List (Input κ)) (e : Input κ) (a : α)
    (hV : V₀ ++ [e] <+: V) : c.run V₀ ≠ .pass a := by
  obtain ⟨U, rfl⟩ := hV
  exact not_passed (e := e) (U := U) (by simpa using h) a
theorem ne_stop_prefix {c : Plan κ S α} {V U : List (Input κ)} (h : c.run (V ++ U) ≠ .stop) : c.run V ≠ .stop :=
  fun e => h (by rw [Plan.run_append, e, Plan.run_stop])
theorem agree_bind {c₂ : Plan κ S α} {c : Plan κ S β} (K₂ : α → Plan κ S γ) (K : β → Plan κ S δ) {V : List (Input κ)}
    (h : Agree c₂ c V) (hs : c.run V ≠ .stop) : Agree (c₂.bind K₂) (c.bind K) V := by
  induction V generalizing c₂ c with
  | nil => trivial
  | cons e V ih =>
    have hp : ∀ a, c ≠ .pass a := not_passed (V := []) hs
    have hp₂ : ∀ a, c₂ ≠ .pass a := fun a e => by
      have := h.1
      subst e
      cases c <;> first | exact this | exact hp _ rfl
    refine ⟨?_, ?_⟩
    · have := h.1
      cases c₂ <;> cases c <;> first | exact this | exact this.elim | exact (hp _ rfl).elim
    · rw [Plan.bind_after _ hp₂, Plan.bind_after _ hp]
      exact ih h.2 hs
theorem bind_pass (c : Plan κ S α) : c.bind .pass = c := by
  induction c <;> simp only [Plan.bind, *]
theorem dealsIn_append (V U : List (Input κ)) : dealsIn (V ++ U) = dealsIn V + dealsIn U := by simp [dealsIn]
theorem takesIn_append (V U : List (Input κ)) : takesIn (V ++ U) = takesIn V + takesIn U := by simp [takesIn]
/-- Along a view, the dealing after a given count of dealings stands at one place. -/
theorem deal_unique {c : Plan κ S α} {W V W₁ : List (Input κ)} (hs : c.run (W ++ [.echoed]) ≠ .stop) (hV : V <+: W) {r n k}
    (hd : c.run V = .deal r n k) (h₁ : W₁ ++ [.dealt] <+: W) (e : dealsIn V = dealsIn W₁) : V = W₁ := by
  have h₂ : V ++ [.dealt] <+: W := by
    obtain ⟨U, rfl⟩ := hV
    cases U with
    | nil => rw [List.append_nil, Plan.run_append, hd] at hs; cases inv_deal hs
    | cons i U =>
      rw [List.append_assoc, Plan.run_append, hd] at hs
      obtain rfl := inv_deal hs
      exact ⟨U, by simp⟩
  have one : ∀ {V W₁ : List (Input κ)}, V ++ [.dealt] <+: W₁ ++ [.dealt] → dealsIn V = dealsIn W₁ → V = W₁ := fun h e => by
    rcases prefix_snoc h with ⟨U, rfl⟩ | h
    · simp [dealsIn_append, dealsIn] at e
    · exact h.1
  rcases List.prefix_or_prefix_of_prefix h₂ h₁ with l | l
  exacts [one l e, (one l e.symm).symm]

/-- The move of `m` sharings of take `k₀` from place `i`, and of nothing else. -/
def coinShift (k₀ i m : ℕ) : Shift :=
  ⟨k₀, i, m, fun P k x => if k = k₀ ∧ i ≤ x ∧ x < i + m then P (x - i) else 0, fun k => if k = k₀ then i + m else 0⟩
theorem coinShares_le {κ : ℕ} (h : 1 ≤ κ) : coinShares κ ≤ 16 ∧ 16 ≤ coinShares κ * κ := by
  unfold coinShares
  refine ⟨Nat.div_le_of_le_mul (by omega), ?_⟩
  have := Nat.div_add_mod (16 + κ - 1) κ
  have := Nat.mod_lt (16 + κ - 1) h
  rw [mul_comm]; omega
theorem batchMask_le (h : 1 ≤ κ) (c : Circ κ S α) (W : List (Input κ)) : batchMask c W + 16 ≤ 2 ^ 24 := by
  have := lastAt_le_small κ 8 (coinShares κ) (pairsOf c (W.drop 2))
  have := (coinShares_le h).1
  unfold batchMask checkMask
  omega
theorem coinShift_ok {k₀ i m : ℕ} {W : List (Input κ)} (h0 : k₀ ≠ 0) (h8 : k₀ < 8) (hb : i + m ≤ 2 ^ 24) (ht : k₀ < takesIn W)
    (hm : 16 ≤ m * κ) : (coinShift k₀ i m).Ok W where
  own P e he := by simp only [coinShift] at he ⊢; simp [he]
  small P k x h := by
    simp only [coinShift] at h ⊢
    split_ifs at h ⊢ with h1 h2 <;> first | rfl | omega | exact absurd h1.1 h2
  bound k := by simp only [coinShift]; split_ifs <;> omega
  first := if_neg h0.symm
  few k hk := if_neg (by omega)
  span N P h k x := by simp only [coinShift]; split_ifs; exacts [h _, N.zero_mem]
  took := ht
  many := hm

/-- **A coin of a batch within a plan.** After `V₀` the plan is a batch on the takes `k₁` and `k₂`, and then `K`. -/
theorem cert_of_batch (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (n nC : ℕ) {k₁ k₂ i : ℕ} (hk : k₁ ≠ k₂)
    {Φ : (ℕ → ℕ → Fq) → Plan g.κ Fq β} {V₀ W : List (Input g.κ)} {c : (ℕ → ℕ → Fq) → Circ g.κ Fq α}
    {K : (ℕ → ℕ → Fq) → α → Plan g.κ Fq β} {ps : List Fq[X]}
    (hrun : ∀ τ, (Φ τ).run V₀ = (batch g pub n nC (τ k₁) (τ k₂) (c τ)).bind (K τ))
    (hpre : ∀ τ τ₂, (∀ k, k ≠ k₂ → τ₂ k = τ k) → Agree (Φ τ₂) (Φ τ) V₀ ∧ c τ₂ = c τ)
    (hcoin : ∀ τ, ∃ t k, (batch g pub n nC (τ k₁) (τ k₂) (c τ)).run (W ++ [.echoed, .listed ps]) = .coin t k)
    (hi : ∀ τ, batchCoin (c τ) W = i) (hd : dealsIn V₀ + 1 = k₂) (x : Fq) :
    Cert (coinShift k₂ i (coinShares g.κ)) (V₀ ++ W) x Φ := by
  have ns (τ) : (batch g pub n nC (τ k₁) (τ k₂) (c τ)).run (W ++ [.echoed]) ≠ .stop := by
    obtain ⟨t, k, h⟩ := hcoin τ
    exact ne_stop_prefix (U := [.listed ps]) (by rw [List.append_assoc]; exact ne_of_eq_of_ne h (by simp))
  have opens (τ) : ∃ k, (Φ τ).run (V₀ ++ W ++ [.echoed]) = .list (coinList g (τ k₂) i) k := by
    obtain ⟨t, k, h⟩ := hcoin τ
    obtain ⟨-, k', e⟩ := (batch_coin g pub n nC h).2.2.2 (τ k₂) fun _ _ => rfl
    rw [List.append_assoc, Plan.run_append, hrun, Plan.run_bind _ _ _ (no_pass_before (ns τ)), e, hi]
    exact ⟨_, rfl⟩
  refine ⟨fun P τ V hV => ?_, fun τ => ⟨g.D₀, opens τ⟩, fun τ V r m k hV hk' => ?_⟩
  · set τ₂ := τ + cut V ((coinShift k₂ i (coinShares g.κ)).mv P) x with hτ₂
    have h1 (k : ℕ) (hk : k ≠ k₂) : τ₂ k = τ k := funext fun y => by simp [hτ₂, cut, coinShift, hk]
    have h2 (y : ℕ) (hy : y < i) : τ₂ k₂ y = τ k₂ y := by simp [hτ₂, cut, coinShift, hy.not_ge]
    obtain ⟨t, k, h⟩ := hcoin τ
    refine Agree.same (e := .echoed) ?_ hV
    rw [List.append_assoc, agree_append, hrun, hrun, (hpre τ τ₂ h1).2, h1 k₁ hk]
    exact ⟨(hpre τ τ₂ h1).1, agree_bind _ _ ((batch_coin g pub n nC h).2.2.2 (τ₂ k₂) (hi τ ▸ h2)).1 (ns τ)⟩
  · simp only [coinShift]
    split_ifs with hV'
    swap
    · exact Nat.zero_le _
    obtain ⟨t, k', h⟩ := hcoin τ
    obtain ⟨h1, -, ⟨W₁, hW₁, hd₁, r', m', c', e, hr⟩, -⟩ := batch_coin g pub n nC h
    obtain ⟨k'', ho⟩ := opens τ
    obtain rfl := deal_unique (W₁ := V₀ ++ W₁) (ne_of_eq_of_ne ho (by simp)) hV hk'
      (by rw [List.append_assoc]; exact (List.prefix_append_right_inj _).2 hW₁) (by rw [dealsIn_append]; omega)
    rw [Plan.run_append, hrun, Plan.run_bind _ _ _ (no_pass_before (ne_of_eq_of_ne e (by simp))), e] at hk'
    obtain ⟨rfl, -⟩ := Plan.deal.inj hk'
    rw [← hi τ]
    omega

/-! ## One shape for all helpers -/

section Shape
variable [AddCommGroup S] [Module Fq S]
/-- The map that forgets held values. -/
abbrev forget (S : Type) [AddCommGroup S] [Module Fq S] : S →ₗ[Fq] PUnit := 0
theorem batch_shape (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) (f : α → β) :
    (batch g pub n nC τ τ' c).map (forget S) f = batch g 0 n nC 0 0 (c.map (forget S) f) := by
  rw [Check.natural g pub (forget S) f n nC τ τ' c, LinearMap.zero_comp, Subsingleton.elim (forget S ∘ τ) 0,
    Subsingleton.elim (forget S ∘ τ') 0]
theorem coin_of_shape {c : Plan κ S α} {c₀ : Plan κ PUnit β} {f : α → β} (h : c.map (forget S) f = c₀) {V : List (Input κ)} :
    (∃ t k, c.run V = .coin t k) ↔ ∃ t k, c₀.run V = .coin t k := by
  rw [← h, Plan.run_map]
  exact ⟨fun ⟨t, k, e⟩ => ⟨t, _, by rw [e]; rfl⟩, fun ⟨t, k, e⟩ => let ⟨k₀, e₀, _⟩ := Plan.map_eq_coin e; ⟨t, k₀, e₀⟩⟩
theorem prepareBy_unit (pub : (Fin κ → Fq) →ₗ[Fq] PUnit) (step : Fin 3 → Fq → Fq → Fq → Fq) (A A' : Mat) (τ : ℕ → PUnit) :
    Circuit.prepareBy pub step A τ = Circuit.prepareBy pub step A' τ := by
  have e : (Gyre.Circuit.matAct A : Vec 5 PUnit → Vec 6 PUnit) = Gyre.Circuit.matAct A' := rfl
  unfold Circuit.prepareBy
  rw [e]
theorem groups_shape (B : ℕ) (pub : (Fin κ → Fq) →ₗ[Fq] S) (A : Mat) (τ : ℕ → S) :
    (Circuit.groups pub B A τ).map (forget S) (fun o b => (o b).map (forget S)) =
      Circuit.groups (0 : (Fin κ → Fq) →ₗ[Fq] PUnit) B 0 0 := by
  rw [Circuit.natural κ B pub (forget S) A τ, LinearMap.zero_comp, Subsingleton.elim (forget S ∘ τ) 0]
  unfold Circuit.groups
  refine congrArg (Circ.all B) (funext fun b => ?_)
  exact prepareBy_unit _ _ A 0 _
end Shape

/-- A shift for each coin of batches whose circuits have one shape. -/
theorem family_cert (g : Geometry) (hκ : 1 ≤ g.κ) (n nC : ℕ) {ι : Type} (pub : ι → (Fin g.κ → Fq) →ₗ[Fq] Fq)
    (c : ι → (ℕ → Fq) → Circ g.κ Fq α) {c₀ : Circ g.κ PUnit β} {f : α → β} (hc : ∀ j τ, (c j τ).map (forget Fq) f = c₀)
    {W : List (Input g.κ)} {ps : List Fq[X]} {j₀ : ι} {τ₀ : ℕ → ℕ → Fq}
    (h : ∃ t k, (batch g (pub j₀) n nC (τ₀ 0) (τ₀ 1) (c j₀ (τ₀ 0))).run (W ++ [.echoed, .listed ps]) = .coin t k) :
    ∃ σ : Shift, σ.Ok W ∧ ∀ j x, Cert σ W x fun τ => batch g (pub j) n nC (τ 0) (τ 1) (c j (τ 0)) := by
  have sh (j) (τ : ℕ → ℕ → Fq) := (batch_shape g (pub j) n nC (τ 0) (τ 1) _ f).trans (congrArg _ (hc j (τ 0)))
  have hi (j τ) : batchCoin (c j τ) W = batchCoin c₀ W := by rw [← hc j τ, batchCoin, batchCoin, pairsOf_map]
  have hcoin (j τ) := (coin_of_shape (sh j τ)).2 ((coin_of_shape (sh j₀ τ₀)).1 h)
  obtain ⟨t', k, h⟩ := h
  obtain ⟨h1, h2, -⟩ := batch_coin g _ n nC h
  have := batchMask_le hκ (c j₀ (τ₀ 0)) W
  refine ⟨coinShift 1 (batchCoin c₀ W) (coinShares g.κ),
    coinShift_ok one_ne_zero (by omega) (by rw [← hi j₀ (τ₀ 0)]; omega) (by omega) (coinShares_le hκ).2, fun j x => ?_⟩
  exact cert_of_batch g (pub j) n nC (k₁ := 0) (V₀ := []) (c := fun τ => c j (τ 0)) (K := fun _ => .pass)
    zero_ne_one (fun τ => (bind_pass _).symm) (fun τ τ₂ h => ⟨trivial, by rw [h 0 zero_ne_one]⟩) (hcoin j)
    (fun τ => hi j _) rfl x

/-- The plan of a signing batch as a function of the tapes by take. -/
def signOf (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (t : ℕ) (A : Mat) (τ : ℕ → ℕ → Fq) :
    Plan g.κ Fq (Fin t → Circuit.Out g.κ Fq) :=
  batch g pub (t * Circuit.size g.κ) (t * Circuit.shows g.κ) (τ 0) (τ 1) (Circuit.groups pub t A (τ 0))
/-- **A shift for each coin of a signing batch**, the same for all helpers. -/
theorem sign_cert (g : Geometry) (hκ : 1 ≤ g.κ) (t : ℕ) {W : List (Input g.κ)} {ps : List Fq[X]} {pub₀ A₀ τ₀}
    (h : ∃ t' k, (signOf g pub₀ t A₀ τ₀).run (W ++ [.echoed, .listed ps]) = .coin t' k) :
    ∃ σ : Shift, σ.Ok W ∧ ∀ pub A x, Cert σ W x (signOf g pub t A) := by
  obtain ⟨σ, h1, h2⟩ := family_cert g hκ (t * Circuit.size g.κ) (t * Circuit.shows g.κ)
    (ι := ((Fin g.κ → Fq) →ₗ[Fq] Fq) × Mat) Prod.fst (fun j τ => Circuit.groups j.1 t j.2 τ)
    (fun j τ => groups_shape t j.1 j.2 τ) (j₀ := (pub₀, A₀)) (τ₀ := τ₀) h
  exact ⟨σ, h1, fun pub A x => h2 (pub, A) x⟩
end GyreHelped.Engine.Luck.Hide
