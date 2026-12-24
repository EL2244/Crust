import GyreHelped.Engine.Proof.OneKey
import GyreHelped.Engine.Proof.KeyTrue
import GyreHelped.Engine.Proof.Key.Counts
import GyreHelped.Engine.Proof.Circuit.Basic
/-! # The kept products are true, but for luck

Key generation on the polynomials through the honest helpers' points (of the dealings and of the four tapes) is each honest
helper's key generation, read at its point, once the helper holds all five takes. A helper that stands at its last echo has passed
batch 2, whose last echo every honest helper made on the same view, so every honest helper keeps what key generation on the
polynomials ends with, read at its point. The shares of the keys fit degree `h` when the dealings are well formed, and those of
`s₁` fit since batch 1 is true. Batch 2 is then true but for luck, as a signing batch is: its masks fit degree `h`, so the products
do, and their lanes are those of batch 2 in the clear, which are the signing layer's `σᵢ` (`Key.Products`). -/
noncomputable section
namespace GyreHelped.Engine.Sigma
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## Batches on held values -/

section Values
variable {S S' α α' β : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']

/-- The value with which a batch passes depends on its circuit alone: two circuits that agree once their held values are
forgotten give batches that pass on the same views with the same values. -/
theorem pass_of_forget (hK : Check.Natural) (g : Geometry) (n nC : ℕ) {pub : (Fin g.κ → Fq) →ₗ[Fq] S}
    {pub' : (Fin g.κ → Fq) →ₗ[Fq] S'} {τ τ' : ℕ → S} (τ₁ τ₁' : ℕ → S') {c : Circ g.κ S α} {c' : Circ g.κ S' α'} {u : α → β}
    {u' : α' → β} (e : c.map (0 : S →ₗ[Fq] PUnit) u = c'.map (0 : S' →ₗ[Fq] PUnit) u') {V : List (Input g.κ)} {a : α}
    (h : (batch g pub n nC τ τ' c).run V = .pass a) : ∃ a', u a = u' a' := by
  have e1 := hK g pub (0 : S →ₗ[Fq] PUnit) u n nC τ τ' c
  have e2 := hK g pub' (0 : S' →ₗ[Fq] PUnit) u' n nC τ₁ τ₁' c'
  have e3 : (batch g pub n nC τ τ' c).map (0 : S →ₗ[Fq] PUnit) u = (batch g pub' n nC τ₁ τ₁' c').map (0 : S' →ₗ[Fq] PUnit) u' := by
    rw [e1, e2, e]
    congr 1
  have e4 := congrArg (fun c => Plan.run c V) e3
  simp only [Plan.run_map, h] at e4
  obtain ⟨a', -, ha⟩ := Plan.map_eq_pass e4.symm
  exact ⟨a', ha⟩

variable {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ)

/-- Batch 2 of key generation on the shares `K` of the keys, the points `s₁` of the secret and the tapes `τ` and `τ'`. -/
abbrev batch2 (pub : (Fin 1 → Fq) →ₗ[Fq] S) (K : Fin N → Fin L.ℓ → Fin sl.d → S) (A : Mat) (s₁ : Vec 5 S) (τ τ' : ℕ → S) :
    Plan 1 S (Fin N → Fin 256 → Fin sl.d → S) :=
  batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' (Key.products pub sl N K (sl.baseAt A s₁) τ)

/-- A linear map sends batch 2 to batch 2 on the mapped values. -/
theorem batch2_map (hK : Check.Natural) (hN : Key.Natural) (f : S →ₗ[Fq] S') (pub : (Fin 1 → Fq) →ₗ[Fq] S)
    (K : Fin N → Fin L.ℓ → Fin sl.d → S) (A : Mat) (s₁ : Vec 5 S) (τ τ' : ℕ → S) :
    (batch2 sl N M h pub K A s₁ τ τ').map f (fun x i p c => f (x i p c)) =
      batch2 sl N M h (f ∘ₗ pub) (fun i a c => f (K i a c)) A (fun i => f (s₁ i)) (f ∘ τ) (f ∘ τ') := by
  unfold batch2
  rw [hK (Key.geo M h) pub f, Key.baseAt_map, hN.2.1 f pub L sl N K _ τ]

/-- On polynomials of degree below `k`, each list of batch 2 opens polynomials of degree below `k`. -/
theorem batch2_list_low (hK : Check.Natural) (hN : Key.Natural) {k : ℕ} (hk : 0 < k) {K : Fin N → Fin L.ℓ → Fin sl.d → Fq[X]}
    (A : Mat) {s₁ : Vec 5 Fq[X]} {τ τ' : ℕ → Fq[X]} (hKd : ∀ i a c, (K i a c).natDegree < k) (hs : ∀ i, (s₁ i).natDegree < k)
    (h0 : ∀ i, (τ i).natDegree < k) (h1 : ∀ i, (τ' i).natDegree < k) {V : List (Input 1)} {v : List (Fq[X] × ℕ)}
    {c : List Fq[X] → Plan 1 Fq[X] (Fin N → Fin 256 → Fin sl.d → Fq[X])}
    (hv : (batch2 sl N M h (lanePoly 1) K A s₁ τ τ').run V = .list v c) : ∀ e ∈ v, e.1.natDegree < k := by
  have e1 := batch2_map sl N M h hK hN (highCoeffs k) (lanePoly 1) K A s₁ τ τ'
  have z0 : highCoeffs k ∘ₗ lanePoly 1 = 0 :=
    LinearMap.ext fun w => highCoeffs_eq_zero_of (lt_of_le_of_lt (lanePoly_natDegree_le w) (by omega))
  have z1 : highCoeffs k ∘ τ = 0 := funext fun i => highCoeffs_eq_zero_of (h0 i)
  have z2 : highCoeffs k ∘ τ' = 0 := funext fun i => highCoeffs_eq_zero_of (h1 i)
  have z3 : (fun i a c => highCoeffs k (K i a c)) = 0 := by funext i a c; exact highCoeffs_eq_zero_of (hKd i a c)
  have z4 : (fun i => highCoeffs k (s₁ i)) = 0 := by funext i; exact highCoeffs_eq_zero_of (hs i)
  rw [z0, z1, z2, z3, z4] at e1
  have e2 := batch2_map sl N M h hK hN (0 : PUnit →ₗ[Fq] (ℕ → Fq)) 0 0 A 0 0 0
  have e3 := congrArg (fun c => Plan.run c V) (e1.trans e2.symm)
  simp only [Plan.run_map, hv] at e3
  obtain ⟨v₀, k₀, -, hv₀, -⟩ := Plan.map_eq_list e3.symm
  intro e he
  have hm : (Prod.map (highCoeffs k) id e) ∈ v₀.map (Prod.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)) id) := by
    rw [← hv₀]
    exact List.mem_map_of_mem he
  obtain ⟨u, -, hu⟩ := List.mem_map.1 hm
  have := congrArg Prod.fst hu
  simp only [Prod.map_fst, LinearMap.zero_apply] at this
  exact natDegree_lt_of_highCoeffs hk this.symm

/-- A tape cut off at `n`. -/
def cut (n : ℕ) (τ : ℕ → S) : ℕ → S := fun i => if i < n then τ i else 0

theorem high_cut {k n : ℕ} {τ : ℕ → Fq[X]} (h : ∀ i < n, (τ i).natDegree ≤ k) : highCoeffs (k + 1) ∘ cut n τ = 0 := by
  funext i
  simp only [comp_apply, cut]
  split_ifs with hi
  · exact highCoeffs_eq_zero_of (Nat.lt_succ_of_le (h i hi))
  · exact map_zero _

theorem high_lanePoly (k : ℕ) : highCoeffs (k + 1) ∘ₗ lanePoly 1 = 0 :=
  LinearMap.ext fun w => highCoeffs_eq_zero_of (lt_of_le_of_lt (lanePoly_natDegree_le w) (by omega))

/-- Batch 1 on polynomials whose random sharings have degree at most `k` gives `s₁` of degree at most `k`. -/
theorem batch1_pass_low (hK : Check.Natural) (hN : Key.Natural) {k : ℕ} {τ τ' : ℕ → Fq[X]}
    (h0 : ∀ i < Key.tapeLen, (τ i).natDegree ≤ k) {V : List (Input 1)} {o : Key.Out1 Fq[X]}
    (hv : (batch (Key.geo M h) (lanePoly 1) Key.tapeLen Key.showLen τ τ' (Key.circuit (lanePoly 1) τ)).run V = .pass (some o))
    (i : Fin (5 * 256)) : (o.s1 i).natDegree ≤ k := by
  have e1 : (Key.circuit (lanePoly 1) τ).map (highCoeffs (k + 1)) (Option.map (Key.Out1.map (highCoeffs (k + 1)))) =
      (Key.circuit (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) 0).map (0 : PUnit →ₗ[Fq] (ℕ → Fq))
        (Option.map (Key.Out1.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)))) := by
    rw [Key.circuit_reads (lanePoly 1) τ (cut Key.tapeLen τ) fun i hi => by simp [cut, hi], ← hN.1, ← hN.1, high_lanePoly,
      high_cut h0]
    rfl
  have e2 := congrArg (Circ.map (0 : (ℕ → Fq) →ₗ[Fq] PUnit) id) e1
  rw [Circ.map_map, Circ.map_map] at e2
  obtain ⟨a', ha⟩ := pass_of_forget hK (Key.geo M h) Key.tapeLen Key.showLen (pub' := (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit)) 0 0 e2 hv
  cases a' with
  | none => cases ha
  | some a' =>
    have := congrFun (congrArg Key.Out1.s1 (Option.some.inj ha)) i
    exact Nat.le_of_lt_succ (natDegree_lt_of_highCoeffs (Nat.succ_pos k) this)

/-- Batch 2 on polynomials of degree at most `k` (its masks among them) keeps products of degree at most `k`. -/
theorem batch2_pass_low (hK : Check.Natural) (hN : Key.Natural) {k : ℕ} {K : Fin N → Fin L.ℓ → Fin sl.d → Fq[X]} (A : Mat)
    {s₁ : Vec 5 Fq[X]} {τ τ' : ℕ → Fq[X]} (hKd : ∀ i a c, (K i a c).natDegree ≤ k) (hs : ∀ i, (s₁ i).natDegree ≤ k)
    (h0 : ∀ i < N * 256 * sl.d, (τ i).natDegree ≤ k) {V : List (Input 1)} {x : Fin N → Fin 256 → Fin sl.d → Fq[X]}
    (hv : (batch2 sl N M h (lanePoly 1) K A s₁ τ τ').run V = .pass x) (i : Fin N) (q : Fin 256) (c : Fin sl.d) :
    (x i q c).natDegree ≤ k := by
  have z3 : (fun i a c => highCoeffs (k + 1) (K i a c)) = 0 := by
    funext i a c; exact highCoeffs_eq_zero_of (Nat.lt_succ_of_le (hKd i a c))
  have z4 : (fun i => highCoeffs (k + 1) (s₁ i)) = 0 := by funext i; exact highCoeffs_eq_zero_of (Nat.lt_succ_of_le (hs i))
  have e1 : (Key.products (lanePoly 1) sl N K (sl.baseAt A s₁) τ).map (highCoeffs (k + 1))
        (fun x i p c => highCoeffs (k + 1) (x i p c)) =
      (Key.products (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) sl N 0 (sl.baseAt A 0) 0).map (0 : PUnit →ₗ[Fq] (ℕ → Fq))
        (fun x i p c => (0 : PUnit →ₗ[Fq] (ℕ → Fq)) (x i p c)) := by
    rw [Key.products_reads (lanePoly 1) sl N K _ τ (cut (N * 256 * sl.d) τ) fun i hi => by simp [cut, hi], ← hN.2.1, ← hN.2.1,
      ← Key.baseAt_map, ← Key.baseAt_map, high_lanePoly, high_cut h0, z3, z4]
    rfl
  have e2 := congrArg (Circ.map (0 : (ℕ → Fq) →ₗ[Fq] PUnit) id) e1
  rw [Circ.map_map, Circ.map_map] at e2
  obtain ⟨a', ha⟩ := pass_of_forget hK (Key.geo M h) _ _ (pub' := (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit)) 0 0 e2 hv
  have := congrFun (congrFun (congrFun ha i) q) c
  exact Nat.le_of_lt_succ (natDegree_lt_of_highCoeffs (Nat.succ_pos k) this)
end Values

/-! ## A key generation that ends -/

section Ends
open OneKey
variable {S : Type} [AddCommGroup S] [Module Fq S] {L : Layer.LockField} {sl : Key.Slots L} {N M h : ℕ} {levels : List ℕ}
  {E : Rho → Mat} {pub : (Fin 1 → Fq) →ₗ[Fq] S} {F : Key.Forms S N M L.ℓ sl.d} {τ₁ τ₁' τ₂ τ₂' : ℕ → S}

/-- What a helper keeps, from batch 1's outputs `o`, the opened lists of `ρ` and `t` and the products `x`. -/
abbrev keep (F : Key.Forms S N M L.ℓ sl.d) (o : Key.Out1 S) (pr pt : List Fq[X]) (x : Fin N → Fin 256 → Fin sl.d → S) :
    Key.Held S N L.ℓ sl.d :=
  ⟨o.s1, Key.sigmaOf sl N x, F.keyAt, Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩

/-- Past the test of form and the two sealed lists, the rest of key generation is batch 2 and the last echo. -/
theorem rest_six {o : Key.Out1 S} {c f pr pt : List Fq[X]} {δ : Ext Fq} {X : Plan 1 S (Key.Held S N L.ℓ sl.d)}
    (hr : (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run
      [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt] = X) (hX : X ≠ .stop) :
    X = (batch2 sl N M h pub F.key (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 τ₂ τ₂').bind fun x => .echo (.pass (keep F o pr pt x)) := by
  unfold Key.rest Key.formPlan at hr
  rcases list_run hr hX with ⟨e, -⟩ | ⟨_, _, e, h1⟩ <;> cases e
  rcases coin_run h1 hX with ⟨e, -⟩ | ⟨_, _, e, h2⟩ <;> cases e
  rcases echo_run h2 hX with ⟨e, -⟩ | ⟨_, e, h3⟩ <;> cases e
  rcases list_run h3 hX with ⟨e, -⟩ | ⟨_, _, e, h4⟩ <;> cases e
  split_ifs at h4
  swap
  · exact absurd (h4.symm.trans (Shape.run_stop _)) hX
  rcases sealed_run h4 hX with ⟨e, -⟩ | ⟨_, _, e, h5⟩ <;> cases e
  split_ifs at h5
  swap
  · exact absurd (h5.symm.trans (Shape.run_stop _)) hX
  rcases sealed_run h5 hX with ⟨e, -⟩ | ⟨_, _, e, h6⟩ <;> cases e
  exact h6.symm

omit [AddCommGroup S] [Module Fq S] in
theorem final_ne_stop {κ : ℕ} {α : Type} {o : α} {X : Plan κ S α} (h : Final o X) : X ≠ .stop := by
  rcases h with e | e <;> rw [e] <;> simp

omit [AddCommGroup S] [Module Fq S] in
/-- A plan at the echo before its last echo ends with one value. -/
theorem final_echo_echo {κ : ℕ} {α : Type} {o o' : α} {U : List (Input κ)}
    (h : Final o' ((Plan.echo (.echo (.pass o)) : Plan κ S α).run U)) : o' = o := by
  have hX := final_ne_stop h
  rcases echo_run rfl hX with ⟨-, e⟩ | ⟨U₁, -, e₁⟩
  · rw [e] at h; rcases h with e' | e' <;> cases e'
  rw [← e₁] at h hX
  rcases echo_run rfl hX with ⟨-, e⟩ | ⟨U₂, -, e₂⟩
  · rw [e] at h
    rcases h with e' | e'
    · exact (Plan.pass.inj (Plan.echo.inj e')).symm
    · cases e'
  rw [← e₂] at h hX
  rw [(pass_run rfl hX).2] at h
  rcases h with e' | e'
  · cases e'
  · exact (Plan.pass.inj e').symm

omit [AddCommGroup S] [Module Fq S] in
/-- A plan at its last echo or past it never comes to the echo before a last echo. -/
theorem final_run_ne {κ : ℕ} {α : Type} {o o' : α} {X : Plan κ S α} (h : Final o X) (U : List (Input κ)) :
    X.run U ≠ .echo (.echo (.pass o')) := by
  intro e
  rcases h with rfl | rfl
  · rcases echo_run e (by simp) with ⟨-, e'⟩ | ⟨U₁, -, e'⟩
    · cases e'
    · cases (pass_run e' (by simp)).2
  · cases (pass_run e (by simp)).2

/-- **A key generation that stands at its last echo or has passed** dealt and took the forms, passed batch 1, opened the lists of
the test of form, `ρ` and `t`, and passed batch 2, and it keeps what these give. -/
theorem plan_final {V : List (Input 1)} {o' : Key.Held S N L.ℓ sl.d}
    (hf : Final o' ((Plan.deal 0 0 (Key.plan sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂')).run V)) :
    ∃ W₁ o c δ f pr pt W₂ x U,
      V = .dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt] ++ W₂ ++ U ∧
      (batch (Key.geo M h) pub Key.tapeLen Key.showLen τ₁ τ₁' (Key.circuit pub τ₁)).run W₁ = .pass (some o) ∧
      (Plan.deal 0 0 (Key.plan sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂')).run
          (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt]) =
        ((batch2 sl N M h pub F.key (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 τ₂ τ₂').bind fun x =>
          .echo (.pass (keep F o pr pt x))) ∧
      (batch2 sl N M h pub F.key (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 τ₂ τ₂').run W₂ = .pass x ∧ o' = keep F o pr pt x := by
  have hs := final_ne_stop hf
  unfold Key.plan at hf hs ⊢
  rcases deal_run rfl hs with ⟨-, e⟩ | ⟨V₁, rfl, h1⟩
  · rw [e] at hf; rcases hf with e' | e' <;> cases e'
  rw [← h1] at hf hs
  rcases take_run rfl hs with ⟨-, e⟩ | ⟨V₂, rfl, h2⟩
  · rw [e] at hf; rcases hf with e' | e' <;> cases e'
  rw [← h2] at hf hs
  rcases bind_split (batch (Key.geo M h) pub Key.tapeLen Key.showLen τ₁ τ₁' (Key.circuit pub τ₁))
    (Key.rest sl N M h levels E pub F τ₂ τ₂') V₂ with ⟨W₁, U, a, rfl, h3, h4⟩ | ⟨h3, h4⟩
  swap
  · exfalso
    rw [h4] at hf
    rcases hf with e | e
    · obtain ⟨c', -, hc'⟩ := bind_eq_echo h3 e
      obtain ⟨a, -, ha⟩ := bind_eq_pass hc'.symm
      cases a <;> cases ha
    · obtain ⟨a, ha, -⟩ := bind_eq_pass e
      rw [ha] at h3
      exact h3 trivial
  rw [h4] at hf hs
  cases a with
  | none => exact absurd (Shape.run_stop U) hs
  | some o =>
  obtain ⟨c, δ, f, pr, pt, U', rfl, -⟩ := rest_final hf
  rw [Shape.run_append] at hf hs
  have h6 := rest_six (levels := levels) (c := c) (f := f) (δ := δ) (pr := pr) (pt := pt) (o := o) (F := F) (pub := pub)
    (τ₂ := τ₂) (τ₂' := τ₂') (E := E) (h := h) rfl fun e => hs (by rw [e]; exact Shape.run_stop U')
  rw [h6] at hf hs
  have head : (Plan.deal 0 0 (Plan.take ((batch (Key.geo M h) pub Key.tapeLen Key.showLen τ₁ τ₁' (Key.circuit pub τ₁)).bind
      (Key.rest sl N M h levels E pub F τ₂ τ₂')))).run
        (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt]) =
      ((batch2 sl N M h pub F.key (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 τ₂ τ₂').bind fun x =>
        .echo (.pass (keep F o pr pt x))) := by
    rw [← h6]
    change ((batch (Key.geo M h) pub Key.tapeLen Key.showLen τ₁ τ₁' (Key.circuit pub τ₁)).bind
      (Key.rest sl N M h levels E pub F τ₂ τ₂')).run (W₁ ++ _) = _
    rw [Shape.run_append, Plan.run_bind_of_ne_stop _ _ _ (by rw [h3]; simp), h3]
    rfl
  rcases bind_split (batch2 sl N M h pub F.key (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 τ₂ τ₂')
    (fun x => Plan.echo (.pass (keep F o pr pt x))) U' with ⟨W₂, U₂, x, rfl, h7, h8⟩ | ⟨h7, h8⟩
  · refine ⟨W₁, o, c, δ, f, pr, pt, W₂, x, U₂, by simp, h3, head, h7, ?_⟩
    rw [h8] at hf
    exact final_echo_echo (U := .echoed :: U₂) hf
  · exfalso
    rw [h8] at hf
    rcases hf with e | e
    · obtain ⟨c', -, hc'⟩ := bind_eq_echo h7 e
      obtain ⟨a, -, ha⟩ := bind_eq_pass hc'.symm
      cases ha
    · obtain ⟨a, ha, -⟩ := bind_eq_pass e
      rw [ha] at h7
      exact h7 trivial
end Ends

/-! ## The two sealed lists of a view -/

/-- The prefixes of a view that end with a sealed list, with its polynomials. -/
def sealedOf (V : List (Input 1)) : List (List (Input 1) × List Fq[X]) :=
  V.inits.filterMap fun W => match W.getLast? with | some (.sealed ps) => some (W, ps) | _ => none

theorem sealedOf_prefix (V U : List (Input 1)) : sealedOf V <+: sealedOf (V ++ U) := by
  unfold sealedOf
  rw [List.inits_append, List.filterMap_append]
  exact List.prefix_append _ _

theorem sealedOf_sealed (V : List (Input 1)) (ps : List Fq[X]) :
    sealedOf (V ++ [.sealed ps]) = sealedOf V ++ [(V ++ [.sealed ps], ps)] := by
  unfold sealedOf
  rw [List.inits_append, List.filterMap_append]
  simp

theorem sealedOf_nil {V : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ V) : sealedOf V = [] := by
  have := sealedAt_eq_none h 0
  rw [sealedAt, List.getElem?_eq_none_iff, Nat.le_zero, List.length_eq_zero_iff] at this
  exact this

/-- After a prefix with no sealed list and two sealed lists, these are the view's first two. -/
theorem sealedAt_two {A : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ A) (pr pt : List Fq[X]) (U : List (Input 1)) :
    sealedAt (A ++ [.sealed pr] ++ [.sealed pt] ++ U) 0 = some (A ++ [.sealed pr], pr) ∧
      sealedAt (A ++ [.sealed pr] ++ [.sealed pt] ++ U) 1 = some (A ++ [.sealed pr] ++ [.sealed pt], pt) := by
  obtain ⟨T, hT⟩ := sealedOf_prefix (A ++ [.sealed pr] ++ [.sealed pt]) U
  rw [sealedOf_sealed, sealedOf_sealed, sealedOf_nil h] at hT
  change (sealedOf _)[0]? = _ ∧ (sealedOf _)[1]? = _
  rw [← hT]
  exact ⟨rfl, rfl⟩

/-! ## Key generation on polynomials -/

theorem takesIn_append {κ : ℕ} (V W : List (Input κ)) : takesIn (V ++ W) = takesIn V + takesIn W := by
  simp [takesIn, List.filter_append]

theorem pass_takes {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ}
    {τ τ' : ℕ → S} {c : Circ g.κ S α} {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    2 ≤ takesIn V := by
  obtain ⟨V₁, δ, ps, i, F, G, H, rfl, ⟨k, hk⟩, -⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ h
  exact (Shape.batch_coin_takes _ _ _ _ _ _ _ hk).trans (takesIn_mono (List.prefix_append _ _))

theorem pass_no_sealed {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ}
    {τ τ' : ℕ → S} {c : Circ g.κ S α} {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a)
    (u : List Fq[X]) : Input.sealed u ∉ V := by
  intro hm
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
  have hne := Plan.run_after_ne_stop (c := batch g pub n nC τ τ' c) (V := A) (e := .sealed u) (W := A ++ .sealed u :: B)
    ⟨B, by simp⟩ (by rw [h]; trivial)
  cases hA : (batch g pub n nC τ τ' c).run A with
  | sealed v k => exact Shape.batch_not_sealed _ _ _ _ _ _ _ hA
  | _ => rw [hA] at hne; exact hne rfl

theorem final_map {κ : ℕ} {S S' α β : Type} {f : S → S'} {g : α → β} {X : Plan κ S α} {o : β} (h : OneKey.Final o (X.map f g)) :
    ∃ o₀, OneKey.Final o₀ X ∧ o = g o₀ := by
  rcases h with e | e
  · obtain ⟨k₀, rfl, hk⟩ := Plan.map_eq_echo e
    obtain ⟨a, rfl, ha⟩ := Plan.map_eq_pass hk.symm
    exact ⟨a, Or.inl rfl, ha⟩
  · obtain ⟨a, rfl, ha⟩ := Plan.map_eq_pass e
    exact ⟨a, Or.inr rfl, ha⟩

variable {p : Setup} {L : Layer.LockField} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} {r : Run p}

/-- Helper `b`'s random sharings of take `k` of run `r`'s key generation, as it holds them. -/
def heldTape (ω : Table p L) (s : State p L) (r : Run p) (k : ℕ) (b : Fin p.M) : ℕ → Fq :=
  ((s.keyProc (.inl b) r).map fun y => (y.held ω (.inr ()) y.view k).1).getD 0
/-- The polynomials through the honest helpers' points of take `k`. -/
def tapePoly (ω : Table p L) (s : State p L) (r : Run p) (k : ℕ) : ℕ → Fq[X] := fun i => honestPoly fun b => heldTape ω s r k b i
/-- The polynomials through the honest helpers' points of the dealings. -/
def formsPoly (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) : Key.Forms Fq[X] p.N p.M L.ℓ sl.d :=
  ⟨fun i a c => honestPoly fun b => (keyForms sl ω s r b).key i a c,
    fun l i a c => honestPoly fun b => (keyForms sl ω s r b).keyAt l i a c,
    fun a e => honestPoly fun b => (keyForms sl ω s r b).blind a e,
    fun l a e => honestPoly fun b => (keyForms sl ω s r b).blindAt l a e⟩
/-- Key generation on these polynomials. -/
def planPoly (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) :
    Plan 1 Fq[X] (Key.Held Fq[X] p.N L.ℓ sl.d) :=
  .deal 0 0 (Key.plan sl p.N p.M p.h p.levels E (lanePoly 1) (formsPoly sl ω s r) (tapePoly ω s r 1) (tapePoly ω s r 2)
    (tapePoly ω s r 3) (tapePoly ω s r 4))

theorem tapePoly_one : tapePoly ω s r 1 = (keyPolyTapes ω s r).1 := by
  funext i
  refine congrArg honestPoly (funext fun b => ?_)
  unfold heldTape keyTapes
  cases s.keyProc (.inl b) r <;> rfl
theorem tapePoly_two : tapePoly ω s r 2 = (keyPolyTapes ω s r).2 := by
  funext i
  refine congrArg honestPoly (funext fun b => ?_)
  unfold heldTape keyTapes
  cases s.keyProc (.inl b) r <;> rfl

theorem forms_prefix (y : Proc p 1) {V W : List (Input 1)} (h : V <+: W) (hV : 0 < takesIn V) :
    y.forms sl ω V = y.forms sl ω W := by
  unfold Proc.forms
  split
  · rw [if_pos hV, if_pos (lt_of_lt_of_le hV (takesIn_mono h))]
  · rfl

/-- At a prefix of its view with all five takes, an honest helper's key generation is key generation on the polynomials, read at its
point. -/
theorem keyAt_eq (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : s.keyProc (.inl b) r = some y) {V : List (Input 1)} (hV : V <+: y.view) (h5 : 5 ≤ takesIn V) :
    y.keyAt E sl ω V = ((planPoly E sl ω s r).run V).map (evalAt (helperPt b)) (Key.Held.map (evalAt (helperPt b))) := by
  have ht : ∀ k < 5, evalAt (helperPt b) ∘ tapePoly ω s r k = (y.held ω (.inr ()) V k).1 := fun k hk => funext fun i => by
    simp only [comp_apply, evalAt_apply, tapePoly]
    rw [honestPoly_eval hp _ hb, heldTape, hy, Option.map_some, Option.getD_some, Proc.held_prefix ω y _ hV (by omega)]
  have hF : (formsPoly sl ω s r).map (evalAt (helperPt b)) = y.forms sl ω V := by
    have e : keyForms sl ω s r b = y.forms sl ω V := by
      rw [keyForms, hy, Option.map_some, Option.getD_some, forms_prefix y hV (by omega)]
    rw [← e]
    simp only [Key.Forms.map, formsPoly, evalAt_apply, honestPoly_eval hp _ hb]
  rw [← Plan.run_map, Proc.keyAt, planPoly, Plan.map, hN.2.2 hK, evalAt_comp_lanePoly_helper, hF, ht 1 (by omega), ht 2 (by omega),
    ht 3 (by omega), ht 4 (by omega)]
  unfold Proc.keyPlan
  rw [State.keyProc_party hy]

/-- What an honest helper will keep is what key generation on the polynomials ends with on a prefix of its view, read at its point. -/
theorem held_poly (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) {b : Fin p.M} (hb : b ∉ p.Ch) {o : KeyOut p L sl}
    (h : helperHeld E sl ω s b r = some o) : ∃ y W oP, s.keyProc (.inl b) r = some y ∧ W <+: y.view ∧
      OneKey.Final oP ((planPoly E sl ω s r).run W) ∧ o = oP.map (evalAt (helperPt b)) := by
  obtain ⟨y, hy, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, hf⟩ := OneKey.lastOut_spec ho
  have h5 : 5 ≤ takesIn W := by
    have hf' := hf
    unfold Proc.keyAt Proc.keyPlan at hf'
    rw [State.keyProc_party hy] at hf'
    obtain ⟨W₁, o₁, c, δ, f, pr, pt, W₂, x, U, rfl, h1, -, h2, -⟩ := plan_final hf'
    have := pass_takes h1
    have := pass_takes h2
    simp only [takesIn_append, List.cons_append, takesIn_head]
    omega
  rw [keyAt_eq hK hN hp hb hy hW h5] at hf
  obtain ⟨oP, h1, h2⟩ := final_map hf
  exact ⟨y, W, oP, hy, hW, h1, h2⟩

/-- After the two sealed lists, the bad coins of key generation for a tag other than the test of form's are those of batch 2:
`Check.Sound`'s on the lanes of the polynomials, and at the degree test `degreeBad`. -/
theorem keyBad_batch2 {A : List (Input 1)} (hA : ∀ ps, Input.sealed ps ∉ A) (pr pt : List Fq[X]) (U : List (Input 1)) {tag : Tag}
    (ht : tag ≠ .form) {K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq[X]} {s₁ : Vec 5 Fq[X]}
    (hKφ : (fun i a c => throughLanes 1 (p.J (p.h + 1)) fun b => (keyForms sl ω s r b).key i a c) = fun i a c => toLanes 1 (K i a c))
    (hsφ : (fun i => throughLanes 1 (p.J (p.h + 1)) fun b => ((batch1Out ω s b r).map (·.s1 i)).getD 0) =
      fun i => toLanes 1 (s₁ i)) :
    keyBad E sl ω s r (A ++ [.sealed pr] ++ [.sealed pt] ++ U) tag =
      soundBad (Key.geo p.M p.h) (p.N * 256 * sl.d) (p.N * 256 * sl.d) (toLanes 1 ∘ tapePoly ω s r 3) (toLanes 1 ∘ tapePoly ω s r 4)
          (Key.products LinearMap.id sl p.N (fun i a c => toLanes 1 (K i a c))
            (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) fun i => toLanes 1 (s₁ i)) (toLanes 1 ∘ tapePoly ω s r 3)) U ∪
        if tag = .degree then degreeBad p.h (p.N * 256 * sl.d) (heldTape ω s r 3)
          (sentAfter (fun b V' => ((s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V').getD .stop)
            (A ++ [.sealed pr] ++ [.sealed pt] ++ U)) else ∅ := by
  unfold keyBad
  simp only [if_neg ht, (sealedAt_two hA pr pt U).1, (sealedAt_two hA pr pt U).2, List.drop_left]
  rw [← hKφ, ← hsφ]
  rfl

/-! ## Batch 2 is true -/

section Batch2
variable {x : Proc p 1} {j : Fin p.M} {A : List (Input 1)} {pr pt : List Fq[X]} {s₁ : Vec 5 Fq[X]}
  {k : (Fin p.N → Fin 256 → Fin sl.d → Fq[X]) → Plan 1 Fq[X] (Key.Held Fq[X] p.N L.ℓ sl.d)}

/-- Batch 2 on the polynomials, with `A` from `ρ`'s list and the polynomials `s₁` of the secret. -/
abbrev poly2 (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) (pr : List Fq[X]) (s₁ : Vec 5 Fq[X]) :=
  batch2 sl p.N p.M p.h (lanePoly 1) (formsPoly sl ω s r).key (E (Key.rhoOf (Key.atZero 32 pr))) s₁ (tapePoly ω s r 3)
    (tapePoly ω s r 4)

/-- While batch 2 on the polynomials has not stopped, past both its takes, each honest helper's key generation stands at its node,
followed by the end and read at the helper's point. -/
theorem keyAt_batch2 (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) (h3 : 3 ≤ takesIn A)
    (head : (planPoly E sl ω s r).run (A ++ [.sealed pr] ++ [.sealed pt]) = (poly2 E sl ω s r pr s₁).bind k)
    {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch) (hy : s.keyProc (.inl b) r = some y) {U : List (Input 1)}
    (hU : A ++ [.sealed pr] ++ [.sealed pt] ++ U <+: y.view) (h2 : 2 ≤ takesIn U) (hs : (poly2 E sl ω s r pr s₁).run U ≠ .stop) :
    y.keyAt E sl ω (A ++ [.sealed pr] ++ [.sealed pt] ++ U) =
      (((poly2 E sl ω s r pr s₁).run U).bind k).map (evalAt (helperPt b)) (Key.Held.map (evalAt (helperPt b))) := by
  rw [keyAt_eq hK hN hp hb hy hU (by simp only [takesIn_append]; omega), Shape.run_append, head, Plan.run_bind_of_ne_stop _ _ _ hs]

/-- A list of batch 2 before an echo, as accepted: its polynomials are the values of batch 2 on the polynomials, of degree at most
`h`. -/
theorem list_eq2 (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) (hf : KeyFacts E sl ω s r x j) (hj : j ∉ p.Ch)
    (h3 : 3 ≤ takesIn A) (hs₁ : ∀ i, (s₁ i).natDegree < #p.honest)
    (head : (planPoly E sl ω s r).run (A ++ [.sealed pr] ++ [.sealed pt]) = (poly2 E sl ω s r pr s₁).bind k)
    {W' : List (Input 1)} (hW : A ++ [.sealed pr] ++ [.sealed pt] ++ W' ++ [.echoed] <+: x.view) {U : List (Input 1)}
    {ps : List Fq[X]} (hU : U ++ [.listed ps] <+: W') {vP : List (Fq[X] × ℕ)}
    {kP : List Fq[X] → Plan 1 Fq[X] (Fin p.N → Fin 256 → Fin sl.d → Fq[X])} (hP : (poly2 E sl ω s r pr s₁).run U = .list vP kP) :
    ps.length = vP.length ∧ ∀ i < vP.length, ps.getD i 0 = (vP.getD i (0, 0)).1 ∧ (ps.getD i 0).natDegree ≤ p.h := by
  have h2 : 2 ≤ takesIn U := Shape.batch_list_takes _ _ _ _ _ _ _ hP
  have hU' : (A ++ [.sealed pr] ++ [.sealed pt] ++ U) ++ [.listed ps] <+: A ++ [.sealed pr] ++ [.sealed pt] ++ W' := by
    rw [List.append_assoc _ U]
    exact (List.prefix_append_right_inj _).2 hU
  have each : ∀ b, b ∉ p.Ch → ∃ Ls, Opens b (vP.map (Prod.map (evalAt (helperPt b)) id)) Ls ∧ ps = polysOf p.M vP.length Ls ∧
      ∀ i < vP.length, (ps.getD i 0).eval (helperPt b) = (vP.getD i (0, 0)).1.eval (helperPt b) := by
    intro b hb
    obtain ⟨y, hy, hpre, v, k', Ls, hl, hO, hps, hev⟩ := hf.lists_true hp hW hU' hb
    have e := keyAt_batch2 hK hN hp h3 head hb hy ((List.prefix_append _ _).trans hpre) h2 (by rw [hP]; simp)
    rw [hl, hP] at e
    simp only [Plan.map, Plan.bind, Plan.list.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rw [List.length_map] at hps hev
    refine ⟨Ls, hO, hps, fun i hi => ?_⟩
    rw [hev i hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
    simp
  obtain ⟨Ls, hO, hps, -⟩ := each j hj
  refine ⟨by rw [hps]; simp [polysOf], fun i hi => ?_⟩
  have hfit := hO.2.2 i (by simpa using hi)
  have hmem : vP.getD i (0, 0) ∈ vP := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hd : ((vP.map (Prod.map (evalAt (helperPt j)) id)).getD i (0, 0)).2 = p.h := by
    have := Shape.batch_list_degree _ _ _ _ _ _ _ hP _ hmem
    rw [List.getD_eq_getElem _ _ hi] at this
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, Prod.map_snd, id, this]
    simp [Geometry.D₀]
  rw [hd] at hfit
  have hM : p.h < p.M := by have := OneKey.h_lt_M hp; omega
  have hd1 : (ps.getD i 0).natDegree ≤ p.h := by
    rw [hps, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi)]
    simp only [polysOf, List.getElem_map, List.getElem_range]
    exact throughPts_natDegree_le hp.helperPt_injective hM hfit
  have hh := hp.h_lt_honest
  have hd2 : (vP.getD i (0, 0)).1.natDegree < #p.honest :=
    batch2_list_low sl p.N p.M p.h hK hN (by omega) _ (fun _ _ _ => honestPoly_natDegree_lt hp _) hs₁
      (fun _ => honestPoly_natDegree_lt hp _) (fun _ => honestPoly_natDegree_lt hp _) hP _ hmem
  refine ⟨eq_of_honest hp (by omega) hd2 fun b hb => ?_, hd1⟩
  obtain ⟨-, -, -, hev⟩ := each b hb
  exact hev i hi

/-- **Batch 2, once an honest helper has passed it, is true but for luck**: its masks lie on polynomials of degree at most `h`, and
the lanes of its products are those of batch 2 in the clear. The shares of the keys and of `s₁` must fit, so that their lanes through
`J (h + 1)`, which the bad coins read, are those of their polynomials. -/
theorem batch2_true (hp : p.Ok) (hK : Check.Natural) (hN : Key.Natural) (hS : Check.Sound) (hf : KeyFacts E sl ω s r x j)
    (hj : j ∉ p.Ch) (hl : ¬ Lucky E sl ω s) (hA : ∀ ps, Input.sealed ps ∉ A) (h3 : 3 ≤ takesIn A)
    (hs₁ : ∀ i, (s₁ i).natDegree < #p.honest)
    (hKφ : (fun i a c => throughLanes 1 (p.J (p.h + 1)) fun b => (keyForms sl ω s r b).key i a c) =
      fun i a c => toLanes 1 ((formsPoly sl ω s r).key i a c))
    (hsφ : (fun i => throughLanes 1 (p.J (p.h + 1)) fun b => ((batch1Out ω s b r).map (·.s1 i)).getD 0) =
      fun i => toLanes 1 (s₁ i))
    (head : (planPoly E sl ω s r).run (A ++ [.sealed pr] ++ [.sealed pt]) = (poly2 E sl ω s r pr s₁).bind k)
    {W : List (Input 1)} (hV : A ++ [.sealed pr] ++ [.sealed pt] ++ W <+: x.view) {xP : Fin p.N → Fin 256 → Fin sl.d → Fq[X]}
    (hPW : (poly2 E sl ω s r pr s₁).run W = .pass xP) :
    (∀ u < p.N * 256 * sl.d, (tapePoly ω s r 3 u).natDegree ≤ p.h) ∧
      (fun i q c => toLanes 1 (xP i q c)) = (Key.products LinearMap.id sl p.N (fun i a c => toLanes 1 ((formsPoly sl ω s r).key i a c))
        (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) fun i => toLanes 1 (s₁ i)) (toLanes 1 ∘ tapePoly ω s r 3)).run.2 := by
  have hPp : ((poly2 E sl ω s r pr s₁).run W).Passed := by rw [hPW]; trivial
  obtain ⟨W', hWW, -⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hPW
  have hWe : A ++ [.sealed pr] ++ [.sealed pt] ++ W' ++ [.echoed] <+: x.view := by rw [hWW, ← List.append_assoc] at hV; exact hV
  have full : ∀ {U : List (Input 1)}, U <+: W → A ++ [.sealed pr] ++ [.sealed pt] ++ U <+: x.view := fun h =>
    ((List.prefix_append_right_inj _).2 h).trans hV
  have atList : ∀ {U : List (Input 1)} {ps}, U ++ [.listed ps] <+: W → ∃ vP kP, (poly2 E sl ω s r pr s₁).run U = .list vP kP := by
    intro U ps hU
    have hne := Plan.run_after_ne_stop hU hPp
    cases hA : (poly2 E sl ω s r pr s₁).run U with
    | list v k => exact ⟨v, k, rfl⟩
    | _ => rw [hA] at hne; exact absurd rfl hne
  -- a coin of batch 2 is read by the helper's key generation at a coin of the same tag
  have luck : ∀ {U : List (Input 1)} {c t k'}, U ++ [.coin c] <+: W → (poly2 E sl ω s r pr s₁).run U = .coin t k' →
      c ∉ keyBad E sl ω s r (A ++ [.sealed pr] ++ [.sealed pt] ++ U) t := by
    intro U c t k' hU hk hbad
    have e := keyAt_batch2 hK hN hp h3 head hj hf.mem (full ((List.prefix_append _ _).trans hU))
      (Shape.batch_coin_takes _ _ _ _ _ _ _ hk) (by rw [hk]; simp)
    rw [hk] at e
    have hU' : U ++ [.coin c] <+: W' := prefix_dropLast (hWW ▸ hU) (by simp)
    exact hl (Or.inr ⟨r, j, x, _, c, t, _, hj, hf.mem, by rw [List.append_assoc _ U]; exact full hU, e,
      hf.listsTrue hp hWe ((List.prefix_append_right_inj _).2 ((List.prefix_append _ _).trans hU')), hbad⟩)
  -- batch 2 in the clear
  have hPc : ∀ U, (batch (Key.geo p.M p.h) LinearMap.id (p.N * 256 * sl.d) (p.N * 256 * sl.d) (toLanes 1 ∘ tapePoly ω s r 3)
      (toLanes 1 ∘ tapePoly ω s r 4) (Key.products LinearMap.id sl p.N (fun i a c => toLanes 1 ((formsPoly sl ω s r).key i a c))
        (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) fun i => toLanes 1 (s₁ i)) (toLanes 1 ∘ tapePoly ω s r 3))).run U =
      ((poly2 E sl ω s r pr s₁).run U).map (toLanes 1) fun x i q c => toLanes 1 (x i q c) := by
    intro U
    rw [← Plan.run_map, batch2_map sl p.N p.M p.h hK hN, toLanes_comp_lanePoly (by unfold q; omega)]
  have hsb := soundBad_spec hS (Key.geo p.M p.h) (p.N * 256 * sl.d) (p.N * 256 * sl.d) (toLanes 1 ∘ tapePoly ω s r 3)
    (toLanes 1 ∘ tapePoly ω s r 4) (Key.products LinearMap.id sl p.N (fun i a c => toLanes 1 ((formsPoly sl ω s r).key i a c))
      (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) fun i => toLanes 1 (s₁ i)) (toLanes 1 ∘ tapePoly ω s r 3))
  have hPcW := hPc W
  rw [hPW] at hPcW
  obtain ⟨ha, -⟩ := hsb.2 W _ hPcW (fun U ps hU => by
      obtain ⟨vP, kP, hP⟩ := atList hU
      obtain ⟨hlen, heq⟩ := list_eq2 hK hN hp hf hj h3 hs₁ head hWe (prefix_dropLast (hWW ▸ hU) (by simp)) hP
      rw [hPc, hP]
      refine ⟨by simpa using hlen, fun i hi s' => ?_⟩
      simp only [List.length_map] at hi
      rw [(heq i hi).1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, toLanes, List.getElem?_eq_getElem hi])
    fun U c hU hbad => by
      have hne := Plan.run_after_ne_stop hU hPp
      have hb := hsb.1 U
      rw [hPc] at hb
      cases hA' : (poly2 E sl ω s r pr s₁).run U with
      | coin t k' =>
        have ht : t ≠ .form := by
          rintro rfl
          rw [hA'] at hb
          exact absurd (Finset.card_pos.2 ⟨c, hbad⟩) (by simp only [Plan.map, Plan.budget] at hb; omega)
        refine luck hU hA' ?_
        rw [keyBad_batch2 hA pr pt U ht hKφ hsφ]
        exact Finset.mem_union_left _ hbad
      | _ => rw [hA'] at hne; exact hne rfl
  refine ⟨fun u hu => ?_, ha⟩
  by_contra hdeg
  have hmis : ¬ FitsOn p.honest p.h (fun b => heldTape ω s r 3 b u) := by
    rw [fitsOn_honest_iff hp hp.h_lt_honest]; exact hdeg
  obtain ⟨V₁, δ, ps, i, F, G, H, hW1, ⟨kd, hkd⟩, kl, hkl⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ hPW
  have hlist : V₁ ++ [.coin δ] ++ [.listed ps] <+: W := by rw [hW1]; simp
  have hlist' : V₁ ++ [.coin δ] ++ [.listed ps] <+: W' := prefix_dropLast (hWW ▸ hlist) (by simp)
  obtain ⟨hlen, heq⟩ := list_eq2 hK hN hp hf hj h3 hs₁ head hWe hlist' hkl
  simp only [List.length_map, List.length_append, List.length_ofFn] at hlen heq
  refine luck ((List.prefix_append _ _).trans hlist) hkd ?_
  rw [keyBad_batch2 hA pr pt V₁ (by simp) hKφ hsφ, if_pos rfl]
  refine Finset.mem_union_right _ ?_
  unfold degreeBad
  rw [if_pos ⟨u, hu, hmis⟩]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i' hi'
  refine ⟨ps.getD (48 + i') 0, (heq _ (by omega)).2, fun a ha => ?_⟩
  obtain ⟨ya, hya, -, va, ka, Lsa, hla, -, hpsa, heva⟩ := hf.lists_true hp hWe
    (V := A ++ [.sealed pr] ++ [.sealed pt] ++ V₁ ++ [.coin δ]) (ps := ps)
    (by rw [List.append_assoc _ V₁, List.append_assoc _ (V₁ ++ _)]; exact (List.prefix_append_right_inj _).2 hlist')
    (Setup.mem_honest.1 ha)
  have hva : va.length = 64 := by
    have := congrArg List.length hpsa
    simp only [polysOf, List.length_map, List.length_range] at this
    omega
  have hat : sentAfter (fun b V' => ((s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V').getD .stop)
      (A ++ [.sealed pr] ++ [.sealed pt] ++ V₁) δ a = va.map (·.1) := by
    unfold sentAfter
    rw [Option.mem_def] at hya
    simp only [hya, Option.map_some, Option.getD_some, hla]
  beta_reduce
  rw [hat, heva (48 + i') (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl
end Batch2

/-! ## The kept products -/

theorem lanePt_one (e : Fin 1) : lanePt e = 0 := by
  rw [Fin.fin_one_eq_zero e]
  simp [lanePt]

/-- Points of honest helpers on a polynomial of degree at most `h` have, through `J (h + 1)`, the lane of the polynomial. -/
theorem throughLanes_J (hp : p.Ok) {P : Fq[X]} (hP : P.natDegree ≤ p.h) {v : Fin p.M → Fq}
    (hv : ∀ b, b ∉ p.Ch → P.eval (helperPt b) = v b) : throughLanes 1 (p.J (p.h + 1)) v = toLanes 1 P := by
  funext e
  rw [toLanes_apply, lanePt_one, ← OneKey.sum_J hp hP hv]
  simp [throughLanes, lanePt_one]

theorem sigmaOf_low {k : ℕ} {x : Fin p.N → Fin 256 → Fin sl.d → Fq[X]} (h : ∀ i q c, (x i q c).natDegree ≤ k) (i : Fin p.N)
    (e : Fin 256) (c : Fin sl.d) : (Key.sigmaOf sl p.N x i e c).natDegree ≤ k :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun q _ => (Polynomial.natDegree_smul_le _ _).trans (h i q c)

/-- **The `σᵢ` that the honest helpers keep are true, but for luck**, once every honest helper stands at its last echo of key
generation and the dealings are well formed. -/
theorem sigmaTrue (hp : p.Ok) (hK : Check.Natural) (hN : Key.Natural) (hS : Check.Sound) (hP : Key.Products)
    (hb : Basic E sl ω s) (hl : ¬ Lucky E sl ω s) (hF : RhoAccepted s r → FormsTrue sl ω s r)
    (hh : ∀ j, j ∉ p.Ch → (helperHeld E sl ω s j r).isSome) : SigmaTrue E sl ω s r := by
  have hlt := hp.h_lt_honest
  obtain ⟨j, hj⟩ : p.honest.Nonempty := Finset.card_pos.1 (by omega)
  replace hj := Setup.mem_honest.1 hj
  obtain ⟨oj, hoj⟩ := Option.isSome_iff_exists.1 (hh j hj)
  obtain ⟨x, Wj, oPj, hx, hWj, hfin, -⟩ := held_poly hK hN hp hj hoj
  obtain ⟨W₁, o, c, δ, f, pr, pt, W₂, xP, U, hWe, b1, head, b2, -⟩ := plan_final hfin
  have hf := hb.keyFacts hx
  obtain ⟨A, hAe⟩ : ∃ A, A = Input.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed, .listed f] := ⟨_, rfl⟩
  have hHd : Input.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt] =
      A ++ [.sealed pr] ++ [.sealed pt] := by rw [hAe]; simp
  rw [hHd] at hWe head
  have hV : A ++ [.sealed pr] ++ [.sealed pt] ++ W₂ <+: x.view := List.IsPrefix.trans ⟨U, hWe.symm⟩ hWj
  have hA : ∀ ps, Input.sealed ps ∉ A := fun ps h => by
    rw [hAe] at h
    simp [pass_no_sealed b1 ps] at h
  have h2 := pass_takes b1
  have h3 : 3 ≤ takesIn A := by
    rw [hAe, List.cons_append, List.cons_append, takesIn_head, takesIn_append]
    omega
  have h1A : Input.dealt :: .taken :: W₁ <+: A := by rw [hAe]; exact List.prefix_append _ _
  -- every honest helper holds the view of batch 2's last echo, and keeps what key generation on the polynomials ends with
  obtain ⟨W', hWW, hW'⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ b2
  have hend : (planPoly E sl ω s r).run (A ++ [.sealed pr] ++ [.sealed pt] ++ W') =
      .echo (.echo (.pass (keep (formsPoly sl ω s r) o pr pt xP))) := by
    unfold planPoly
    rw [Shape.run_append, head, Plan.run_bind_of_ne_stop _ _ _ (by rw [hW']; simp), hW']
    rfl
  have each : ∀ b, b ∉ p.Ch → batch1Out ω s b r = some (o.map (evalAt (helperPt b))) ∧
      helperHeld E sl ω s b r = some ((keep (formsPoly sl ω s r) o pr pt xP).map (evalAt (helperPt b))) := by
    intro b hbh
    obtain ⟨y, hy, hpre, -⟩ := hf.echo (A ++ [.sealed pr] ++ [.sealed pt] ++ W') (by rw [List.append_assoc _ W', ← hWW]; exact hV)
      b hbh
    have h1y : Input.dealt :: .taken :: W₁ <+: y.view :=
      h1A.trans (List.IsPrefix.trans ⟨[.sealed pr] ++ [.sealed pt] ++ W', by simp⟩ hpre)
    refine ⟨OneKey.batch1Out_eq hy h1y (W₁ := W₁) (U := []) (by simp) ?_, ?_⟩
    · rw [keyBatch1_poly hK hN hp hbh hy h1y (by rw [takesIn_head]; omega), Plan.run_map, keyPoly, ← tapePoly_one, ← tapePoly_two, b1]
      rfl
    · obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 (hh b hbh)
      obtain ⟨y', Wb, oPb, hy', hWb, hfb, rfl⟩ := held_poly hK hN hp hbh hob
      obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
      rcases List.prefix_or_prefix_of_prefix hWb hpre with ⟨T, hT⟩ | ⟨T, rfl⟩
      · rw [← hT, Shape.run_append] at hend
        exact absurd hend (final_run_ne hfb T)
      · rw [Shape.run_append, hend] at hfb
        rw [hob, final_echo_echo hfb]
  -- the shares of s₁ and of the keys fit degree h
  have h1x : Input.dealt :: .taken :: W₁ <+: x.view :=
    h1A.trans (List.IsPrefix.trans ⟨[.sealed pr] ++ [.sealed pt] ++ W₂, by simp⟩ hV)
  have hkt := hf.keyTrue hp hK hN hS hj h1x (by
    rw [keyBatch1_poly hK hN hp hj hx h1x (by rw [takesIn_head]; omega), Plan.run_map, keyPoly, ← tapePoly_one, ← tapePoly_two]
    change (Plan.map _ _ ((batch _ _ _ _ _ _ _).run W₁)).Passed
    rw [b1]
    trivial) hl
  have hs : ∀ i, (o.s1 i).natDegree ≤ p.h :=
    batch1_pass_low p.M p.h hK hN (fun i hi => by rw [tapePoly_one]; exact hkt.2.1 i hi) b1
  have hFt := hF ⟨j, x, A, pr, hj, hx, List.IsPrefix.trans ⟨[.sealed pt] ++ W₂, by simp⟩ hV⟩
  have hKd : ∀ i a c, ((formsPoly sl ω s r).key i a c).natDegree ≤ p.h := fun i a c => by
    obtain ⟨P, h1, h2, -⟩ := hFt.1 i a c
    exact (fitsOn_honest_iff hp hlt).1 ⟨P, h1, h2⟩
  have hKφ : (fun i a c => throughLanes 1 (p.J (p.h + 1)) fun b => (keyForms sl ω s r b).key i a c) =
      fun i a c => toLanes 1 ((formsPoly sl ω s r).key i a c) := by
    funext i a c
    exact throughLanes_J hp (hKd i a c) fun b hbh => honestPoly_eval hp _ hbh
  have hsφ : (fun i => throughLanes 1 (p.J (p.h + 1)) fun b => ((batch1Out ω s b r).map (·.s1 i)).getD 0) =
      fun i => toLanes 1 (o.s1 i) := by
    funext i
    exact throughLanes_J hp (hs i) fun b hbh => by rw [(each b hbh).1]; rfl
  -- batch 2 is true
  obtain ⟨hτ, hclear⟩ := batch2_true hp hK hN hS hf hj hl hA h3 (fun i => (hs i).trans_lt hlt) hKφ hsφ head hV b2
  have hx2 := batch2_pass_low sl p.N p.M p.h hK hN _ hKd hs hτ b2
  -- the key, the secret and the products at 0
  have hAk : (keyOf E ω s r).1.2 = E (Key.rhoOf (Key.atZero 32 pr)) := by
    rw [← OneKey.helperHeld_eq_keyOf hp hb (each j hj).2]
    rfl
  let σ : Pair := (fun i => (((o.s1 i).eval 0).val : ℤ), 0)
  have hσ : ∀ i, modq σ.1 i = (o.s1 i).eval 0 := fun i => by simp [modq, σ]
  have hsec : keySecret ω s r = modq σ.1 := funext fun i => by
    rw [hσ]
    exact OneKey.sum_J hp (hs i) fun b hbh => by rw [(each b hbh).1]; rfl
  let K : Fin p.N → Fin L.ℓ → L.F := fun i a => sl.elt fun c => ((formsPoly sl ω s r).key i a c).eval 0
  have eK : (fun i a c => toLanes 1 ((formsPoly sl ω s r).key i a c)) = fun i a c _ => sl.coords (K i a) c := by
    funext i a c e
    rw [toLanes_apply, lanePt_one]
    exact (congrFun (sl.basis.equivFun.apply_symm_apply fun c => ((formsPoly sl ω s r).key i a c).eval 0) c).symm
  have es : (fun i => toLanes 1 (o.s1 i)) = fun i _ => modq σ.1 i := by
    funext i e
    rw [toLanes_apply, lanePt_one, hσ]
  rw [eK, es] at hclear
  intro i k
  have hval : ∀ c, (Key.sigmaOf sl p.N xP i k c).eval 0 = sl.coords (Layer.sigma L (E (Key.rhoOf (Key.atZero 32 pr))) σ (K i) k) c := by
    intro c
    have e := congrFun (hP L sl p.N (E (Key.rhoOf (Key.atZero 32 pr))) σ K (toLanes 1 ∘ tapePoly ω s r 3) i k c) 0
    rw [← hclear, Key.sigmaOf_map] at e
    beta_reduce at e
    rwa [toLanes_apply, lanePt_one] at e
  have lhs : (∑ b ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) b 0 •
      ((helperHeld E sl ω s b r).map fun o => sl.elt (o.sigma i k)).getD 0) =
      sl.elt fun c => (Key.sigmaOf sl p.N xP i k c).eval 0 := by
    have e : (fun c => (Key.sigmaOf sl p.N xP i k c).eval 0) = ∑ b ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) b 0 •
        fun c => (Key.sigmaOf sl p.N xP i k c).eval (helperPt b) := by
      funext c
      rw [← OneKey.sum_J hp (sigmaOf_low hx2 i k c) fun _ _ => rfl, Finset.sum_apply]
      rfl
    rw [e, Key.Slots.elt, map_sum]
    refine Finset.sum_congr rfl fun b hbJ => ?_
    have eb : ((keep (formsPoly sl ω s r) o pr pt xP).map (evalAt (helperPt b))).sigma i k =
        fun c => (Key.sigmaOf sl p.N xP i k c).eval (helperPt b) := by
      simp only [Key.Held.map, evalAt_apply]
    rw [(each b (OneKey.J_honest hbJ)).2, map_smul, Option.map_some, Option.getD_some, eb, Key.Slots.elt]
  rw [lhs, funext hval, Key.elt_coords, sl.sigma_eq, hAk, hsec]
  rfl
end GyreHelped.Engine.Sigma
