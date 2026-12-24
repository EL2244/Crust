import GyreHelped.Engine.Witness.Relay.Defs
import GyreHelped.Engine.Proof.Carry.Sign.Reads
import GyreHelped.Engine.Proof.PlanMap
/-! # Plans on tapes that agree where they were dealt

A batch reads the tape of each take only after that take and only below the count that was dealt, and it shows no more values than
it dealt covers. So two helpers' plans on tapes that agree there stand at the same nodes (`twin_key`, `twin_sign`). Key generation
reads at most 21 coins (`coins_key`), and on held values of a one-point type each plan is its skeleton (`skeleton_key`,
`skeleton_sign`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open SignLift (ShowsLe)

variable {κ : ℕ} {S α β γ : Type} {ag : ℕ → ℕ → Prop} {z t : ℕ}

/-! ## Twins -/

theorem twin_showsLe {k k' : α → Plan κ S β} (hk : ∀ a m, Twin ag z (k a) (k' a) t none m) :
    ∀ (c : Plan κ S α) {m₀ m : ℕ}, ShowsLe c m₀ → m₀ ≤ m → Twin ag z (c.bind k) (c.bind k') t none m
  | .deal .., _, _, h, _ => h.elim
  | .take _, _, _, h, _ => h.elim
  | .show _ c, _, _, h, hm => ⟨_, rfl, h.1.trans hm, fun o _ => twin_showsLe hk (c o) (h.2 o) (Nat.sub_le_sub_right hm _)⟩
  | .echo c, _, _, h, hm => ⟨_, rfl, twin_showsLe hk c h hm⟩
  | .list _ c, _, _, h, hm => ⟨_, rfl, fun ps => twin_showsLe hk (c ps) (h ps) hm⟩
  | .coin _ c, _, _, h, hm => ⟨_, rfl, fun r => twin_showsLe hk (c r) (h r) hm⟩
  | .sealed _ c, _, _, h, hm => ⟨_, rfl, fun ps => twin_showsLe hk (c ps) (h ps) hm⟩
  | .pass a, _, m, _, _ => hk a m
  | .stop, _, _, _, _ => rfl

section Batch
variable [AddCommGroup S] [Module Fq S]

theorem twin_circ {K K' : γ → List (Show S × (Fin κ → Fq)) → Plan κ S α} {k k' : α → Plan κ S β}
    (hK : ∀ a log m, Twin ag z ((K a log).bind k) ((K' a log).bind k') t none m) :
    ∀ (c : Circ κ S γ) (log) {n m : ℕ}, c.Asks n → n ≤ m → Twin ag z ((c.plan K log).bind k) ((c.plan K' log).bind k') t none m
  | .ret a, log, _, m, _, _ => hK a log m
  | .ask _ c, _, _, _, h, hm =>
    ⟨_, rfl, h.1.trans hm, fun o ho => twin_circ hK (c o) _ (h.2 o ho) (Nat.sub_le_sub_right hm _)⟩

variable {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ} {τ τ' τ₁ τ₁' : ℕ → S} {k k' : α → Plan g.κ S β}

theorem twin_check (hz : z ≤ t) (h : ∀ u < n, τ u = τ₁ u) (h' : ∀ m, ag t m → ∀ u < m, τ' u = τ₁' u)
    (hk : ∀ a m, Twin ag z (k a) (k' a) (t + 1) none m) (a : α) (log : List (Show S × (Fin g.κ → Fq))) (m : ℕ) :
    Twin ag z ((check g pub n τ τ' log (.pass a)).bind k) ((check g pub n τ₁ τ₁' log (.pass a)).bind k') t none m := by
  rw [SignLift.check_eq, SignLift.check_eq]
  split_ifs
  · rfl
  refine ⟨rfl, _, rfl, _, rfl, _, _, rfl, rfl, fun ha => ?_⟩
  rw [if_neg (by omega), ← SignLift.body_congr g pub log _ h (h' _ ha)]
  exact twin_showsLe hk _ (SignLift.showsLe_body g pub n τ τ' log a) le_rfl

theorem twin_batch {c c₁ : Circ g.κ S α} (hz : z ≤ t) (h : ag t n → (∀ u < n, τ u = τ₁ u) ∧ c = c₁)
    (h' : ∀ m, ag (t + 1) m → ∀ u < m, τ' u = τ₁' u) (hc : c.Asks nC) (hk : ∀ a m, Twin ag z (k a) (k' a) (t + 2) none m)
    (m : ℕ) : Twin ag z ((batch g pub n nC τ τ' c).bind k) ((batch g pub n nC τ₁ τ₁' c₁).bind k') t none m := by
  unfold batch
  split_ifs
  · rfl
  refine ⟨rfl, _, rfl, _, _, rfl, rfl, fun ha => ?_⟩
  obtain ⟨h0, rfl⟩ := h ha
  rw [if_neg (by omega)]
  exact twin_circ (twin_check (by omega) h0 h' hk) c _ hc le_rfl
end Batch

theorem bind_pass : ∀ c : Plan κ S α, c.bind .pass = c
  | .deal _ _ c => congrArg _ (bind_pass c)
  | .take c => congrArg _ (bind_pass c)
  | .echo c => congrArg _ (bind_pass c)
  | .show _ c => congrArg _ (funext fun o => bind_pass (c o))
  | .list _ c => congrArg _ (funext fun o => bind_pass (c o))
  | .coin _ c => congrArg _ (funext fun o => bind_pass (c o))
  | .sealed _ c => congrArg _ (funext fun o => bind_pass (c o))
  | .pass _ => rfl
  | .stop => rfl

variable {p : Setup} {L : Layer.LockField}

attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows Key.circuit Key.products batch

/-- **Signing batches on tapes that agree where they were dealt are twins.** -/
theorem twin_sign [AddCommGroup S] [Module Fq S] (pub : (Fin p.κ → Fq) →ₗ[Fq] S) (t : TaskNo p) (A : Mat) (τ τ' : ℕ → ℕ → S)
    (ag : ℕ → ℕ → Prop) (h1 : ∀ k m, ag k m → ∀ u < m, τ k u = τ' k u) :
    Twin ag 0 (signOn pub t A (τ 0) (τ 1)) (signOn pub t A (τ' 0) (τ' 1)) 0 none 0 := by
  rw [← bind_pass (signOn pub t A (τ 0) (τ 1)), ← bind_pass (signOn pub t A (τ' 0) (τ' 1))]
  refine twin_batch (g := p.toGeometry) le_rfl (fun ha => ⟨h1 _ _ ha, Circuit.reads _ _ _ _ _ _ (h1 _ _ ha)⟩) (h1 1)
    (Circuit.counts _ _ _ _ _) (fun _ _ => ?_) 0
  rfl

/-- **Key generations on dealings and tapes that agree where they were dealt are twins.** -/
theorem twin_key [AddCommGroup S] [Module Fq S] (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ) (E : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F F' : Key.Forms S N M L.ℓ sl.d) (τ τ' : ℕ → ℕ → S) (ag : ℕ → ℕ → Prop)
    (h0 : ∀ m, ag 0 m → F = F') (h1 : ∀ k m, 1 ≤ k → ag k m → ∀ u < m, τ k u = τ' k u) :
    Twin ag 1 (.deal 0 0 (Key.plan sl N M h levels E pub F (τ 1) (τ 2) (τ 3) (τ 4)))
      (.deal 0 0 (Key.plan sl N M h levels E pub F' (τ' 1) (τ' 2) (τ' 3) (τ' 4))) 0 none 0 := by
  refine ⟨rfl, _, rfl, _, _, rfl, rfl, fun ha => ?_⟩
  obtain rfl := h0 _ ha
  refine twin_batch (g := Key.geo M h) le_rfl (fun ha => ⟨h1 _ _ le_rfl ha, Key.circuit_reads _ _ _ (h1 _ _ le_rfl ha)⟩)
    (fun m => h1 2 m (by omega)) (Key.circuit_asks _ _) (fun o m => ?_) _
  cases o with
  | none => rfl
  | some o =>
    unfold Key.rest Key.formPlan
    refine ⟨_, rfl, fun _ => ⟨_, rfl, fun δ => ⟨_, rfl, _, rfl, fun ps => ?_⟩⟩⟩
    beta_reduce
    split_ifs
    swap; · rfl
    refine ⟨_, rfl, fun pr => ?_⟩
    beta_reduce
    split_ifs
    swap; · rfl
    refine ⟨_, rfl, fun pt => ?_⟩
    refine twin_batch (g := Key.geo M h) (by omega)
      (fun ha => ⟨h1 3 _ (by omega) ha, Key.products_reads _ _ _ _ _ _ _ (h1 3 _ (by omega) ha)⟩)
      (fun m => h1 4 m (by omega)) (Key.products_asks _ _ _ _ _ _) (fun _ _ => ?_) _
    exact ⟨_, rfl, rfl⟩

/-! ## Coins -/

theorem Coins.mono : ∀ {c : Plan κ S α} {m n : ℕ}, Coins c m → m ≤ n → Coins c n
  | .deal _ _ c, _, _, h, hm => Coins.mono (c := c) h hm
  | .take c, _, _, h, hm => Coins.mono (c := c) h hm
  | .echo c, _, _, h, hm => Coins.mono (c := c) h hm
  | .show .., _, _, h, hm => fun o => Coins.mono (h o) hm
  | .list .., _, _, h, hm => fun o => Coins.mono (h o) hm
  | .coin .., _, _, h, hm => ⟨h.1.trans hm, fun r => Coins.mono (h.2 r) (Nat.sub_le_sub_right hm _)⟩
  | .sealed .., _, _, h, hm => fun o => Coins.mono (h o) hm
  | .pass _, _, _, _, _ => trivial
  | .stop, _, _, _, _ => trivial
theorem Coins.bind {k : α → Plan κ S β} {n : ℕ} (hk : ∀ a, Coins (k a) n) :
    ∀ {c : Plan κ S α} {m : ℕ}, Coins c m → Coins (c.bind k) (m + n)
  | .deal _ _ c, _, h => Coins.bind hk (c := c) h
  | .take c, _, h => Coins.bind hk (c := c) h
  | .echo c, _, h => Coins.bind hk (c := c) h
  | .show .., _, h => fun o => Coins.bind hk (h o)
  | .list .., _, h => fun o => Coins.bind hk (h o)
  | .coin .., _, h => ⟨h.1.trans (Nat.le_add_right _ _), fun r => (Coins.bind hk (h.2 r)).mono (by have := h.1; omega)⟩
  | .sealed .., _, h => fun o => Coins.bind hk (h o)
  | .pass a, _, _ => (hk a).mono (Nat.le_add_left _ _)
  | .stop, _, _ => trivial
theorem Coins.ite {P : Prop} [Decidable P] {c d : Plan κ S α} {n : ℕ} (hc : Coins c n) (hd : Coins d n) :
    Coins (if P then c else d) n := by split_ifs <;> assumption

section Batch
variable [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S}

theorem coins_fold {τ' : ℕ → S} {f K lo : ℕ} {a b : Ext S} {i len : ℕ} {u v : ℕ → Ext S} {y : Ext S}
    {k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} {m : ℕ} (hk : ∀ i r u v y, Coins (k i r u v y) m) :
    Coins (fold g pub τ' f K lo a b i len u v y k) (m + 1) :=
  fun _ _ => ⟨by omega, fun _ => Coins.ite trivial (hk _ _ _ _ _)⟩
theorem coins_folds {τ' : ℕ → S} {last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} {m : ℕ}
    (hl : ∀ i F G H, Coins (last i F G H) m) : ∀ fuel f i len u v y, Coins (foldsTo g pub τ' last fuel f i len u v y) (m + fuel)
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _ => Coins.ite (coins_fold fun _ _ _ _ _ => coins_folds hl fuel _ _ _ _ _ _)
      ((coins_fold fun _ _ _ _ _ => hl _ _ _ _).mono (by omega))
theorem coins_circ {K : γ → List (Show S × (Fin κ → Fq)) → Plan κ S α} {m : ℕ} (hK : ∀ a log, Coins (K a log) m) :
    ∀ (c : Circ κ S γ) (log), Coins (c.plan K log) m
  | .ret a, log => hK a log
  | .ask _ c, _ => fun o => coins_circ hK (c o) _
theorem coins_batch (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) : Coins (batch g pub n nC τ τ' c) 10 := by
  unfold batch
  refine Coins.ite trivial (coins_circ (fun a log => ?_) c _)
  simp only [check_to]
  unfold checkTo
  refine Coins.ite trivial fun _ => ⟨by omega, fun γ => coins_folds (m := 1) (fun i F G H => ?_) 8 _ _ _ _ _ _⟩
  exact ⟨le_rfl, fun _ _ => Coins.ite trivial trivial⟩
end Batch

/-- **Key generation reads at most 21 coins**: ten in each batch and one in the test of form. -/
theorem coins_key {E : Rho → Mat} {sl : Key.Slots L} : Coins (keySkeleton p E sl) 21 := by
  refine Coins.bind (n := 11) (fun o => ?_) (coins_batch (g := Key.geo p.M p.h) _ _ _ _ _)
  cases o with
  | none => trivial
  | some o =>
    refine fun _ => ⟨by omega, fun δ _ => Coins.ite (fun pr => Coins.ite (fun pt => ?_) trivial) trivial⟩
    refine Coins.bind (n := 0) (fun _ => ?_) (coins_batch (g := Key.geo p.M p.h) _ _ _ _ _)
    trivial

/-! ## Skeletons -/

/-- **The skeleton of key generation.** -/
theorem skeleton_key {E : Rho → Mat} {sl : Key.Slots L} (F : Key.Forms Fq[X] p.N p.M L.ℓ sl.d) (τ : ℕ → ℕ → Fq[X]) :
    (Plan.deal 0 0 (Key.plan sl p.N p.M p.h p.levels E (lanePoly 1) F (τ 1) (τ 2) (τ 3) (τ 4))).map (fun _ => ())
      (Key.Held.map fun _ => ()) = keySkeleton p E sl := by
  have e := Key.plan_natural Check.natural (0 : Fq[X] →ₗ[Fq] Unit) sl p.N p.M p.h p.levels E (lanePoly 1) F (τ 1) (τ 2) (τ 3) (τ 4)
  rw [LinearMap.zero_comp] at e
  exact congrArg (Plan.deal 0 0) e

/-- **The skeleton of a signing batch.** -/
theorem skeleton_sign (t : TaskNo p) (A : Mat) (τ τ' : ℕ → Fq[X]) :
    (signOn (lanePoly p.κ) t A τ τ').map (fun _ => ()) (fun o b => (o b).map fun _ => ()) =
      signOn (0 : _ →ₗ[Fq] Unit) t A 0 0 := by
  have e := signOn_map Check.natural Circuit.natural (lanePoly p.κ) (0 : Fq[X] →ₗ[Fq] Unit) t A τ τ'
  rw [LinearMap.zero_comp] at e
  exact e
end GyreHelped.Engine.Witness
