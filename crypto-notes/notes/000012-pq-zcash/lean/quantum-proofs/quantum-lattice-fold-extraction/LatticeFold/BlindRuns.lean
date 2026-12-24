import LatticeFold.ShortResponses
/-! Provers whose responses vanish on the first block: the reductions to Module-LWE do not see the challenge. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

section
variable {E X Lb O : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype X] [Fintype O]
  (I : Submodule ℂ E) (Z : X → Prop)
/-- From a state in J, the adversary stays in I and sends only values with the property Z. -/
def Adv.Within : {k : ℕ} → Submodule ℂ E → Adv E X Lb k → Prop
  | _, _, .done _ => True
  | _, J, .move _ _ K _ B nx => ∀ h, (∀ x ∈ J, K h x ∈ I) ∧ (∀ o, ∀ x ∈ I, B h o x ∈ I) ∧
      (∀ o, ¬ Z o → ∀ x ∈ I, B h o x = 0) ∧ (nx h).Within I
variable {I Z}
theorem Adv.Within.val {V V' : Lb → X → Prop} (hV : ∀ u o, Z o → (V u o ↔ V' u o)) (g : ℕ → X → O) {k : ℕ}
    (a : Adv E X Lb k) : ∀ J, a.Within I Z J → ∀ x ∈ J, a.val V g x = a.val V' g x := by
  induction a with
  | done => exact fun _ _ _ _ => rfl
  | @move k H fin K U B nx ih =>
    intro J w x hx
    simp only [Adv.val]
    refine sum_congr rfl fun h _ => ?_
    obtain ⟨a, b, c, d⟩ := w h
    have y := a x hx
    cases U h with
    | none => exact ih h I d _ y
    | some u =>
      refine sum_congr rfl fun o _ => ?_
      have e : proj (B h) (fun z => V' u z ∧ g k z = o) (K h x) = proj (B h) (fun z => V u z ∧ g k z = o) (K h x) := by
        simp only [proj, LinearMap.sum_apply, sum_filter]
        refine sum_congr rfl fun z _ => ?_
        by_cases q : Z z
        · simp only [hV u z q]; congr
        · split_ifs <;> simp [c z q _ y]
      rw [e]
      refine ih h I d _ ?_
      rw [proj, LinearMap.sum_apply]
      exact I.sum_mem fun z _ => b z _ y
theorem Adv.Within.cut (j : ℕ) (Y : X → Prop) {k : ℕ} (a : Adv E X Lb k) : ∀ J, a.Within I Z J → (a.cut j Y).Within I Z J := by
  induction a with
  | done => exact fun _ _ => trivial
  | @move k H fin K U B nx ih =>
    refine fun J w h => ⟨(w h).1, (w h).2.1, (w h).2.2.1, ?_⟩
    beta_reduce
    split_ifs
    exacts [trivial, trivial, ih h I (w h).2.2.2]
theorem viewer_stays (T₀ T₁ : E →ₗ[ℂ] E) : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (u : Fin n → Lb) (B : Fin n → X → E →ₗ[ℂ] E),
    (∀ j, ∀ x ∈ I, P j x ∈ I) → (∀ j o, ∀ x ∈ I, B j o x ∈ I) → (∀ j o, ¬ Z o → ∀ x ∈ I, B j o x = 0) →
    (viewer T₀ T₁ P u B).Within I Z I
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, p, b, z => fun h => ⟨fun x hx => by cases h; exacts [I.sub_mem hx (p 0 x hx), p 0 x hx], b 0, z 0, by
    cases h
    exacts [trivial, viewer_stays T₀ T₁ _ _ _ (fun j => p j.succ) (fun j => b j.succ) fun j => z j.succ]⟩
theorem joined_stays {H : Type} [Fintype H] (ψ : E) (c : H → ℝ) {n : ℕ} (a : H → Plan E X Lb n) (v : ∀ h, (a h).v ∈ I)
    (p : ∀ h j, ∀ x ∈ I, (a h).P j x ∈ I) (b : ∀ h j o, ∀ x ∈ I, (a h).B j o x ∈ I)
    (z : ∀ h j o, ¬ Z o → ∀ x ∈ I, (a h).B j o x = 0) : (joined ψ c a).Within I Z ⊤ := by
  cases n with
  | zero => trivial
  | succ n =>
    rintro ⟨h, s⟩
    have k := fun x => show prepare ψ (c h) (a h).v x ∈ I from I.smul_mem _ (I.smul_mem _ (v h))
    refine ⟨fun x _ => ?_, b h 0, z h 0, ?_⟩ <;> cases s
    exacts [I.sub_mem (k x) (p h 0 _ (k x)), p h 0 _ (k x), trivial,
      viewer_stays _ _ _ _ _ (fun j => p h j.succ) (fun j => b h j.succ) fun j => z h j.succ]
end

/-- The first stage and the forks depend on the protocol only through acceptance, the seeds and the labels. -/
theorem plan_congr {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A) (P : Proto 𝕊 μ0 ε)
    (g : Run.good { 𝔯 with P := P } = 𝔯.good) (a : P.cls = 𝔯.P.cls) (b : P.ch = 𝔯.P.ch) (c : P.U = 𝔯.P.U) (i l) :
    Run.plan { 𝔯 with P := P } i l = 𝔯.plan i l := by
  have ac : Run.accAt { 𝔯 with P := P } = 𝔯.accAt := by unfold Run.accAt; rw [g]
  have st : Run.stale { 𝔯 with P := P } = 𝔯.stale := by unfold Run.stale; rw [ac]; rfl
  have se : Run.second { 𝔯 with P := P } = 𝔯.second := by unfold Run.second; rw [g]; simp only [a]; rfl
  have am : Run.Amp { 𝔯 with P := P } = 𝔯.Amp := by unfold Run.Amp; rw [ac, se]; rfl
  have fo : Run.forkEq { 𝔯 with P := P } = 𝔯.forkEq := by unfold Run.forkEq Run.fork; rw [am, se]; rfl
  have ho : Run.holds { 𝔯 with P := P } = 𝔯.holds := by unfold Run.holds; rw [g]; rfl
  have pa : Run.pair { 𝔯 with P := P } = 𝔯.pair := by unfold Run.pair Proto.c; simp only [b]
  have ba : Run.back { 𝔯 with P := P } = 𝔯.back := by unfold Run.back; rw [ho, fo]
  have sa : Run.staleAny { 𝔯 with P := P } = 𝔯.staleAny := by unfold Run.staleAny; rw [st]
  unfold Run.plan
  rw [ho, fo, am, pa, ba, sa]
  simp only [c]
  rfl

variable {𝕊 : Sets} {R : Type} [CommRing R] {p h f Q m n t : ℕ} {c : Cyc R 𝕊.Rg p h f Q} {μ0 γ : ℝ} {ε : Fin 𝕊.r → ℝ}
  {A K : Type} [Fintype A] [Fintype K] {w : K → ℝ} {𝔯 : Keys 𝕊 K m n t → Run (𝕊.lattice m n t) μ0 ε A} {q : ℕ}
  {μ2 : Idx m n t → R} {τ β : ℝ} {op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R}
variable (c w 𝔯 q μ2 τ β op) in
/-- The extractor's registers have a state of weight 1, and from each state every reduction has the advantage 0. -/
def Blind (χ : Noise γ) (ϱ : ℝ) : Prop := (∃ ψ : Big (𝕊.lattice m n t) A q, ‖ψ‖ = 1) ∧
  ∀ ψ i j s e r, c.advM χ (c.reduction χ (attack w 𝔯 q μ2 τ β op ψ i) ϱ j s e r) = 0
theorem blind_core (χ : Noise γ) (H : Lattice c 𝔯 μ2 τ β op) (κ₀ : K)
    (hp : ∀ κ M i l, HEq (((𝔯 (κ, M)).setq q).plan i l) (((𝔯 (κ, 0)).setq q).plan i l))
    (out : ∀ κ a j, ((𝔯 κ).out a).2.2 (.inl j) = 0) (ϱ) : Blind c w 𝔯 q μ2 τ β op χ ϱ := by
  refine ⟨start_exists (𝔯 (κ₀, 0)) q, fun ψ i j s e r => ?_⟩
  have same : ∀ M, (attack w 𝔯 q μ2 τ β op ψ i).a M = (attack w 𝔯 q μ2 τ β op ψ i).a 0 :=
    fun M => congrArg (joined ψ _) (funext fun z => eq_of_heq (hp z.1 M i z.2))
  let I : Submodule ℂ (Big (𝕊.lattice m n t) A q) :=
    { carrier := {x | ∀ a : (𝕊.lattice m n t).Prf, (¬ ∀ j, a.2.2 (.inl j) = 0) → x a = 0}
      add_mem' := fun p q a k => by rw [PiLp.add_apply, p a k, q a k, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ p a k => by rw [PiLp.smul_apply, p a k, smul_zero] }
  have hb : ∀ f, ∀ x ∈ I, blk f x ∈ I := fun f x p a k => by rw [blk_ap, p a k, map_zero]
  have W : ((attack w 𝔯 q μ2 τ β op ψ i).a 0).Within I (fun o => ∀ j, o.1 (.inl j) = 0) ⊤ :=
    joined_stays _ _ _ (fun z a k => by
        have : ((𝔯 (z.1, 0)).setq q).holds a = 0 := Run.diag_none _ fun _ b e => k (e.2 ▸ out _ b.1)
        simp only [Run.plan, col_ap, this, ite_self]; rfl)
      (fun _ _ => hb _) (fun _ _ _ => hb _) fun z j o no x hx => PiLp.ext fun a => by
        refine (blk_ap _ x a).trans ?_
        by_cases k : ∀ j, a.2.2 (.inl j) = 0
        · rw [Run.diag_none _ (p := fun s b => ((𝔯 (z.1, 0)).setq q).pair a j s b = o) fun s b e => no fun j => by
            rw [← e]; exact sub_eq_zero.2 ((k j).trans (out _ b.1 j).symm), mul_zero, zero_mul]; rfl
        · exact (congrArg _ (hx a k)).trans (map_zero _)
  have V : ∀ M u o, (∀ j, o.1 (.inl j) = 0) → (c.valid (attack w 𝔯 q μ2 τ β op ψ i) M u o ↔
      c.valid (attack w 𝔯 q μ2 τ β op ψ i) 0 u o) := fun M u o z => by
    have a : (fun j => c.red ((op o).1 (.inl j))) = 0 := funext fun j => (congrFun (congrArg Prod.fst (H.lift o)) _).trans (z j)
    simp only [Cyc.valid, Cyc.Opens, attack, Cyc.com, a, Matrix.mulVec_zero]
  have E : ∀ M σ l, c.expt χ (attack w 𝔯 q μ2 τ β op ψ i) ϱ j s e M σ l
      = c.expt χ (attack w 𝔯 q μ2 τ β op ψ i) ϱ j s e 0 σ l := fun M σ l => by
    fin_cases e <;> simp only [Cyc.expt, Cyc.run, same M]
    exacts [W.val (V M) _ _ _ _ trivial, W.val (V M) _ _ _ _ trivial, (W.cut _ _ _ _).val (V M) _ _ _ _ trivial]
  obtain ⟨φ, e⟩ : ∃ φ : _ → _ → ℝ, ∀ M σ l, c.expt χ (attack w 𝔯 q μ2 τ β op ψ i) ϱ j s e M σ l = φ σ l := ⟨_, E⟩
  unfold Cyc.reduction Cyc.rowTest Cyc.planted
  simp only [e]
  exact c.advM_blind χ _

/-- If the columns vanish on the first block, the honest prover's forks are the same under all keys. -/
theorem lat_plan {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q k m n t : ℕ} {c : Cyc R Rp p h f Q}
    {Ω Dg : Type} [Fintype Ω] [Nonempty Ω] [Fintype Dg] {τ β : ℝ} (s : Seeds c Ω τ) (H : _ → Dg) (L)
    (w : Option (Fin k) → Idx m n t → Rp) (hw : ∀ i j, w i (.inl j) = 0) (τ0 β0 τ1 β1) :
    (∀ M a j, ((latRun s β H L M w τ0 β0 τ1 β1).out a).2.2 (.inl j) = 0) ∧ ∀ M i l,
      HEq ((latRun s β H L M w τ0 β0 τ1 β1).plan i l) ((latRun s β H L 0 w τ0 β0 τ1 β1).plan i l) := by
  have cm : ∀ (M : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (z : Idx m n t → Rp), (∀ j, z (.inl j) = 0) → Cyc.com M z = Cyc.com 0 z :=
    fun M z e => by simp only [Cyc.com, show (fun j => z (.inl j)) = 0 from funext e, Matrix.mulVec_zero]
  have o : ∀ M a j, ((latRun s β H L M w τ0 β0 τ1 β1).out a).2.2 (.inl j) = 0 := fun M a j => by simp [latRun, hw]
  refine ⟨o, fun M i l => ?_⟩
  have a : latHead (Ω := Ω) H M w = latHead H 0 w := by simp only [latHead, cm M _ (hw _)]
  have b : HEq (latQuery (Ω := Ω) H M w).adv (latQuery (Ω := Ω) H 0 w).adv := by
    rw [show latQuery (Ω := Ω) H M w = latQuery H 0 w by simp only [latQuery, a]]
  have e : latRun s β H L M w τ0 β0 τ1 β1 = { latRun s β H L 0 w τ0 β0 τ1 β1 with P := latProto s β H L M } := by
    simp only [latRun, a, cm M _ (hw _)]; congr 1; exact eq_of_heq b
  rw [e]
  exact heq_of_eq (plan_congr (latRun s β H L 0 w τ0 β0 τ1 β1) (latProto s β H L M) (funext fun x => propext (and_congr_left' (and_congr_right'
    (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' (Eq.congr_left (cm M _ (o 0 x.1))))))))))) rfl rfl rfl i l)
end LatticeFold
