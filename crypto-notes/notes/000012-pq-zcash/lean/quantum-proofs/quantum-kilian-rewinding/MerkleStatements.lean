import QuantumRewinding.BindingProver
/-! Kilian's protocol and interactive BCS with Merkle trees: instance, soundness, knowledge, completeness, the honest
prover under any hash, and a broken hash. -/
open Finset QuantumRewinding
noncomputable section
namespace KilianRewinding
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (I : IOP) {Dg : Type} [Fintype Dg] [Inhabited Dg] (dec : Dg × Dg → I.Sym)

/-- Every IOP, hash and quantum prover give an argument that meets the hypotheses of main_form. -/
theorem merkle_instance (h : Dg × Dg → Dg) (P : I.Prover E Dg) : (IOP.compile h dec P).Hyp ∧
    (IOP.compile h dec P).k = Nat.clog 2 I.N + 1 ∧ ∀ i, ((IOP.compile h dec P).pl i).card = I.ℓ i :=
  ⟨IOP.compile_hyp h dec P, rfl, IOP.compile_card h dec P⟩

/-- Soundness.  If the IOP has soundness error ε for L, the argument accepts an instance outside L with probability at
most ε + ζ + Jrk·Clp/2 + Col, for games and a collision finder with the stated numbers of runs. -/
theorem merkle_soundness {Key : Type} [Fintype Key] (w : Key → ℝ) (w0 : ∀ κ, 0 ≤ w κ) (w1 : ∑ κ, w κ = 1)
    (h : Key → Dg × Dg → Dg) (P : Key → I.Prover E Dg) {L : I.X → Prop} {ε : ℝ} (ε0 : 0 ≤ ε) (s : I.Sound L ε)
    {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) {J : ℕ} (hJ : J = ⌈Real.logb (5 / 4) (2 * I.r * I.t / ζ)⌉₊) :
    ∃ (C : ℕ) (n : ℕ → ℕ),
      (∀ κ (U : (IOP.compile (h κ) dec (P κ)).Unitaries),
        PRuns U.gates ⌊1 + 320 * J ^ 2 * I.r * (∑ i ∈ range I.r, (I.ℓ i : ℝ)) / ζ⌋₊ (fun u => u.pre ζ J C n I.r) ∧
        ∀ i < I.r, ∀ j < J, ∀ l, GRuns U.gates ⌊420 * J ^ 2 * I.r * (∑ i ∈ range I.r, (I.ℓ i : ℝ)) / ζ⌋₊
          fun u => u.game ζ J C n i j l) ∧
      (∀ κ, ∀ i < I.r, ∀ j l, Game.Valid (h κ) (Arg.cgame (IOP.compile_hyp (h κ) dec (P κ)) ζ J C n i j l)) ∧
      ∀ ψ, ‖ψ‖ = 1 → ∀ Clp : ℝ, 0 ≤ Clp → (∀ i < I.r, ∀ j < J, ∀ l < I.links,
          ∑ κ, w κ * Game.diff (Arg.cgame (IOP.compile_hyp (h κ) dec (P κ)) ζ J C n i j l) ψ ≤ Clp) →
        ∑ κ, w κ * (IOP.compile (h κ) dec (P κ)).real (fun m => ¬ L m.1) ψ ≤ ε + ζ + 1 / 2 * J * I.r * I.links * Clp
          + ∑ κ, w κ * (Arg.pre (IOP.compile_hyp (h κ) dec (P κ)) ζ J C n I.r).pr Arg.coll ψ := by
  obtain ⟨C, n, par, a, -, b, c⟩ := main_core (k := I.links) w w0 w1 _ (fun κ => IOP.compile_hyp (h κ) dec (P κ)) I.r1 I.t1
    (fun i _ => (I.len i).1) (fun κ => ⟨rfl, rfl, rfl, IOP.compile_card _ _ _⟩) ζ0 ζ1 hJ
  refine ⟨C, n, a, b, fun ψ hψ Clp c0 k => ?_⟩
  have d := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left
    ((Prog.pr_mono (Arg.pre (IOP.compile_hyp (h κ) dec (P κ)) ζ J C n I.r)
      (A := fun s => (Arg.iop s ∧ Arg.acc s.1 s.2.2) ∧ ¬ L s.1.1) (fun _ e => ⟨e.1.1, e.2⟩) ψ).trans
      (IOP.pre_bound (h κ) dec (P κ) (fun _ _ => true) _ (s.prob ε0) (par κ) hψ)) (w0 κ)
  rw [← sum_mul, w1] at d
  have e := (c ψ hψ Clp c0 k fun _ m => ¬ L m.1).trans d
  rw [one_mul, sub_le_iff_le_add, sub_le_iff_le_add, sub_le_iff_le_add] at e
  exact e.trans_eq (by ring)

/-- Straight-line knowledge.  β is a bit of the transcript, and Arg.only β demands it.  P' ends with an accepted transcript
that has the bit, and the IOP's extractor finds a witness in its strings, nearly as often as the argument accepts with it. -/
theorem merkle_knowledge {Key W : Type} [Fintype Key] (w : Key → ℝ) (w0 : ∀ κ, 0 ≤ w κ) (w1 : ∑ κ, w κ = 1)
    (h : Key → Dg × Dg → Dg) (P : Key → I.Prover E Dg) {Rel : I.X → W → Prop} {ext : I.X → I.Strs → I.Coins → W} {ε : ℝ}
    (s : I.Knows Rel ext ε) (β : I.Msg Dg → I.Tr Dg → Bool) {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) {J : ℕ}
    (hJ : J = ⌈Real.logb (5 / 4) (2 * I.r * I.t / ζ)⌉₊) : ∃ (C : ℕ) (n : ℕ → ℕ),
      (∀ κ m ω, Arg.acc (A := (IOP.compile (h κ) dec (P κ)).only β) m ω
        ↔ β m ω = true ∧ Arg.acc (A := IOP.compile (h κ) dec (P κ)) m ω) ∧
      (∀ κ (U : ((IOP.compile (h κ) dec (P κ)).only β).Unitaries),
        PRuns U.gates ⌊1 + 320 * J ^ 2 * I.r * (∑ i ∈ range I.r, (I.ℓ i : ℝ)) / ζ⌋₊ (fun u => u.pre ζ J C n I.r) ∧
        ∀ i < I.r, ∀ j < J, ∀ l, GRuns U.gates ⌊420 * J ^ 2 * I.r * (∑ i ∈ range I.r, (I.ℓ i : ℝ)) / ζ⌋₊
          fun u => u.game ζ J C n i j l) ∧
      (∀ κ, ∀ i < I.r, ∀ j l, Game.Valid (h κ) (Arg.cgame ((IOP.compile_hyp (h κ) dec (P κ)).only β) ζ J C n i j l)) ∧
      ∀ ψ, ‖ψ‖ = 1 → ∀ Clp : ℝ, 0 ≤ Clp → (∀ i < I.r, ∀ j < J, ∀ l < I.links,
          ∑ κ, w κ * Game.diff (Arg.cgame ((IOP.compile_hyp (h κ) dec (P κ)).only β) ζ J C n i j l) ψ ≤ Clp) →
        ∀ 𝒢 : Key → I.Msg Dg → Prop,
          ∑ κ, w κ * ((IOP.compile (h κ) dec (P κ)).only β).real (𝒢 κ) ψ - ε - ζ - 1 / 2 * J * I.r * I.links * Clp
              - ∑ κ, w κ * (Arg.pre ((IOP.compile_hyp (h κ) dec (P κ)).only β) ζ J C n I.r).pr Arg.coll ψ
            ≤ ∑ κ, w κ * (Arg.pre ((IOP.compile_hyp (h κ) dec (P κ)).only β) ζ J C n I.r).pr (fun s =>
              (Arg.acc s.1 s.2.2 ∧ 𝒢 κ s.1) ∧
              Rel s.1.1 (ext s.1.1 (IOP.strs (h κ) dec (P κ) s) (IOP.coins (h κ) dec (P κ) s))) ψ := by
  obtain ⟨C, n, par, a, -, b, c⟩ := main_core (k := I.links) w w0 w1 (fun κ => (IOP.compile (h κ) dec (P κ)).only β)
    (fun κ => (IOP.compile_hyp (h κ) dec (P κ)).only β) I.r1 I.t1 (fun i _ => (I.len i).1) (fun κ => ⟨rfl, rfl, rfl, IOP.compile_card (h κ) dec (P κ)⟩) ζ0 ζ1 hJ
  refine ⟨C, n, fun κ => (IOP.compile (h κ) dec (P κ)).only_acc β, a, b, fun ψ hψ Clp c0 k 𝒢 => ?_⟩
  have d := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (Prog.pr_split
    (Arg.pre ((IOP.compile_hyp (h κ) dec (P κ)).only β) ζ J C n I.r) (A := fun s => (Arg.iop s ∧ Arg.acc s.1 s.2.2) ∧ 𝒢 κ s.1)
    (B := fun s => (Arg.acc s.1 s.2.2 ∧ 𝒢 κ s.1) ∧
      Rel s.1.1 (ext s.1.1 (IOP.strs (h κ) dec (P κ) s) (IOP.coins (h κ) dec (P κ) s)))
    (fun s a => or_iff_not_imp_left.2 fun b => ⟨by
      have := a.1.1
      simp only [Arg.iop, (((IOP.compile (h κ) dec (P κ)).only_acc β s.1 s.2.2).1 a.1.2).1, if_true] at this
      exact this, fun c => b ⟨⟨a.1.2, a.2⟩, c⟩⟩)
    (IOP.pre_bound (h κ) dec (P κ) β _ s (par κ) hψ)) (w0 κ)
  simp only [mul_add, sum_add_distrib, ← sum_mul, w1, one_mul] at d
  have e := (c ψ hψ Clp c0 k 𝒢).trans d
  rw [← sub_le_iff_le_add] at e
  exact le_of_eq_of_le (by ring) e

/-- Completeness.  The prover that commits to the strings of an IOP prover F and opens them is accepted at least as
often as F, under any hash. -/
theorem merkle_completeness (h : Dg × Dg → Dg) (enc : I.Sym → Dg × Dg) (hd : ∀ a, dec (enc a) = a) (x : I.X)
    (F : I.Coins → I.Strs) (c : I.Causal F) :
    I.acc x F ≤ (IOP.compile h dec (IOP.committer h enc x F)).real (fun m => m.1 = x) 1 :=
  IOP.committer_real h dec enc hd x F fun i ρ ρ' e => by rw [IOP.rootOf, IOP.rootOf, c i ρ ρ' e]

/-- The terms for the hash can vanish though the hash has collisions.  For that prover, under any hash, every game has
difference 0, the collision finder fails, and P' is accepted at most ζ less often than F. -/
theorem merkle_honest (h : Dg × Dg → Dg) (enc : I.Sym → Dg × Dg) (hd : ∀ a, dec (enc a) = a) (x : I.X)
    (F : I.Coins → I.Strs) (c : I.Causal F) {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) {J : ℕ}
    (hJ : J = ⌈Real.logb (5 / 4) (2 * I.r * I.t / ζ)⌉₊) : ∃ (C : ℕ) (n : ℕ → ℕ),
      (∀ i < I.r, ∀ j l, Game.diff (Arg.cgame (IOP.compile_hyp h dec (IOP.committer h enc x F)) ζ J C n i j l) 1 = 0) ∧
      (Arg.pre (IOP.compile_hyp h dec (IOP.committer h enc x F)) ζ J C n I.r).pr Arg.coll 1 = 0 ∧
      I.acc x F - ζ ≤ (Arg.pre (IOP.compile_hyp h dec (IOP.committer h enc x F)) ζ J C n I.r).pr
        (fun s => Arg.iop s ∧ s.1.1 = x) 1 := by
  obtain ⟨C, n, par, -, -, -, k⟩ := main_core (k := I.links) (fun _ : Unit => 1) (fun _ => zero_le_one) (by simp) _
    (fun _ => IOP.compile_hyp h dec (IOP.committer h enc x F)) I.r1 I.t1 (fun i _ => (I.len i).1)
    (fun κ => ⟨rfl, rfl, rfl, IOP.compile_card _ _ _⟩) ζ0 ζ1 hJ
  have b := IOP.committer_binds h dec enc hd x c
  have g := fun i hi j l => b.game (IOP.compile_hyp h dec _) (par ()) (i := i) hi j l 1
  have d := b.coll (IOP.compile_hyp h dec _) (par ()) 1
  have k := k 1 norm_one 0 le_rfl (fun i hi j _ l _ => by simp [g i hi]) fun _ m => m.1 = x
  simp only [univ_unique, sum_singleton, one_mul, mul_zero, sub_zero] at k
  exact ⟨C, n, g, d, (sub_le_sub_right (merkle_completeness I dec h enc hd x F c) ζ).trans
    (((sub_zero _).symm.trans (congrArg _ d.symm)).trans_le (k.trans (Prog.pr_mono _ (fun _ e => ⟨e.1.1, e.2⟩) 1)))⟩

/-- A broken hash.  An IOP of soundness error 1/2 compiles under a constant hash to an argument that always accepts a
false instance. -/
theorem merkle_broken : guessIOP.Sound (fun _ => False) (1 / 2) ∧ ∃ P : guessIOP.Prover ℂ Bool,
    1 ≤ (IOP.compile (fun _ => false) Prod.fst P).real (fun _ => True) 1 := by
  refine ⟨guess_sound, _, le_trans ?_ ((IOP.committer_real (I := guessIOP) (fun _ => false) Prod.fst (fun a => (a, a))
    (fun _ => rfl) () (fun ρ _ _ => ρ (0 : Fin 1)) fun _ _ _ _ => rfl).trans_eq
      (congrArg (Arg.real _ · 1) (funext fun _ => eq_true rfl)))⟩
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card (s := univ) fun ρ _ =>
    (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, beq_self_eq_true (α := Bool) _⟩)) (by positivity))
  show (1 : ℝ) = (Fintype.card (Fin 1 → Bool) : ℝ) / (Fintype.card Bool : ℝ) ^ 1
  simp

end KilianRewinding
