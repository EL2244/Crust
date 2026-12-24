import GyreHelped.Engine.Witness.RunPlan
import GyreHelped.Engine.Witness.Key
import GyreHelped.Engine.Proof.Key.Counts
import GyreHelped.Engine.Proof.Key.Generates
/-! # Key generation ends, in the clear

For each draw `k` of a key and a seed there is a tape of batch 1 on which the honest path of key generation, in the clear, with
every holder's key and every blind zero, ends in a pass that keeps `s₁` of the draw, the draw's seed `ρ` and
`t = A s₁ + s₂` (`ends_keyPlan`). The tape comes from the tape of ones, on which batch 1 has a result, through the bijection of
`Key.Generates`. -/
set_option maxRecDepth 4000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Gyre.Circuit (KeyDraw)

variable {κ : ℕ} {α : Type}

theorem log_length : ∀ {c : Circ κ (Fin κ → Fq) α} {n : ℕ}, c.Asks n → c.log.length = n
  | .ret _, n, h => by rw [show n = 0 from h]; rfl
  | .ask v k, n, h => by
    have := log_length (h.2 (v.map Show.value) (by simp))
    have h1 := h.1
    simp only [Circ.log, Circ.run, List.flatten_cons, List.length_append] at this ⊢
    omega

theorem pairs_le {S : Type} (l : List (Show S)) {m : ℕ} (h : ∀ x ∈ l, x.pairs.length ≤ m) :
    (l.map (·.pairs.length)).sum ≤ l.length * m := by
  simpa using List.sum_le_card_nsmul (l.map (·.pairs.length)) m (by simpa using h)

attribute [local irreducible] List.range Key.bits Key.trits in
theorem circuit_pairs (τ : ℕ → Fin 1 → Fq) : ∀ x ∈ (Key.circuit LinearMap.id τ).log, x.pairs.length ≤ 1 := by
  intro x hx
  simp only [Circ.log, Key.circuit, Circ.run, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
    List.mem_map] at hx
  rcases hx with (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩ <;> rfl

theorem products_pairs {L : Layer.LockField} (sl : Key.Slots L) (N : ℕ) (K : Fin N → Fin L.ℓ → Fin sl.d → Fin 1 → Fq)
    (base : Fin 256 → Fin sl.d → Fin 1 → Fq) (τ : ℕ → Fin 1 → Fq) :
    ∀ x ∈ (Key.products LinearMap.id sl N K base τ).log, x.pairs.length ≤ sl.d := by
  intro x hx
  simp only [Circ.log, Key.products, Circ.bind, Circ.run, List.flatten_cons, List.flatten_nil, List.append_nil] at hx
  obtain ⟨u, hu, rfl⟩ := List.mem_mapIdx.1 hx
  have hm := List.getElem_mem hu
  generalize (Key.prodShows sl N K base)[u] = y at hm
  simp only [Key.prodShows, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨i, -, p, -, c, -, rfl⟩ := hm
  simp [Key.Slots.mulShow]

theorem atZero_lanePolys {n h : ℕ} (u : Fin n → Fin 1 → Fq) :
    Key.atZero n (lanePolys ((List.ofFn u).map (·, h))) = fun i => u i 0 := by
  funext i
  have e := lanePoly_eval (κ := 1) (by simp [q]) (u i) 0
  rw [show lanePt (0 : Fin 1) = 0 by simp [lanePt]] at e
  simp [Key.atZero, lanePolys, List.getD_eq_getElem?_getD, e]

/-- Dealings of key generation that are all zero. -/
def zeroForms (S : Type) [Zero S] (N M ℓ d : ℕ) : Key.Forms S N M ℓ d := ⟨0, 0, 0, 0⟩

theorem laneTest_zero (levels : List ℕ) {ps : List Fq[X]} (h : ∀ P ∈ ps, P = 0) : Key.LaneTest levels ps := by
  have e : ∀ i, ps.getD i 0 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases hi : ps[i]? with
    | none => rfl
    | some P => exact h P (List.mem_of_getElem? hi)
  intro _ _ _ _ _ _
  rw [e, e, eval_zero, eval_zero]

theorem combine_zero (n : ℕ) (δ : Ext Fq) : combine (0 : Ext (Fin 1 → Fq)) 0 n δ = 0 := by
  funext k; simp [combine, Ext.scale]

/-- What key generation keeps on the lane, for the draw `k` and zero keys: `s₁`, zero `σ` and levels, `ρ` and `t`. -/
def keptLane {L : Layer.LockField} (sl : Key.Slots L) (N : ℕ) (E : Rho → Mat) (k : KeyDraw) :
    Key.Held (Fin 1 → Fq) N L.ℓ sl.d :=
  ⟨fun i _ => modq k.key.1 i, 0, 0, k.2.2, image (E k.2.2) k.key⟩

variable {c₀ : Ext Fq}

theorem ends_rest (hc : ∀ j : ℕ, j ≤ 32 → c₀ ≠ Ext.of (j : Fq)) {L : Layer.LockField} (sl : Key.Slots L) {N : ℕ}
    (hN : N ≤ 1024) (hd : sl.d ≤ 32) (M h : ℕ) (levels : List ℕ) (E : Rho → Mat) (k : KeyDraw) (o : Key.Out1 (Fin 1 → Fq)) :
    Ends c₀ (Key.rest sl N M h levels E LinearMap.id (zeroForms _ N M L.ℓ sl.d) 0 0 (some (o.drawn k))) (keptLane sl N E k) := by
  have hfl : Key.flat (0 : Fin N → Fin L.ℓ → Fin sl.d → Fin 1 → Fq) = 0 := by
    funext u; unfold Key.flat; split_ifs <;> rfl
  have h1 (δ : Ext Fq) : (zeroForms (Fin 1 → Fq) N M L.ℓ sl.d).shareComb δ = 0 := by
    simp [Key.Forms.shareComb, zeroForms, hfl, combine_zero]
  have h2 (l : ℕ) (δ : Ext Fq) : (zeroForms (Fin 1 → Fq) N M L.ℓ sl.d).levelComb l δ = 0 := by
    simp [Key.Forms.levelComb, zeroForms, hfl, combine_zero]
  have hρ : Key.atZero 32 (lanePolys ((List.ofFn (o.drawn k).rho).map (·, h))) = fun b => ((k.2.2 b).val : Fq) :=
    atZero_lanePolys _
  have hρ' : Key.rhoOf (Key.atZero 32 (lanePolys ((List.ofFn (o.drawn k).rho).map (·, h)))) = k.2.2 := by
    rw [hρ]; exact Key.generates.2.1 k
  unfold Key.rest Key.formPlan
  refine .list (fun _ _ => Nat.zero_le _) (.coin (.echo (.list (fun _ _ => Nat.zero_le _) ?_)))
  beta_reduce
  rw [if_pos (laneTest_zero _ (by
    intro P hP
    simp only [lanePolys, h1, h2, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_ofFn] at hP
    obtain ⟨y, ⟨z, ⟨i, rfl⟩, rfl⟩ | ⟨l, -, z, ⟨i, rfl⟩, rfl⟩, rfl⟩ := hP <;> simp))]
  refine .sealed (fun _ _ => Nat.zero_le _) ?_
  beta_reduce
  rw [if_pos (by
    intro b
    rw [hρ, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (k.2.2 b).2)]
  rw [hρ']
  refine .sealed (fun _ _ => Nat.zero_le _) ?_
  beta_reduce
  have hcount : N * 256 * sl.d ≤ 2 ^ 23 := calc
    N * 256 * sl.d ≤ 1024 * 256 * 32 := by gcongr
    _ = 2 ^ 23 := by norm_num
  have hlog := log_length (Key.products_asks (LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] _) sl N
    (zeroForms (Fin 1 → Fq) N M L.ℓ sl.d).key (sl.baseAt (E k.2.2) (o.drawn k).s1) 0)
  refine (ends_batch (Key.geo M h) (by simp [q]) hc _ _ _ _ _ (by omega) (by rw [hlog]; omega) ?_).bind ?_
  · refine (pairs_le _ (products_pairs sl N _ _ _)).trans ?_
    rw [hlog]
    calc N * 256 * sl.d * sl.d ≤ 2 ^ 23 * 32 := by gcongr
      _ ≤ 16 ^ 8 := by norm_num
  refine .echo ?_
  have hσ : Key.sigmaOf sl N (Key.products LinearMap.id sl N (zeroForms (Fin 1 → Fq) N M L.ℓ sl.d).key
      (sl.baseAt (E k.2.2) (o.drawn k).s1) 0).run.2 = 0 := by
    funext i m c
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Key.products_run]
    simp [Key.Slots.mulShow, zeroForms, Function.comp_def]
  have ht : Key.atZero (6 * 256) (lanePolys ((List.ofFn (Gyre.Circuit.matAct (E k.2.2) (o.drawn k).s1 +
      (o.drawn k).s2)).map (·, h))) = image (E k.2.2) k.key := by
    rw [atZero_lanePolys]
    have e := Key.matAct_map (LinearMap.proj (R := Fq) (φ := fun _ : Fin 1 => Fq) 0) (E k.2.2) (o.drawn k).s1
    funext i
    rw [Pi.add_apply, Pi.add_apply, image, ← Key.generates.2.2, Pi.add_apply]
    congr 1
  rw [hσ, ht]
  exact .pass _

/-- **Key generation ends**, in the clear, with the key and seed of any draw. -/
theorem ends_keyPlan (hc : ∀ j : ℕ, j ≤ 32 → c₀ ≠ Ext.of (j : Fq)) (k : KeyDraw) : ∃ τ : Key.Tape,
    ∀ {L : Layer.LockField} (sl : Key.Slots L) {N : ℕ}, N ≤ 1024 → sl.d ≤ 32 → ∀ (M h : ℕ) (levels : List ℕ) (E : Rho → Mat),
      Ends c₀ (Key.plan sl N M h levels E LinearMap.id (zeroForms _ N M L.ℓ sl.d) (Key.clear τ) 0 0 0) (keptLane sl N E k) := by
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  obtain ⟨τ₀, h₀⟩ := Key.premisesExist.2
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h₀
  refine ⟨(Ψ (τ₀, k)).1, fun sl N hN hd M h levels E => .take ?_⟩
  have hlog := log_length (Key.circuit_asks (LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] _) (Key.clear (Ψ (τ₀, k)).1))
  have hb := ends_batch (c₀ := c₀) (Key.geo M h) (by simp [q]) hc Key.tapeLen Key.showLen (Key.clear (Ψ (τ₀, k)).1) 0
    (Key.circuit LinearMap.id (Key.clear (Ψ (τ₀, k)).1)) (by norm_num [Key.tapeLen, Key.showLen])
    (by rw [hlog]; norm_num [Key.tapeLen, Key.showLen])
    ((pairs_le _ (circuit_pairs _)).trans (by rw [hlog]; norm_num [Key.showLen]))
  rw [(hΨ τ₀ k).2.1, ho] at hb
  exact hb.bind (ends_rest hc sl hN hd M h levels E k o)
end GyreHelped.Engine.Witness
