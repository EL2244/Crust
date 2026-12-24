import MoulinMajority.Threshold.Proof.Relay
/-! # The translation that takes the coordinator's last step is a layer, so a quantum adversary's gains pass through it -/
open Common Common.Hop Common.Threshold
noncomputable section
namespace MoulinMajority.Threshold
open Classical Function Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type}

theorem aside_low (ν) (p : Net G α) : aside ν (low p) = p := by
  unfold aside
  generalize (fun _ => none : (z : Empty) → Option (Nothing z)) = T
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem strip_run (A) : (stripLayer G).run A = (forming G).strip G.corrupt A := by
  funext ⟨u, st⟩
  refine Eq.trans (congrArg (aside _) ?_) (aside_low _ _)
  simp only [stripLayer, Scheme.Forming.strip, low, Common.via_map, Common.via_serve]
  rfl
theorem calls_low {c : Threshold.Move (scheme G) → Bool} {p : Net G α} {n} (h : Law.Calls c p n) :
    Law.Spends (onBelow c) (low p) n fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem strip_passes {A : Threshold.Adversary (forming G).scheme (Forgery (types G))} {v : Gains} {M : ℕ} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (v.under id (40 * (M + 2))).Bounds Threshold.Move.isOracle ((forming G).strip G.corrupt A) ∧
      Common.Sends Threshold.Move.isOracle ((forming G).strip G.corrupt A) (M + 2) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (stripLayer G) Threshold.Move.isOracle Threshold.Move.isOracle id fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (Sum.inl (Threshold.Move.oracle z)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  have own (c w) := (tools.owns _ _ _ _ _ _ _ _ (stripLayer G) Threshold.Move.isOracle c A M hM).1 (fun _ => True) w
  have few (x s) (u : ¬ Threshold.Move.isOracle x) := by simpa [u] using Coordinated.answer_calls (F := forming G) few_notes x s
  rw [← strip_run]
  exact ⟨p.1 ⟨⟨(), []⟩, fun _ => ((), [])⟩ A v _ (own _ 40 ⟨fun _ => trivial, fun x s u _ => calls_low (few x s u).1, fun _ _ _ => trivial⟩) hv,
    by simpa using p.2.1 A _ (own _ 1 ⟨fun _ => trivial, fun x s u _ => calls_low (few x s u).2, fun _ _ _ => trivial⟩)⟩
theorem coordinatedQuantum : UnforgeableCoordinatedQuantum := fun G M n d h level A ok hs hn hA hM => by
  obtain ⟨hv₀, hS₀⟩ := strip_passes ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h hA) hM
  obtain ⟨hv, hS⟩ := passes hv₀ hS₀
  have big : M ≤ 2 ^ 90 := by have := hs.2.2.2; omega
  intro N v B
  refine (coordinator_adds_nothing _ _ _ _ _ (forming G) (model G) _ _ level _).trans ((Forms.inOurGame G level _ ok).trans
    ((KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS
      (e := v.search 1 (4096 * N + 40 * (M + 2)) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) false).2.trans_eq ?_))
  · simp only [v, Gains.quantum, Gains.under, id, mul_zero, add_zero, one_mul]
    have : ((j + 40 * (M + 2) : ℕ) : ℝ) ≤ (4096 * N + 40 * (M + 2) : ℕ) := by exact_mod_cast Nat.add_le_add_right hj _
    refine max_le (sq_nonneg _) ?_
    gcongr
  · simp only [Gains.quantum, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + 1 * (40 * (M + 2)) + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum, Gains.under, id, mul_zero, add_zero]; exact_mod_cast this
  · rw [MoulinMajority.Forms.bound_eq]
    simp only [Gains.under, id, mul_zero, add_zero, one_mul]; rfl
theorem strip_above (G : Setup) : Hop.ShapedAbove (stripLayer G) Threshold.Move.isOracle Threshold.Move.isOracle (fun _ => ()) (fun _ => True) id 40 1 1 False := by
  have few (x s) (u : ¬ Threshold.Move.isOracle x) := by simpa [u] using Coordinated.answer_calls (F := forming G) few_notes x s
  have e : (Sum.elim Threshold.Move.isOracle fun _ : (stripLayer G).Z => true) = onBelow (Threshold.Move.isOracle (S := scheme G)) :=
    funext fun | .inl _ => rfl | .inr e => e.elim
  refine ⟨fun _ x => match x with
      | .oracle z => .ask (Sum.inl (Threshold.Move.oracle z)) .ret | x => Prod.fst <$> (stripLayer G).host x (⟨(), []⟩, fun _ => ((), [])),
    fun _ => True, ⟨fun s x u => ?_, fun t x k u => ?_⟩, ⟨fun _ => trivial, fun x s u _ => e ▸ calls_low (few x s u).1, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x s u _ => calls_low (few x s u).2, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  · cases x with
    | oracle z => rfl
    | _ => cases u
  · cases x with
    | oracle z => exact And.intro rfl ⟨le_rfl, fun _ => trivial⟩
    | _ => cases u
theorem coordinatedAlgorithm : CoordinatedForgerIsAlgorithm := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨sm, f, -⟩ := KeyOnly.shapes G κ
  obtain ⟨run, shape, u, fw⟩ := (f false).1
  refine Hop.Shaped.reduction (Hop.Shaped.comp le_rfl (strip_above G) (Hop.Shaped.comp le_rfl (Forms.above G) shape))
    (fun A => by rw [← strip_run]; exact (run _).trans ((Hop.composes ..).symm.trans (Hop.composes ..).symm)) rfl
    (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind u)) (Hop.small_of_kinds _ sm.1 fun x h => ?_) (Hop.small_const Common.Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (o' := Threshold.Move.isOracle) (fun x s h => ?_) (KeyOnly.Forwards.comp (fun x s h => ?_) fw), le_rfl⟩))
  · cases x with
    | oracle z => exact sm.2 (.online (.ora z)) rfl
    | _ => cases h
  · cases x with
    | oracle z => exact .inr ⟨.inl (.oracle z), rfl, rfl, rfl⟩
    | _ => cases h
  · cases x with
    | oracle z => exact .inr ⟨.inl (.online (.ora z)), rfl, rfl, rfl⟩
    | _ => cases h
end MoulinMajority.Threshold
