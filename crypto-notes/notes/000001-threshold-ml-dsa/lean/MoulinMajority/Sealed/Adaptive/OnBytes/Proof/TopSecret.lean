import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Top
import MoulinMajority.Sealed.Adaptive.Proof.Silent
/-! # From the steps of the proof to the claims on keys and shares -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions (types Room)
open MoulinMajority.Sealed.Silent (lall lany lserve lrun lmapfst)
open Shared.Games Moulin.Proof
set_option exponentiation.threshold 6000
variable {G : Setup} {V : Type} {D : Form G V}

theorem leaves_right {G' Z Z₀ β : Type} {RG : G' → Type} {W : Z → Type} {W₀ : Z₀ → Type} {P : β → Prop} :
    ∀ (p : Prog (G' ⊕ Z) (Two RG W) β), Leaves P p → Leaves P (right (V₀ := W₀) p)
  | .ret _, h => h
  | .draw _ k, h => fun b => leaves_right (k b) (h b)
  | .ask (.inl _) k, h => fun r => leaves_right (k r) (h r)
  | .ask (.inr _) k, h => fun r => leaves_right (k r) (h r)
/-- The reduction for keys and shares never outputs a forgery. -/
theorem exposing_silent (A : Threshold.Adversary (layered D) Guess) (i) : Leaves Silent.NF ((exposing D).run A i) := by
  refine lrun (exposing D) A (P := fun _ => True) (fun i => lall _) (fun a s _ => ?_) i
  refine lany _ fun r => leaves_right _ ?_
  refine lmapfst _ (lserve (P := Silent.NF) _ _ _ (lany _ fun y => ?_))
  show Silent.NF (r.1.win _)
  generalize r.1 = a
  cases a <;> intro a b c h <;> cases h
theorem secret_from (h : AllSteps) : Secret := fun G V D n₀ M₀ S₀ n M pre A ⟨room, s, c⟩ a m => by
  intro _
  have k := (counted_holds G V D).2.2.2 _ _ _ _ A s.1 room m
  exact (add_of_near (near_exposure h s.1 room (mono_counted n) (fun _ => collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m)
    (chance_nonneg ..)).trans (add_le_add (Silent.signer_classical ⟨s, c, k.2.2 n a, k.2.1⟩ (exposing_silent A) pre) le_rfl)
theorem signer_quantum {n₀ M₀ S₀ n d k M} {A : Threshold.Adversary (layered D) Guess} (pre) (f : Fits D n₀ M₀ S₀ (n + d + k) M)
    (hv : (Gains.quantum n d k).Bounds Threshold.Move.isOracle A) (m : Common.Sends Threshold.Move.isOracle A M) :
    let N := moves M₀ M + 2; let v := Gains.quantum n d k; let c := n₀ + own G M
    (gameFalls (stock true false)).chance ((exposing D).run A) ≤
      lossFalls G fun κ => resigned G ((exposing D).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512) := by
  intro N v c
  obtain ⟨room, hs, hn⟩ := f
  have hS := ((counts_by (naming D)).2.2 _ _ _ _ A hs.1 room m).2.1
  have hv' : (v.under (max · 1) c).Bounds Act.isOra _ := both_gains (naming D) hs.1 room m hv
  replace hn : n + d + k + c ≤ 2 ^ 258 := by omega
  clear_value c
  refine Silent.signer_alone hs _ (exposing_silent A) _ hv' hS (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) pre
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.2.1
    simp only [Gains.under, max_self, one_mul c, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
theorem secretQuantum_from (h : AllSteps) : SecretQuantum := fun G V D n₀ M₀ S₀ n d k M pre A f caps m => by
  intro N v c
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps
  exact near_up (near_exposure h f.2.1.1 f.1 (mono_quantum n d k) (fun _ => collide_quantum _ _ _ _ (by positivity)) hv m) le_rfl
    (add_le_add (signer_quantum pre f hv m) le_rfl)
theorem signer_relayed {n₀ M₀ S₀ n d k m M} {A : Threshold.Adversary (layered D) Guess} (pre) (f : Fits D n₀ M₀ S₀ (2 * (n + d + k) + m) M)
    (hv : (relayed n d k m).Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    let N := moves M₀ M + 2; let v := relayed n d k m; let c := n₀ + own G M
    (gameFalls (stock true false)).chance ((exposing D).run A) ≤
      lossFalls G fun κ => resigned G ((exposing D).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512) := by
  intro N v c
  obtain ⟨room, hs, hn⟩ := f
  have hS := ((counts_by (naming D)).2.2 _ _ _ _ A hs.1 room hM).2.1
  have hv' : (v.under (max · 1) c).Bounds Act.isOra _ := both_gains (naming D) hs.1 room hM hv
  replace hn : 2 * (n + d + k) + m + c ≤ 2 ^ 258 := by omega
  clear_value c
  refine Silent.signer_alone hs _ (exposing_silent A) _ hv' hS (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) pre
  · show max 0 (v.search (max 1 1) (j + 1 * c) _) ≤ _
    rw [max_self 1]
    exact search_relayed n d k m (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := (1 + 1) * n + (j + 1 * c + 1 * m + (1 + 1) * k)) (by omega) hs.2.2.2.1
    simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self, v]; exact le_rfl
theorem secretUnder_from (h : AllSteps) : SecretUnder := fun G V D n₀ M₀ S₀ n d k m M pre A f hv hM => by
  intro N v c
  exact near_up (near_exposure h f.2.1.1 f.1 (mono_relayed n d k m) (fun _ => collide_relayed _ _ _ _ _ (by positivity)) hv hM) le_rfl
    (add_le_add (signer_relayed pre f hv hM) le_rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes
