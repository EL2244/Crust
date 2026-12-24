import Refine.MoulinMajorityFull.Proof.JoinPlanHelperPlan
import Refine.MoulinMajorityFull.Proof.JoinPlanSignsPacked
open Refine.MoulinMajorityFull.Send MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type}

theorem Task.after_of_k {t : MoulinMajority.Task G} (hk : t.slots = 0) : t.afterCommit = t := by
  rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp_all [Task.afterCommit, Task.slots]

theorem RoundPlan.all {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G} {k : Cont G β}
    (hk : t.slots = 0) (h : RoundPlan X view d t r k) : RoundPlanAll X view d t r k := by
  obtain ⟨I, a, b⟩ := h
  refine ⟨I, a, fun r q hI => ⟨(b r q hI).1, fun c p φ j s => ?_⟩⟩
  have T := (b r q hI).2 c p φ j s
  unfold Turn at T; unfold TurnAll
  dsimp only at T ⊢
  rw [Task.after_of_k hk]
  simp only [ite_self]
  rcases e : next X (q (some (c, p, φ))) (stepLine j) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | _ | _ | _ <;>
    rw [e] at T <;> try exact T
  obtain ⟨t1, t2, t3, t4⟩ := T
  refine ⟨t1, t2, t3, ?_⟩
  generalize view v = w at t4 ⊢
  cases w <;> first | exact t4 | exact Or.inl t4

theorem RoundPlanAll.after {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G} {k : Cont G β}
    (h : RoundPlanAll X view d t r k) (hp : r.passed = true) (hw : r.party ∈ t.signers) (hk : r.kind = 2) :
    RoundPlan X view d t.afterCommit r k := by
  obtain ⟨I, a, b⟩ := h
  have hrd (r : RunOf G) (c p : Bytes) : (r.heard X c p).passed = r.passed := by
    unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> rfl
  have noPass (r : RunOf G) (hp : r.passed = true) (t' : MoulinMajority.Task G) :
      ¬ (t'.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := fun h => h.2.2.2.1 hp
  have kp (r : RunOf G) (hp : r.passed = true) (hk : r.kind = 2) (m : Bytes) :
      r.kept t m = r.kept t.afterCommit m ∧ (r.kept t m).passed = true := by
    have hs : ¬ r.Stores := by unfold RunOf.Stores; omega
    unfold RunOf.kept
    rw [if_neg hs, if_neg hs, if_neg (noPass r hp t), if_neg (noPass r hp t.afterCommit)]
    simp [hk, hp]
  refine ⟨fun r k => I r k ∧ r.passed = true ∧ r.party ∈ t.signers ∧ r.kind = 2, ⟨a, hp, hw, hk⟩,
    fun r q ⟨hI, hp', hw', hk'⟩ => ⟨?_, fun c p φ j s => ?_⟩⟩
  · have := (b r q hI).1
    cases t with
    | keygen ρ => exact this
    | batch S key K => rcases K with ⟨K, _ | k, w⟩ <;> exact Or.inl hk'
    | reshare S key ρ => exact this
  · have T := (b r q hI).2 c p φ j s
    obtain ⟨k1, -, k3⟩ := heard_keeps (X := X) (c := c) (p := p) r
    have hp'' : (r.heard X c p).passed = true := (hrd r c p).trans hp'
    have hk'' : (r.heard X c p).kind = 2 := k1.trans hk'
    have step (m : Bytes) (k' : Cont G β) (h1 : I ((r.heard X c p).kept t m) k') :
        I ((r.heard X c p).kept t.afterCommit m) k' ∧ ((r.heard X c p).kept t.afterCommit m).passed = true ∧
          ((r.heard X c p).kept t.afterCommit m).party ∈ t.signers ∧ ((r.heard X c p).kept t.afterCommit m).kind = 2 := by
      obtain ⟨e1, e2⟩ := kp _ hp'' hk'' m
      obtain ⟨j1, -, j3⟩ := kept_keeps (r.heard X c p) t m (noPass _ hp'' t)
      rw [← e1]
      exact ⟨h1, e2, by rw [j3, k3]; exact hw', by rw [j1, hk'']⟩
    unfold TurnAll at T; unfold Turn
    dsimp only at T ⊢
    simp only [hp', if_true] at T
    rcases e : next X (q (some (c, p, φ))) (stepLine j) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, k', l'⟩ <;>
      rw [e] at T <;> try exact T
    · obtain ⟨t1, t2, t3, t4⟩ := T
      refine ⟨t1, t2, t3, ?_⟩
      generalize view v = w at t4 ⊢
      cases w <;> first | exact t4 | exact t4.resolve_right fun h => h.2.2.1 hw'
    · exact ⟨step _ _ T.1, T.2⟩

section
variable (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {r : RunOf G} {l m l'}
include hG
open Refine.MoulinMajorityFull.Send in
theorem batch_plan_packed {S key} {sz : Size} (ht : (Task.batch S key sz : MoulinMajority.Task G).Ok) (hk0 : sz.slots ≠ 0)
    (hj : r.party ∈ (Task.batch S key sz : MoulinMajority.Task G).signers) (hk : r.kind = 2) (hsl : r.slots ≠ 0) (hnp : r.passed = false)
    (hf : r.round = 1) {k}
    (e : next X (Run.prog (startRun K d (batchRestK K d key)) (Here.begin r.party (.batch S key sz) r.parts)) l = .wait m k l') :
    RoundPlanAll X poolView d (.batch S key sz) r k := by
  obtain ⟨K0, k0, w0⟩ := sz
  obtain ⟨k1, rfl⟩ : ∃ k1, k0 = k1 + 1 := ⟨k0 - 1, by simp at hk0; omega⟩
  have hK : (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).attempts ≤ 32 := ht.2.2.2.2.1
  have ht' := Task.Ok.after hG ht
  have hjS : r.party ∈ S := by
    simp only [Task.signers, List.mem_toFinset] at hj
    exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj)
  have p18 : Linking.passAt (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G) = 18 := by simp [Linking.passAt]
  let I (r : RunOf G) (k : Cont G (Last (ReadyBatch × OutputShares))) : Prop :=
    EarlyI K (.batch S key ⟨K0, k1 + 1, w0⟩)
      (fun r => r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.party ∈ (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).signers)
      (fun κ => ∀ τ, 32 ≤ τ → κ.revealed τ = none) (batchRestK K d key) r k ∨
    (Late' (fun y : ReadyBatch × OutputShares => (∀ τ, 32 ≤ τ → y.1.image τ = none) ∧ y.1.key = key) X K d
      (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).afterCommit 2 r k ∧ r.passed = true ∧
      r.party ∈ (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).signers)
  refine ⟨I, .inl (early_start hG ht (mem_union_left _ hjS) d hf (by omega) (.inl hk) ⟨hk, hsl, by simp [hnp], hj⟩
    (endsIn_party_packed _ r.party hk0 hK) (fun _ => .inr (lastAt_signer S key _ hk0 r.party hj 0)) e), fun r k h => ?_⟩
  rcases h with h | ⟨h, hp, hw⟩
  · have h' := h
    obtain ⟨H, kf, past, hS, k5, hP, -, -, lt, -⟩ := h'
    refine ⟨hS.kind, fun c p φ h₀ hs => turn_all_early (early_turn_packed ht (fun _ _ => .inl)
      (batch_seam_packed K X d hG hk0 ht fun _ _ a b c => .inr ⟨a, b, c⟩) ?_ hk0 hP.2.2.2 h c p φ h₀ hs) ?_ ?_⟩
    · rintro r c p m ⟨k2, sl, np, hw⟩ lt'
      obtain ⟨k1', f1, k3⟩ := heard_keeps (X := X) (c := c) (p := p) r
      have hpass : ¬ ((Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).slots ≠ 0 ∧ (r.heard X c p).kind = 2 ∧
          (r.heard X c p).slots ≠ 0 ∧ ¬ (r.heard X c p).passed ∧ (r.heard X c p).round = packedPassAt) := by
        rintro ⟨-, -, -, -, u⟩; rw [f1, p18] at *; unfold packedPassAt at u; omega
      obtain ⟨j1, -, j3⟩ := kept_keeps (r.heard X c p) (.batch S key ⟨K0, k1 + 1, w0⟩) m hpass
      obtain ⟨m1, m2⟩ := heard_kept_marks (X := X) r (.batch S key ⟨K0, k1 + 1, w0⟩) c p m hpass
      exact ⟨j1.trans (k1'.trans k2), by rw [m2]; exact sl, by rw [m1]; exact np, by rw [j3, k3]; exact hw⟩
    · cases hb : r.passed
      · rfl
      · exact absurd hb hP.2.2.1
    · have := (hS.run k5).2.1; rw [p18] at lt; unfold readyAt; omega
  · have hk2 : r.kind = 2 := by obtain ⟨-, -, -, -, -, -, hk2, -⟩ := h; exact hk2
    refine ⟨.inl hk2, fun c p φ h₀ hs => turn_all_late ((late_turn (κ := 2) (S := (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).signers)
      (n := K0) hG ht' (fun _ _ x => x) ⟨fun _ y q => ⟨y.1, y.2, rfl, q⟩, nofun⟩ h c p φ h₀ hs).imp fun m k' L => .inr ⟨L, ?_, ?_⟩) hp hk2 hw⟩
    · obtain ⟨m1, -⟩ := heard_kept_marks (X := X) r (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).afterCommit c p m (fun u => u.1 rfl)
      exact m1.trans hp
    · obtain ⟨-, -, k3⟩ := heard_keeps (X := X) (c := c) (p := p) r
      obtain ⟨-, -, j3⟩ := kept_keeps (r.heard X c p) (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).afterCommit m (fun u => u.1 rfl)
      erw [j3, k3]; exact hw
theorem batch_plan_helper {S key} {sz : Size} (ht : (Task.batch S key sz : MoulinMajority.Task G).Ok) (hk0 : sz.slots ≠ 0) (hj : r.party ∈ S)
    (hh : r.party ∉ (Task.batch S key sz : MoulinMajority.Task G).signers) (hk : r.kind = 2) (hf : r.round = 1) (hp0 : r.passed = false) {k}
    (e : next X (Run.prog (startRun K d (batchRestK K d key)) (Here.begin r.party (.batch S key sz) r.parts)) l = .wait m k l') :
    RoundPlanAll X poolView d (.batch S key sz) r k :=
  batch_plan_helper' K X d hG ht hk0 hj hh hk hf hp0 e
end

end Refine.MoulinMajorityFull
