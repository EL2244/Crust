import Refine.MoulinMajorityFull.Proof.LevelPaceLife
open Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Paced Tri Costs paced_bind Sized)
variable {G : Setup} (K : Kem) {w : ℕ}
attribute [local irreducible] jobCost findingCost replayCost

theorem ht_round (ok : G.Ok) (a : ByteBlame.CorruptReply G) (files : Bytes × Bytes) (n : ℕ) (p : (model (G := G) K a.key).P)
    (hp : p.2.1 ≤ 32) (z : Search G) (next : (model (G := G) K a.key).P → Coordinator.Host G (Lifetime G)) (stop : Coordinator.Host G (Lifetime G))
    (hnext : ∀ p' : (model (G := G) K a.key).P, p'.2.1 ≤ 32 → HT w (next p') (w - segE - 1) 128 (w - segE - 1) 128)
    (hE1 : segE + 1 ≤ w) (hc : 4 + jobCost 33 ≤ segE) :
    HT w (Coordinator.round ofModel (model K a.key) next stop a files n p z) w 128 (w - segE - 1) 128 := by
  unfold Coordinator.round
  refine ((hc_ofModel (mc_pure (c := 0) (Q := fun r : Option (List ℕ × ℕ) × (model (G := G) K a.key).P =>
    (∀ x Kt, r.1 = some (x, Kt) → Kt ≤ 32) ∧ r.2.2.1 ≤ 32) ⟨fun x Kt e => ?_, hp⟩)).at (Nat.zero_le _) 128).bind
    (fun r hr => ?_) (by omega) le_rfl
  · simp only [Option.map_eq_some_iff] at e
    obtain ⟨_, _, e⟩ := e
    simp only [Prod.mk.injEq] at e
    rw [← e.2]; split_ifs <;> omega
  · rcases r with ⟨y, p'⟩
    obtain ⟨hy, hp'⟩ := hr
    rw [Nat.sub_zero]
    dsimp only
    rw [if_neg (show ¬ (model (G := G) K a.key).bounded p' = true from by simp [model])]
    refine ht_ite (ht_throw _ (by omega) le_rfl) (ht_ite (ht_throw _ (by omega) le_rfl) ?_)
    split
    · rename_i _ x Kt i S heq
      simp only [Prod.mk.injEq] at heq
      have hK : Kt ≤ 32 := hy x Kt heq.1
      obtain ⟨hA, -, -, hon⟩ := Bound.pick_prefix heq.2
      have hV := (Bound.widen_between (ρ := a.key.committee) _ hA).2
      generalize Selector.widen _ _ _ = V at hV ⊢
      have hS : #V.1.toFinset ≤ 128 := (card_le_card fun j m => hon j (hV.subset (List.mem_toFinset.1 m))).trans (Linking.Count.card_on ok _)
      refine HT.bind (Q := fun _ => True) ((hc_ofModel (mc_pure (c := 0) trivial)).at (Nat.zero_le _) 128) (fun _ _ => ?_) (by omega) le_rfl
      rw [Nat.sub_zero]
      refine ht_ite (ht_throw _ (by omega) le_rfl) ?_
      refine (ht_batch K ok a files i V.1 ⟨Kt, V.2.1, V.2.2⟩ n hS hK hE1 hc).bind (fun res _ => ?_) le_rfl le_rfl
      have hnote : ∀ (q : (model (G := G) K a.key).P), q.2.1 ≤ 32 →
          HT w (do let q ← res.1.elim (pure q) fun y => ofModel ((model K a.key).note q y)
                   let r ← next q
                   pure (r.1, (Option.map (fun x => (if x.misfit.isSome then i :: S else V.1, x)) res.1).toList ++ r.2.1, res.2.2 ++ r.2.2))
            (w - segE - 1) 128 (w - segE - 1) 128 := by
        intro q hq
        refine HT.bind (Q := fun q' : (model (G := G) K a.key).P => q'.2.1 ≤ 32) ?_ (fun q' hq' => ?_) le_rfl le_rfl
        · cases res.1 with
          | none => exact ht_pure hq le_rfl le_rfl
          | some y =>
            refine (hc_ofModel (Q := fun q' : (model (G := G) K a.key).P => q'.2.1 ≤ 32) ?_).at (Nat.zero_le _) 128 |>.mono
              le_rfl le_rfl (by omega) le_rfl (fun _ e => e)
            show MC (if _ then pure _ else failure) 0 _
            exact mc_ite (mc_pure hq) mc_failure
        · exact (hnext q' hq').bind (fun r _ => ht_pure trivial le_rfl le_rfl) le_rfl le_rfl
      refine ht_ite ?_ ?_
      · refine HT.bind (o' := w - segE - 1) (m' := 128) (Q := fun q' : (model (G := G) K a.key).P => q'.2.1 ≤ 32) ?_
          (fun q hq => hnote q hq) le_rfl le_rfl
        refine ((hc_ofModel ?_).at (Nat.zero_le _) 128).mono le_rfl le_rfl (by omega) le_rfl (fun _ e => e)
        show MC (pure _) 0 _
        exact mc_pure hp'
      · rw [LawfulMonad.pure_bind]; exact hnote p' hp'
    · exact ht_pure trivial (by omega) le_rfl
theorem ht_life (ok : G.Ok) (a : ByteBlame.CorruptReply G) (files : Bytes × Bytes)
    (rest : ℕ → Selector G → Search G → Coordinator.Host G (Lifetime G)) (hE1 : segE + 1 ≤ w) (hc : 4 + jobCost 33 ≤ segE) :
    ∀ n (p : (model (G := G) K a.key).P), p.2.1 ≤ 32 → ∀ o, w - segE - 1 ≤ o →
      HT w (Coordinator.lifetime ofModel (model K a.key) rest a files n p) o 128 (w - segE - 1) 128 := by
  intro n
  induction n with
  | zero => intro p _ o ho; exact ht_pure trivial ho le_rfl
  | succ n ih =>
    intro p hp o ho
    rw [Coordinator.lifetime]
    refine (ht_game (tri_hear _)).bind (fun a' _ => ?_) (by omega) le_rfl
    exact ht_round K ok a files n p hp _ _ _ (fun p' hp' => ih p' hp' _ le_rfl) hE1 hc
theorem ht_drive (ok : G.Ok) (valid : Bytes → Prop) (rest : ByteBlame.CorruptReply G → Bytes × Bytes → ℕ → ℕ → Selector G → Search G →
    Coordinator.Host G (Lifetime G)) (n : ℕ) (hE1 : segE + 1 ≤ w) (hc : 4 + jobCost 33 ≤ segE) (o : ℕ) :
    HT w (drive ofModel (model K) rest valid n) o 128 (w - segE - 1) 128 := by
  unfold drive
  refine (ht_game (tri_hear _)).bind (fun a _ => ?_) (by omega) le_rfl
  split
  · refine ((hc_game (costs_hashAt _ _)).at (by omega) 128).bind (fun h _ => ?_) (by omega) le_rfl
    refine ht_ite (ht_throw _ (by omega) le_rfl) ?_
    refine HT.bind (o' := w - 1) (m' := 128) (Q := fun p : (model (G := G) K a.key).P => p.2.1 ≤ 32) ?_ (fun p hp => ?_)
      (by omega) le_rfl
    · refine ((hc_ofModel ?_).at (Nat.zero_le _) 128).mono le_rfl le_rfl (by omega) le_rfl (fun _ e => e)
      show MC (pure _) 0 _
      exact mc_pure (by dsimp only; split_ifs with hk <;> simp_all <;> omega)
    · rw [← bind_pure_comp]
      exact (ht_life K ok a _ _ hE1 hc n p hp (w - 1) (by omega)).bind (fun _ _ => ht_pure trivial le_rfl le_rfl) le_rfl le_rfl
  · exact ht_throw _ (by omega) le_rfl
end Refine.MoulinMajorityFull.Level
