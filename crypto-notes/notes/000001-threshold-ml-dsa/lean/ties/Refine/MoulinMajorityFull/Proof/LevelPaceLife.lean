import Refine.MoulinMajorityFull.Proof.LevelPaceDrive
open MoulinMajority MoulinMajority.ByteBlame
open MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Paced Tri Costs paced_bind Sized)
variable {G : Setup} (K : Kem) {w : ℕ}
attribute [local irreducible] jobCost findingCost replayCost

theorem callsOK_run : CallsOK (Session.calls (G := G) K fun _ h => some h) SFit :=
  callsOK K _ SFit fun _ h hs o e => by simp only [Option.some.injEq] at e; exact e ▸ hs
theorem callsOK_online : CallsOK (Session.calls (G := G) K fun e _ => match e with | .signed s => some s | .ready => none)
    (fun _ => True) := callsOK K _ _ fun _ _ _ _ _ => trivial
theorem ht_closing (key : KeyInfo) (t : MoulinMajority.Task G) (i : Party G) (g : Sized (bareLink t 0 i)) (r : Session G) (hr : SFit r)
    (v : ByteBlame.View G) (c : Party G → ℕ) (o : ℕ) :
    HT w (closing ofModel t i (model K key) r v c) o 128 w 128 fun res => SFit res.2 := by
  unfold closing
  refine (ht_words _ i (sized_after g) v false _ o).bind (fun y _ => ?_) le_rfl le_rfl
  rcases y with ⟨wl, _⟩
  dsimp only
  refine ((hc_feed (w := w) _ (fun s p d hs => mc_model_complaint K key s hs p d) _ r hr).at (Nat.zero_le _) 128).bind
    (fun res hres => ?_) (by simp) le_rfl
  rcases res with ⟨y, r'⟩
  rw [Nat.mul_zero, Nat.sub_zero]
  exact ht_ite (ht_throw _ le_rfl le_rfl) (ht_pure hres le_rfl le_rfl)
theorem ht_phases (key : KeyInfo) (t : MoulinMajority.Task G) (i : Party G) (g : Sized (bareLink t 0 i)) (hE : segE ≤ w)
    (hc : 1 + jobCost 33 ≤ segE) (c : Party G → ℕ) : ∀ n (r : (model (G := G) K key).R) signed, SFit r → ∀ o, w - segE ≤ o →
    HT w (Coordinator.signingSessions ofModel t i (model K key) c n r signed) o 128 (w - segE) 128 := by
  intro n
  induction n with
  | zero => intro r signed _ o ho; exact ht_pure trivial ho le_rfl
  | succ n ih =>
    intro r signed hr o ho
    rw [Coordinator.signingSessions.eq_def]
    dsimp only
    refine (ht_game (tri_hear _)).bind (fun a _ => ?_) (by omega) le_rfl
    split
    · rename_i ts msg _
      refine ((hc_ofModel (mc_pure (c := 0) (a := Session.attempts r) (Q := fun _ => True) trivial)).at (Nat.zero_le _) 128).bind (fun left _ => ?_)
        (by omega) le_rfl
      rw [Nat.sub_zero]
      refine ht_ite (ht_throw _ (by omega) le_rfl) ?_
      refine ((hc_ofModel (mc_model_opens K key r hr ts.length msg)).at (by omega) 128).bind (fun res hres => ?_)
        (by omega) le_rfl
      rcases res with ⟨_ | ⟨s, opening⟩, r'⟩
      · exact ht_throw _ (by omega) le_rfl
      · dsimp only
        refine (ht_rounds (callsOK_online K) _ i (sized_after g) hE 6 s {} _ true c [] (hres.2 s opening rfl) _ (by omega)).bind
          (fun y _ => ?_) le_rfl le_rfl
        rcases y with ⟨y, c', past⟩
        dsimp only
        split
        · rename_i v _
          refine HT.bind (o' := w - segE) (Q := fun res => SFit res.2) ?_ (fun res hres' => ?_) le_rfl le_rfl
          · cases v with
            | none => exact ht_pure hres.1 le_rfl le_rfl
            | some v => exact (ht_closing K key t i g r' hres.1 v c' _).mono le_rfl le_rfl (by omega) le_rfl (fun _ e => e)
          · rcases res with ⟨y', r''⟩
            dsimp only
            refine ht_ite (ht_pure trivial (by omega) le_rfl) ?_
            exact (ht_game (tri_hear _)).bind (fun b _ => ih r'' _ hres' w (by omega)) (by omega) le_rfl
        · exact ht_pure trivial le_rfl le_rfl
    · exact ht_pure trivial (by omega) le_rfl
theorem ht_beyond (key : KeyInfo) (t : MoulinMajority.Task G) (i : Party G) (g : Sized (bareLink t 0 i)) (hE : segE ≤ w)
    (hc : 1 + jobCost 33 ≤ segE) (y : Told ⊕ (model (G := G) K key).R × Option (ByteBlame.View G))
    (hy : ∀ r v, y = .inr (r, v) → SFit r) (c : Party G → ℕ) (n o : ℕ) (ho : w - segE ≤ o) :
    HT w (beyond ofModel t i (model K key) y c n) o 128 (w - segE) 128 := by
  unfold beyond
  split
  · exact ht_pure trivial ho le_rfl
  · exact ht_throw _ ho le_rfl
  · rename_i r v
    refine (ht_closing K key t i g r (hy r _ rfl) v c o).bind (fun res hres => ?_) (by omega) le_rfl
    rcases res with ⟨y', r'⟩
    dsimp only
    exact ht_ite (ht_pure trivial (by omega) le_rfl) (ht_phases K key t i g hE hc c n r' false hres w (by omega))
theorem sized_bare (t : MoulinMajority.Task G) (i : Party G) (ho : #t.parties ≤ 128) (hn : t.receivers = ∅) (ht : t.attempts ≤ 32) :
    Sized (bareLink t 0 i) := ⟨ho, hn, ht, by simp [bareLink]⟩
theorem ht_batch (ok : G.Ok) (a : ByteBlame.CorruptReply G) (files : Bytes × Bytes) (i : Party G) (S : List (Party G)) (Kt : Size) (n : ℕ)
    (hS : #S.toFinset ≤ 128) (hK : Kt.attempts ≤ 32) (hE1 : segE + 1 ≤ w) (hc : 4 + jobCost 33 ≤ segE) :
    HT w (Coordinator.batch ofModel i (model K a.key) a files S Kt n) w 128 (w - segE - 1) 128 := by
  have hE : segE ≤ w := by omega
  have g := sized_bare (.batch S.toFinset a.key Kt) i hS rfl hK
  unfold Coordinator.batch
  dsimp only
  refine ht_ite (ht_throw _ (by omega) le_rfl) ?_
  refine ((hc_game (costs_drawn 64)).at (Nat.zero_le _) 128).bind (fun nu _ => ?_) (by omega) le_rfl
  refine ((hc_game (costs_drawn 64)).at (Nat.zero_le _) 128).bind (fun dr _ => ?_) (by omega) le_rfl
  rw [Nat.sub_zero, Nat.sub_zero]
  refine ((hc_ofModel (mc_opens ok a.key files.1 files.2 (S.map G.point) Kt hK (nu, dr))).at (by omega) 128).bind
    (fun r hr => ?_) (by omega) le_rfl
  rcases r with _ | ⟨s, task⟩
  · exact ht_throw _ (by omega) le_rfl
  · dsimp only
    refine (ht_rounds (callsOK_run K) _ i g hE 20 s {} _ true 0 [] (hr _ rfl) _ (by omega)).bind (fun y hy => ?_) (by omega)
      le_rfl
    rcases y with ⟨y, c, past⟩
    dsimp only
    refine (ht_beyond K a.key _ i g hE (by omega) y (fun r v e => hy r v (by rw [e]; rfl)) c n _ le_rfl).bind (fun z _ => ?_)
      (by omega) le_rfl
    refine ht_ite ?_ ?_
    · rw [LawfulMonad.pure_bind]; exact ht_pure trivial (by omega) le_rfl
    · rw [← bind_pure_comp, LawfulMonad.bind_assoc]
      refine ((hc_game (costs_hashAt _ _)).at (by omega) 128).bind (fun _ _ => ?_) le_rfl le_rfl
      rw [LawfulMonad.pure_bind]; exact ht_pure trivial le_rfl le_rfl
end Refine.MoulinMajorityFull.Level
