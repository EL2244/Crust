import AllLive.Proof.Sessions.Calls
import Rime.Proof.Tools.All
/-! # The outer layer: its profile, its own calls, and the gains it passes on -/
noncomputable section
namespace AllLive.Proof.Rel
open Classical Common Common.Hop Function
open Finset hiding image
variable {G : Setting}
abbrev OC (G : Setting) := Prog (Inner.Call G.r ⊕ Outer.Side G) (Two Inner.Call.Reply Outer.Side.Ans)
abbrev allC : Inner.Call G.r ⊕ Outer.Side G → Bool := fun _ => true

theorem calls_look (a : Rho × Mat) (w : Outer.Written G) (x : Point G.r G.κ) : Law.Calls allC (Outer.look a w x) 2 := by
  cases x with
  | expandA rho => simp only [Outer.look]; split_ifs <;> [exact calls_pure _; exact Law.calls_mono (calls_one _) (by norm_num)]
  | commit gid j sd => simp only [Outer.look]; cases w (gid, j, sd) <;> [exact Law.calls_mono (calls_one _) (by norm_num); exact calls_pure _]
  | commitPad gid j sd k =>
    simp only [Outer.look]; cases w (gid, j, sd)
    · exact calls_le (n := 1) (m := 1) (calls_one _) (fun _ => calls_map _ (calls_one _)) (by norm_num)
    · exact calls_pure _
  | _ => exact Law.calls_mono (calls_one _) (by norm_num)
theorem calls_fips (y : Bytes) : Law.Calls allC (Outer.fips (G := G) y) 1 := calls_one _
theorem calls_known (s : Outer.State G) (i lb k) : Law.Calls allC (Outer.known s i lb k) G.r.N := by
  unfold Outer.known
  exact calls_le (n := G.r.N * 1) (m := 0) (calls_each fun _ => calls_ite (calls_map _ (calls_one _)) (calls_pure _)) (fun _ => calls_pure _) (by simp)
theorem calls_deal (s : Outer.State G) (ek) : Law.Calls allC (Outer.deal s ek) (G.r.N * 2 + (G.r.N * 1 + 0)) := by
  unfold Outer.deal
  refine calls_add (calls_each fun _ => calls_le (n := 0) (m := 2) (calls_sample _) (fun _ => calls_ite (calls_le (n := 1) (m := 1)
    (calls_one _) (fun _ => calls_le (n := 1) (m := 0) (calls_one _) (fun _ => calls_pure _) le_rfl) le_rfl)
    (calls_map _ (calls_sample _))) (by omega)) fun _ => calls_add (calls_each fun _ => calls_one _) fun _ => calls_pure _
theorem calls_answer (x : Req G) (s : Outer.State G) : Law.Calls allC (Outer.answer x s) (effort G.r) := by
  unfold effort
  cases x with
  | deal ek => simp only [Outer.answer]; split_ifs <;> first | exact calls_pure _ | exact calls_map _ (Law.calls_mono (calls_deal s _) (by nlinarith))
  | load i p =>
    simp only [Outer.answer]; split <;> [split_ifs <;> [exact calls_map _ (Law.calls_mono (calls_one _) (by omega)); exact calls_pure _]; exact calls_pure _]
  | commit i =>
    simp only [Outer.answer]; split
    · split_ifs
      · refine calls_le (n := 0) (m := 1) (calls_sample _) (fun ok => ?_) (by omega)
        cases ok
        · exact calls_pure _
        · exact calls_le (n := 1) (m := 0) (calls_one _) (fun _ => calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) le_rfl) le_rfl
      · exact calls_pure _
    · exact calls_pure _
  | reveal n ctx msg cms sum =>
    simp only [Outer.answer]; split
    · split_ifs
      · refine Law.calls_mono (n := 2 + (1 + (1 + (G.r.N * 1 + (1 + 0))))) ?_ (by nlinarith)
        refine calls_add (calls_digest calls_fips ..) fun mu => calls_add (calls_one _) fun ssid => ?_
        split_ifs
        · refine calls_le (n := 0) (m := G.r.N * 1 + (1 + 0)) (calls_pure _) (fun _ => ?_) (by omega)
          refine calls_add (calls_each fun _ => calls_ite (calls_pure _) (calls_ite (calls_one _) (calls_pure _))) fun _ =>
            calls_add (calls_one _) fun c => ?_
          cases c <;> first | exact calls_pure _ | exact calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) le_rfl
        · refine calls_le (n := 1) (m := G.r.N * 1 + (1 + 0)) (calls_one _) (fun _ => ?_) (by omega)
          refine calls_le (n := 0) (m := G.r.N * 1 + (1 + 0)) (calls_pure _) (fun _ => ?_) (by omega)
          refine calls_add (calls_each fun _ => calls_ite (calls_pure _) (calls_ite (calls_one _) (calls_pure _))) fun _ =>
            calls_add (calls_one _) fun c => ?_
          cases c <;> first | exact calls_pure _ | exact calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) le_rfl
      all_goals exact calls_pure _
    · exact calls_pure _
  | flag n sds =>
    simp only [Outer.answer]; split
    · refine Law.calls_mono (n := G.r.N * 2 + (G.r.N * (G.r.K * 2) + (G.r.K * 16 + (1 + (0 + (G.r.K * 1 + (1 + 0))))))) ?_ (by nlinarith)
      refine calls_add (calls_each fun _ => calls_look _ _ _) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_each fun _ => calls_each fun _ => calls_look _ _ _) fun _ =>
        calls_add (calls_each fun _ => calls_steer calls_fips ..) fun _ => calls_add (calls_one _) fun _ => calls_add (calls_sample _) fun ok => ?_
      cases ok
      · exact calls_pure _
      · exact calls_add (calls_each fun _ => calls_elim (calls_pure _) fun _ => calls_map _ (calls_fips _)) fun _ => calls_map _ (calls_one _)
    · exact calls_pure _
  | respond n want =>
    simp only [Outer.answer]; split
    · split_ifs with w
      · refine Law.calls_mono (calls_add (n := 1) (m := 2 * G.r.N) (calls_one _) (fun r => calls_elim (calls_pure _) fun sums => ?_)) (by nlinarith)
        refine calls_add (m := 0) (Law.calls_mono (calls_each_sum (w := fun k => if k ∈ want then G.r.N else 0) fun k => ?_)
          ((sum_wanted w.2.1 _))) fun _ => calls_pure _
        split_ifs
        · exact calls_le (m := 0) (calls_known _ _ _ _) (fun _ => calls_map _ (calls_elim (calls_sample _) fun _ => calls_pure _)) (by omega)
        · exact calls_pure _
      · exact calls_pure _
    · exact calls_pure _

theorem outer_profile : (outer G).Profile isOra Inner.Call.isOra (max · 2) := fun x s o => by
  rcases x with (y | x) | x
  · exact ⟨Outer.fips y, rfl, fun k => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
  · refine ⟨Outer.look s.given.1 s.written x, rfl, fun k => ?_⟩
    cases x with
    | expandA rho =>
      simp only [Outer.look]
      by_cases hr : rho = s.given.1.1
      · simp only [hr, if_true]; trivial
      · simp only [hr, if_false]; exact ⟨le_max_right _ _ |>.trans' (by norm_num), fun _ => trivial⟩
    | commit gid j sd =>
      simp only [Outer.look]; cases s.written (gid, j, sd)
      · exact ⟨le_max_right _ _ |>.trans' (by norm_num), fun _ => trivial⟩
      · trivial
    | commitPad gid j sd k' =>
      simp only [Outer.look]; cases s.written (gid, j, sd)
      · exact ⟨le_max_right _ _ |>.trans' (by norm_num), fun _ => ⟨by omega, fun _ => trivial⟩⟩
      · trivial
    | _ => exact ⟨le_max_right _ _ |>.trans' (by norm_num), fun _ => trivial⟩
  · exact absurd o (by simp [isOra])
theorem outer_steps (c : Inner.Call G.r ⊕ Outer.Side G → Bool) : (outer G).Steps isOra c (fun _ => True) (effort G.r) where
  first _ := Law.calls_iff.1 (calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_le (n := 0) (m := 0) (calls_sample _)
    (fun _ => calls_pure _) le_rfl) (by omega))
  host x s o _ := by
    rcases x with (y | x) | x
    · exact absurd rfl o
    · exact absurd rfl o
    · exact Law.calls_iff.1 (calls_sub (fun _ _ => rfl) (calls_answer x s))
  last _ _ _ := calls_pure _
theorem outer_own (c : Inner.Call G.r ⊕ Outer.Side G → Bool) {A : Adversary G} {M : ℕ} (hM : Sends isOra A M) :
    (outer G).Own isOra c A (mine G M) :=
  (Rime.tools.owns _ _ _ _ _ _ _ _ (outer G) isOra c A M hM).1 _ _ (outer_steps c)
instance : Nonempty (outer G).σ :=
  ⟨⟨((0, 0), 0, 0), fun _ => (G.κ.gen 0).1, fun _ _ => 0, false, none, fun _ => none, [], [], fun _ => none, []⟩⟩
theorem _root_.AllLive.Proof.relays : Relays := fun G A _ _ v M hv hM =>
  (Rime.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ outer_profile).1 inferInstance A v _ (outer_own _ hM) hv
end AllLive.Proof.Rel
