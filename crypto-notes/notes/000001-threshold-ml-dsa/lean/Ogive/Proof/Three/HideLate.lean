import Ogive.Proof.Three.HideLateSim
/-! # The late world of the box is the late vault, until a stop -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Late
open Classical Finset Common Common.Hop Terms Three.Front
open Function hiding eval
open scoped ENNReal
variable {Γ : Setting} {α : Type} {G : (box Γ).Table} (A : Mat)

theorem noDraw_cell' (z : Cell Γ) : NoDraw (Proof.cell z) := noDraw_call _
theorem noDraw_pub' (w : Written Γ) (z) : NoDraw (Proof.pub w z) := by
  unfold Proof.pub; split
  exacts [noDraw_elim (noDraw_cell' _) fun _ => trivial, noDraw_cell' _]
theorem noDraw_look' (w : Written Γ) (z) : NoDraw (Proof.look .late A w z) := by
  unfold Proof.look; split
  · refine noDraw_ite (noDraw_pub' _ _) ?_
    rename_i x; cases x <;> exact noDraw_cell' _
  · exact noDraw_ite (noDraw_cell' _) trivial
  · exact noDraw_pub' _ _
theorem noDraw_low (w : Written Γ) {p : Three.Code Γ α} (h : NoDraw p) : NoDraw (low .late A w p) := noDraw_via h (noDraw_look' A w)
theorem noDraw_late (c : Sec Γ) (w : Written Γ) : NoDraw (serveSec .late A c w) := by
  have wr {l : L Γ (Entries Γ)} (h : NoDraw l) : NoDraw (writes .late w l) := noDraw_ite trivial (noDraw_map _ h)
  have ga {n : ℕ} {l : Fin n → L Γ (Entries Γ)} (h : ∀ i, NoDraw (l i)) : NoDraw (gather l) := noDraw_map _ (noDraw_each h)
  have no {β : Type} {p q : L Γ β} (h : NoDraw q) : NoDraw (if Mode.late = .plain then p else q) := by rwa [if_neg nofun]
  cases c with
  | look z => exact noDraw_map _ (noDraw_look' A w z)
  | pub z => exact noDraw_map _ (noDraw_pub' w z)
  | toss => exact noDraw_bind (noDraw_cell' _) fun _ => noDraw_map _ (wr (ga fun _ => ga fun _ => noDraw_ite trivial
      (noDraw_bind (noDraw_cell' _) fun _ => noDraw_bind (noDraw_cell' _) fun _ => noDraw_bind (noDraw_cell' _) fun _ => trivial)))
  | gated => exact noDraw_map _ (noDraw_low A w (noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_F _)) fun _ =>
      noDraw_bind (noDraw_sdOf _ _ _ _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_F _)) fun _ => trivial))
  | reveal => exact noDraw_map _ (wr (ga fun _ => noDraw_ite trivial
      (noDraw_bind (noDraw_low A w (noDraw_sdOf _ _ _ _)) fun _ => noDraw_bind (noDraw_cell' _) fun _ => trivial)))
  | opening => exact noDraw_map _ (wr (noDraw_bind (noDraw_low A w (noDraw_each fun _ => noDraw_halves _ _ _ _)) fun _ =>
      ga fun _ => noDraw_bind (noDraw_cell' _) fun _ => trivial))
  | unmask => exact noDraw_bind (noDraw_low A w (noDraw_each fun _ => noDraw_sealOf _ _ _)) fun _ =>
      noDraw_map _ (wr (noDraw_mapM fun _ => noDraw_bind (noDraw_cell' _) fun _ => trivial))
  | cmt => exact noDraw_map _ (no (noDraw_cell' _))
  | mask => exact noDraw_map _ (no (noDraw_cell' _))
  | blind => exact noDraw_map _ (no (noDraw_cell' _))
  | coin => exact noDraw_map _ (no trivial)
  | guess => exact noDraw_map _ (no trivial)
  | cell z => exact noDraw_map _ (noDraw_cell' _)
  | note => trivial
  | write => trivial
variable (G) in
/-- The box and the late vault show the same public answers. -/
structure Near (w : Written Γ) (s : (box Γ).State) : Prop where
  (calm : s.Calm true G) (clean : Hd.junk ∉ s.made) (shows : Shows G w s)
theorem avg_stop {p : X Γ α} {s : (box Γ).State} (h : s.Stop) {F : α × (box Γ).State → ℝ≥0∞} (d : ∀ a s', s'.Stop → F (a, s') = 0) :
    avg (lawWith (steps true G) p s) F = 0 :=
  le_antisymm ((avg_le_avg fun r m => (d r.1 r.2 (steps_inv G (Inv := State.Stop) (fun _ _ k => (k.next _ _ _).1) p h r m)).le).trans (avg_const ..).le) zero_le
/-- Code on Sec, on the box and in the late vault. -/
theorem sec_le (p : C Γ α) {w : Written Γ} {s : (box Γ).State} (r : Near G w s) {F : α × (box Γ).State → ℝ≥0∞} {F' : α × Written Γ → ℝ≥0∞}
    (d : ∀ a s', s'.Stop → F (a, s') = 0) (e : ∀ a s' w', Near G w' s' → F (a, s') ≤ F' (a, w')) :
    avg (lawWith (steps true G) (p.via tr) s) F ≤ avg (fixed (tbl G) (p.serve (serveSec .late A) w)) F' := by
  induction p generalizing w s with
  | ret a => exact (avg_pure ..).trans_le ((e a s w r).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact (avg_bind ..).trans_le ((avg_le_avg fun b _ => ih b r).trans_eq (avg_bind ..).symm)
  | ask c k ih =>
    show avg (lawWith _ (tr c >>= fun y => (k y).via tr) s) F ≤ avg (fixed _ (serveSec .late A c w >>= fun y => (k y.1).serve _ y.2)) F'
    rw [lawWith_seq, lawWith_steps true G (noDraw_tr c), PMF.pure_bind, fixed_bind, fixed_eval _ (noDraw_late A c w), PMF.pure_bind]
    by_cases n : (runs true G (tr c) s).2.Stop
    · rw [avg_stop n d]; exact zero_le
    · obtain ⟨h, h'⟩ := sim A r.calm r.shows r.clean c n
      rw [h]; exact ih _ ⟨r.calm.runs _, clean_tr c s r.clean, h'⟩
/-- **The late world of the box is the late vault.** -/
theorem leaves : Leaves' := fun Γ B => by
  have (z : (box Γ).Z ⊕ (box Γ).H) : Countable (Two (box Γ).W (box Γ).V z) := by cases z; exacts [(box Γ).countable _, countable_V _]
  refine le_trans ?_ (on_via route lazy_route start (Proof.host late) (final late) B).le
  refine on_le_dead _ (fun G (s : Mine Γ × (box Γ).State) (t : All Γ) => t = (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2, t.2.2.2.2) ∧ Near G t.2.2.2.2 s.2)
    (·.2.Stop) (fun G x s h r m => ?_) (fun G o s h => ?_) (fun G F F' e => ?_) (fun G x s t F F' ⟨e, r⟩ d k => ?_) (fun G o s t ⟨e, r⟩ => ?_) B
  · rw [fixed_under, PMF.support_map] at m
    obtain ⟨y, m, rfl⟩ := m
    exact steps_inv G (Inv := State.Stop) (fun _ _ k => (k.next _ _ _).1) _ h y m
  · rw [fixed_map, map_true, fixed_serve_steps]
    exact avg_stop h fun a s' k => by simp [indB, k]
  · rw [fixed_under, fixed_route, avg_map]
    refine (avg_bind ..).trans_le ((avg_le_avg fun a _ => ?_).trans_eq (avg_bind ..).symm)
    refine (avg_bind ..).trans_le ((avg_le_avg fun x _ => ?_).trans_eq (avg_bind ..).symm)
    exact (avg_pure ..).trans_le ((e _ _ _ ⟨rfl, State.calm_start, List.not_mem_nil, fun _ => rfl⟩).trans_eq (avg_pure ..).symm)
  · rw [fixed_under, fixed_route, avg_map, serve, map_eq_bind, lawWith_seq, avg_bind, Proof.host, fixed_map, avg_map, e]
    refine sec_le _ _ r (fun a s' h => (avg_pure ..).trans (d _ _ h)) fun a s' w' h => (avg_pure ..).trans_le (k _ _ _ ⟨rfl, h⟩)
  · rw [fixed_map, map_true, fixed_serve_steps, fixed_route, final, fixed_map, map_true, e]
    refine sec_le _ _ r (fun a s' h => by simp [indB, h]) fun a s' w' _ => ?_
    cases a
    · exact (if_neg fun h => Bool.false_ne_true (@of_decide_eq_true _ (propDecidable _) h).1).trans_le zero_le
    · exact (show indB _ ≤ 1 by unfold indB; split_ifs; exacts [le_rfl, zero_le]).trans_eq (if_pos rfl).symm
end Ogive.Three.Proof.Hide.Late
