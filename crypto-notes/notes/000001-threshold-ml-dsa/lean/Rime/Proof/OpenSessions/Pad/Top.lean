import Common.OracleGames.Proof.Chains
import Rime.Proof.OpenSessions.Pad.Box
import Rime.Proof.OpenSessions.Pad.Like
import Rime.Proof.Oracle.Lifted.PadGamePTop
open Common.Hop Common.PadGame
noncomputable section
namespace Rime
namespace Sess
namespace Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Tool.Hyb
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} (g : Tables ℓ W)

abbrev earlySim : Sim ℓ W (Low ℓ W) := drawn (fun x _ => base false x) fips
structure Early (P : Pend ℓ W → Prop) (n : ℕ) (x : Two ℓ W Unit (PadBox ℓ W)) : Prop where
  same : x.K'.next = x.K.next ∧ x.K'.passed = x.K.passed ∧ x.K'.rows = x.K.rows
  cells : x.t'.cells = fun _ => none
  log : x.K'.log ⊆ x.K.log
  shown : x.K'.shown = x.t'.shown
  next : x.t'.next ≤ n
  wait : ∀ p, P p → p.1 < n ∧ x.t'.made p.1 = some ⟨p.2.1, x.K.made p.1, p.2.2⟩ ∧
    (.inl (p.2.1.pt (x.K.made p.1)), p.2.1.digest p.2.2) ∈ x.K.log
theorem match_early : Match (plain g) (boxed g false) (anew earlySim) padding (seedCount W) Early where
  left := rfl
  right := rfl
  mono h i l := ⟨h.same, h.cells, h.log, h.shown, h.next.trans l, fun p u => ⟨(h.wait p (i p u)).1.trans_le l, (h.wait p (i p u)).2⟩⟩
  same h := h.same
  note a d h := ⟨h.same, h.cells, List.cons_subset_cons _ h.log, h.shown, h.next,
    fun p u => ⟨(h.wait p u).1, (h.wait p u).2.1, List.mem_cons_of_mem _ (h.wait p u).2.2⟩⟩
  set a b c h := ⟨⟨rfl, rfl, rfl⟩, h.cells, h.log, h.shown, h.next, h.wait⟩
  h {_ _ x} y h := by
    obtain ⟨a, u, v⟩ := values g false y .empty x.t' h.cells.symm
    exact .value (fun F => by rw [show (anew earlySim).h y x.K = _ from base_over y]; exact v F) u
  f t t' y := .value (val_plain g (.inl y) ·) (val_side g false (.inl y) · t')
  close {P n x} st sd j h l c := fun F F' le => by
    rw [val_close g false F' sd x.K' ⟨h.next.trans l, c⟩]
    simp only [Bool.false_eq_true, if_false, avg_pure]
    refine (run_draw ..).trans_le (avg_mono _ fun s => ?_)
    refine ((val_map ..).trans (val_read g st _ s)).trans_le (le _ _ _ _ ⟨rfl, ?_, rfl⟩)
    refine ⟨h.same, h.cells, List.subset_cons_of_subset _ h.log, h.shown, le_rfl, fun p u => ?_⟩
    rcases u with u | rfl
    · have := h.wait p u
      have e : p.1 ≠ j := by omega
      simp only [update_of_ne e]
      exact ⟨by omega, this.2.1, List.mem_cons_of_mem _ this.2.2⟩
    · simp only [update_self]
      exact ⟨Nat.lt_succ_self _, trivial, List.mem_cons_self⟩
  «show» {P n x} st j v h i := fun F F' le => by
    obtain ⟨-, e, u⟩ := h.wait _ i
    rw [val_show g false F' v x.K' e]
    simp only [Bool.false_eq_true, if_false, avg_pure]
    refine (val_pure ..).trans_le (le _ _ _ _ ⟨rfl, ?_, rfl⟩)
    refine ⟨h.same, h.cells, List.cons_subset.2 ⟨u, h.log⟩, congrArg _ h.shown, h.next, fun p u => ?_⟩
    simp only [update_of_ne u.2]
    exact h.wait p u.1
def padOut (late b : Bool) (B : PadBox ℓ W) : Bool := decide (b = true ∨ late = false ∧ ¬ B.shown.Nodup)
theorem ends_early (c : Win) : Ends (Early (W := W)) (backed c) (sharp c) (fun b _ => b) (padOut false) := by
  intro ok s t K' B P n h e
  obtain ⟨e1, e2, e3⟩ := of_decide_eq_true e
  refine decide_eq_true ?_
  by_cases d : B.shown.Nodup
  · refine .inl (decide_eq_true ⟨e1, ⟨fun a i b j => e2 a (h.log i) b (h.log j), h.shown ▸ d⟩, e3.imp id fun u => ?_⟩)
    intro p i; exact u p (h.same.2.1 ▸ i)
  · exact .inr ⟨rfl, d⟩

structure Late (P : Pend ℓ W → Prop) (n : ℕ) (x : Two ℓ W (PadBox ℓ W) Unit) : Prop where
  same : x.K'.next = x.K.next ∧ x.K'.passed = x.K.passed ∧ x.K'.rows = x.K.rows
  cells : x.K'.cells = x.t.cells
  log : x.K'.log = x.K.log
  shown : x.K'.shown = x.K.shown
  next : x.t.next ≤ n
  wait : ∀ p, P p → p.1 < n ∧ ∃ sd, x.t.made p.1 = some ⟨p.2.1, sd, p.2.2⟩
theorem match_late : Match (boxed g true) (plain g) padding (written (base false) fips) (seedCount W) Late where
  left := rfl
  right := rfl
  mono h i l := ⟨h.same, h.cells, h.log, h.shown, h.next.trans l, fun p u => ⟨(h.wait p (i p u)).1.trans_le l, (h.wait p (i p u)).2⟩⟩
  same h := h.same
  note a d h := ⟨h.same, h.cells, congrArg (List.cons _) h.log, h.shown, h.next, h.wait⟩
  set a b c h := ⟨⟨rfl, rfl, rfl⟩, h.cells, h.log, h.shown, h.next, h.wait⟩
  h {_ _ x} y h := by
    obtain ⟨a, u, v⟩ := values g true y x.K' x.t h.cells
    exact .value u v
  f t t' y := .value (val_side g true (.inl y) · t) (val_plain g (.inl y) ·)
  close {P n x} st sd j h l c := fun F F' le => by
    rw [val_close g true F sd x.K ⟨h.next.trans l, c⟩]
    refine le_of_le_of_eq ((avg_mono _ fun s => ?_).trans_eq (Tool.Hyb.avg_const ..)) ((val_map ..).trans (val_sample ..)).symm
    refine avg_mono _ fun v => le _ _ _ _ ⟨rfl, ⟨h.same, h.cells, h.log, h.shown, le_rfl, fun p u => ?_⟩, rfl⟩
    rcases u with u | rfl
    · have := h.wait p u
      have e : p.1 ≠ j := by omega
      simp only [update_of_ne e]
      exact ⟨by omega, this.2⟩
    · exact ⟨Nat.lt_succ_self _, s, update_self ..⟩
  «show» {P n x} st j v h i := fun F F' le => by
    obtain ⟨-, sd, e⟩ := h.wait _ i
    rw [val_show g true F v x.K e]
    simp only [if_true]
    refine le_of_le_of_eq (avg_mono _ fun s => ?_) ((val_map ..).trans (val_sample ..)).symm
    refine le _ _ _ _ ⟨rfl, ?_, rfl⟩
    refine ⟨h.same, congrArg (update · (st, s) (some v)) h.cells, congrArg (List.cons _) h.log, congrArg (List.cons _) h.shown,
      h.next, fun p u => ?_⟩
    simp only [update_of_ne u.2]
    exact h.wait p u.1
theorem ends_late (c : Win) : Ends (Late (W := W)) (sharp c) (sharp c) (padOut true) fun b _ => b := by
  intro ok s B K' t P n h e
  obtain ⟨e1, e2, e3⟩ := of_decide_eq_true ((of_decide_eq_true e).elim id fun u => nomatch u.1)
  refine decide_eq_true ⟨e1, ⟨fun a i b j => e2.1 a (h.log ▸ i) b (h.log ▸ j), h.shown ▸ e2.2⟩, e3.imp id fun u => ?_⟩
  intro p i; exact u p (h.same.2.1 ▸ i)

theorem pad_eq (late : Bool) (D : Caller (PadReply (W := W))) : chance Stem.law (seedCount W) late (D ()) =
    (Game.on (V := Ans Seed Stem.Ans) (fun p => p.1.law) (pure ((), .empty)) (world late)
      fun b B => pure (padOut late b B)).chance D := by
  rw [Hop.chance_on, chance]
  rw [show play (pure ((), .empty)) (world late) (fun b B => pure (padOut late b B)) D =
    (fun r : Bool × PadBox ℓ W => padOut late r.1 r.2) <$> (D ()).serve (world late) .empty from rfl, lazy_map, lazy_map,
    PMF.map_apply, PMF.map_apply]
  refine congrArg _ <| tsum_congr fun r => ?_
  congr 1
  simp [padOut]
theorem route_keeps (T : Tools) (p : Prog _ (Common.Two (Rest.Ans seeded) (Ans Seed Stem.Ans)) Bool) :
    lazy (lowLaw (W := W)) (p.via route) (fun _ => none) = lazy (Common.laws (restLaw seeded) fun p => p.1.law) p fun _ => none := by
  refine T.tables.1 _ _ _ _ _ _ _ place back p place_injective ?_
  rintro ((_ | _) | ⟨_ | _ | _, _⟩) <;> exact PMF.map_id _
theorem card_seed : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show (384 : ℕ) = 8 * 48 from rfl, pow_mul]; norm_num
instance (st : Stem ℓ W) : Countable st.Ans := by cases st <;> infer_instance
theorem padding_costs {o : PadCall ℓ W → Bool} {a : ℕ} (h : ∀ p, (o (.ask p)).toNat ≤ a) (s : ∀ y, o (.send y) = false) :
    (padding (W := W)).Costs (onBelow o) a 0 := by
  have e (y) (n) : Law.Calls (onBelow o) (above (R := PadReply) (.send y) : Prog _ (Under ℓ W) _) n :=
    calls_call _ (by simp [s])
  refine shaped_costs (m := padding) rfl (fun x _ => ?_) (fun _ => calls_call _ (Nat.zero_le _)) (fun _ _ _ => .up (Law.calls_map.2 (e _ _)))
    fun _ _ _ _ => Law.calls_map.2 (e _ _)
  cases x <;> first | exact calls_call _ (h _) | exact calls_call _ (Nat.zero_le _)
end Pair
open Shared.Games Shared.GamesRime Common Rime.Sess.Pair in
theorem pads (T : Tools) : Pads := fun ℓ W C' c B _ _ v N hv hB => by
  let L := simLayer C' (restLaw seeded) padding c (sharp c)
  have prof {o : PadCall ℓ W → Bool} (h : ∀ p, o (.ask p)) : L.Profile isOra o (max · 1) :=
    sim_profile _ _ _ _ (fun x _ k => by
      cases x <;> first | exact weigh_below (h _) (le_max_left ..) | exact weigh_side _ (le_max_right ..))
      fun _ _ => weigh_side _ (le_max_right ..)
  have gains := (T.passes _ _ _ _ _ _ _ _ L isOra (· matches .ask _) _ (prof fun _ => rfl)).1 ⟨.start 0 0 0 fun _ => (W.identity.gen 0).1⟩ B v _
    (sim_own _ _ _ _ T (padding_costs (a := 1) (fun _ => le_rfl) fun _ => rfl) hB) hv
  have looks := (T.passes _ _ _ _ _ _ _ _ L isOra (fun x => !x matches .look _) _ (prof fun _ => rfl)).2.1 B _
    (sim_own _ _ _ _ T (padding_costs (a := 0) (fun _ => le_rfl) fun _ => rfl) hB) ()
  simp only [Bool.not_not, mul_zero, zero_mul] at looks
  obtain ⟨Z, V, C, out, ok, hid, lo, hi⟩ := carry _ Seed _ Stem.law (seedCount W) (L.run B ())
  rw [card_seed] at hid lo
  have near := T.hides _ _ _ _ (L.run B) (v.under (max · 1) (work ℓ * 1 * (N + 2))) 0 _ (by positivity)
    (by convert gains using 2 with x; cases x <;> rfl) (by convert looks using 2 with x; cases x <;> rfl) Z V C out ok hid
  rw [pad_eq, lift _ _ _ _ _ _ _ _ _ route (route_keeps T)] at lo hi
  rw [← pow_succ'] at lo
  refine ⟨Hide.chance C true (L.run B ()) out, ENNReal.toReal_nonneg, ?_, chains.2.2.1 _ _ _ _ _ _ _ ?_ ?_ near⟩
  · refine (low_anew C' (m := earlySim) rfl c (backed c) (fun _ _ _ h => h) B).trans (le_trans ?_ lo)
    rw [low_eq]
    refine pres_le C' (shaped_tame (m := anew earlySim) rfl (fun _ _ _ K => ?_) fun _ _ _ K => Eq.refl K.next) (fun _ => Early) match_early
      (fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ h => h, rfl, le_rfl, fun _ h => h.elim⟩) (fun _ => ends_early c) B
    exact leaves_bind (P := (·.2 = K)) (leaves_map _ fun _ => rfl) fun r e => leaves_map _ fun _ => (congrArg Kept.next e :)
  · refine add_le_add (hi.trans ?_) (by simp [Gains.under])
    rw [late, low_eq]
    exact pres_le C' (shaped_tame (m := padding) rfl (fun _ _ _ K => leaves_map _ fun _ => Eq.refl K.next)
      fun _ _ _ K => leaves_map _ fun _ => Eq.refl K.next)
      (fun _ => Late) match_late (fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, le_rfl, fun _ h => h.elim⟩) (fun _ => ends_late c) B
  · simp [Gains.under]
end Sess
end Rime
