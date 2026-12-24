import Ml87.Glaze.Moulin.Proof.Engine.FormAskHop
import Ml87.Glaze.Moulin.Proof.Engine.FormAskNat
import Ml87.Glaze.Moulin.Proof.Engine.FormAskWalk2
-- A copy of `Moulin.Proof.Engine.FormAsk`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] Scene.exchange Scene.products Scene.middle toss covers Hidden.times closing Scene.first
  Scene.rest family elt interval flat Common.Coin.unif drawn secrets Scene.front Front.back
theorem sum_strides : ∑ r : Fin 86, 16384 / strides r = 43520 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 16384 / if i < 2 then 1 else 128)]; decide
theorem proper_cover (X : Fin 86 → O) : Proper strides 1 [0.0035] (coverRun upA asked D j X).run [] 43520 := by
  unfold coverRun
  refine proper_up (ends_true _) fun x _ => ?_
  refine proper_up (ends_true _) fun F _ => ?_
  refine proper_up (ends_true _) fun c _ => ?_
  refine proper_ask (by simp) (by simp) (paid_cover c.2.2) sum_strides.le fun g => ?_
  refine proper_up (ends_true _) fun r _ => ?_
  exact proper_last _
theorem cover_hop (hH : Hints) : Under (grow (-94)) 0 (coverGame D j false) (coverGame D j true) ∧
    Under (grow (-94)) 0 (coverGame D j true) (coverGame D j false) := by
  have key := hop hH strides 1 .small [0.0035] 43520 (fun i => by unfold strides; split_ifs <;> norm_num) fit_cover
    (fun X => coverRun upA asked D j X) (fun y => coverRun id y.2 D j y.1)
    (fun x => coverRun_map D j (reads_on x).morph upA (reads_on x).up asked _ (reads_on x).ask x)
    (fun h x => coverRun_map D j (reads_from h).morph upA (reads_from h).up asked _ (reads_from h).ask x)
    (proper_cover D j)
  exact ⟨(Under.of_dom key.1).mono cost_cover le_rfl, (Under.of_dom key.2).mono cost_cover le_rfl⟩
abbrev costN : ℝ≥0∞ := cost (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004] 3146008
abbrev costB : ℝ≥0∞ := cost (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035] 98560
abbrev costC : ℝ≥0∞ := cost (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035] 45312
theorem hop_n (hH : Hints) (hL : D.L.Fits D.t) (tb tc : Bool) :
    Under costN 0 (game D j false tb tc) (game D j true tb tc) ∧
      Under costN 0 (game D j true tb tc) (game D j false tb tc) := by
  have key := hop hH (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004] 3146008 (fun _ => one_dvd _) fit_n
    (fun x => upA (sourceB tb) >>= fun b => upA (sourceC tc) >>= fun c =>
      Ops.whole D ⟨upA, asked, upH b.2, upH c.2⟩ j x b.1 c.1)
    (fun n => do let b ← sourceB tb; let c ← sourceC tc; Ops.whole D ⟨id, n.2, b.2, c.2⟩ j n.1 b.1 c.1)
    (fun x => by
      have hφ := reads_on (G := G) x
      simp only [hφ.bind, hφ.up]
      exact bind_congr fun b => bind_congr fun c =>
        whole_map D j hφ.morph ⟨upA, asked, upH b.2, upH c.2⟩ ⟨id, hintOn x, b.2, c.2⟩ (fun p => hφ.up p) hφ.ask
          (fun _ _ _ _ _ => hφ.up _) (fun _ _ _ _ _ => hφ.up _) x b.1 c.1)
    (fun h x => by
      have hφ := reads_from (G := G) h
      simp only [hφ.bind, hφ.up]
      exact bind_congr fun b => bind_congr fun c =>
        whole_map D j hφ.morph ⟨upA, asked, upH b.2, upH c.2⟩ ⟨id, hintFrom h, b.2, c.2⟩ (fun p => hφ.up p) hφ.ask
          (fun _ _ _ _ _ => hφ.up _) (fun _ _ _ _ _ => hφ.up _) x b.1 c.1)
    (fun x => proper_up (ends_true _) fun b _ => proper_up (ends_true _) fun c _ => proper_n D j hL _ _ x b.1 c.1)
  exact ⟨Under.of_dom key.1, Under.of_dom key.2⟩
theorem hop_b (hH : Hints) (tn tc : Bool) :
    Under costB 0 (game D j tn false tc) (game D j tn true tc) ∧
      Under costB 0 (game D j tn true tc) (game D j tn false tc) := by
  have key (n : (Fin 176 → O) × Hint (Steps G) (Fin 176)) := hop hH (fun _ : Fin 4 => 1) 1 .small
    [0.0006, 0.0006, 0.0026, 0.0035] 98560 (fun _ => one_dvd _) fit_b
    (fun x => upA (sourceC tc) >>= fun c => Ops.whole D ⟨upA, upH n.2, asked, upH c.2⟩ j n.1 x c.1)
    (fun b => do let c ← sourceC tc; Ops.whole D ⟨id, n.2, b.2, c.2⟩ j n.1 b.1 c.1)
    (fun x => by
      have hφ := reads_on (G := G) x
      simp only [hφ.bind, hφ.up]
      exact bind_congr fun c =>
        whole_map D j hφ.morph ⟨upA, upH n.2, asked, upH c.2⟩ ⟨id, n.2, hintOn x, c.2⟩ (fun p => hφ.up p)
          (fun _ _ _ _ _ => hφ.up _) hφ.ask (fun _ _ _ _ _ => hφ.up _) n.1 x c.1)
    (fun h x => by
      have hφ := reads_from (G := G) h
      simp only [hφ.bind, hφ.up]
      exact bind_congr fun c =>
        whole_map D j hφ.morph ⟨upA, upH n.2, asked, upH c.2⟩ ⟨id, n.2, hintFrom h, c.2⟩ (fun p => hφ.up p)
          (fun _ _ _ _ _ => hφ.up _) hφ.ask (fun _ _ _ _ _ => hφ.up _) n.1 x c.1)
    (fun x => proper_up (ends_true _) fun c _ => proper_b D j _ _ n.1 x c.1)
  exact ⟨Under.bind_of (ends_true _) fun n _ => Under.of_dom (key n).1,
    Under.bind_of (ends_true _) fun n _ => Under.of_dom (key n).2⟩
theorem hop_c (hH : Hints) (tn tb : Bool) :
    Under costC 0 (game D j tn tb false) (game D j tn tb true) ∧
      Under costC 0 (game D j tn tb true) (game D j tn tb false) := by
  have key (n : (Fin 176 → O) × Hint (Steps G) (Fin 176)) (b : (Fin 4 → O) × Hint (Steps G) (Fin 4)) :=
    hop hH (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035] 45312 (fun _ => by norm_num) fit_c
    (fun x => Ops.whole D ⟨upA, upH n.2, upH b.2, asked⟩ j n.1 b.1 x)
    (fun c => Ops.whole D ⟨id, n.2, b.2, c.2⟩ j n.1 b.1 c.1)
    (fun x => whole_map D j (reads_on x).morph ⟨upA, upH n.2, upH b.2, asked⟩ ⟨id, n.2, b.2, hintOn x⟩
      (fun p => (reads_on x).up p) (fun _ _ _ _ _ => (reads_on x).up _)
      (fun _ _ _ _ _ => (reads_on x).up _) (reads_on x).ask n.1 b.1 x)
    (fun h x => whole_map D j (reads_from h).morph ⟨upA, upH n.2, upH b.2, asked⟩ ⟨id, n.2, b.2, hintFrom h⟩
      (fun p => (reads_from h).up p) (fun _ _ _ _ _ => (reads_from h).up _)
      (fun _ _ _ _ _ => (reads_from h).up _) (reads_from h).ask n.1 b.1 x)
    (fun x => proper_c D j _ _ n.1 b.1 x)
  exact ⟨Under.bind_of (ends_true _) fun n _ => Under.bind_of (ends_true _) fun b _ => Under.of_dom (key n b).1,
    Under.bind_of (ends_true _) fun n _ => Under.bind_of (ends_true _) fun b _ => Under.of_dom (key n b).2⟩
theorem game_hops (hH : Hints) (hL : D.L.Fits D.t) :
    Under (grow (-83)) 0 (game D j false false false) (game D j true true true) ∧
      Under (grow (-83)) 0 (game D j true true true) (game D j false false false) := by
  have h1 := hop_n D j hH hL false false
  have h2 := hop_b D j hH true false
  have h3 := hop_c D j hH true true
  refine ⟨((h1.1.trans h2.1).trans h3.1).mono ?_ (by simp), ((h3.2.trans h2.2).trans h1.2).mono ?_ (by simp)⟩
  · exact cost_three
  · calc costC * costB * costN = costN * costB * costC := by ring
      _ ≤ _ := cost_three
end Moulin.Engine.Hiding
