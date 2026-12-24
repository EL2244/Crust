import Ml87.Glaze.MoulinUnaided.Proof.EngineTop
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Counts
import Ml87.Glaze.Groups.Proof.Early.Relay
import Ml87.Glaze.Groups.Proof.Engine.Layout
import Ml87.Glaze.Groups.Proof.Engine.Rest
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Top` for keys on small groups.
/-! # From the engine to the late session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (Crs Top Trapdoor Mode hybrid prior)
open MoulinUnaided.Engine (Consistent honestPart)
open MoulinUnaided.Joined (lazyT_eq Cnt cnt_mode cnt_answer serve_calls via_calls)
attribute [local irreducible] Prog.Same layout
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {τ : Testing} {r : ℕ} {n : Numbers}

theorem setup_ok [Cap] (hρ : Γ.ρ ∈ keys) (hC : #C < Γ.ρ.T) : (setup Γ C).Ok := by
  have h : 2 ≤ Γ.ρ.T ∧ Γ.ρ.T ≤ Γ.ρ.N ∧ Γ.ρ.N ≤ 128 := by
    revert hρ; generalize Γ.ρ = ρ; revert ρ; decide
  refine ⟨fun j => ⟨Nat.le_add_left .., ?_⟩, fun ρ => ⟨fun a _ b _ l => Nat.succ_lt_succ l, h.1, h.2.1.trans h.2.2, (card_le_card inter_subset_right).trans_lt hC, ?_⟩⟩
  · exact (Nat.succ_le_of_lt j.2).trans h.2.2
  · by_cases e : 0 = ρ
    · exact .inr (by simpa [Moulin.Engine.Setup.on, e] using h.2.1)
    · exact .inl (by simp [Moulin.Engine.Setup.on, e])
theorem store_bind {ι : Type} (μ : PMF ι) (told) (f : ι → Party Γ.ρ → ℕ → Quartet) (g : Outer Γ τ) :
    store told (fun _ => μ.map f) g = μ.bind fun u => store told (fun _ => pure (f u)) g := by
  unfold store
  generalize (do let y ← decode told; pure (y, ← g.shared.1 y.1) : Option _) = o
  rcases o with _ | ⟨y, p⟩
  · exact (PMF.bind_const ..).symm
  · simp only [Option.elim_some]; split
    · simp only [pure, PMF.pure_map, PMF.map_comp]; rfl
    · exact (PMF.bind_const ..).symm
theorem draw_right [Cap] : (draw C τ n).Right layout := fun v a u out coins g T _ hc => by
  have e : (fun v => if Matches a out v then dealt a u out v else (given prior (a.Agrees u)).map fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)) =
      fun _ => (given prior (a.Agrees u)).map fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i) := funext fun v => by
    split
    · next m => exact (gives_at hc m).symm
    · rfl
  have : (draw C τ n v a u out g).Same (sample (given prior (a.Agrees u)) >>= fun u' => (rest C τ n).enter v (honestPart (a.entry u' out)) g) := by
    rw [draw, e, store_bind]
    exact Prog.Same.sample_bind _ _ fun y => pure ((), y)
  unfold Prog.Same at this
  simp only [lazyT_eq]
  exact this _ _ T
theorem total_mono {A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ))} {x y : ℝ} (h : x ≤ y) : total n A x ≤ total n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _

/-- The simulator makes at most three calls of the late session for a call of the network. -/
theorem simulating_calls (x z) : Law.Calls (fun _ => true) ((simulating C r).net x z) 3 := by
  let c : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ → Bool | .inl (.inl (.pass _)) | .inl (.inr _) | .inr _ => true | _ => false
  refine Law.calls_map.2 (serve_calls (c := c) (fun q u => ?_) (couple_calls (k := 1) (fun q h => ?_) (fun _ _ => Bool.toNat_le _) x z.2.1) _)
  swap; · cases q <;> first | rfl | exact absurd rfl (h _)
  rcases q with (q | ⟨id, i, k, t⟩) | q
  · let e : Top (boxed (setup Γ C)) → Bool | .base (.final ..) => true | _ => false
    refine Law.calls_map.2 (via_calls (c := e) (fun y => ?_) ?_)
    · rcases y with (_ | ⟨a, v, out⟩) | _ | _
      · trivial
      · refine Hop.calls_ite ?_ trivial
        cases decode (Γ := Γ) out.told
        exacts [trivial, Law.calls_map.2 (Hop.calls_one _)]
      · exact fun _ _ => trivial
      · trivial
    · have quiet (y : Moulin.Engine.Move (boxed (setup Γ C))) (hy : ∀ q, y ≠ .base q) (w) : Cnt e (Moulin.Engine.answer (rules r) z.1.1
          { (hybrid (rules r) z.1.1 z.1.2 r : Mode (boxed (setup Γ C))) with pass := fun _ _ _ _ => pure none } y w) 0 :=
        cnt_mode (F := boxed (setup Γ C)) (e := e) (n := 0) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) _ _ (fun _ _ _ _ => by exact .pure _) y (fun q h => absurd h (hy q)) w
      cases q with
      | pass k =>
        simp only [Act.on, serve_map, serve_call]
        exact Law.calls_map.2 (cnt_answer (F := boxed (setup Γ C)) (e := e) (n := 1) (fun _ _ => rfl) (fun _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) (fun _ _ => rfl) _ _ _ _ _ _ (.pass k ())
          (fun _ h => by cases h) _)
      | start j t => simp only [Act.on, serve_call]; exact quiet (.start j t) (fun _ h => by cases h) _
      | reply k y held => simp only [Act.on, serve_call]; exact quiet (.reply k y held 0) (fun _ h => by cases h) _
      | coin a d => simp only [Act.on, serve_call]; exact quiet (.coin a d) (fun _ h => by cases h) _
      | look => simp only [Act.on, serve_call]; exact quiet .look (fun _ h => by cases h) _
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Law.calls_map.2 (Hop.calls_one _)
theorem reduce_counted {A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ))} (h : Counted₂ n A) : Counted₂ n.delayed (reduce A) := fun x => by
  have := Delay.run_counted (C := C) (T := simulating C r) (k := 3) (by decide) simulating_calls (Delay.defer_counted h) x
  exact ⟨this.1, Law.calls_mono this.2 (by simp only [Numbers.delayed]; omega)⟩

theorem toSession_of (hD : Defers)
    (hR : ∀ Γ τ C r n (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ))), Γ.OnLines → RealTie r n B)
    (hI : ∀ Γ τ C r n (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ))), Γ.OnLines → IdealTie r n B) : ToSession := fun Γ τ C r n A ok hC => by
  refine ⟨?_, reduce_counted⟩
  have := MoulinUnaided.engine_realizes_drawn _ _ _ (draw C τ n) (rules r) (coupled (defer A)) (setup_ok ok.1 hC) (fits Γ C) draw_right
  rw [hD Γ τ _ n C A rfl, hR Γ τ C r n _ ok, ← real_game]
  exact this.trans (total_mono (A := A) ((ideal_game _).trans ((hI Γ τ C r n _ ok).trans (sim_game _).symm)).le)

end Glaze.Game.Joined.OnEngine
