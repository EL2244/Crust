import MoulinMajority.Adaptive.Proof.LinkLate
/-! # The first commit of a key generation -/
open Moulin Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Up
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {a : PrepRun G} {κ : PrepResult G} {l : List KeyState} {ρ : ℕ}

theorem opening_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (hl : l.length < G.maxKeys) (p k) (c : Coins G)
    (F : Moved G × List KeyState → ℝ≥0∞) : let rid := (a.transcript.reply 1).sid
    avg (onBox G g (Sim.opening { w with committed := p } a κ k c) l) F =
      avg keyLaw fun s => avg (each (5 * 256) fun _ => gauss sW) fun wm => avg (unif Omega) fun ω =>
      avg (each 21 fun _ => gauss sW) fun wb => avg (unif Proof.Quotient) fun qm =>
        let aim := simKey (bits (G.params ρ).row s) (opened (g (.a (rhoOf ω))) s qm) ω (cut (21, 1301) (nth c.u))
        F (⟨k, a.transcript.task.parties, aim - w.secrets a κ, aim, simWide (s.1 - wm) (weigh (g (.tie rid ω)) s.1 + wb)⟩,
          l ++ [madeKey g (G.params ρ) rid s wm ω wb qm]) := by
  intro rid
  obtain ⟨h, hh⟩ := leads_exists hG ok
  unfold Task.IsLeader at hh
  unfold Sim.opening
  simp only [hh]
  simp only [ht, onBox_bind, onBox_key g l _ hl, Up.mean_bind, Up.mean_map, Option.getD_some, onBox_pure, Up.mean_pure]
  refine congrArg _ (funext fun s => (mean_move1 ..).trans (congrArg _ (funext fun wm => (mean_omega ..).trans ?_)))
  refine congrArg _ (funext fun ω => (mean_move2 ..).trans (congrArg _ (funext fun wb => (mean_opens ..).trans ?_)))
  rfl
theorem wideOf_zero : wideOf 0 = 0 := by
  funext k; unfold wideOf; rw [nth_of_zero rfl]; rfl
theorem added_keyAdds (ht : a.transcript.task = .keygen ρ) (k : ℕ) (aim : OutputShares) (own : Vals) (π : Table G) (u R) :
    (fun j => (0 : Party G → OutputShares) j + Moved.added ⟨k, a.transcript.task.parties, aim - w.secrets a κ, aim, own⟩ ⟨0, 0, 0, π, u, R⟩
      a.transcript.task.afterCommit j) = keyAdds w a κ aim π own := by
  funext j
  unfold keyAdds World.added Moved.added
  generalize w.secrets a κ = tot
  generalize a.transcript.task = t at ht
  subst ht
  rw [Pi.zero_apply, zero_add, if_neg fun h => h rfl, if_neg fun h => h rfl]
  show _ + _ + (Pi.single Output.wideMask (if _ then own else wideOf 0) : OutputShares) = _
  rw [wideOf_zero]
  rfl

theorem firstMake : FirstMake := by
  intro G g hG w₀ w s ds p q γ n l a κ I W J _ ps hn sd kind _ _ F F' h
  obtain ⟨ok, rid, ix, cap⟩ := first_facts firsts_holds hG W ps hn
  obtain ⟨ρ, ht⟩ : ∃ ρ, a.transcript.task = .keygen ρ := make_of kind
  have hl : l.length = w.of w.committed.length := (J.goes ps.grows).keys
  have hR : l.length < G.maxKeys := by
    rw [ht] at cap
    rw [hl, World.of, List.take_length]
    refine lt_of_eq_of_lt (List.countP_congr fun y _ => ?_) cap
    rcases y with ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Task.cap]
  have new : ¬ a.transcript.task.receivers ≠ ∅ := by rw [ht]; exact fun h => h rfl
  unfold midMean freeMean
  simp only [if_neg new]
  rw [mean_firstLate]
  simp only [opening_make hG ok ht hR, Up.mean_comm (unif (Fin 2960 → Twin)) (each G.n _)]
  rw [Up.mean_comm (unif (Table G)) (each G.n _)]
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun R _ => ?_)
  rw [mean_pair (A := Table G) (B := Fin 2960 → Twin)]
  rw [ideal_make ht, Up.mean_comm (unif (Table G × _))]
  refine Up.mean_mono _ fun k hk => ?_
  rw [Up.mean_comm (unif Moulin.Proof.Quotient), Up.mean_comm (unif (Table G × _))]
  simp only [Up.mean_comm (unif (Table G × (Fin 2960 → Twin))) (unif Omega)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun ω _ => ?_
  simp only [Up.mean_comm (unif (Table G × (Fin 2960 → Twin))) (each 21 _),
    Up.mean_comm (unif (Table G × (Fin 2960 → Twin))) (unif Moulin.Proof.Quotient), Up.mean_comm (each 21 _) (unif Moulin.Proof.Quotient)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun qm _ => ?_
  simp only [Up.mean_comm (unif (Table G)) (each 1301 _)]
  rw [Up.mean_comm (unif (Fin 1301 → Twin))]
  simp only [own_make ht]
  let Wt := g (.tie (a.transcript.reply 1).sid ω)
  obtain ⟨c, hc⟩ := pads_shift_zero hG ok _ (sum_split hG ok (dealers_subset _)
    (by have := dealers_ge hG ok; rw [(dealers_card hG ok).1]; omega) (1, -1) (moveOf Wt k.1))
  let Φ (n : ℕ → ℤ) := avg (unif (Fin 1301 → Twin)) fun u => avg (unif (Table G)) fun π =>
    F (keyAdds w a κ (midKey (G.params ρ).row k qm ω (cut (21, 1301) (nth u))) π fun i => (n i : ℤ))
  refine (mean_each_add (gauss sW) 21 (5 * 256) Φ).trans_le (Up.mean_mono _ fun wm _ => Up.mean_mono _ fun wb _ => ?_)
  let pr : (Fin 2960 → Twin) →+ (Fin 1301 → Twin) := ⟨⟨fun u i => u (i.castLE (by decide)), rfl⟩, fun _ _ => rfl⟩
  have onto : Surjective pr := fun u => ⟨fun i => nth u i, funext fun i => nth_fin u i⟩
  have cutpr (u : Fin 2960 → Twin) : cut (21, 1301) (nth (pr u)) = cut (21, 1301) (nth u) := by
    funext i
    refine Prod.ext (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
    · have c : i < 21 := c
      rw [nth_eq, nth_eq, dif_pos (show i < 1301 by omega), dif_pos (show i < 2960 by omega)]; rfl
    · have c : i < 1301 := c
      rw [nth_eq, nth_eq, dif_pos c, dif_pos (show i < 2960 by omega)]; rfl
  simp only [Φ]
  rw [← Up.mean_unif_onto pr onto, mean_lift (fun _ => toFin 2960 (mbOf (moveOf Wt k.1))) (fun _ => c)
    (fun _ _ => rfl) fun _ _ => rfl]
  refine Up.mean_mono _ fun x _ => h _ _ _ _ _ rfl ⟨?_, fun hb => ?_⟩
  · rw [cutpr, added_keyAdds ht]
    exact drew_make hG ok ht (by rw [rid]; rfl) hl hk wm wb qm ω Wt rfl (cut_nth_add (by decide) (by decide) _ _)
      (wide_less _) (hc x.1)
  · rw [ht] at hb; cases hb
end MoulinMajority.Adaptive.Link
