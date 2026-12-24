import MoulinHelped.Adaptive.Proof.LinkMakeDrew
/-! # The first commit of a key generation -/
open Moulin Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Up MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {a : PrepRun G} {κ : PrepResult G} {l : List KeyState} {ρ : ℕ}

theorem opening_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (hl : l.length < G.maxKeys) (p k) (c : Coins G)
    (F : Moved G × List KeyState → ℝ≥0∞) : let rid := (a.transcript.reply 1).sid
    avg (onBox G g (Sim.opening { w with committed := p } a κ k c) l) F =
      avg keyLaw fun s => avg (each (5 * 256) fun _ => gauss sW) fun wm => avg (unif Omega) fun ω =>
      avg (each 21 fun _ => gauss sW) fun wb => avg (unif Proof.Quotient) fun qm =>
        let aim := simKey (bits (G.params ρ).row s) (opened (g (.a (rhoOf ω))) s qm) ω (trio c.u)
        F (⟨k, a.transcript.task.holders, aim - w.secrets a κ, aim - w.secrets a κ, aim, simWide (s.1 - wm) (weigh (g (.tie rid ω)) s.1 + wb)⟩,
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
theorem ideal_held (ht : a.transcript.task = .keygen ρ) (F : OutputShares → ℝ≥0∞) :
    avg (heldAim w a κ) F = avg keyLaw fun s => avg (unif Proof.Quotient) fun qm =>
      avg (unif Omega) fun ω => avg (unif Trio) fun u => F (midKey (G.params ρ).row s qm ω (trio u)) := by
  refine (Up.mean_map ..).trans ?_
  show avg (w.idealOn Task.blurred a κ) (fun aim => F (a.transcript.task.unguarded aim)) = _
  unfold World.idealOn; rw [ht]
  simp only [Up.mean_bind', Up.mean_pure']
  refine congrArg _ (funext fun s => congrArg _ (funext fun qm => congrArg _ (funext fun ω => ?_)))
  refine Eq.trans ?_ (mean_trio fun x => F (midKey (G.params ρ).row s qm ω x))
  refine congrArg _ (funext fun u => congrArg _ (funext fun x => congrArg F (funext fun y => ?_)))
  cases y <;> rfl
theorem wideOf_zero : wideOf 0 = 0 := by
  funext k; unfold wideOf; rw [nth_of_zero rfl]; rfl
theorem added_keyAdds (ht : a.transcript.task = .keygen ρ) (k : ℕ) (aim : OutputShares) (own : Vals) (π : Table G) (u R) :
    (fun j => (0 : Party G → OutputShares) j + Moved.added ⟨k, a.transcript.task.holders, aim - w.secrets a κ, aim - w.secrets a κ, aim, own⟩
      ⟨0, 0, 0, π, u, R, 0⟩ a.transcript.task.afterCommit j) = keyAdds w a κ aim π own := by
  funext j
  rw [keyAdds, Pi.add_apply, added_old (by rw [ht]; exact notMem_empty _)]
  unfold Moved.added
  generalize w.secrets a κ = tot
  generalize a.transcript.task = t at ht
  subst ht
  rw [Pi.zero_apply, zero_add, if_neg fun h => h rfl, if_neg fun h => h rfl]
  show _ + _ + (Pi.single Output.wideMask (if _ then own else wideOf 0) : OutputShares) = _
  rw [wideOf_zero]
  rfl

theorem firstMake : FirstMake := by
  intro G g hG Ξ w₀ w s ds p q γ n l a κ I W J _ ps hn sd kind _ _ ready F F' h
  obtain ⟨ok, rid, ix, cap⟩ := first_facts firsts_holds hG W ps hn
  obtain ⟨ρ, ht⟩ : ∃ ρ, a.transcript.task = .keygen ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · exact ⟨_, rfl⟩
    · cases kind
    · cases kind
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
  simp only [opening_make hG ok ht hR, Up.mean_comm (unif Trio) (each G.n _)]
  rw [Up.mean_comm (unif (Table G)) (each G.n _)]
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun R _ => ?_)
  rw [mean_pair (A := Table G) (B := Trio)]
  rw [ideal_held ht, Up.mean_comm (unif (Table G × _))]
  refine Up.mean_mono _ fun k hk => ?_
  rw [Up.mean_comm (unif Moulin.Proof.Quotient), Up.mean_comm (unif (Table G × _))]
  simp only [Up.mean_comm (unif (Table G × Trio)) (unif Omega)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun ω _ => ?_
  simp only [Up.mean_comm (unif (Table G × Trio)) (each 21 _),
    Up.mean_comm (unif (Table G × Trio)) (unif Moulin.Proof.Quotient), Up.mean_comm (each 21 _) (unif Moulin.Proof.Quotient)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun qm _ => ?_
  simp only [Up.mean_comm (unif (Table G)) (each 1301 _)]
  rw [Up.mean_comm (unif Trio)]
  simp only [own_make ht]
  let Wt := g (.tie (a.transcript.reply 1).sid ω)
  let Φ (n : ℕ → ℤ) := avg (unif Trio) fun u => avg (unif (Table G)) fun π =>
    F (keyAdds w a κ (midKey (G.params ρ).row k qm ω (trio u)) π fun i => (n i : ℤ))
  refine (mean_each_add (gauss sW) 21 (5 * 256) Φ).trans_le (Up.mean_mono _ fun wm _ => Up.mean_mono _ fun wb _ => ?_)
  simp only [Φ]
  set K := keyAndGram (G.params ρ).row k with hK
  rw [Up.mean_unif_prod, Up.mean_comm (unif (Table G)), mean_turn _ (trioMove_fix (mbOf (moveOf Wt k.1)) K)]
  refine Up.mean_mono _ fun x _ => ?_
  have hm := trio_add (mbOf (moveOf Wt k.1)) K x x
  generalize trio (x + trioMove (mbOf (moveOf Wt k.1)) K x) = m at hm
  have z (A B : Tags.Elt) (k : ℕ) (h : k ≠ 1 ∧ k ≠ 2) : element (testMove A B) k = 0 := by rw [element_testMove, if_neg h.1, if_neg h.2]
  have h1 : m.1 - (trio x).1 = cut (21, 1301) (mbOf (moveOf Wt k.1)) := by rw [hm]; exact add_sub_cancel_left ..
  have h2 : m.2.1 - (trio x).2.1 = tagMove K (element m.2.1 1) := by
    rw [hm]; simp only [element_add, element_tagMove, add_zero, add_sub_cancel_left]
  have h3 : m.2.2 - (trio x).2.2 = testMove (element m.2.2 0) (combineBy (element m.2.2 6) (shareBlock K)) := by
    rw [hm]; simp only [element_add, z _ _ 0 (by decide), z _ _ 6 (by decide), add_zero, add_sub_cancel_left]
  have hp := ps.grows.passed
  have mem (v) := crowd_plain (w := w) (κ := κ) (s := s) (Task.plain_of_make ht) ▸ crowd_mem (I := I) (a := a) (κ := κ) W hp v
  obtain ⟨c, fit⟩ := (ready (midKey (G.params ρ).row k qm ω m) 0 fun j => if a.transcript.task.IsLeader j then 0 else 0).well.fit _ (mem _)
    (by show a.transcript.task matches .keygen _; rw [ht])
  have hh := Task.holders_plain (Task.plain_of_make ht)
  obtain ⟨cπ, -, hc⟩ := padOn_zero sdiff_disjoint (honest_nonempty hG ok) _ (keyMove_zero (w := w) (κ := κ) (s := s) hG ok ht (moveOf Wt k.1)
    (aim := midKey (G.params ρ).row k qm ω m) (aim' := simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω (trio x))
    (fun j hj y h1 h2 => by
      rw [← point_make (π := 0) (u := 0) j ht h1 h2]
      refine Eq.trans ?_ (fit j hj y h1 h2)
      exact (congrFun (fill_make j ht _ _) y).symm)
    fun o e1 e2 => by
      refine claims_less (K := K) (cut_cut ..) (held_secret (secret_of Wt _ k qm ω h1 _) (e1 ▸ h2)) (fun e he => ?_) ?_
      · show element (m.2.2 - (trio x).2.2) e = 0
        rw [h3]; exact z _ _ _ (by revert e; decide)
      · show element (m.2.2 - (trio x).2.2) 2 = element (o .tagTest) 0 * element (m.2.2 - (trio x).2.2) 1
        rw [h3, element_testMove, element_testMove, if_neg (by decide), if_pos rfl, if_pos rfl, e2]; rfl)
  rw [← Up.mean_unif_add cπ]
  refine Up.mean_mono _ fun π _ => h _ _ _ _ _ (element m.2.1 1) rfl ⟨?_, fun hb => ?_⟩
  · rw [added_keyAdds ht]
    let _ := Ξ.set l.length (element m.2.1 1)
    exact drew_make hG ok ht (by rw [rid]; rfl) hl hk wm wb qm ω Wt rfl h1 (wide_less _) (update_self ..) h2 h3
      fun j hj => by rw [latePad, latePad, hh]; exact hc π j hj
  · rw [ht] at hb; cases hb
end MoulinHelped.Adaptive.Link
