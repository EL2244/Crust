import MoulinHelped.Adaptive.Proof.CheckFamilies
import MoulinHelped.Adaptive.Proof.CheckStep
import MoulinHelped.Adaptive.Proof.CheckTop
/-! # The check is sound in the game with falls -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

variable {α : Type} {n i : ℕ}
theorem ridAt_suffix {w w' : World G} (h : w.tables <:+ w'.tables) (e : w.ridAt n = some I) : w'.ridAt n = some I := by
  obtain ⟨m, hm⟩ := h
  simp only [World.ridAt, Option.map_eq_some_iff] at e ⊢
  obtain ⟨y, hy, rfl⟩ := e
  refine ⟨y, ?_, rfl⟩
  rw [← hm, List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]
  exact hy
/-- Once the session has its number, the event is one of four. -/
theorem reach_four (A : Prog (Act G) Act.Reply α) (h : z.w.ridAt n = some I) : Stop.reach (Host g) (fun z => EvAt z n i) A z ≤
    ∑ v ∈ range 4, Stop.reach (Host g) (fun z => Ev ⟨I, pick G i I.1.committee⟩ z v) A z :=
  (Stop.reach_mono (Inv := fun z : Stand G => z.w.ridAt n = some I) (B' := fun z => ∃ v ∈ range 4, Ev ⟨I, pick G i I.1.committee⟩ z v)
    (fun _ _ hz y hy => ridAt_suffix (host_tables y hy) hz)
    (fun z hz ⟨I', hI', v, hv, e⟩ => by
      obtain rfl : I = I' := Option.some.inj (hz.symm.trans hI')
      exact ⟨v, mem_range.2 hv, e⟩) A z h).trans (Stop.reach_sum (range 4) (fun v z => Ev ⟨I, pick G i I.1.committee⟩ z v) _ _)
/-- The move that draws the table of the session. -/
theorem draw_le (fit : G.Fit) (hz : Good z) (h : Takes z S.I c r p a k) (hT : z.w.tables.lookup S.I = none)
    (K : Response G → Prog (Act G) Act.Reply α) :
    ∑ v ∈ range 4, mean (unif (Table G)) (fun T => mean (Host g (.move (.reply c r p)) (add z S.I T)) fun y =>
      Stop.reach (Host g) (fun z => Ev S z v) (K y.1) y.2) ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  have sup (T) (y) (hy : y ∈ (Host g (.move (.reply c r p)) (add z S.I T)).support) : y ∈ (Host g (.move (.reply c r p)) z).support := by
    rw [host_draw h hT, PMF.mem_support_bind_iff]; exact ⟨T, PMF.mem_support_uniformOfFintype T, hy⟩
  by_cases ok : S.Ok ∧ Live S z
  swap
  · refine (Finset.sum_eq_zero fun v _ => le_antisymm (mean_le _ fun T _ => mean_le _ fun y hy => ?_) zero_le).le.trans zero_le
    exact (quiet_zero fit _ (host_good fit hz y (sup T y hy)).1 fun hS ly => absurd ⟨hS, host_live y (sup T y hy) ly⟩ ok).le
  obtain ⟨hS, hl⟩ := ok
  have ht := tame_of hz.1
  refine families hS _ fun v _ X _ _ E N F T => ?_
  simp only [add_bump hT]
  refine ask_le (g := g) (x := .move (.reply c r p)) (α := α) fit add_lookup
    (cases_all hS F (tame_add ht) hl add_lookup (fun δ => ?_) ?_ _) K (fun δ y hy => ?_) fun (b : Response G) => family (g := g) fit hS F (K b)
  · rw [← add_bump hT, view_add ht hT]; exact hz.2 S hS hl
  · rw [view_add ht hT]; exact view_blind ht hT
  · rw [← add_bump hT] at hy; exact (host_good fit hz y (sup _ y hy)).1
theorem rare : Rare := by
  intro G α g A n i fit
  let _ := Bad.of (G := G) ∅
  refine Stop.reach_le_of_draw (Inv := Good) (C := fun z => ∃ I, z.w.ridAt n = some I) (fun x z hz y hy => (host_good fit hz y hy).1)
    (fun z _ hc ⟨I, hI, _⟩ => hc ⟨I, hI⟩) (fun x z K hz hc => ?_) A _ (good_init fit) (by simp [World.ridAt, Stand.init, GameState.init])
  by_cases hex : ∃ y ∈ (Host g x z).support, ∃ I, y.2.w.ridAt n = some I
  swap
  · rw [mean_congr _ fun y hy => if_neg fun e => hex ⟨y, hy, e⟩, mean_const]; exact zero_le
  obtain ⟨y₀, hy₀, I₀, hI₀⟩ := hex
  have hn : z.w.ridAt n = none := by simpa [Option.eq_none_iff_forall_ne_some] using hc
  rcases host_new y₀ hy₀ with e | ⟨c, r, p, a, k, I, T₀, rfl, h, hT, e⟩
  · exact absurd ⟨I₀, by simpa only [World.ridAt, e] using hI₀⟩ hc
  have hlen : n = z.w.tables.length := by
    have h1 := Stop.ridAt_none_le hn
    have h2 := Stop.ridAt_some_lt hI₀
    rw [e, List.length_cons] at h2
    omega
  have rid (T) (y) (hy : y ∈ (Host g (.move (.reply c r p)) (add z I T)).support) : y.2.w.ridAt n = some I :=
    ridAt_suffix (host_tables y hy) (hlen ▸ Stop.ridAt_top (J := (I, T)) (l := z.w.tables) rfl)
  rw [host_draw h hT, mean_bind, mean_bind, mean_congr _ fun T _ => mean_congr _ fun y hy => if_pos ⟨I, rid T y hy⟩,
    mean_congr (unif (Table G)) (g' := fun _ => 1) fun T _ => (mean_congr _ fun y hy => if_pos ⟨I, rid T y hy⟩).trans (mean_const _ _),
    mean_const, mul_one]
  refine le_trans ?_ (draw_le (g := g) (S := ⟨I, pick G i I.1.committee⟩) fit hz h hT K)
  rw [← mean_sum]
  refine mean_mono _ fun T _ => ?_
  rw [← mean_sum]
  exact mean_mono _ fun y hy => reach_four _ (rid T y hy)
end MoulinHelped.Adaptive.Chk
open MoulinMajority
namespace MoulinHelped.Adaptive
theorem checks : Checks := Chk.checks_of Chk.rare
end MoulinHelped.Adaptive
