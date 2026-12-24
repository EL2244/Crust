import Rime.Mldsa87.Proof.BoxSpec
import Rime.Mldsa87.Witness.Live.KeyWin
import Rime.Proof.Bound.Wit
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Shared.Games Shared.GamesRime Common Quantum
open Rime.Live (Play Goes onGame mem_pure)
open Rime.Bound (layered layered_shadow mass_one after_caps script_calls wins_by map_map)
set_option maxRecDepth 100000
attribute [local irreducible] keyCheckOne gaussianSample
theorem met_by {y : Toy} (hy : y.Fit) (T : Signer y.G) (f : Forgery y.G)
    (Γ : Game (Party y.G → Option y.G.W.identity.VK) (Call.Reply (T := T)) (Forgery y.G)) (sess)
    (win : ∀ l, Goes (toyTable T sess fun _ => 0) answer (st0 T) l (keyState T) →
      0 < Γ.chance fun _ => (fun _ => f) <$> Rime.Live.script l) :
    ∃ (A : Quantum.Attacker (Party y.G → Option y.G.W.identity.VK) (Call T) Call.Reply (Forgery y.G)) (h N : ℕ),
      A.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧ Sends Call.isOra A.shadow N ∧
      0 < Γ.chance A.shadow := by
  let p : Prog (Call T) Call.Reply (Forgery y.G) := (fun _ => f) <$> Rime.Live.script (keyPlay T)
  have e (i : Party y.G → Option y.G.W.identity.VK) : (layered (.ora (.f [])) p).shadow i =
      (fun _ => f) <$> Rime.Live.script (⟨.ora (.f []), (0 : Out)⟩ :: keyPlay T) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (Bound.map_map _ (fun _ => f) _).symm))
  refine ⟨layered (.ora (.f [])) p, (keyPlay T).length, (keyPlay T).length + 1,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ f _)⟩⟩,
    fun i => e i ▸ script_calls _ f _, fun i => e i ▸ script_calls _ f _, ?_⟩
  rw [funext e]
  exact win _ (.cons (x := .ora (.f [])) (r := (0 : Out)) (s' := st0 T) (mem_pure (toyTable T sess fun _ => 0) _) (goes_key hy))
theorem metBy {y : Toy} (hy : y.Fit) (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) :
    ∃ (A : Quantum.Attacker (Party y.G → Option y.G.W.identity.VK) (Call T) Call.Reply (Forgery y.G)) (h N : ℕ),
      A.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧ Sends Call.isOra A.shadow N ∧
      0 < (game T c).chance A.shadow :=
  let sess := fun x => (T.law x).support_nonempty.some
  met_by hy T ⟨rec0 y, [], [], forged 0, forged 0⟩ (game T c) sess fun _ h => wins_by (game T c) _
    (toyTable_support T sess (fun _ => 0) fun x => (T.law x).support_nonempty.some_mem) _ (first_mem c) (Goes.game c h)
    (last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c))
theorem metBy_zero {ρ : Row} {C h F} (hy : (rowToy ρ C h F).Fit) : let W := toyWorld ρ.n C h F
    ∃ (A : Quantum.Attacker (Fin ρ.n → Option W.identity.VK) (Call (signer ρ W)) Call.Reply (Forgery (setting ρ W))) (k N : ℕ),
      A.Caps Call.isOra 1 1 1 k ∧ (∀ i, Law.Calls Call.isOra (A.shadow i) (k + 1)) ∧ Sends Call.isOra A.shadow N ∧
      0 < (zero ρ W).chance A.shadow := by
  let T := signer ρ (toyWorld ρ.n C h F)
  let sess := fun x => (T.law x).support_nonempty.some
  exact met_by (y := rowToy ρ C h F) hy T (bare0 _) (zero ρ _) sess fun _ g => wins_by (zero ρ _) _
    (toyTable_support T sess (fun _ => 0) fun x => (T.law x).support_nonempty.some_mem) _
    (first_mem (y := rowToy ρ C h F) (T := T) (sess := sess) (fips := fun _ => 0) .released)
    (Goes.game (y := rowToy ρ C h F) (T := T) .released g) (zero_last sess)
theorem toy_verifies (x c m rnd s) (e : Rime.Live.toyScheme.sign (Rime.Live.toyScheme.gen x).2 c m rnd = some s) :
    Rime.Live.toyScheme.verify (Rime.Live.toyScheme.gen x).1 c m s := by cases e; exact decide_eq_true rfl
theorem rate_pos {G : Setting} (h : (G.t < G.n ∨ ∀ x, G.redraw x) ∨ (∃ X, G.dist.draw X = some 0) ∧ G.redraw 0) :
    0 < Box.passRate G := by
  unfold Box.passRate
  split_ifs with l
  · exact one_pos
  · obtain ⟨⟨X, e⟩, r⟩ := h.resolve_left l
    refine ENNReal.toReal_pos (fun z => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    · have m : some 0 ∈ (tryLaw G).support := (PMF.mem_support_map_iff _ _ _).2 ⟨X, by simp, e⟩
      exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 z) m ⟨0, rfl, by rw [scaled_zero]; exact r⟩
    · exact (PMF.toOuterMeasure_mono _ (s := {x | ∃ E ∈ x, G.redraw (scaled E)}) (t := Set.univ) (by simp)).trans
        (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
theorem passes : ∀ e ∈ Num.table, ∀ W, 0 < Box.passRate (setting e.row W) := fun e he W => by
  have k : ∀ e ∈ Num.table, (e.row.t < e.row.n ∨ e.row.n = e.row.t) ∧ 0 < e.row.off := by decide +kernel
  obtain ⟨a, b⟩ := k e he
  refine rate_pos (a.imp .inl fun h => ⟨?_, by simp only [Row.keeps, check_zero _ _ _ b, Bool.or_true]⟩)
  have := samp_zero _ (piece_mem e he (.inr h))
  rwa [pieceWidth, ← draw_gauss (gauss_rows e he)] at this
end Rime.Mldsa87.Live
