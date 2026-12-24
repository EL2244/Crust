import Rime.BoundSessions.Proof.KeyGeneration.Count
import Rime.BoundSessions.Proof.KeyGeneration.JoinIdle
import Rime.Proof.KeyGeneration.Join
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Cost Cost.any Fit calls hops work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Join
export Rime.Keygen.Join (hop_pos hops_pos near_add near_fin near_hop pos_under sq_le)
end Rime.BoundSessions.Keygen.Join
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem _root_.Rime.BoundSessions.Keygen.grows (S : Solvers) : Grows S := by
  intro G T c C' ld w A v N x x' p h
  refine sq_le ?_ (hop_pos p _ _ 0 _).1
  have := sum_le_sum (s := range G.W.qG) fun r hr => show S.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) ≤
    S.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x' r) from
      sq_le (by linarith [h r (mem_range.1 hr)]) (hops_pos (pos_under p _ _) _)
  linarith
theorem passed (tl : Tools) (h : Counts) (fit : Fit T C' ld w) {A : Attacker T} {v : Gains} {N : ℕ} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (r : ℕ) : (v.under id (calls G w N)).Bounds Op.isOra ((upper C' ld T r).run A) ∧
      Sends Op.isOra ((upper C' ld T r).run A) (calls G w N) := by
  obtain ⟨pro, st⟩ := h G T C' ld w r fit
  have any (c) : (upper C' ld T r).Steps Call.isOra c (fun _ => True) (work G w) :=
    ⟨fun i => spends_of (Cost.any (Law.calls_iff.2 (st.first i)) c) (leaves_true _),
      fun x s o _ => spends_of (Cost.any (Law.calls_iff.2 (st.host x s o trivial)) c) (leaves_true _), fun a s _ => Cost.any (st.last a s trivial) c⟩
  have own (c) := (tl.owns _ _ _ _ _ _ _ _ (upper C' ld T r) _ c A N hN).1 _ _ (any c)
  have ne : Nonempty (upper C' ld T r).σ := ⟨(⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩ : Up T)⟩
  have ps := tl.passes _ _ _ _ _ _ _ _ (upper C' ld T r) _ _ _ pro
  exact ⟨ps.1 ne A v _ (own _) hv, ps.2.1 A _ (own _)⟩
theorem no_star (tl : Tools) {A : Attacker T} {N : ℕ} (hN : Sends Call.isOra A N) (b : Op T → Bool) (hb : ∀ x, NoStar x → b x = false) :
    Law.Calls b ((upper C' ld T G.W.qG).run A ()) 0 := by
  have pro : (upper C' ld T G.W.qG).Profile Call.isOra (!b ·) id := by
    intro x s o
    cases x
    case ora z => exact ⟨call (Sum.inl (Op.pub z)), rfl, fun _ => weigh_below (by simp [hb (.pub z) nofun]) le_rfl⟩
    all_goals cases o
  have own := (tl.owns _ _ _ _ _ _ _ _ (upper C' ld T G.W.qG) _ _ A N hN).1 _ _ (idle_steps (fun x => !!b x) fun x h => by simp [hb x h])
  simpa using (tl.passes _ _ _ _ _ _ _ _ (upper C' ld T G.W.qG) _ _ _ pro).2.1 A _ own ()
theorem _root_.Rime.BoundSessions.Keygen.joins : Joins := by
  intro S tl seeds shell draws roles kems names pads lates randoms tosses opens idles ends counts G T c C' ld w A v N fit p hv hN
  have p' := pos_under p id (calls G w N)
  have nn (lv B) : 0 ≤ (boxed C' ld lv T c).chance B := chance_nonneg ..
  have one (r) : (boxed C' ld 0 T c).chance ((upper C' ld T r).run A) ≤ S.run T c C' ld A (v.under id (calls G w N)) (calls G w N)
      (calls G w (calls G w N)) r ((dealtGame T c C').chance ((S.toDealt T C' ld r).run A)) := by
    obtain ⟨hB, hM⟩ := passed tl counts fit hv hN r
    obtain ⟨d₀, d₁⟩ := draws _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨n₅, n₆⟩ := pads _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨n₇, n₈⟩ := lates _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨o₁, o₂⟩ := opens _ T c C' ld w _ _ _ fit hB hM
    have k₃ := kems _ T c C' ld w _ _ _ fit hB hM
    have cc : 0 ≤ ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run ((upper C' ld T r).run A))) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨a₂, e₂⟩ := near_hop p' (chains.1 _ _ _ d₀) d₁ (nn ..) (nn ..) (by positivity)
    obtain ⟨a₃, e₃⟩ := near_hop p' a₂ (roles _ T c C' ld w _ _ _ fit hB hM) (nn ..) (nn ..) e₂
    obtain ⟨a₅, e₅⟩ := near_hop p' (near_add a₃ k₃) (names _ T c C' ld w _ _ _ fit hB hM) (nn ..) (nn ..) (add_nonneg e₃ cc)
    obtain ⟨a₆, e₆⟩ := near_hop p' a₅ n₅ (nn ..) (nn ..) e₅
    obtain ⟨a₇, e₇⟩ := near_hop p' a₆ n₆ (nn ..) (nn ..) e₆
    obtain ⟨a₈, e₈⟩ := near_hop p' a₇ n₇ (nn ..) (nn ..) e₇
    obtain ⟨a₉, -⟩ := near_hop p' a₈ n₈ (nn ..) (nn ..) e₈
    have a := near_add (near_add (near_add (near_add a₉ (randoms _ T c C' ld w _ _ _ fit hB hM)) (tosses _ T c C' ld w _ _ _ fit hB hM)) o₁) o₂
    have z := ends _ T c C' ld w _ _ _ fit hB hM
    dsimp only at z a
    rw [← tl.composes] at z
    refine near_fin (nn ..) a ?_ ?_
    · simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Solvers.toDealt] at z ⊢; linarith
    · simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
  have last : (boxed C' ld 0 T c).chance ((upper C' ld T G.W.qG).run A) ≤
      (√((G.W.qRun * calls G w N : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id (calls G w N)).hideE 1 (calls G w (calls G w N)) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id (calls G w N)).hideX 1 (calls G w (calls G w N)) (G.W.qRun / 2 ^ 512)) ^ 2 := by
    obtain ⟨hB, hM⟩ := passed tl counts fit hv hN G.W.qG
    obtain ⟨d₀, d₁⟩ := draws _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨a₂, -⟩ := near_hop p' (chains.1 _ _ _ d₀) d₁ (nn ..) (nn ..) (by positivity)
    have z := idles _ T c C' ld w _ _ _ fit hB hM (no_star tl hN _ fun x h => by cases x <;> first | rfl | exact (h _ rfl).elim)
    dsimp only at z a₂
    refine near_fin (nn ..) a₂ ?_ ?_
    · linarith
    · linarith
  have sh := shell _ T c C' ld w A v N fit hv hN
  dsimp only at sh
  rw [sum_range_succ] at sh
  have all := sum_le_sum (s := range G.W.qG) fun r _ => one r
  refine near_fin (chance_nonneg ..) (seeds _ T c C' ld w A v N fit hv hN) ?_ le_rfl
  linarith
end Rime.BoundSessions.Keygen.Join
