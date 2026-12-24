import KeyMoves.Gone.Statement
import KeyMoves.Proof.Kept
import KeyMoves.Proof.RowsRare

/-! # True points at sound places give the key -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ}

theorem Trace.givesKey (hD : D.Ok e₁ e₂ e₃) {st tr} (h : Trace D C k (st :: tr)) (t : TrueState D C k (st :: tr)) {σ G} (s : Stands D st σ G) :
    GivesKey D st σ G (k G.key) := by
  obtain ⟨K, hK, stay, R, Q, sub, size, held⟩ := h.notLost hD.names s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  obtain ⟨c, len, head, lies⟩ := t K R G.key
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #Q by omega)
  obtain ⟨-, p, _, -, seat, -⟩ := held j hj
  have ok := (h.seat_ok List.mem_cons_self seat).2.2.2.1
  refine ⟨K, R, Q, fun j => poly c ((D.rings K.setting.profile).pt j), hK.imp_right (·.2), size, ?_, fun j hj => ?_⟩
  · rw [(hD.rings _).through_deg (fun u hu => (mem_Icc.1 (sub hu)).2.trans ok.2.2.2.1) (d := K.f) (by omega) ⟨c, len, fun _ => rfl⟩]
    rcases c with _ | ⟨a, c⟩
    · cases head
    · cases head; simp [poly]
  · obtain ⟨sound, p, v, line, seat, holds⟩ := held j hj
    exact ⟨sub hj, sound, p, line, seat, stay j p line sound, by rwa [(lies st List.mem_cons_self p j seat).1 v holds] at holds⟩
theorem keyStays : KeyStays := fun T D C e₁ e₂ e₃ q A hD hC hq => by
  obtain ⟨A', hA, c, h⟩ := fix_draws_then (noting (keyed (real D C))) (({}, 0), []) pure
    (fun b => ∃ σ G, Stands D b.2.1.1 σ G ∧ ¬ GivesKey D b.2.1.1 σ G (b.2.1.2 G.key)) A
  have hG : NoDraw (course D C A') := serve_noDraw real_keyed_hosts hA _ _
  obtain ⟨I, hI⟩ := exists_cover hG
  rw [bind_pure, bind_pure, lazy_eager hG hI] at h
  refine h.trans (le_trans (eager_mono fun t b e ⟨σ, G, s, w⟩ => ⟨b, e, fun g => w ?_⟩) (rows_rare hD hC hA (c _ _ hq) hI))
  exact (course_trace e).givesKey hD (g.1.always (course_trace e)) s

end KeyMoves
