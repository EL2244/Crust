import Refine.MoulinHelped.Join.Brief
import Refine.MoulinHelped.Join.LinkedSpec
open MoulinHelped
/-! # A short phase that waits, as a joined session -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {X : Tables} {ch : Pick} {s : OnState G} {c : ℕ} {p : Paused G (Last Bool)} {keep : OutputShares}

/-- The steps of a short phase after a reply. -/
def briefGo (K : Kem) (keep : OutputShares) (F : PostCommit G Unit) : Run G (Last Bool) := lateShort K keep (serve keep) F >>= fun e => pure (briefEnd e)
theorem paused_brief {K : Kem} {kf} (hp : p.Short K keep kf) (common private' : Bytes) :
    p.prog (some (common, private')) = Run.prog (Here.take K common private' >>= fun y => briefGo K keep (kf y.1 y.2)) p.H := by
  unfold Paused.prog
  rw [hp]
  show Run.prog (briefEnd <$> (Last.done <$> Here.take K common private' >>= _)) p.H = _
  simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl
/-- These steps never halt, and show no complaint where the link is long. -/
theorem brief_mild (F : PostCommit G Unit) (H : Here G) : ∀ L, (H.l.attempts = 0 → Long H.l → Plainly (shown fun _ => none) (next X (Run.prog (briefGo X.K keep F) H) L)) ∧
    ∀ e L', next X (Run.prog (briefGo X.K keep F) H) L ≠ .done (.error e) L' := by
  induction F with
  | done | fail => exact fun L => ⟨fun _ _ => show ([] : Bytes).length ≠ 1 by simp, nofun⟩
  | ask x f ih =>
    intro L
    obtain ⟨a, L', e⟩ : ∃ a L', next X (Run.prog (serve keep x) H) L = .done (.ok (a, H)) L' := by
      by_cases hx : ∀ key sh, x ≠ .store key sh
      · exact ⟨_, _, (serve_ends X keep ⟨[], [], [], [], [], 0, {}⟩ ⟨H.l.party, ⟨H.l.task, []⟩, (0, keep), [], none, none⟩ x hx H L).2⟩
      · push Not at hx; obtain ⟨key, sh, rfl⟩ := hx; exact ⟨_, _, rfl⟩
    rw [Run.prog, briefGo, short_ask X H L keep x f _ e]
    exact ih a L'
  | send y f _ =>
    intro L
    rw [Run.prog, briefGo, short_send]
    refine ⟨fun h0 h => ?_, fun e L' => by dsimp only; split <;> nofun⟩
    obtain ⟨m, e, hm⟩ := message_length X (H.briefing X y keep) (H.briefing X y keep).l.last (long_staged h0 h y.step)
    have := (e L).2.symm.trans ((H.briefing X y keep).message_gives X _ L)
    cases this
    exact plainly_of hm hm
/-- A reply in a short phase adds no record, keeps no batch and makes no report. -/
theorem brief_booked (hM : MirrorS k.K s c p keep) (common private' : Bytes) (h : Host) (a : Option (Option Bytes)) (f : Feed) :
    Booked (fun _ => none) s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p
      (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  obtain ⟨m1, m2, m3, m4⟩ := brief_moves k X ch hM common private' ⟨h, a, none⟩ f
  obtain ⟨l, e, ar, kf, hl, -, -, hat, ha, -, -, -, -, ⟨-, -, -, kept, wait, -⟩, -⟩ := hM
  have line : (next X (p.prog (some (common, private'))) ⟨h, a, none⟩).line.stored = none := by
    revert m4; rcases next X _ _ with ⟨_ | _, L⟩ | ⟨_, _, L⟩
    exacts [fun u => congrArg Line.stored u.1, congrArg Line.stored, congrArg Line.stored]
  refine ⟨?_, fun _ => .inl fun l' n a' x y z => ?_, fun key ⟨l₀, n, a₀, k₀, x₁, x₂, x₃, x₄, _⟩ _ => ?_⟩
  · unfold Filed; rw [line]
    exact ⟨m3.elim (congrArg State.stored) fun ⟨_, _, _, _, _, _, _, _, B⟩ => B.same.2.1, m1⟩
  · obtain ⟨l₁, u, v⟩ := m2 l' x
    cases hl.symm.trans u
    obtain rfl : n = e := Sum.inr.inj (y.symm.trans (v.trans hat))
    rcases m3 with m3 | ⟨_, _, _, r, u1, u2, u3, -, B⟩
    · cases ha.symm.trans (m3 ▸ z :); exact kept
    · cases hl.symm.trans u1; cases hat.symm.trans u2; cases ha.symm.trans u3
      obtain ⟨log, w⟩ := B.runs
      have z : (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1.2.1.2.runs[n]? = some a' := z
      rw [w, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at z
      cases z; exact kept
  · cases hl.symm.trans x₁; cases hat.symm.trans x₂; cases ha.symm.trans x₃; cases wait.symm.trans x₄
theorem brief_over (hM : MirrorS k.K s c p keep) (L : Line) (hL : L.stopped = false) : next X (p.prog none) L = .done (.error .over) L := by
  obtain ⟨l, e, a, kf, -, hS, -, hat, -, -, -, hP, -⟩ := hM
  have h1 : p.prog none = Run.prog ((Here.ended false >>= Here.onward fun r l => lateShort k.K keep (serve keep) (kf r l)) >>= fun e => pure (briefEnd e)) p.H := by
    unfold Paused.prog; rw [hP]; dsimp only; rw [map_eq_pure_bind]; rfl
  rw [h1, next_run_bind, next_run_bind, ended_step X false p.H L hL, if_neg fun h => by
    have := h.2.2.1; rw [← hS.side, hat] at this; cases this]
end Refine.Helped
