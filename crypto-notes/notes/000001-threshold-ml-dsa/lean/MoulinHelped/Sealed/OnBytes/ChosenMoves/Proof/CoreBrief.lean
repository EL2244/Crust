import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGameLate
import MoulinHelped.Proof.Approvals.CoreShort
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (μ₀)
open MoulinHelped.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinHelped.Approvals (Flew)
open MoulinHelped.Approvals.Core (RunOk isStore view at_next at_wave)

/-! ## The deeds of four rounds -/
theorem rights_onward (n r x) : rights g (deed (.onward n r x)) (d, z, u, used) =
    (fixed (ora g) (State.answer realHooks (.fastNext n r x) z.2)).map fun q => (q.1, d, (z.1, q.2), u, used) := by
  rw [rights_calls]
  show (calls g (move (.online (.fastNext n r x)) >>= fun y => pure (y, d)) _).map _ = _
  rw [calls_bind, calls_probed, probed_eq (fun _ _ e => by cases e), PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)
theorem rights_fast (c ts msg x) : rights g (deed (.fast c ts msg x)) (d, z, u, used) =
    (fixed (ora g) (State.answer realHooks (.fastSign c ts msg x) z.2)).map fun q => ((z.2.runs.length, q.1), d, (z.1, q.2), u, used) := by
  rw [rights_calls]
  show (calls g (lateRuns >>= fun n => move (.online (.fastSign c ts msg x)) >>= fun y => pure ((n, y), d)) _).map _ = _
  rw [calls_then _ calls_lateRuns, calls_bind, calls_probed, probed_eq (fun _ _ e => by cases e), PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)
/-- A move of four rounds on a waiting run keeps what holds under translate. -/
theorem tidy_onward (td : Tidy d z) {n r x y s} (m : (y, s) ∈ (fixed (ora g) (State.answer realHooks (.fastNext n r x) z.2)).support)
    (w : ∀ a ∈ s.runs[n]?, a.wait = none) (others : ∀ e ≠ n, s.runs[e]? = z.2.runs[e]?) : Tidy d (z.1, s) := by
  rcases Approvals.Core.at_onward (ora g) td.ok td.briefs n r x _ m with v | ⟨j, dd, v₀, ⟨S, key, K, bt⟩, vw, ok, ss, -, ks, -, wk⟩
  · rw [show s = z.2 from v.2]; exact td
  have len : s.runs.length = z.2.runs.length := by simpa [view] using congrArg List.length vw
  have sto : s.stored.map (fun y => (y.1, y.2.1)) = z.2.stored.map fun y => (y.1, y.2.1) := ks
  refine ⟨td.unnamed, td.rids, td.tables, td.passed, td.tasks, td.stored.trans ?_, fun v mv => ?_, by rw [show (z.1, s).2.sessions = _ from ss]; exact td.waves,
    td.beyond, ok, fun c => ⟨fun l => (td.late c).1 (len ▸ l), fun a ha => ?_⟩, wk⟩
  · simpa [Function.comp_def] using (congrArg (List.map (·.2)) sto).symm
  · obtain ⟨v', mv', e⟩ := List.mem_map.1 (sto ▸ List.mem_map.2 ⟨v, mv, rfl⟩ : (v.1, v.2.1) ∈ z.2.stored.map fun y => (y.1, y.2.1))
    exact (Prod.mk.inj e).1 ▸ td.honest v' mv'
  by_cases e : c = n
  swap; · exact (td.late c).2 a ((others c e).symm.trans ha)
  subst e
  refine ⟨fun nb => (nb ?_).elim, fun _ _ k hk => by cases (w a ha).symm.trans hk⟩
  have lt : c < (view z.2).length := (List.getElem?_eq_some_iff.1 v₀).1
  have : (view s)[c]? = some (a.party, a.transcript) := by simp [view, Option.mem_def.1 ha]
  rw [vw, List.getElem?_set_self lt] at this
  rw [← (Prod.mk.inj (Option.some.inj this)).2]; dsimp only; rw [bt]; rfl
theorem fast_keeps {or : Oracles} {c x} {p : PostCommit G Unit} {s : State G} {a} (ha : s.runs[c]? = some a) (w : a.wait = none) (q : Approvals.Core.Quiet p) :
    ∀ r ∈ (fixed or (State.fastSettle realHooks c x p s)).support, (∀ b ∈ r.2.runs[c]?, b.wait = none) ∧ ∀ e ≠ c, r.2.runs[e]? = s.runs[e]? := by
  induction p generalizing s with
  | done _ | fail => intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨fun b e => by cases ha.symm.trans e; exact w, fun _ _ => rfl⟩
  | send f k ih =>
    simp only [State.fastSettle, ha, Option.elim, realHooks]
    refine Linking.Mch.at_map ((Approvals.Core.at_padded or a f x s).mono fun r v => ?_)
    dsimp only; rw [v.1]
    exact ⟨fun b e => by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at e; cases e; exact w, fun e n => List.getElem?_set_ne n.symm⟩
  | ask y k ih =>
    simp only [State.fastSettle, ha, Option.elim, realHooks, id]
    exact Linking.Mch.at_bind (Approvals.Core.at_serve or s a y fun key A m v => by subst v; exact q.1) fun r v =>
      fun r' m => v.1 ▸ ih r.1 (v.1 ▸ ha) (q.2 r.1) r' m
theorem game_onward (td : Tidy d z) (n y x) : ∀ r ∈ (rights g (deed (.onward n { sum := y } x)) (d, z, u, used)).support,
    ∃ s, (r.1, s) ∈ (fixed (ora g) (State.answer realHooks (.fastNext n { sum := y } x) z.2)).support ∧ r.2 = (d, (z.1, s), u, used) ∧ Tidy d (z.1, s) := by
  intro r mr
  rw [rights_onward, PMF.mem_support_map_iff] at mr
  obtain ⟨⟨y', s⟩, m, rfl⟩ := mr
  have : (∀ a ∈ s.runs[n]?, a.wait = none) ∧ (∀ e ≠ n, s.runs[e]? = z.2.runs[e]?) ∨ s = z.2 := by
    rcases ha : z.2.runs[n]? with _ | a <;> rcases hk : z.2.fast.waits.lookup n with _ | k <;> simp only [State.answer, ha, hk] at m
    iterate 3 cases (PMF.mem_support_pure_iff ..).1 m; exact .inr rfl
    obtain ⟨a₀, h₀, w, -, q⟩ := td.briefs (n, k) (Approvals.Core.lookup_mem hk)
    cases ha.symm.trans h₀
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨k₁, k₂⟩ := fast_keeps (a := { a with transcript := ⟨a.transcript.task, { sum := y } :: a.transcript.past⟩ }) (by simp [lt]) w (q _ 0) _ m
    exact .inl ⟨k₁, fun e ne => (k₂ e ne).trans (List.getElem?_set_ne ne.symm)⟩
  exact ⟨s, m, rfl, this.elim (fun v => tidy_onward td m v.1 v.2) fun e => by rw [e]; exact td⟩
/-- A test of a verdict on a waiting run reads its last padded message and changes nothing. -/
theorem game_test {r₁ r : Broadcast G} {b : Phase G} {n v y f k'} (h : Waits z r₁ b n v y) (e : ∀ k ∈ b.wait, k r 0 = .send f k') :
    rights g (deed (.test n r)) (d, z, u, used) = .pure (!(if f.holds y then f.step else .commit) matches .commit, d, z, u, used) := by
  obtain ⟨a', ha, seat, -, -, -, ⟨k, hk, w⟩, mk⟩ := h
  have e := e _ w
  have : calls g (move (.online (.peek n r))) (z, u, used) = .pure (if f.holds y then f.step else .commit, z, u, used) := by
    rw [calls_probed]
    simp only [State.answerProbed, Option.mem_def.1 ha, Option.mem_def.1 hk, seat, mk, Option.getD_some]
    generalize k r 0 = p at e
    rcases p with _ | _ | ⟨f₀, k₀⟩ | _
    any_goals cases e
    exact PMF.pure_map ..
  exact rights_deed (calls_map _ this)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
