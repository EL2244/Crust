import Pingo.Game.Engine.Tools
import Common.Tools.Prog
/-! The real world of the engine and the game of the whole protocol, as hosts on plain states. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
open Pingo.Engine.Proof (Tb)

section Real
variable {G : Setting}
/-- The state with a new state for one run. -/
def setRun (s : G.Real) (i : G.Party) (ν : G.Nonce) (r : G.Run) : G.Real := { s with runs := s.runs.set i ν r }
/-- The host of the real world. -/
def rhost (c : G.Call) (u : G.Real × Tb G) : PMF (Call.Ans G c × G.Real × Tb G) := under (ro (Hash.law G)) engine c u
theorem real_mean {α : Type} (p : Prog G.Call (Call.Ans G) α) (φ : α → ℝ≥0∞) : mean (G.real.law p) φ =
    mean (unif G.Table) fun t => mean (lawWith rhost p (⟨t, none, fun _ _ => .unused⟩, fun _ => none)) fun r => φ r.1 := by
  rw [Env.mean_law]
  refine (mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans (mean_pure _ _))
variable {s : G.Real} {o : Tb G} {i : G.Party} {ν : G.Nonce} {L : G.Lay} {j : Fin G.T} {v : G.View}
theorem rhost_hash (z) : rhost (.hash z) (s, o) = (ro (Hash.law G) z o).map fun r => (r.1, s, r.2) := by
  simp only [rhost, under, engine, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem rhost_fix (k) : rhost (.fix k) (s, o) = .pure ((), { s with known := some (s.known.getD k) }, o) := PMF.pure_map _ _
theorem rhost_draw (h : i ∉ G.corrupt) (k : s.known.isSome) : rhost (.draw i) (s, o) = (unif G.Nonce).map fun ν =>
    (some ν, { s with runs := if s.runs i ν = .unused then s.runs.set i ν .drawn else s.runs }, o) := by
  simp only [rhost, under, engine, Runs.draw, if_pos (And.intro h k), lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem rhost_refuse {x} (h : s.runs i ν = .drawn) (e : opens i ν x = none) :
    rhost (.start i ν x) (s, o) = .pure (none, setRun s i ν .stopped, o) := by
  simp only [rhost, under, engine, if_pos h, e]; exact PMF.pure_map _ _
theorem rhost_start {x} (h : s.runs i ν = .drawn) (e : opens i ν x = some (L, j)) :
    rhost (.start i ν x) (s, o) = (ro (Hash.law G) (.name x) o).map fun r =>
      (some (r.1, send L j ⟨r.1, []⟩ s.table), setRun s i ν (.live L j ⟨r.1, []⟩), r.2) := by
  simp only [rhost, under, engine, if_pos h, e, lawWith_call_seq, PMF.map_bind]
  exact congrArg _ (funext fun _ => PMF.pure_map _ _)
theorem rhost_reply (h : s.runs i ν = .live L j v) (e) : rhost (.reply i ν e) (s, o) = if v.len < last L then
    (lawWith (ro (Hash.law G)) (advance call L v e) o).map fun r => r.1.elim (.stop, setRun s i ν .stopped, r.2) fun v' =>
      (send L j v' s.table, setRun s i ν (.live L j v'), r.2) else .pure (.stop, s, o) := by
  simp only [rhost, under, engine, h]
  split_ifs
  · rw [lawWith_seq, PMF.map_bind]
    exact congrArg _ (funext fun r => by obtain ⟨_ | _, _⟩ := r <;> exact PMF.pure_map _ _)
  · exact PMF.pure_map _ _
theorem rhost_verdict (h : s.runs i ν = .live L j v) (y) : rhost (.verdict i ν y) (s, o) = .pure ((), (if v.len < last L then s else
    setRun s i ν (if y = toward L v s.table j j then .passed v.pid (shownCoins v.seen, v.now) else .stopped)), o) := by
  simp only [rhost, under, engine, h]
  split_ifs <;> exact PMF.pure_map _ _
theorem rhost_result : rhost (.result i ν) (s, o) = .pure ((s.runs i ν).output, s, o) := PMF.pure_map _ _
theorem rhost_bits {pid} (h : s.runs.Passed pid) (A) : rhost (.bits A pid) (s, o) = .pure (some (s.table.bits pid A), s, o) := by
  simp only [rhost, under, engine, if_pos h]; exact PMF.pure_map _ _
theorem passed_set {r : G.Runs} (h : ∀ p o, r i ν ≠ .passed p o) (x) {p} (k : r.Passed p) : (r.set i ν x).Passed p := by
  obtain ⟨i', ν', out, e⟩ := k
  refine ⟨i', ν', out, (if_neg ?_).trans e⟩
  rintro ⟨rfl, rfl⟩; exact h _ _ e
theorem note_bad {w : Watch G} (h : w.bad) (c a) : (w.note c a).bad := by
  unfold Watch.note; split <;> first | exact .inl h | exact h
theorem watched_bad {σ : Type} (h : (c : G.Call) → σ → PMF (Call.Ans G c × σ)) (c) (u : Watch G × σ) (b : u.1.bad) :
    ∀ r ∈ (watched h c u).support, r.2.1.bad := fun r hr => by
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact note_bad b _ _
end Real

variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
/-- The distributions of the answers of the oracles of `whole`. -/
abbrev lawsAll (κ : Arith Γ) : (z : κ.Ora) → PMF (κ.Ans z)
  | .inl z => laws Γ z
  | .inr _ => unif (Dig × κ.bare.Coins)
theorem rom_answer : κ.rom.answer = ro (lawsAll κ) := by
  funext z; rcases z with z | z <;> rfl
/-- How the calls of party `i` are answered on the tapes and pages `z`. -/
def loc (i : Party Γ) (z : Tapes Γ × κ.Pages) : (x : κ.Ora ⊕ Read κ) → Tab κ.Ans → PMF (Two κ.Ans Read.Ans x × Tab κ.Ans)
  | .inl y, t => ro (lawsAll κ) y t
  | .inr x, t => .pure (x.answer (some i) z, t)
theorem law_link {α : Type} (bad i z) (p : κ.Code α) (t) : lawWith (ro (lawsAll κ)) (p.serve ((whole κ).link bad i) z) t =
    (lawWith (loc i z) p t).map fun r => ((r.1, z), r.2) := by
  induction p using Prog.induction_do generalizing t with
  | hp a => exact (PMF.pure_map (fun r : α × Tab κ.Ans => ((r.1, z), r.2)) (a, t)).symm
  | hs _ p k ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    rcases x with y | x
    · simp only [serve_seq, serve_call, Scheme.link, bind_map_left, lawWith_call_seq, PMF.map_bind, ih, loc]
    · simp only [serve_seq, serve_call, Scheme.link, pure_bind, lawWith_call_seq, PMF.map_bind, ih, loc, PMF.pure_bind]
/-- The host of the game of `whole`. -/
def whost (x : Move (whole κ)) (u : Config (whole κ) × Tab κ.Ans) : PMF (x.Reply × Config (whole κ) × Tab κ.Ans) :=
  under (ro (lawsAll κ)) (model (whole κ)).answer x u
variable {g : Config (whole κ)} {t : Tab κ.Ans}
theorem whost_oracle (z) : whost (.oracle z) (g, t) = (ro (lawsAll κ) z t).map fun r => (r.1, g, r.2) := by
  simp only [whost, under, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem whost_corrupt (i) : whost (.corrupt i) (g, t) = .pure (none, g, t) := by
  simp only [whost, under, Model.answer, Model.static, false_and, if_false]; exact PMF.pure_map _ _
theorem whost_ideal (c x) : whost (.ideal c x) (g, t) =
    .pure (if ∀ i ∈ c, g.log.Corrupt i then some (x.answer c g.shared) else none, g, t) := by
  simp only [whost, under, Model.answer]
  split_ifs <;> exact PMF.pure_map _ _
theorem whost_step (i n x) : whost (.step i n x) (g, t) = if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ c, ¬ g.log.Started i n c) then
    (lawWith (loc i g.shared) ((g.state i).step i n x) t).map fun r =>
      (some (r.1.1, []), ⟨g.log.add (.step i n x r.1.1 []), update g.state i r.1.2, g.shared⟩, r.2) else .pure (none, g, t) := by
  simp only [whost, under, Model.answer, Model.static, true_and]
  split_ifs
  · rw [lawWith_sample_seq, PMF.pure_bind, lawWith_seq, law_link, lawWith_map]
    simp only [PMF.bind_map, PMF.map_comp, PMF.map_bind]
    exact congrArg _ (funext fun _ => by simp only [comp, lawWith_pure, PMF.pure_map]; congr; exact Subsingleton.elim _ _)
  · exact PMF.pure_map _ _
end Pingo.Game.Engine
