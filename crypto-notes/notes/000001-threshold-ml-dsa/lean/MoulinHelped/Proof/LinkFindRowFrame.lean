import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.LinkPlaceAll
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.Linking.Row
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Place
open Moulin.Engine (nth)
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure leaves_bind leaves_map leaves_true)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {β γ : Type} {k : Kit G} {g : Fixed} {x : Vault G} {z z' : GameState G}

def But (c : Option ℕ) (z z' : GameState G) : Prop := ∀ e a, some e ≠ c → z.1.runs[e]? = some a →
  ∃ a', z'.1.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own.2 = a.own.2
theorem But.of_eq {c} (h : z'.1.runs = z.1.runs) : But c z z' := fun _ a _ e => ⟨a, h ▸ e, rfl, rfl, rfl⟩
def Ends (k : Kit G) (g : Fixed) (x : Vault G) (p : Low G β) (z : GameState G) (P : GameState G → Prop) : Prop :=
  ∀ s T F c, (∀ b z' s' T', P z' → F (b, z', s', T') ≤ c) → rr k g x p (z, s, T) F ≤ c
theorem Ends.local {p : Low G β} {P} (h : Local k g x p) (u : P z) : Ends k g x p z P := fun s T F c hF => by
  obtain ⟨ν, e⟩ := h s; rw [e]; exact (avg_mono _ fun y => hF _ _ _ _ u).trans_eq (avg_const ..)
theorem Ends.bind {p : Low G β} {f : β → Low G γ} {P Q} (h : Ends k g x p z P) (h' : ∀ b z', P z' → Ends k g x (f b) z' Q) :
    Ends k g x (p >>= f) z Q := fun s T F c hF => by
  rw [rr_bind]; exact h s T _ c fun b z' s' T' u => h' b z' u s' T' F c hF
theorem Ends.bare {y : StepCall G} {P} (n : ¬ y matches .reply .. | .fastSign .. | .fastNext ..) (h : Leaves (fun r => P r.2) (y.answer z)) :
    Ends k g x (MoulinHelped.bare y) z P := fun s T F c hF => by
  rw [rr_bare n]; exact (avg_le_avg fun r m => hF _ _ _ _ (leaves_fixed _ h r m)).trans_eq (avg_const ..)
theorem Ends.brief {c ts msg v} {P} (hz : P z) (h : ∀ v', Leaves (fun r => P r.2) ((StepCall.fastSign c ts msg v').answer z)) :
    Ends k g x (MoulinHelped.bare (.fastSign c ts msg v)) z P := fun s T F c' hF => by
  unfold rr MoulinHelped.bare; rw [serve_one]
  simp only [filled]
  rcases shortOf x with _ | l
  · simp only [Option.elim, fixed_pure, avg_pure]; exact hF _ _ _ _ hz
  · simp only [Option.elim, fixed_bind, fixed_map, fixed_onOra, avg_bind', avg_map]
    refine (avg_le_avg fun y _ => ?_).trans_eq (avg_const ..)
    exact (avg_le_avg fun r m => hF _ _ _ _ (leaves_fixed _ (h _) r m)).trans_eq (avg_const ..)
theorem Ends.onward {c r v} {P} (hz : P z) (h : ∀ v', Leaves (fun y => P y.2) ((StepCall.fastNext c r v').answer z)) :
    Ends k g x (MoulinHelped.bare (.fastNext c r v)) z P := fun s T F c' hF => by
  unfold rr MoulinHelped.bare; rw [serve_one]
  simp only [filled]
  rcases shortOf x with _ | l
  · simp only [Option.elim, fixed_pure, avg_pure]; exact hF _ _ _ _ hz
  · simp only [Option.elim, fixed_bind, fixed_map, fixed_onOra, avg_bind', avg_map]
    refine (avg_le_avg fun y _ => ?_).trans_eq (avg_const ..)
    exact (avg_le_avg fun r m => hF _ _ _ _ (leaves_fixed _ (h _) r m)).trans_eq (avg_const ..)
theorem brief_but (c ts msg v) (z : GameState G) : Leaves (fun y => But none z y.2) ((StepCall.fastSign c ts msg v).answer z) := by
  obtain ⟨w, s⟩ := z; exact leaves_map _ fun _ => But.of_eq rfl
theorem onward_but (c r v) (z : GameState G) : Leaves (fun y => But none z y.2) ((StepCall.fastNext c r v).answer z) := by
  obtain ⟨w, s⟩ := z; exact leaves_map _ fun _ => But.of_eq rfl

theorem Ends.map {p : Low G β} {P} (f : β → γ) (h : Ends k g x p z P) : Ends k g x (f <$> p) z P :=
  h.bind fun _ _ u => .local (.pure _) u
theorem local_map {p : Low G β} (f : β → γ) (h : Local k g x p) : Local k g x (f <$> p) := h.bind fun _ => .pure _
theorem local_pads (l : Link G) : Local k g x (l.pads true) := by
  rw [Link.pads_eq]; exact local_map _ (Link.local_pads _)
theorem local_repad (l : Link G) : Local k g x (l.repad true) := by
  have two (y j) : Local k g x (l.signed y j) := Local.bind (local_map _ (.safely _)) fun _ => local_map _ (.safely _)
  refine local_map _ (.mapM (fun j => (two _ j).bind fun _ => local_map _ ?_) _)
  split_ifs; exacts [two _ j, .pure _]
theorem local_seeds (l : Link G) (c d) : Local k g x (l.discloseSeeds true c d) := local_map _ (.mapM (fun _ => by exact .safely _) _)
theorem local_keys (l : Link G) (y) : Local k g x (l.discloseKeys true y) := local_map _ (.mapM (fun _ => by exact .safely _) _)
theorem start_but (j t) (z : GameState G) : Leaves (fun y => But none z y.2) ((StepCall.move (.start j t)).answer z) := by
  simp only [StepCall.answer, host, answer_start, StateT.run_bind]
  refine leaves_bind (P := fun r : (Response G × World G) × State G => z.1.runs <+: r.1.2.runs) (leaves_bind (leaves_true _) fun b _ => ?_)
    fun r e => show But none z _ from fun c a _ ha => ?_
  · show Leaves _ (Prog.ret _)
    split_ifs
    exacts [List.prefix_append .., List.prefix_rfl]
  · obtain ⟨l, e⟩ := e
    exact ⟨a, by show r.1.2.runs[c]? = _; rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha], rfl, rfl, rfl⟩
theorem stop_but (c) (z : GameState G) : Leaves (fun y => But none z y.2) ((StepCall.move (.abort c)).answer z) := by
  simp only [StepCall.answer, host, answer_stop]
  cases ha : z.1.runs[c]? with
  | none => exact .of_eq rfl
  | some a =>
    intro e b _ hb
    refine ⟨_, get_set ha hb, ?_⟩
    split_ifs with q
    · subst q; cases ha.symm.trans hb; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
theorem ends_quiet (h : ∀ l r p e, x = .step l r p → l.runBelow ≠ .inl e) : Ends k g x (x.answer true) z (But none z) := by
  have after (y : OnlineMove G) : Ends k g x (bare (.move (.online y))) z (But none z) :=
    .bare nofun (leaves_mono (move_after y z) fun _ q => .of_eq (by rw [q]))
  cases x with
  | ora y => exact after (.ora y)
  | count => exact (Ends.bare (y := .move .look) nofun (leaves_mono (move_look z) fun _ q => .of_eq (by rw [q]))).map _
  | look => exact (after .look).map _
  | start j t => exact .bare (y := .move (.start j t)) nofun (start_but j t z)
  | sign c ts msg => exact after (.sign c ts msg)
  | peek c r => exact after (.peek c r)
  | fastSign l c ts msg =>
    simp only [Vault.answer]
    exact (Ends.local (P := (· = z)) (local_pads l) rfl).bind fun _ z' q => q ▸ Ends.brief (But.of_eq rfl) fun _ => brief_but ..
  | sec y _ => exact .local (.safely y) (.of_eq rfl)
  | audit l b => exact .local (local_seeds _ _ _) (.of_eq rfl)
  | owed l => exact .local (local_repad l) (.of_eq rfl)
  | step l r p =>
    rcases e : l.runBelow with c | c
    · exact (h l r p c rfl e).elim
    · simp only [Vault.answer, e, Sum.elim_inr]
      split_ifs
      · exact (Ends.local (P := (· = z)) (local_pads l) rfl).bind fun _ z' q => q ▸ Ends.onward (But.of_eq rfl) fun _ => onward_but ..
      · exact .bare (y := .next c r p) nofun (leaves_mono (next_world c r p z) fun _ q => .of_eq (by rw [q]))
  | abort l =>
    simp only [Vault.answer]
    split
    · refine (Ends.bare (y := .move (.abort _)) nofun (stop_but _ z)).bind fun b z' u => .local ?_ u
      split
      exacts [Local.bind (local_map _ (local_seeds _ _ _)) fun _ => local_map _ (local_keys _ _), .pure _]
    · exact .local (.pure _) (.of_eq rfl)
def Took (e : ℕ) (r : Broadcast G) (d : ℕ → Pair) (went : Prop) (z z' : GameState G) : Prop := But (some e) z z' ∧ ∀ a, z.1.runs[e]? = some a →
  ∃ a', z'.1.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧ (went → a'.transcript.past = r :: a.transcript.past ∧
    a'.own.2 = if a.transcript.past.length = 1 then d else a.own.2) ∧ (a'.transcript.past = r :: a.transcript.past ∧
    a'.own.2 = (if a.transcript.past.length = 1 then d else a.own.2) ∨ a'.transcript = a.transcript ∧ a'.own.2 = a.own.2)
theorem heed_took {e r p named d v F c} {a} (ha : z.1.runs[e]? = some a)
    (h : ∀ y z', Took e r (List.getD d · 0) (∃ y, a.heard r p = some (.inr y)) z z' → F (y, z') ≤ c) : heed g z e r p named d v F ≤ c := by
  refine (avg_le_avg fun y m => h y.1 y.2 ?_).trans_eq (avg_const ..)
  obtain ⟨a', e1, ⟨e2, e3⟩, e4⟩ := leaves_fixed _ (reply_runs ha ..) y m
  refine ⟨fun e' b n hb => ⟨b, by rw [e1, get_set ha hb, if_neg fun q => n (by rw [q])], rfl, rfl, rfl⟩, fun b hb => ?_⟩
  cases ha.symm.trans hb
  refine ⟨a', by rw [e1]; simpa using get_set ha ha, e2, e3, ?_⟩
  split_ifs at e4 with w
  · have : a'.transcript.past = r :: a.transcript.past ∧ a'.own.2 = if a.transcript.past.length = 1 then (List.getD d · 0) else a.own.2 := ⟨e4.2, by rw [e4.1]; rfl⟩
    exact ⟨fun _ => this, .inl this⟩
  · exact ⟨fun u => (w u).elim, .inr (by rw [e4]; exact ⟨rfl, rfl⟩)⟩
theorem rr_step {l : Link G} {r p e a} (h : l.runBelow = .inl e) (ha : z.1.runs[e]? = some a) (s T)
    (F : Response G × GameState G × HiddenStore G × Tabs G → ℝ≥0∞) (Ψ : List Pair → ℝ≥0∞)
    (hF : ∀ d y z' s' T', Took e r (List.getD d · 0) (∃ y, a.heard r p = some (.inr y)) z z' → F (y, z', s', T') ≤ Ψ d) :
    rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s, T) F ≤
      avg (fixed g (if l.n = 2 then l.seeds.mapM fun _ => sample (dithLaw l) else pure [] : Mc _)) Ψ := by
  simp only [step_eq h, not_true, and_false, if_false, LawfulMonad.pure_bind, rr_bind]
  obtain ⟨ν, hν⟩ := local_arcs (k := k) (g := g) (x := .step l r p) (l := l)
    ((others l).filter fun j => l.n = 1 ∧ (False ∨ j ∈ G.corrupt ∨ j ∈ l.apart)) s
  rw [hν]
  refine (avg_mono _ fun y => ?_).trans_eq (avg_const ..)
  rw [rr_reply]
  exact (avg_mono _ fun tabs => avg_mono _ fun d => (avg_mono _ fun v => heed_took ha fun y z' u => hF d y z' _ _ u).trans_eq
    (avg_const ..)).trans_eq (avg_const ..)
end MoulinHelped.Linking.Row
