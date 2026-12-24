import MoulinHelped.Proof.Fast.LinkStepPads
import MoulinHelped.Proof.LinkStepMoves
open Common.Hop
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Step
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β γ : Type} (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z) (x : Vault G)

abbrev St (G : Setup) := GameState G × HiddenStore G × Tabs G
def Below (L : List (Link G × Transcript G)) (F F' : β × St G → ℝ≥0∞) : Prop :=
  ∀ r w s sh t t' P, Tied L t t' P → F (r, (w, s), sh, t) ≤ F' (r, (w, setP P s), sh, t')
def Good (L : List (Link G × Transcript G)) (p : Low G β) : Prop := ∀ w s sh t t' P F F', Tied L t t' P → Below L F F' →
  avg (fixed g (p.serve (filled k x) ((w, s), sh, t))) F ≤ avg (fixed g (p.serve (filledE k x) ((w, setP P s), sh, t'))) F'
theorem avg_serve {σ : Type} (h : (y : StepCall G ⊕ SecretCall G) → σ → Mc (Beneath G y × σ)) (p : Low G β) (f : β → Low G γ) (s : σ) (F) :
    avg (fixed g ((p >>= f).serve h s)) F = avg (fixed g (p.serve h s)) fun r => avg (fixed g ((f r.1).serve h r.2)) F :=
  (congrArg (fun p => avg (fixed g p) F) (Law.serve_bind ..)).trans ((congrArg (avg · F) (fixed_bind ..)).trans (avgB ..))
theorem serve_one {σ : Type} (h : (y : StepCall G ⊕ SecretCall G) → σ → Mc (Beneath G y × σ)) (y : StepCall G) (t : σ) :
    (bare y).serve h t = h (.inl y) t := bind_pure (h (.inl y) t)
variable {k g x} {L : List (Link G × Transcript G)}
theorem Good.bind {p : Low G β} {f : β → Low G γ} (h : Good k g x L p) (h' : ∀ b, Good k g x L (f b)) : Good k g x L (p >>= f) :=
  fun w s sh t t' P F F' e u => by
    rw [avg_serve, avg_serve]; exact h w s sh t t' P _ _ e fun r w s sh t t' P e => h' r w s sh t t' P F F' e u
theorem Good.pure (b : β) : Good k g x L (Pure.pure b) := fun w s sh t t' P _ F' e u =>
  (avg_pure ..).trans_le ((u b w s sh t t' P e).trans_eq (avg_pure (b, (w, setP P s), sh, t') F').symm)
theorem Good.map {p : Low G β} (f : β → γ) (h : Good k g x L p) : Good k g x L (f <$> p) := h.bind fun _ => .pure _
theorem secs_le {Q : β → Prop} {p : Low G β} (h : Secs Q p) (z z' : GameState G) (t t' : Tabs G) : ∀ (sh : HiddenStore G) {F F'},
    (∀ b sh₁, F (b, z, sh₁, t) ≤ F' (b, z', sh₁, t')) →
    avg (fixed g (p.serve (filled k x) (z, sh, t))) F ≤ avg (fixed g (p.serve (filledE k x) (z', sh, t'))) F' := by
  induction p with
  | ret b => exact fun sh F F' hF => (avg_pure ..).trans_le ((hF b sh).trans_eq (avg_pure (b, z', sh, t') F').symm)
  | draw q f ih => exact fun sh F F' hF => (avgB ..).trans_le ((avg_le_avg fun b _ => ih b (h b) sh hF).trans_eq (avgB ..).symm)
  | ask y f ih =>
    rcases y with y | y
    · exact h.elim
    intro sh F F' hF
    refine (congrArg (avg · F) (fixed_bind ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · F') (fixed_bind ..)).symm)
    simp only [filledE, filled, fixed_map, avgB, avgM]
    exact avg_le_avg fun r _ => ih r.1 (h r.1) r.2 hF
theorem good_secs {Q : β → Prop} {p : Low G β} (h : Secs Q p) : Good k g x L p :=
  fun w s sh t t' P _ _ e u => secs_le h _ _ t t' sh fun b sh₁ => u b w s sh₁ t t' P e
theorem steps_le {y : StepCall G} (n : ¬ BareShort y) {w s sh t t' P} {F F' : y.Reply × St G → ℝ≥0∞} (e : Tied L t t' P) (u : Below L F F') :
    avg (fixed g ((fun r => (r.1, r.2, sh, t)) <$> onOra (y.answer (w, s)))) F ≤
      avg (fixed g ((fun r => (r.1, r.2, sh, t')) <$> onOra (y.answer (w, setP P s)))) F' := by
  simp only [fixed_map, avgM, fixed_ora, bare_set n]
  exact avg_le_avg fun r _ => u r.1 r.2.1 r.2.2 sh t t' P e
theorem good_move {m : Move G} (n : ¬ MoveShort m) : Good k g x L (bare (.move m)) := fun w s sh t t' P F F' e u => by
  rw [serve_one, serve_one]; exact steps_le (y := .move m) n e u
theorem good_next (c r p) : Good k g x L (bare (.next c r p)) := fun w s sh t t' P F F' e u => by
  rw [serve_one, serve_one]; exact steps_le (y := .next c r p) id e u
theorem good_reply {l : Link G} (ok : l.task.Ok) (r₀ p₀ c r p d v) : Good k g (.step l r₀ p₀) L (bare (.reply c r p d v)) :=
  fun w s sh t t' P F F' e u => by
  have real : (ridOf l.task r).2.1 ≠ fun _ => none := fun q => by
    obtain ⟨j, m⟩ := ok.2.1; simpa [ridOf, m] using congrFun q j
  rw [serve_one, serve_one, filledE, filled_eq, filled_eq]
  simp only [fixed_bind, avgB, e.real _ real]
  have rest {t t'} (e : Tied L t t' P) {A B : Type} (q : PMF A) (q' : PMF B) (y : A → B → Option (Table G) → StepCall G) (n : ∀ a b T, ¬ BareShort (y a b T))
      {F F' : ∀ a b T, (y a b T).Reply × St G → ℝ≥0∞} (u : ∀ a b T, Below L (F a b T) (F' a b T)) :
      (avg q fun a => avg q' fun b => let T := t.lookup (ridOf l.task r)
        avg (fixed g ((fun r => (r.1, r.2, sh, t)) <$> onOra ((y a b T).answer (w, s)))) (F a b T)) ≤
      avg q fun a => avg q' fun b => let T := t'.lookup (ridOf l.task r)
        avg (fixed g ((fun r => (r.1, r.2, sh, t')) <$> onOra ((y a b T).answer (w, setP P s)))) (F' a b T) := by
    rw [e.real _ real]; exact avg_le_avg fun a _ => avg_le_avg fun b _ => steps_le (n _ _ _) e (u _ _ _)
  let y (a : List Pair) (b : MoulinMajority.Vals) (T : Option (Table G)) : StepCall G := .reply c r { p with named := fun j => (p.named j).or (if l.n = 1 ∧ j ∈ others l then
    some (mask l j l.party j (T.getD 0 l.party j), mask l j j l.party (T.getD 0 j l.party)) else none) } (a.getD · 0) b
  by_cases q : l.n = 1 ∧ t.lookup (ridOf l.task r) = none
  · simp only [if_pos q]
    rw [fixed_map, fixed_map, fixed_sample', avgM, avgM]
    exact avg_le_avg fun T _ => rest (e.rid real T) _ _ y (fun _ _ _ => id) (F := fun _ _ _ => F) (F' := fun _ _ _ => F') fun _ _ _ => u
  · simp only [if_neg q, fixed_pure, avg_pure]
    exact rest e _ _ y (fun _ _ _ => id) (F := fun _ _ _ => F) (F' := fun _ _ _ => F') fun _ _ _ => u
theorem secs_pads' (l : Link G) : Secs (fun _ => True) (l.pads true) :=
  (secs_mapM (Q := fun _ _ => True) _ fun _ => Secs.seq (secs_safely _) (secs_safely _) fun _ _ => trivial).map fun _ _ => trivial
theorem call_le (μ : Watch G) {w s sh t t' P} (st : μ.Steps (w, s) x) (e : Tied μ.pads t t' P) {F F'}
    (u : ∀ y, Below (μ.note (w, s) sh x y).pads F F') (y₀ : x.Reply) :
    avg (fixed g ((x.answer true).serve (filled k x) ((w, s), sh, t))) F ≤
      avg (fixed g ((x.answer true).serve (filledE k x) ((w, setP P s), sh, t'))) F' := by
  have plain (h : shortOf x = none) (c : Good k g x μ.pads (x.answer true)) := c w s sh t t' P F F' e (by
    simpa only [Watch.note, h, Option.filter_none, Option.bind_none, Option.toList_none, List.nil_append] using u y₀)
  have noted {l c r} {a : OnlineRun G} (h : shortOf x = some (l, c, r)) (ha : s.runs[c]? = some a) (e2 : a.transcript.task = l.task) :
      (μ.note (w, s) sh x y₀).pads = (if l.party ∈ l.task.signers then [(l, ⟨l.task, r :: a.transcript.past⟩)] else []) ++ μ.pads := by
    simp only [Watch.note, h, Option.filter_some, decide_eq_true_eq]
    split_ifs <;> simp [nextDg, ha, e2]
  cases x with
  | ora z => exact plain rfl (good_move id)
  | count => exact plain rfl ((good_move id).map _)
  | look => exact plain rfl ((good_move id).map _)
  | start j t => exact plain rfl (good_move id)
  | sign c ts msg => exact plain rfl (good_move id)
  | peek c r => exact plain rfl (good_move id)
  | sec y free => exact plain rfl (good_secs (secs_safely y))
  | audit l b => exact plain rfl (good_secs (secs_seeds ..))
  | owed l => exact plain rfl (good_secs (secs_repad l))
  | abort l =>
    refine plain rfl ?_
    simp only [Vault.answer]
    cases l.runBelow with
    | inr e => exact .pure _
    | inl e =>
      refine (good_move id).bind fun y => ?_
      cases y <;> first | exact .pure _ | exact good_secs (Secs.seq (P' := fun _ => True) (secs_seeds ..) (secs_keys ..) fun _ _ => trivial)
  | fastSign l c ts msg =>
    obtain ⟨a, ha, e1, e2, tie⟩ := st
    simp only [Vault.answer, avg_serve]
    refine secs_le (secs_pads' l) _ _ _ _ sh fun v sh₁ => ?_
    refine (congrArg (fun p => avg (fixed g p) F) (serve_one ..)).trans_le
      (le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (serve_one ..)).symm)
    simp only [filled, filledE, shortOf, Option.elim, eagerHost, fixed_bind, avgB, fixed_map, avgM, fixed_ora, StepCall.answer, host_after]
    refine tables_le g e ha e1 e2 tie fun t₁ y P₁ h kp => ?_
    simp only [host_after, fixed_map, avgM]
    exact opens_same _ v y ha (by rw [e1, e2]; exact kp) fun r s₁ P' q => u y₀ r w s₁ sh₁ t₁ t' P' (noted rfl ha e2 ▸ h.same q)
  | step l r p =>
    simp only [Watch.Steps] at st
    rcases he : l.runBelow with c | c <;> rw [he] at st
    · obtain ⟨a, -, -, -, -, ok, -⟩ := st
      refine plain (by simp [shortOf, he]) ?_
      simp only [Vault.answer, he, Sum.elim_inl, not_true_eq_false, and_false, if_false, pure_bind, false_or]
      exact (good_secs (secs_mapM (Q := fun _ _ => True) _ fun j => Secs.seq (secs_arc ..) (secs_arc ..) fun _ _ => trivial)).bind
        fun _ => good_reply ok _ _ _ _ _ _ _
    by_cases sh' : l.fast
    swap
    · refine plain (by simp [shortOf, sh']) ?_
      simp only [Vault.answer, he, Sum.elim_inr, if_neg sh']; exact good_next _ _ _
    simp only [Sum.elim_inr, if_pos sh'] at st
    obtain ⟨kp, a, ha, e1, e2, tie⟩ := st
    have so : shortOf (.step l r p) = some (l, c, r) := by simp [shortOf, sh', he]
    simp only [Vault.answer, he, Sum.elim_inr, if_pos sh', avg_serve]
    refine secs_le (secs_pads' l) _ _ _ _ sh fun v sh₁ => ?_
    refine (congrArg (fun p => avg (fixed g p) F) (serve_one ..)).trans_le
      (le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (serve_one ..)).symm)
    simp only [filled, filledE, so, Option.elim, eagerHost, fixed_bind, avgB, fixed_map, avgM, fixed_ora, StepCall.answer, host_after]
    refine tables_le g e ha e1 e2 tie fun t₁ y P₁ h kp' => ?_
    obtain ⟨V, q₀, rfl⟩ := kp' kp
    simp only [host_after, fixed_map, avgM]
    rw [← e1]
    exact goes_same _ (v + l.extra) ha (by rw [e2]; exact q₀) fun r s₁ P' q => u y₀ r w s₁ sh₁ t₁ t' P' (noted so ha e2 ▸ h.same q)
theorem note_set (μ : Watch G) (w s P sh) (x : Vault G) (y) : μ.note (w, setP P s) sh x y = μ.note (w, s) sh x y := by cases x <;> rfl
theorem note_pads (μ : Watch G) (z sh) (x : Vault G) (y y') : (μ.note z sh x y).pads = (μ.note z sh x y').pads := rfl
theorem half_eager (k : Kit G) (last : α → State G → X Bool) (un : Unpadded last) (B : Linking.Above G α) :
    (half k last).chance B ≤ (halfE k last).chance B := by
  refine on_le_lost id (fun _ v => v) injective_id (fun _ => PMF.map_id _) (fun σ => σ.2.misstep)
    (fun σ τ => ∃ P t', τ = (((σ.1.1.1, setP P σ.1.1.2), σ.1.2.1, t'), σ.2) ∧ Tied σ.2.pads σ.1.2.2 t' P) (fun g => ?_) B
  refine ⟨fun F F' h => ?_, fun x σ b r hr => ?_, fun a σ b => ?_, fun x σ τ F F' r h0 h => ?_, fun a σ τ r => ?_⟩
  · simp only [fixed_map, avgM]
    exact avg_le_avg fun y _ => h _ _ _ ⟨[], [], rfl, fun _ _ => rfl, nofun, fun _ _ => nofun, fun _ => nofun⟩
  · rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact Bool.or_eq_true_iff.2 (.inl b)
  · rw [fixed_map, map_true]
    simp [b, indB, avg]
  · obtain ⟨⟨⟨w, s⟩, sh, t⟩, μ⟩ := σ
    obtain ⟨P, t', rfl, r⟩ := r
    rw [fixed_map, avgM, fixed_map, avgM]
    by_cases c : μ.Steps (w, s) x
    · obtain ⟨y₀, -⟩ := (fixed g ((x.answer true).serve (filled k x) ((w, s), sh, t))).support_nonempty
      exact call_le μ c r (fun y b w₁ s₁ sh₁ t₁ t₁' P₁ q => h _ _ _ ⟨P₁, t₁', by simp only [note_set], note_pads μ _ sh x y b ▸ q⟩) y₀.1
    · refine le_trans (avg_le_avg fun y _ => (h0 _ _ (Bool.or_eq_true_iff.2 (.inr (decide_eq_true c)))).le) ?_
      rw [avg_const]; exact zero_le
  · obtain ⟨P, t', rfl, -⟩ := r
    exact le_of_eq (congrArg (fun q => fixed g ((· && !σ.2.misstep) <$> onOra q) true) (un a σ.1.1.2 P).symm)
end MoulinHelped.Fast.Link
