import Rime.Mldsa87.Proof.Adaptive.Closed
import Rime.Proof.Adaptive.LiftTree
import Rime.Mldsa87.Proof.Adaptive.Lift
import Rime.Mldsa87.Proof.Adaptive.All
import Rime.Mldsa87.Proof.Identity.Game.MoreAll
import Refine.Rime87.Proof.AdaptiveModel
import Refine.Rime87.Proof.GameQuantum
/-! # A win against the code under adaptive corruption is a win in the model's game -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Adaptive
variable [Form]
attribute [local instance] Adaptive.streams
set_option linter.unusedSectionVars false
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Common.Hop
open Common hiding fixed
open Model.Adaptive (Side)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## The front on the model -/
section
variable (t : Tables φ κ) (hC : κ.C = ∅) (m : Model.State ρ (φ.world87 κ)) (B : Side ρ)
include hC in
theorem map_law (y : Model.Move ρ (φ.world87 κ)) (F : y.Reply → α) (hn : ∀ p, y ≠ .name p) (h : ∀ j ∈ owner m y, j ∉ B.bad) :
    Common.fixed t (((F <$> move y).via raise).serve (Model.Adaptive.host (face φ κ) tests) (m, B)) = (unif (Key × Seed)).map fun τ =>
      (F (answerAt t.oracles τ y m).1, (answerAt t.oracles τ y m).2, (owner m y).elim B (B.note · (spent τ m y (answerAt t.oracles τ y m).1))) := by
  show Common.fixed t (Prog.bind ((Model.Adaptive.answer tests (.move y) (m, B)).via (face φ κ).text) fun r => .ret (F r.1, r.2)) = _
  rw [fixed_bind', answer_law t hC m B y hn h, PMF.bind_map]; rfl
theorem pure_law (x : α) : Common.fixed t (((pure x : Tie.Below φ κ α).via raise).serve (Model.Adaptive.host (face φ κ) tests) (m, B)) =
    (unif (Key × Seed)).map fun _ => (x, m, B) := (PMF.map_const _ _).symm
include hC in
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) (hn : ∀ p, y ≠ .name p)
    (h : ∀ j ∈ party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y, j ∉ B.bad) :
    Common.fixed t (((Tie.front vk (.inr y) f).via raise).serve (Model.Adaptive.host (face φ κ) tests) (m, B)) = (unif (Key × Seed)).map fun τ =>
      let r := under t.oracles τ (Tie.front vk (.inr y) f) m
      (r.1, r.2, (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))) := by
  have one {y' : Model.Move ρ (φ.world87 κ)} {F : y'.Reply → _} (e : Tie.front vk (.inr y) f = F <$> move y') (n : ∀ p, y' ≠ .name p)
      (o : party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y = owner m y')
      (u : ∀ τ a, used τ.1 τ.2 m.description.isSome (F a).1 y = spent τ m y' a) : Common.fixed t (((Tie.front vk (.inr y) f).via raise).serve
      (Model.Adaptive.host (face φ κ) tests) (m, B)) = (unif (Key × Seed)).map fun τ => let r := under t.oracles τ (Tie.front vk (.inr y) f) m
      (r.1, r.2, (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))) := by
    rw [e, map_law t hC m B y' F n (o ▸ h), o]; simp only [under_map, u]
  have zero {x} (e : Tie.front vk (.inr y) f = pure x) (u : ∀ τ : Key × Seed, used τ.1 τ.2 m.description.isSome x.1 y = []) :
      Common.fixed t (((Tie.front vk (.inr y) f).via raise).serve (Model.Adaptive.host (face φ κ) tests) (m, B)) =
      (unif (Key × Seed)).map fun τ => let r := under t.oracles τ (Tie.front vk (.inr y) f) m
      (r.1, r.2, (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))) := by
    rw [e, pure_law]; simp only [under_pure, u, note_nil]
  cases y with
  | «name» p => exact absurd rfl (hn p)
  | start i => exact one rfl (fun _ a => by cases a) rfl fun _ _ => rfl
  | deliver n b =>
    cases e : f.runs[n]? with
    | none => exact zero (by simp only [Tie.front, e]; rfl) fun _ => rfl
    | some x => exact one (by simp only [Tie.front, e]; rfl) (fun _ a => by cases a) List.getElem?_map fun _ _ => rfl
  | recover i b =>
    cases e : f.description.bind fun p => decode (IsRecord p (bytes b.val)) with
    | none => exact zero (by simp only [Tie.front, e]; rfl) fun _ => rfl
    | some x => exact one (by simp only [Tie.front, e]; rfl) (fun _ a => by cases a) rfl fun _ _ => rfl
  | ack i gid => exact one rfl (fun _ a => by cases a) rfl fun _ _ => rfl
  | offer n => exact one rfl (fun _ a => by cases a) List.getElem?_map fun _ a => by cases a <;> rfl
  | commit n b =>
    by_cases c : b.length ≠ 96 ∨ f.dropped n 0 (handle b) = true
    · exact zero (by simp only [Tie.front, if_pos c]; rfl) fun _ => rfl
    · exact one (by simp only [Tie.front, if_neg c]; rfl) (fun _ a => by cases a) List.getElem?_map fun _ a => by cases a <;> rfl
  | respond n b => exact zero rfl fun _ => rfl
  | reveal n b u c e =>
    simp only [Tie.front]
    split
    · split
      · rw [map_law t hC m B _ _ (fun _ a => by cases a) (by simpa only [owner, party, List.getElem?_map] using h)]
        simp only [under_map, used, spent, note_nil]
      · rw [pure_law]; simp only [under_pure, used, note_nil]
    · rw [pure_law]; simp only [under_pure, used, note_nil]
  | sign n b =>
    simp only [Tie.front]
    split
    · rw [map_law t hC m B _ _ (fun _ a => by cases a) (by simpa only [owner, party, List.getElem?_map] using h)]
      simp only [under_map, used, spent, note_nil]
    · rw [pure_law]; simp only [under_pure, used, note_nil]
  | pair n b u c e =>
    simp only [Tie.front, used, note_nil]
    have h : ∀ j ∈ (m.processes[n]?).map (·.2.i), j ∉ B.bad := by simpa only [party, List.getElem?_map] using h
    split
    swap
    · exact pure_law t m B _
    split
    · rename_i i hd S cms sum ctx msg _ _
      show Common.fixed t (Prog.bind ((Model.Adaptive.answer tests (.move (.request n (.reveal hd S cms sum ctx msg))) (m, B)).via
        (face φ κ).text) _) = _
      rw [fixed_bind', answer_law t hC m B (.request n (.reveal hd S cms sum ctx msg)) (fun _ a => by cases a) h, PMF.bind_map]
      have q (τ) := quiet t.oracles m n (y := .reveal hd S cms sum ctx msg) (by simp) τ (0, 0)
      simp only [under_bind, comp_def, q, spent, note_nil]
      rw [PMF.bind_const]
      have same : (answerAt t.oracles (0, 0) (.request n (.reveal hd S cms sum ctx msg)) m).2.processes = m.processes := by
        cases e : m.processes[n]? with
        | none => rw [at_request_none _ _ _ n _ e]
        | some x => rw [at_request _ _ _ n _ x.1 x.2 e]; rfl
      generalize answerAt t.oracles (0, 0) _ m = r at same
      obtain ⟨_ | own, m'⟩ := r
      · exact pure_law t m' B (none, f)
      · refine (map_law t hC m' B (.request n (.sign hd _)) _ (fun _ a => by cases a) (by rw [owner, show m'.processes = _ from same]; exact h)).trans ?_
        simp only [spent, note_nil]; rfl
    · exact pure_law t m B _
end

/-! ## The simulation -/
/-- The relation of the static game, with the same corrupt parties and used bytes on all sides. -/
def Sims (O : Oracles φ κ) (L : Description (G φ κ) → Links φ κ) (vk : Model.Keys ρ (φ.world87 κ)) (s : State φ κ)
    (u : (Front φ κ × Finset (Fin ρ.n)) × Model.Adaptive.State ρ (φ.world87 κ)) : Prop :=
  Sim O L s.2.bad vk s.1 u.1.1 u.2.1 ∧ u.1.2 = s.2.bad ∧ u.2.2 = s.2
theorem parties {O : Oracles φ κ} {L Z vk s f m} (h : Sim O L Z vk s f m) : (s.runs.map (·.1) = m.runs.map (·.1) ∧
    f.runs.map (·.1) = m.runs.map (·.1)) ∧ s.processes.map (·.2.1) = m.processes.map (·.2.i) ∧ f.processes = m.processes.map (·.2.i) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine List.ext_getElem? fun n => ?_
  · obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, -⟩ := h.runs.cases n <;> simp [*]
  · obtain ⟨-, e2, e3⟩ | ⟨x, y, _, -, e2, e3, -, a, -⟩ := h.runs.cases n <;> simp [*]
  · obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, -⟩ := h.processes.cases n <;> simp [*]
  · obtain ⟨-, e2, e3⟩ | ⟨x, y, _, -, e2, e3, -, -, a, -⟩ := h.processes.cases n <;> simp [*]
theorem serve_eq [rime.Ext] (O : Oracles φ κ) (r f) {y : Call φ κ} (hn : ∀ p, y ≠ .name p) (s B) : serve O r f y (s, B) =
    let i := party (s.runs.map (·.1)) (s.processes.map (·.2.1)) y
    if ∃ j ∈ i, j ∈ B.bad then .ok (none, s, B) else
      (fun z => (z.1, z.2, i.elim B (B.note · (used r f s.description.isSome z.1 y)))) <$> Tie.serve O r f y s := by
  cases y <;> first | exact absurd rfl (hn _) | rfl
theorem front_eq (vk) {y : Call φ κ} (hn : ∀ p, y ≠ .name p) (s D) : front vk (.inr (.call y)) (s, D) =
    if ∃ j ∈ party (s.runs.map (·.1)) s.processes y, j ∈ D then pure (none, s, D) else
      (fun z => (z.1, z.2, D)) <$> (Tie.front vk (.inr y) s).via raise := by
  cases y <;> first | exact absurd rfl (hn _) | rfl
theorem bad_elim (B : Side ρ) (o : Option (Fin ρ.n)) (c) : (o.elim B (B.note · c)).bad = B.bad := by cases o <;> rfl
theorem final_heard (m : Model.State ρ (φ.world87 κ)) (B c k least weak z) (hw : Form.mode = .wanted → weak = true) :
    Model.Adaptive.final c k least weak z ({ m with log := heard m.log }, B) = Model.Adaptive.final c k least weak z (m, B) := by
  by_cases e : Form.mode = .wanted
  swap
  · rw [show heard m.log = m.log from List.filter_eq_self.2 fun _ _ => by simp [read, e]]
  obtain rfl := hw e
  have u (gid) : Mldsa87.under (G := G φ κ) (heard m.log) gid = (Mldsa87.under m.log gid).filter fun x => read x.2 := by
    simp only [Mldsa87.under, heard, List.filter_map, List.filter_filter, comp_def, Bool.and_comm]
  have c1 {ι : Type} (p q : ι → Bool) (l : List ι) (h : ∀ x, p x = true → q x = true) : (l.filter q).countP p = l.countP p := by
    rw [List.countP_filter]; congr 1; funext x; cases e : p x <;> simp [e, h x]
  have c3 (l : List (Fin ρ.n × Note (G φ κ))) : sessionIds (G := G φ κ) (l.filter fun x => read x.2) = sessionIds (G := G φ κ) l := by
    rw [sessionIds, sessionIds, List.filterMap_filter]; congr 2; funext ⟨_, x⟩; cases x <;> simp [read]
  have c4 (l : List (Fin ρ.n × Note (G φ κ))) (j S con msg) : (j, Note.bind S con msg) ∈ l.filter (fun x => read x.2) ↔ (j, .bind S con msg) ∈ l := by
    simp [read]
  have w (D) : Model.Adaptive.Within k least D { m with log := heard m.log } = Model.Adaptive.Within k least D m := by
    simp only [Model.Adaptive.Within, u, c3]
    rw [heard, c1 _ _ _ (by rintro ⟨_, _, x⟩; cases x <;> simp [read])]
    refine congrArg _ (congrArg _ (congrArg _ (forall_congr fun gid => ?_)))
    rw [c1 _ _ _ (by rintro ⟨_, x⟩; cases x <;> simp [read])]
  have : Model.Adaptive.Wins c k least true ({ m with log := heard m.log }, B) = Model.Adaptive.Wins c k least true (m, B) := by
    funext gid msg y; simp only [Model.Adaptive.Wins, Model.Adaptive.spent, w, u, c4, if_true]
  simp only [Model.Adaptive.final, this]; rfl
theorem final_same {O : Oracles φ κ} {L Z vk s f m} (h : Sim O L Z vk s f m) (B c k least weak z) (hw : Form.mode = .wanted → weak = true) :
    Model.Adaptive.final c k least weak z (s.judged, B) = Model.Adaptive.final c k least weak z (m, B) := by
  have c1 (j) : (s.runs.map fun x => (x.1, (none : Option (Run (G φ κ))))).countP (·.1 = j) = m.runs.countP (·.1 = j) := by
    have := congrArg (List.countP (· = j)) (parties h).1.1
    simpa [List.countP_map, comp_def] using this
  rw [← final_heard s.judged B c k least weak z hw, ← final_heard m B c k least weak z hw]
  have e2 : heard s.judged.log = heard m.log := h.log
  have w (D) : Model.Adaptive.Within k least D { s.judged with log := heard m.log } = Model.Adaptive.Within k least D { m with log := heard m.log } := by
    simp only [Model.Adaptive.Within, State.judged, List.length_map, h.runs.1, c1]
  have : Model.Adaptive.Wins c k least weak ({ s.judged with log := heard m.log }, B) =
      Model.Adaptive.Wins c k least weak ({ m with log := heard m.log }, B) := by
    funext gid msg y; simp only [Model.Adaptive.Wins, Model.Adaptive.spent, w]
  rw [e2, Model.Adaptive.final, this]
  simp only [Model.Adaptive.final, Model.Adaptive.judge, show s.judged.description = m.description from h.desc]

theorem step_law [X : rime.Ext] (hρ : ρ ∈ served) (hC : κ.C = ∅) (t : Tables φ κ) {D L vk} (M : Meets t.oracles D L) (A : Acknowledges t.oracles)
    (y : Call φ κ) {s u} (h : Sims t.oracles L vk s u) : ∃ F : Key × Seed → Option Bytes × _,
      ((Common.fixed t ((front vk (.inr (.call y)) u.1).serve (Model.Adaptive.host (face φ κ) tests) u.2)).map
        fun r => (r.1.1, r.1.2, r.2)) = (unif _).map F ∧
      ∀ τ, ∃ s', serve t.oracles τ.1 τ.2 y s = ok ((F τ).1, s') ∧ Sims t.oracles L vk s' (F τ).2 := by
  obtain ⟨s, B⟩ := s
  obtain ⟨⟨f, _⟩, m, _⟩ := u
  obtain ⟨h, e1, e2⟩ := h
  dsimp only at h e1 e2 ⊢
  subst e2 e1
  rename_i B
  by_cases hn : ∃ p, y = .name p
  · obtain ⟨p, rfl⟩ := hn
    by_cases c : m.description = none ∧ Names p ∧ ∀ j ∉ B.bad, vk j = some (p.keys j)
    · refine ⟨fun _ => (none, ({ f with description := p }, B.bad), { m with description := p }, B), ?_,
        fun τ => ⟨({ s with description := p }, B), by simp only [serve, h.desc, h.vk1, if_pos c], ?_, rfl, rfl⟩⟩
      · simp only [front, h.desc', if_pos c]
        show PMF.map _ (Common.fixed t (Prog.bind ((Model.Adaptive.answer tests (.move (.name p)) (m, B)).via (face φ κ).text) _)) = _
        simp only [Model.Adaptive.answer, h.vk2, if_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨c.1, c.2.1.1, c.2.1.2, c.2.2⟩)]
        exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
      · have no {P : Description (G φ κ) → Prop} : ¬ ∃ q ∈ m.description, P q := fun ⟨_, a, _⟩ => by rw [c.1] at a; cases a
        exact { h with
          desc := rfl, desc' := rfl, names := fun q a => by cases a; exact ⟨c.2.1, fun j _ a => c.2.2 j a⟩
          runs := h.runs.mono fun _ _ _ a => (no a.2.2).elim, processes := h.processes.mono fun _ _ _ a => (no a.2.2.2).elim
          kept := fun n => (h.kept n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a
          held := fun n => (h.held n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a }
    · refine ⟨fun _ => (none, (f, B.bad), m, B), ?_, fun τ => ⟨(s, B), by simp only [serve, h.desc, h.vk1, if_neg c], h, rfl, rfl⟩⟩
      simp only [front, h.desc', if_neg c]
      show PMF.map _ (Common.fixed t (Prog.bind ((Model.Adaptive.answer tests (.move (.name p)) (m, B)).via (face φ κ).text) _)) = _
      simp only [Model.Adaptive.answer, h.vk2, if_neg (show ¬ (_ ∧ _ ∧ _ ∧ _) from fun a => c ⟨a.1, ⟨a.2.1, a.2.2.1⟩, a.2.2.2⟩)]
      exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
  have hn : ∀ p, y ≠ .name p := fun p e => hn ⟨p, e⟩
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := parties h
  rw [front_eq vk hn]; simp only [serve_eq _ _ _ hn, p1, p2, p3, p4]
  split
  · exact ⟨fun _ => (none, (f, B.bad), m, B), (PMF.pure_map _ _).trans (PMF.map_const _ _).symm, fun τ => ⟨(s, B), rfl, h, rfl, rfl⟩⟩
  rename_i c
  have c : ∀ j ∈ party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y, j ∉ B.bad := fun j a b => c ⟨j, a, b⟩
  refine ⟨fun τ => let r := under t.oracles τ (Tie.front vk (.inr y) f) m; (r.1.1, (r.1.2, B.bad), r.2,
    (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))), ?_, fun τ => ?_⟩
  · show PMF.map _ (Common.fixed t ((Prog.bind _ _).serve _ _)) = _
    rw [serve_bind', fixed_bind', front_law t hC m B vk y f hn c, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun τ => PMF.pure_map _ _)
  · obtain ⟨s', e, h'⟩ := keeps hρ M A h τ y (by rintro i (rfl | ⟨b, rfl⟩) <;> exact c i rfl)
    refine ⟨(s', _), by rw [e, map_eq_pure_bind, bind_tc_ok, h.desc]; rfl, ?_, (bad_elim ..).symm, rfl⟩
    exact (bad_elim B _ _).symm ▸ h'

theorem wins_le (R : Refines) (hρ : ρ ∈ served) (hC : κ.C = ∅) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (c k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world87 κ))) (g : Tables φ κ)
    (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF (Fin ρ.n → Key)) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code c k least weak A g)
      (Common.fixed g (play (Model.Adaptive.opening.via (face φ κ).text) (Model.Adaptive.host (face φ κ) tests)
        (fun z m => (Model.Adaptive.final c k least weak z m).via (face φ κ).text) (toModel A)) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  have nc (j : Fin ρ.n) : j ∉ κ.C := by simp [hC]
  let vk (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world87 κ) := fun j => some (φ.pub (hk g.oracles (.identity (seed j))))
  have first : Common.fixed g (Model.Adaptive.opening.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, ⟨∅, fun _ => []⟩) := by
    have once : Once (Fin ρ.n → Key) (Model.Adaptive.opening (ρ := ρ) (W := φ.world87 κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => (calm_H _).still) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    simp only [Model.Adaptive.opening, value_bind, value_sample, value_each, value_pure]
    erw [value_sample]; rfl
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
  have ids : identities (κ := κ) seed = ok fun j =>
      if φ.made (hk g.oracles (.identity (seed j))) then some (φ.pub (hk g.oracles (.identity (seed j)))) else none :=
    each_ok _ _ fun j => by
      obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
      rw [key_arr] at hr; dsimp only at hr
      rw [if_neg (nc j), e, bind_tc_ok]; split at hr
      · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
      · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
  rw [ids, returned_ok, Option.elim_some]
  split
  · rename_i bad
    obtain all | low := lost
    · obtain ⟨j, e⟩ := bad; simp [all] at e
    · simpa using low _
  rename_i good
  have made (j) : φ.made (hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, by simp [a]⟩
  rw [show (fun j => if φ.made (hk g.oracles (.identity (seed j))) then
    some (φ.pub (hk g.oracles (.identity (seed j)))) else none) = vk seed from funext fun j => by simp [vk, made]]
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ × Finset (Fin ρ.n)), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  have still (z m) : NoDraw (Model.Adaptive.final (ρ := ρ) (W := φ.world87 κ) c k least weak z m) :=
    still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
      noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial
  simp only [law_still g (still ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (Sims g.oracles L (vk seed)) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · obtain ⟨f, m, B⟩ := u
    obtain ⟨h, -, rfl⟩ := h
    simp only [h.alive, Bool.false_or, final_same h _ c k least weak z hw]
  · rcases x with o | y | i
    · refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    · obtain ⟨F, e, hF⟩ := step_law hρ hC g M ack y h
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s.1 with crashed := true }, s.2), F,
        PMF.monad_map_eq_map _ _, e, fun τ => ?_⟩
      obtain ⟨s', e, h'⟩ := hF τ
      simp only [e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
    · obtain ⟨s, B⟩ := s
      obtain ⟨⟨f, _⟩, m, _⟩ := u
      obtain ⟨h, e1, e2⟩ := h
      dsimp only at h e1 e2 ⊢
      subst e2 e1
      rename_i B
      refine ⟨Unit, .pure (), fun _ => ((s.seed i, B.past i), s, { B with bad := insert i B.bad }),
        fun _ => ((m.seed i, B.past i), (f, insert i B.bad), m, { B with bad := insert i B.bad }), by rw [PMF.pure_map]; rfl,
        (PMF.pure_map _ _).trans (by rw [PMF.pure_map]; rfl), fun _ => ⟨by rw [h.seed], ?_, rfl, rfl⟩⟩
      exact { h with names := fun p a => ⟨(h.names p a).1, fun j b e => (h.names p a).2 j b fun x => e (Finset.mem_insert_of_mem x)⟩ }
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun j _ => ⟨made j, rfl⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩, rfl, rfl⟩
theorem carries_of (R : Refines) : Carries := fun φ ρ hρ κ hC code hc weak hw c k least A => by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [Model.Adaptive.chance, Model.Adaptive.game, chance_on]
  have le := fun g => wins_le R hρ hC code hc c k least weak hw A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le)
  have eq := fun all g => wins_le R hρ hC code hc c k least weak hw A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
  generalize play _ _ _ (toModel A) = p at le eq ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code c k least weak A ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun all => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (eq all g).ge.trans (h g))

/-! ## Counts, gains and quantum adversaries -/
theorem calls_raise (c : (face φ κ).O ⊕ Model.Move ρ (φ.world87 κ) → Bool) (c' : (face φ κ).O ⊕ Model.Adaptive.Act ρ (φ.world87 κ) → Bool)
    (h1 : ∀ o, c' (.inl o) = c (.inl o)) (h2 : ∀ y, c' (.inr (.move y)) = c (.inr y)) :
    ∀ (p : Tie.Below φ κ α) n, Law.Calls c p n → Law.Calls c' (p.via raise) n
  | .ret _, _, _ => trivial
  | .draw _ k, n, h => fun b hb => calls_raise c c' h1 h2 (k b) n (h b hb)
  | .ask (.inl o) k, n, h => ⟨h1 o ▸ h.1, fun r => h1 o ▸ calls_raise c c' h1 h2 (k r) _ (h.2 r)⟩
  | .ask (.inr y) k, n, h => ⟨h2 y ▸ h.1, fun r => h2 y ▸ calls_raise c c' h1 h2 (k r) _ (h.2 r)⟩
theorem front_moves (vk) (y : Act φ κ) (f) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧ Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 2 := by
  obtain ⟨f, D⟩ := f
  rcases y with y | i
  swap
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
  by_cases hn : ∃ p, y = .name p
  · obtain ⟨p, rfl⟩ := hn; exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
  rw [front_eq vk fun p e => hn ⟨p, e⟩]
  split
  · exact ⟨trivial, trivial⟩
  · exact ⟨calls_le (calls_raise _ _ (fun _ => rfl) (fun _ => rfl) _ _ (Tie.front_moves vk y f).1) (fun _ => calls_pure _) (m := 0) le_rfl,
      calls_le (calls_raise _ _ (fun _ => rfl) (fun _ => rfl) _ _ (Tie.front_moves vk y f).2) (fun _ => calls_pure _) (m := 0) le_rfl⟩
theorem calls_front (vk) (c : (face φ κ).O ⊕ Act φ κ → Bool) (c' : (face φ κ).O ⊕ Model.Adaptive.Act ρ (φ.world87 κ) → Bool) (w : ℕ)
    (h : ∀ x f, Law.Calls c' (front vk x f) (w * (c x).toNat)) : ∀ (p : Prog _ (Replies φ κ) α) f n, Law.Calls c p n →
    Law.Calls c' (p.serve (front vk) f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_front vk c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_front vk c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])
open Shared.Games Rime.Model.Hosted Rime.Model.Small
/-- The front with the keys in its state. -/
def keeping (x : (face φ κ).O ⊕ Act φ κ) (s : Model.Keys ρ (φ.world87 κ) × Front φ κ × Finset (Fin ρ.n)) :
    Below φ κ (Replies φ κ x × (Model.Keys ρ (φ.world87 κ) × Front φ κ × Finset (Fin ρ.n))) := (front s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Model.Keys ρ (φ.world87 κ)) (Replies φ κ) α (Model.Keys ρ (φ.world87 κ)) (Model.Adaptive.Replies (face φ κ)) α where
  σ := Model.Keys ρ (φ.world87 κ) × Front φ κ × Finset (Fin ρ.n)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := .ret (vk, vk, Front.start, ∅)
  host x s := widened (keeping x s)
  last a _ := .ret a
theorem serve_keeping (vk) : ∀ (p : Prog _ (Replies φ κ) α) (f : Front φ κ × Finset (Fin ρ.n)),
    (p.serve keeping (vk, f)).bind (fun r => .ret r.1) = Prod.fst <$> p.serve (front vk) f
  | .ret _, _ => rfl
  | .draw p k, f => congrArg (Prog.draw p) (funext fun b => serve_keeping vk (k b) f)
  | .ask x k, f => by
    show Prog.bind (Prog.bind (Prog.bind (front vk x f) _) _) _ = Prog.bind (Prog.bind (front vk x f) _) _
    rw [assoc, assoc, assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × Front φ κ × Finset (Fin ρ.n) => serve_keeping vk (k r.1) r.2)
theorem run_layer (A : Player φ κ α) : (layer φ κ α).run A = toModel A := funext fun vk => by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A vk).serve (layer φ κ α).host (vk, Front.start, ∅)) _).trans ?_)
  have e : ((A vk).serve (layer φ κ α).host (vk, Front.start, ∅)).via strip = (A vk).serve keeping (vk, Front.start, ∅) :=
    (Model.Hosted.via_serve (layer φ κ α).host strip (A vk) _).trans
      (congrArg (fun h => (A vk).serve h (vk, Front.start, ∅)) (funext fun x => funext fun s => strip_widened (keeping x s)))
  exact (congrArg (· >>= _) e).trans (serve_keeping vk (A vk) (Front.start, ∅))
theorem skel_sends (F : Foe φ κ) (q d h N) (c : F.Caps Sum.isLeft 1 q d h) (s : Sends Sum.isLeft (fun i => (F.tree i).skel) N) :
    Sends Sum.isLeft (fun i => (F.lifted.tree i).skel) (2 * N) := fun vk => by
  have one : ∀ (x : (face φ κ).O ⊕ Act φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Model.Adaptive.Replies (face φ κ) z → Replies φ κ x,
      Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have := Rime.Model.Adaptive.Lifting.under_skel (front vk) id (o := Sum.isLeft) (c := (!Sum.isLeft ·)) (a := 0) (w := 2)
    (by rintro (z | y) s c; exacts [⟨le_rfl, fun _ => trivial⟩, by cases c])
    (by rintro (z | y) s c; exacts [(c rfl).elim, (front_moves vk y s).2])
    (fun f s k => (Model.Hosted.plain_kept _ one f s 1 k).1) (F.tree vk) (Front.start, ∅) q d h N (c.2 vk) (s vk)
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact this
theorem lifts : Lifts := fun φ ρ κ => by
  refine ⟨fun α A => ⟨fun q h vk => ?_, fun N h vk => ?_, fun v h => ?_⟩, fun o => ?_, (fun vk => by
    rintro (o | y) s h
    exacts [⟨call (Sum.inl o), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, by cases h]), fun F q d n => ?_⟩
  · exact calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)
  · exact calls_le (calls_front vk _ _ 2 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)
  · rw [← run_layer]
    refine bounds_run (layer φ κ α) (fun _ => none, Front.start, ∅) _ _ ?_ (fun _ => trivial) ?_ (fun _ _ => trivial) h
    · rintro (o | y) s hx
      · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases hx
    · rintro (o | y) s hx
      · exact absurd rfl hx
      · exact calls_widened _ _ _ (Hop.calls_le (front_moves s.1 y s.2).1 (fun _ => Hop.calls_pure _) (m := 0) le_rfl)
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ _ _ => PMF.pure_map _ _⟩
    · exact ⟨.inr (.o y), Whole.shown _ true y, fun _ _ _ => PMF.pure_map _ _⟩
  · have one (vk) : ∀ (x : (face φ κ).O ⊕ Act φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Model.Adaptive.Replies (face φ κ) z → Replies φ κ x,
        Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg (vk) : ∀ (x : (face φ κ).O ⊕ Act φ κ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (front vk x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, (front_moves vk y s).1]
    have last : ∀ (a : Model.Output ρ (φ.world87 κ)) (_ : Front φ κ × Finset (Fin ρ.n)), Law.Calls Sum.isLeft (.ret a : Below φ κ _) 0 :=
      fun _ _ => trivial
    refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
      tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
      fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩,
      fun N => skel_sends _ _ _ _ N⟩
    obtain ⟨z | y, hx, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
    · cases hx
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ hC code hc weak w k least y v N A U i ok under fit sends gains => by
  have l := lifts φ κ
  have n := (l.1 _ A).2.1 N sends
  refine (h φ ρ hρ κ hC code hc weak w ρ.t k least A).1.trans ?_
  obtain ⟨-, b, c, q, -⟩ := Model.Adaptive.claims
  obtain a | ⟨q, e, a⟩ | ⟨F, q', d, h', e, rfl, a⟩ := gains
  · exact ((b ρ (served_rows hρ) _).2 _ (wired φ κ)).1 tests k least weak y v _ _ U i ok (.inl rfl) under fit ⟨a.1, (l.1 _ A).2.2 v a.2⟩ n
  · exact ((c ρ (served_rows hρ) _).2 _ (wired φ κ)).1 tests k least weak y v _ _ U i ok (.inl rfl) under fit ⟨q, e, (l.1 _ A).1 q a⟩ n
  · exact ((q ρ (served_rows hρ) _).2 _ (wired φ κ)).1 tests k least weak y v _ _ U i ok (.inl rfl) under fit
      ⟨F.lifted, q', d, h', e, (l.2.2.2 F q' d h').1.symm, (l.2.2.2 F q' d h').2.1 a⟩ n
set_option maxHeartbeats 1000000 in
theorem hedged_of (h : Carries) : Hedged := fun φ ρ hρ κ hC code hc weak w δ s up k least y v N A U i ok under fit sends gains => by
  have l := lifts φ κ
  have n := (l.1 _ A).2.1 N sends
  refine (h φ ρ hρ κ hC code hc weak w ρ.t k least A).1.trans ?_
  have m : Model.Identity.More := Model.Identity.more
  obtain ⟨q, e, a⟩ | ⟨F, q', d, h', e, rfl, a⟩ := gains
  · exact ((m.2.1.2.1 ρ (served_rows hρ) (φ.world87 κ) δ s up).2 (wire φ κ) (wired φ κ)).1 tests k least weak y v (2 * N)
      (toModel A) U i ok (.inl rfl) under fit ⟨q, e, (l.1 _ A).1 q a⟩ n
  · exact ((m.2.1.2.2 ρ (served_rows hρ) (φ.world87 κ) δ s up).2 (wire φ κ) (wired φ κ)).1 tests k least weak y v (2 * N)
      _ U i ok (.inl rfl) under fit ⟨F.lifted, q', d, h', e, (l.2.2.2 F q' d h').1.symm, (l.2.2.2 F q' d h').2.1 a⟩ n
set_option maxRecDepth 20000 in
theorem numbered_of (h : Carries) : Numbered := fun φ ρ hρ κ hC code hc weak w cap k least q N A U i under fit calls sends => by
  have l := (lifts φ κ).1 _ A
  have c := (h φ ρ hρ κ hC code hc weak w ρ.t k least A).1
  exact ⟨fun a cov => c.trans (Model.Adaptive.numbers.1 ρ (served_rows hρ) _ cap tests k least weak q _ _ true _ U i (.inl rfl) under (wired φ κ) fit
      (l.1 q calls) (l.2.1 N sends) a cov),
    fun δ d up a cov => c.trans (Model.Identity.more.2.2.2 ρ (served_rows hρ) _ cap δ d tests k least weak q _ _ true _ U i up (.inl rfl) under
      (wired φ κ) fit (l.1 q calls) (l.2.1 N sends) a cov)⟩
theorem claim (R : Refines) : Claim :=
  ⟨carries_of R, lifts, bounded_of (carries_of R), hedged_of (carries_of R), numbered_of (carries_of R)⟩
end Rime.Mldsa87.MaskedForm.Tie.Adaptive
