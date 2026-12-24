import Rime.Mldsa87.Proof.Stamped.InvBind
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q : Type} {R : Q → Type} (C' : PieceSet (Gs ρ W)) {G : Group (Gs ρ W)} {s : State ρ W}
theorem keeps_inner : Keeps (inner (ρ := ρ) (W := W)) := fun _ _ _ _ _ _ => leaves_map _ fun _ => rfl
theorem keeps_summed : Keeps (summed (ρ := ρ) (W := W) (R := R)) := fun _ _ _ _ _ _ => leaves_map _ fun _ => rfl
theorem Lv.all {α : Type} {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Q R α} (h : ∀ j, Leaves (P j) (f j)) :
    Leaves (fun v => ∀ j, P j (v j)) (Common.each n f) := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih => exact leaves_bind (h 0) fun a ha => leaves_bind (ih fun j => h j.succ) fun v hv j => Fin.cases ha hv j
theorem slots_leaves (low : (z : Low ρ W) → Prog Q R z.Ans) (b gid i a cms) : Leaves (Slots b i a cms) (slots low b gid i a cms) := by
  refine Lv.imp (Lv.all (P := fun j v => (j = i → v = .inl a.n) ∧ (j ∈ a.S.1 → j ≠ i → v.getLeft? = b.find j (cms j))) fun j => ?_)
    fun v h => ⟨(h i).1 rfl, fun j => (h j).2⟩
  split_ifs with c c'
  · exact ⟨fun _ => rfl, fun _ e => (e c).elim⟩
  · cases b.find j (cms j) with
    | none => exact leaves_map _ fun _ => ⟨fun e => (c e).elim, fun _ _ => rfl⟩
    | some n => exact ⟨fun e => (c e).elim, fun _ _ => rfl⟩
  · exact ⟨fun e => (c e).elim, fun e => (c' e).elim⟩
theorem planning_leaves (low : (z : Low ρ W) → Prog Q R z.Ans) (f g i a c K) :
    Leaves (fun r => Planned g i a c K r.2) (planning low f g i a c K) := by
  unfold planning
  split_ifs with o
  · exact leaves_bind (leaves_true _) fun tr _ => leaves_bind (slots_leaves low ..) fun sl h =>
      leaves_bind (leaves_true _) fun D _ => .inr ⟨o, sl, _, D, h, rfl⟩
  · exact .inl rfl
theorem tame_phase {μ : Masking ρ W} (h : Keeps μ) (act named : Bool) : (phase μ act named).Tame :=
  ⟨planning_leaves _ _, h⟩
theorem tidy_begin : Leaves (fun r => Tidy r.2) (begin (ρ := ρ) (W := W) (R := R)) := by
  refine leaves_bind (P := fun r => r.2.log = [] ∧ r.2.group = none ∧ r.2.shares = fun _ => none) ?_ fun r h => ?_
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact ⟨by simp [h.1, commits], fun i => by simp [h.2.2], fun _ => ⟨h.1, rfl, fun _ => rfl⟩, by simp [h.2.1]⟩
theorem Move.commits {i room n l K l' notes K'} (m : Move G i room n l K l' notes K') :
    Share.commits (notes.map (i, ·)) = 0 ∨ room.commit ∧ Share.commits (notes.map (i, ·)) = 1 := by
  cases m with
  | idle | offer | drop | bind => exact .inl (by simp [Share.commits])
  | void h => exact .inr ⟨h, by simp [Share.commits]⟩
  | commit _ _ _ h => exact .inr ⟨h, by simp [Share.commits]⟩
  | sign _ _ _ _ _ _ _ _ _ _ _ hn => rcases hn with rfl | ⟨z, rfl⟩ <;> exact .inl (by simp [Share.commits])
theorem Move.log {i room n l K l' notes K'} (m : Move G i room n l K l' notes K') : K.log ⊆ K'.log ∧ (K'.met = false → K.met = false) := by
  cases m with
  | idle | void => exact ⟨List.Subset.refl _, id⟩
  | offer _ _ gr | drop _ gr => exact ⟨fun _ => gr.lasts.mem, fun e => gr.lasts.fields.2.2.1 ▸ e⟩
  | commit u' a K' _ _ _ gr => exact ⟨fun _ e => gr.lasts.mem (List.mem_cons_of_mem _ e), fun e =>
      (Bool.or_eq_false_iff.1 (gr.lasts.fields.2.2.1.symm.trans e)).1⟩
  | bind a c K₁ sd pad _ _ p => exact ⟨p.fields.2.2.2.2.2.2.2.2.1, fun e => p.fields.2.2.2.2.1 ▸ e⟩
  | sign a c e K₁ K' notes _ gr _ _ la =>
    exact ⟨fun _ x => la.mem (gr.lasts.mem x), fun e => gr.lasts.fields.2.2.1.symm.trans (la.fields.2.2.1.symm.trans e)⟩
theorem Kept.Good.of {K K' : Kept ρ W} (h : K'.Good) (l : K.log ⊆ K'.log) (m : K'.met = false → K.met = false) : K.Good :=
  ⟨fun a ha b hb => h.1 a (l ha) b (l hb), fun y d e => h.2.1 y d (l e), m h.2.2⟩
theorem room_commit {b : Dealt.State (Sg ρ W)} {gid free} : (roomOf b gid free).commit ↔ commits b.log < W.qC := by
  have e : under (G := Gs ρ W) (b.log.map (gid, ·)) gid = b.log := by
    simp [under, List.filter_map, Function.comp_def]
  simp only [roomOf, room, e, decide_eq_true_eq]
  refine iff_of_eq (congrArg (· < _) (List.countP_congr fun x _ => ?_))
  rcases x with ⟨_, _ | _ | _ | _⟩ <;> simp
theorem request_move {m : Sim ρ W R} (h : m.Tame) (i l free x) (s : State ρ W) : Leaves (fun r => r.2 = s ∨
    ∃ G ∈ s.base.group, ∃ l' notes K', (s.base.shares i).isSome ∧
      Move G i (roomOf s.base G.gid free) (commits s.base.log) (s.links (i, l)) s.kept l' notes K' ∧
      r.2 = ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) l', K'⟩)
    (answer C' m (.request i l free x) s) := by
  rcases eg : s.base.group with _ | G <;> rcases es : s.base.shares i with _ | ⟨E, k⟩ <;> simp only [answer, eg, es]
  iterate 3 exact Or.inl rfl
  exact Lv.map (Lv.imp (step_move h E k x) fun y hy => .inr ⟨G, rfl, _, _, _, rfl, hy, rfl⟩)
def Quiet (b b' : Dealt.State (Sg ρ W)) : Prop := b'.log = b.log ∧ b'.A = b.A ∧ b'.rho = b.rho ∧
  (∀ i, (b'.shares i).isSome → (b.shares i).isSome ∨ i ∉ W.C) ∧ (∀ i, (b.shares i).isSome → (b'.shares i).isSome) ∧
  (∀ v ∈ b.img, b'.img = some v) ∧ (b'.group = b.group ∨ b.group = none ∧ ∀ G ∈ b'.group, G.A = b.A ∧ G.rho = b.rho ∧
    b'.img = some G.img ∧ ∀ i ∉ W.C, (b.shares i).isSome)
theorem Quiet.refl (b : Dealt.State (Sg ρ W)) : Quiet b b := ⟨rfl, rfl, rfl, fun _ => .inl, fun _ => id, fun _ => id, .inl rfl⟩
theorem other_quiet (m : Sim ρ W R) (x) (hx : ∀ i l f y, x ≠ .request i l f y) (s : State ρ W) :
    Leaves (fun r => Quiet s.base r.2.base ∧ r.2 = { s with base := r.2.base }) (answer C' m x s) := by
  cases x with
  | s x => exact leaves_map _ fun _ => ⟨.refl _, rfl⟩
  | f y => exact leaves_map _ fun _ => ⟨.refl _, rfl⟩
  | request i l f y => exact (hx _ _ _ _ rfl).elim
  | tries =>
    simp only [answer, Dealt.answer]; split_ifs
    exacts [fun _ => ⟨⟨rfl, rfl, rfl, fun _ => .inl, fun _ => id, fun _ => id, .inl rfl⟩, rfl⟩, ⟨.refl _, rfl⟩]
  | deal img =>
    simp only [answer, Dealt.answer]
    split
    · rename_i e; exact ⟨⟨rfl, rfl, rfl, fun _ => .inl, fun _ => id, by simp [e], .inl rfl⟩, rfl⟩
    · exact ⟨.refl _, rfl⟩
  | load i E k =>
    simp only [answer, Dealt.answer]
    split
    · split_ifs with c c'
      any_goals exact ⟨⟨rfl, rfl, rfl, fun _ => .inl, fun _ => id, fun _ => id, .inl rfl⟩, rfl⟩
      all_goals
        refine ⟨⟨rfl, rfl, rfl, fun j h => ?_, fun j h => ?_, fun _ => id, .inl rfl⟩, rfl⟩
        · by_cases e : j = i
          exacts [.inr (e ▸ c.1), .inl (by simpa [update_of_ne e] using h)]
        · by_cases e : j = i
          exacts [by simp [e], by simpa [update_of_ne e] using h]
    · exact ⟨.refl _, rfl⟩
  | name gid vs =>
    simp only [answer, Dealt.answer]
    split
    · rename_i img e
      split_ifs with c
      · refine ⟨⟨rfl, rfl, rfl, fun _ => .inl, fun _ => id, fun _ => id, .inr ⟨c.1, fun G q => ?_⟩⟩, rfl⟩
        obtain rfl := Option.some.inj (Option.mem_def.1 q)
        exact ⟨rfl, rfl, e, c.2⟩
      · exact ⟨.refl _, rfl⟩
    · exact ⟨.refl _, rfl⟩
theorem Tidy.quiet (h : Tidy s) {b} (q : Quiet s.base b) : Tidy { s with base := b } := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := q
  refine ⟨q1 ▸ h.few, fun i hi => (q4 i hi).elim (h.honest i) id, fun e => ?_, fun G e => ?_⟩
  · exact q1 ▸ h.fresh (q7.elim (fun q => q ▸ e) (·.1))
  · rcases q7 with q | ⟨q, q'⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.named G (q ▸ e)
      exact ⟨a1.trans q2.symm, a2.trans q3.symm, q6 _ a3, fun i hi => q5 i (a4 i hi),
        a5.weaken (fun _ _ => id) (Grows.refl _).lasts (e := []) q1 (by simp)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := q' G e
      obtain ⟨f1, f2, f3⟩ := h.fresh q
      refine ⟨a1.trans q2.symm, a2.trans q3.symm, a3, fun i hi => q5 i (a4 i hi), ?_⟩
      constructor <;> simp [q1, f1, f2, f3, Kept.empty, Book.empty]
theorem Tidy.move (h : Tidy s) (hG : G ∈ s.base.group) {i l free l' notes K'} (hi : (s.base.shares i).isSome)
    (m : Move G i (roomOf s.base G.gid free) (commits s.base.log) (s.links (i, l)) s.kept l' notes K') :
    Tidy ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) l', K'⟩ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.named G hG
  refine ⟨?_, h.honest, fun q => by simp [Option.mem_def.1 hG] at q, fun G' q => ?_⟩
  · have := h.few
    show commits (_ ++ _) ≤ _
    rw [commits_append]
    rcases m.commits with q | ⟨q, q'⟩
    · omega
    · have := room_commit.1 q; omega
  · obtain rfl : G = G' := Option.some.inj ((Option.mem_def.1 hG).symm.trans q)
    exact ⟨a1, a2, a3, a4, a5.move (h.honest i hi) m⟩
theorem is_request (x : Dealt.Call (Sg ρ W)) : (∀ i l f y, x ≠ .request i l f y) ∨ ∃ i l f y, x = .request i l f y := by
  cases x <;> first | exact .inr ⟨_, _, _, _, rfl⟩ | exact .inl nofun
theorem tidy_answer {m : Sim ρ W R} (h : m.Tame) (x) {s : State ρ W} (t : Tidy s) :
    Leaves (fun r => Tidy r.2) (answer C' m x s) := by
  rcases is_request x with hx | ⟨i, l, f, y, rfl⟩
  · exact Lv.imp (other_quiet C' m x hx s) fun r ⟨q, e⟩ => e ▸ t.quiet q
  · refine Lv.imp (request_move C' h i l f y s) fun r => ?_
    rintro (e | ⟨G, hG, l', notes, K', hi, m, e⟩) <;> rw [e]
    exacts [t, t.move hG hi m]
theorem log_answer {m : Sim ρ W R} (h : m.Tame) (x) (s : State ρ W) :
    Leaves (fun r => s.kept.log ⊆ r.2.kept.log ∧ (r.2.kept.met = false → s.kept.met = false)) (answer C' m x s) := by
  rcases is_request x with hx | ⟨i, l, f, y, rfl⟩
  · exact Lv.imp (other_quiet C' m x hx s) fun r ⟨_, e⟩ => e ▸ ⟨List.Subset.refl _, id⟩
  · refine Lv.imp (request_move C' h i l f y s) fun r => ?_
    rintro (e | ⟨G, -, l', notes, K', -, m, e⟩) <;> rw [e]
    exacts [⟨List.Subset.refl _, id⟩, m.log]
theorem good_answer {m : Sim ρ W R} (h : m.Tame) (x) (s : State ρ W) :
    Leaves (fun r => r.2.kept.Good → s.kept.Good) (answer C' m x s) :=
  Lv.imp (log_answer C' h x s) fun _ e g => g.of e.1 e.2
theorem length_le {α : Type} {l : List α} {f : α → Fin W.qC} (h : (l.map f).Nodup) : l.length ≤ W.qC := by
  simpa using h.length_le_card
theorem Tidy.counts {s : State ρ W} (h : Tidy s) :
    s.kept.opened.length ≤ W.qC ∧ s.kept.signed.length ≤ W.qC ∧ s.kept.book.plans.length ≤ W.qC := by
  cases e : s.base.group with
  | none => simp [(h.fresh e).2.1, Kept.empty, Book.empty]
  | some G =>
    have u := (h.named G e).2.2.2.2
    exact ⟨length_le u.openedOnce, length_le u.signedOnce, length_le u.plansOnce⟩
end Rime.Mldsa87.Share
