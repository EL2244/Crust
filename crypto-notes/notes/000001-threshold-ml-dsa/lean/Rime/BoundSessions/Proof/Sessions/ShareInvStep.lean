import Rime.BoundSessions.Proof.Sessions.ShareInvKeep
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {G : Group (Gs ρ W)} {s : State ρ W}
theorem inner_keeps : Masking.Keeps (ρ := ρ) (W := W) inner := fun _ _ _ _ _ _ => leaves_map _ fun _ => rfl
theorem summed_keeps : Masking.Keeps (ρ := ρ) (W := W) summed := fun _ _ _ _ _ _ => leaves_map _ fun _ => rfl
theorem inv_begin : ∀ r ∈ (fixed g (begin : L ρ W _)).support, Inv g r.2 := by
  refine leaves_fixed (leaves_bind (P := fun r => r.2.log = [] ∧ r.2.group = none ∧ r.2.shares = fun _ => none) ?_ fun r h => ?_)
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact ⟨nofun, by simp [h.1, commits], fun i => by simp [h.2.2], fun _ => ⟨h.1, rfl, fun _ => rfl⟩, by simp [h.2.1]⟩
theorem Move.log {i room n l K l' notes K'} (m : Move g G i room n l K l' notes K') :
    (∀ e ∈ K.log, e ∈ K'.log) ∧ ∀ e ∈ K'.log, e ∈ K.log ∨ e.2 = g.value e.1 := by
  cases m with
  | idle | void => exact ⟨fun _ => id, fun _ => .inl⟩
  | offer _ _ gr | drop _ gr => exact gr.later.fields.2.2.2
  | reveal _ _ _ _ _ _ _ _ _ _ _ gr => exact gr.later.fields.2.2.2
  | commit u u' a K' _ an ac gr => exact ((Grown.note K (.tok n)).trans (by rw [ac] at gr; exact gr)).later.fields.2.2.2
  | sign u a c sd K₁ K' notes e gr _ _ la =>
    obtain ⟨a1, a2⟩ := gr.later.fields.2.2.2; obtain ⟨b1, b2⟩ := la.fields.2.2.2
    exact ⟨fun e he => b1 e (a1 e he), fun e he => (b2 e he).elim (a2 e) .inr⟩
theorem Move.commits {i room n l K l' notes K'} (m : Move g G i room n l K l' notes K') :
    Share.commits (notes.map (i, ·)) = 0 ∨ room.commit ∧ Share.commits (notes.map (i, ·)) = 1 := by
  cases m with
  | idle | offer | drop | reveal => exact .inl (by simp [Share.commits])
  | void h => exact .inr ⟨h, by simp [Share.commits]⟩
  | commit _ _ _ _ h => exact .inr ⟨h, by simp [Share.commits]⟩
  | sign _ _ _ _ _ _ _ _ _ _ _ _ hn => rcases hn with rfl | ⟨z, rfl⟩ <;> exact .inl (by simp [Share.commits])
theorem room_commit {b : Dealt.State (Sg ρ W)} {gid free} (h : (roomOf b gid free).commit) : commits b.log < W.qC := by
  have e : under (G := Gs ρ W) (b.log.map (gid, ·)) gid = b.log := by
    simp [under, List.filter_map, Function.comp_def]
  simp only [roomOf, room, e, decide_eq_true_eq] at h
  refine lt_of_eq_of_lt (List.countP_congr fun x _ => ?_) h
  rcases x with ⟨_, _ | _ | _ | _⟩ <;> simp
theorem request_move {μ : Masking ρ W} (hμ : μ.Keeps) (C' : PieceSet (Gs ρ W)) (i l free x) :
    ∀ r ∈ (fixed g (answer C' (masked μ) (.request i l free x) s)).support, r.2 = s ∨ ∃ G ∈ s.base.group, ∃ l' notes K',
      (s.base.shares i).isSome ∧ Move g G i (roomOf s.base G.gid free) (commits s.base.log) (s.links (i, l)) s.kept l' notes K' ∧
      r.2 = ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) l', K'⟩ := by
  intro r h
  rcases eg : s.base.group with _ | G <;> rcases es : s.base.shares i with _ | ⟨E, k⟩ <;> simp only [answer, eg, es] at h
  any_goals exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h))
  rw [fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact .inr ⟨G, rfl, _, _, _, rfl, step_move hμ E k x y hy, by simp only [eg]⟩
def Quiet (b b' : Dealt.State (Sg ρ W)) : Prop := b'.log = b.log ∧ b'.A = b.A ∧ b'.rho = b.rho ∧
  (∀ i, (b'.shares i).isSome → (b.shares i).isSome ∨ i ∉ W.C) ∧ (∀ i, (b.shares i).isSome → (b'.shares i).isSome) ∧
  (∀ v ∈ b.img, b'.img = some v) ∧ (b'.group = b.group ∨ b.group = none ∧ ∀ G ∈ b'.group, G.A = b.A ∧ G.rho = b.rho ∧
    b'.img = some G.img ∧ ∀ i ∉ W.C, (b.shares i).isSome)
theorem Quiet.refl (b : Dealt.State (Sg ρ W)) : Quiet b b := ⟨rfl, rfl, rfl, fun _ => .inl, fun _ => id, fun _ => id, .inl rfl⟩
theorem other_quiet {μ : Masking ρ W} (C' : PieceSet (Gs ρ W)) (x) (hx : ∀ i l f y, x ≠ .request i l f y) :
    ∀ r ∈ (fixed g (answer C' (masked μ) x s)).support, Quiet s.base r.2.base ∧ r.2 = { s with base := r.2.base } := by
  refine leaves_fixed ?_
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
theorem Inv.quiet (h : Inv g s) {b} (q : Quiet s.base b) : Inv g { s with base := b } := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := q
  refine ⟨h.true, q1 ▸ h.few, fun i hi => (q4 i hi).elim (h.honest i) id, fun e => ?_, fun G e => ?_⟩
  · exact q1 ▸ h.fresh (q7.elim (fun q => q ▸ e) (·.1))
  · rcases q7 with q | ⟨q, q'⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.named G (q ▸ e)
      exact ⟨a1.trans q2.symm, a2.trans q3.symm, q6 _ a3, fun i hi => q5 i (a4 i hi),
        a5.weaken (fun _ _ => id) (Grown.refl g _).later (e := []) q1 (by simp)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := q' G e
      obtain ⟨f1, f2, f3⟩ := h.fresh q
      refine ⟨a1.trans q2.symm, a2.trans q3.symm, a3, fun i hi => q5 i (a4 i hi), ?_⟩
      constructor <;> simp [q1, f1, f2, f3, Kept.empty]
theorem inv_answer {μ : Masking ρ W} (hμ : μ.Keeps) (C' : PieceSet (Gs ρ W)) (x) (h : Inv g s) :
    ∀ r ∈ (fixed g (answer C' (masked μ) x s)).support, Inv g r.2 := by
  intro r hr
  by_cases hx : ∀ i l f y, x ≠ .request i l f y
  · obtain ⟨q, e⟩ := other_quiet C' x hx r hr
    exact e ▸ h.quiet q
  · simp only [ne_eq, not_forall, not_not] at hx
    obtain ⟨i, l, f, y, rfl⟩ := hx
    rcases request_move hμ C' i l f y r hr with e | ⟨G, hG, l', notes, K', hi, m, e⟩
    · exact e ▸ h
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.named G hG
      rw [e]
      refine ⟨fun y hy => (m.log.2 y hy).elim (h.true y) id, ?_, h.honest, fun q => by simp [Option.mem_def.1 hG] at q, fun G' q => ?_⟩
      · have := h.few
        show commits (_ ++ _) ≤ _
        rw [commits_append]
        rcases m.commits with q | ⟨q, q'⟩
        · omega
        · have := room_commit q; omega
      · obtain rfl : G = G' := Option.some.inj ((Option.mem_def.1 hG).symm.trans q)
        exact ⟨a1, a2, a3, a4, a5.move (h.honest i hi) m⟩
theorem apart_of_answer {μ : Masking ρ W} (hμ : μ.Keeps) (C' : PieceSet (Gs ρ W)) (x) :
    ∀ r ∈ (fixed g (answer C' (masked μ) x s)).support, r.2.kept.Apart → s.kept.Apart := by
  intro r hr
  by_cases hx : ∀ i l f y, x ≠ .request i l f y
  · obtain ⟨-, e⟩ := other_quiet C' x hx r hr
    exact e ▸ id
  · simp only [ne_eq, not_forall, not_not] at hx
    obtain ⟨i, l, f, y, rfl⟩ := hx
    rcases request_move hμ C' i l f y r hr with e | ⟨G, -, l', notes, K', -, m, e⟩ <;> rw [e]
    exacts [id, fun A a ha b hb => A a (m.log.1 a ha) b (m.log.1 b hb)]
end Rime.BoundSessions.Share
