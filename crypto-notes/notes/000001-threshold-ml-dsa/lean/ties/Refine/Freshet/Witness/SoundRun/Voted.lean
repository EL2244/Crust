import Refine.Freshet.Witness.SoundRun.Voters
/-! # The whole run, which is no win, and a forged join -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (zeros)
open Refine.RangeKeys.Witness (zeros_len nil_nil reach_pure slice_of)
open Refine.Freshet.Prepare.Witness (one)
variable [Lock] {grp : prepare.shape.Group} {L : List (String × Bytes)} {s : State trio} {l : Fin 4}

/-- The vouch and the notarize vote. -/
theorem vouches (G : Given grp L) (b : Base grp L s) (hl : l ≠ 3) {x} (hx : X s l = .opened x) (k : Ready (l.val + 1) x) :
    ∃ s' τ h, Leads s s' ∧ Base grp L s' ∧ X s' l = .voter τ h ∧ Voter τ h ∧ Moved l s s' [(κ0, l, false, M0)] := by
  obtain ⟨M, hM, fit⟩ := small G.wide M0 (by simp [M0])
  obtain ⟨_, τ, _, a1, a2, a3, f, f', a4, -⟩ := vouch_step G b hl hx k
  obtain ⟨_, h', e, f''⟩ := notarize0 f f'
  obtain ⟨s', c1, c2, c3, c4⟩ := casts G a2 hl fit a3 (hM ▸ e)
  exact ⟨s', τ, h', a1.trans c1, c2, c3, f'', fun j hj => (c4.1 j hj).trans (a4.1 j hj), by rw [c4.2.1, a4.2.1, hM]; rfl, c4.2.2.trans a4.2.2⟩
theorem enough (h : ∀ i : Fin 4, i ≠ 3 → (κ0, i, false, M0) ∈ s.votes) : ¬ s.Few κ0 false M0 := fun c => by
  have := Finset.card_le_card (s := ({0, 1} : Finset (Fin 4))) (t := Finset.univ.filter fun i => i ∉ trio.C ∧ (κ0, i, false, M0) ∈ s.votes) fun i hi => by
    have ne : i ≠ 3 := by revert i; decide
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun m => ne (Finset.mem_singleton.1 m), h i ne⟩
  exact absurd (this.trans_lt c) (by decide : ¬ ({0, 1} : Finset (Fin 4)).card < 4 - 2 * ((4 - 1) / 3))
theorem soundRun : SoundRun := fun hw => by
  obtain ⟨grp, out, s, G, l7, b, h⟩ := opened hw
  obtain ⟨v, p⟩ := silent l7 fun l hl _ _ c => let ⟨_, d, _⟩ := h l hl; nomatch d.symm.trans c
  obtain ⟨_, x0, r0⟩ := h 0 (by decide)
  obtain ⟨_, x1, r1⟩ := h 1 (by decide)
  obtain ⟨_, x2, r2⟩ := h 2 (by decide)
  obtain ⟨_, _, _, a0', b, y0, k0', m0⟩ := vouches G b (by decide) x0 r0
  obtain ⟨_, _, _, a1, b, y1, k1, m1⟩ := vouches G b (by decide) ((m0.1 1 (by decide)).trans x1) r1
  obtain ⟨s₁, _, _, a2, b, y2, k2, m2⟩ := vouches G b (by decide) ((m1.1 2 (by decide)).trans ((m0.1 2 (by decide)).trans x2)) r2
  have l8 := l7.trans (a0'.trans (a1.trans a2))
  have v₁ : s₁.votes = [(κ0, 2, false, M0), (κ0, 1, false, M0), (κ0, 0, false, M0)] := by rw [m2.2.1, m1.2.1, m0.2.1, v]; rfl
  have w (i : Fin 4) (hi : i ≠ 3) : (κ0, i, false, M0) ∈ s₁.votes := by rcases three hi with rfl | rfl | rfl <;> simp [v₁]
  obtain ⟨_, f0, b, n0, d0, e0⟩ := seals G b (by decide) ((m2.1 0 (by decide)).trans ((m1.1 0 (by decide)).trans y0)) k0'
  obtain ⟨_, f1, b, n1, d1, e1⟩ := seals G b (by decide) ((n0.1 1 (by decide)).trans ((m2.1 1 (by decide)).trans y1)) k1
  obtain ⟨s₂, f2, b, n2, d2, e2⟩ := seals G b (by decide) ((n1.1 2 (by decide)).trans ((n0.1 2 (by decide)).trans y2)) k2
  have all := l8.trans (f0.trans (f1.trans f2))
  have same : ∀ e ∈ s₂.votes, e.2.2.2 = M0 := by rw [n2.2.1, n1.2.1, n0.2.1, v₁]; simp
  have plain : s₂.plains = [] := by rw [n2.2.2, n1.2.2, n0.2.2, m2.2.2, m1.2.2, m0.2.2, p]
  have mk := marked all
  obtain ⟨xs, go⟩ := all
  refine ⟨trio, T0, a0, k0, xs ++ [], s₂, trio_ok hw, rfl, rfl, k0_drawn, (go [] _ (reach_pure _)).fixed, b.sound, b.whole, ?_, ?_,
    fun c => mk.2 c b.tried, b.fair, (one.terms key0).keyFor (trio.view M0), M0, fun i hi => ?_⟩
  · rw [d2, d1, d0]
    rintro (((c | c) | c) | c)
    · simpa [v₁] using (marked l8).1 (.inl c)
    · exact enough w c
    · exact enough (fun i hi => n0.2.1 ▸ List.mem_append_right _ (w i hi)) c
    · exact enough (fun i hi => n1.2.1 ▸ List.mem_append_right _ (n0.2.1 ▸ List.mem_append_right _ (w i hi))) c
  · rintro ⟨_, _, _, _, c, d | ⟨_, ne, d, -⟩⟩
    · exact List.not_mem_nil (plain ▸ d)
    · exact ne ((same _ d).trans (same _ c).symm)
  · rw [e2, e1, e0, k0'.terms, k1.terms, k2.terms]
    rcases three (honest hi) with rfl | rfl | rfl <;> simp

theorem forgedJoinWins : ForgedJoinWins := fun hw => by
  obtain ⟨keys, grp, hg, en⟩ := enrols hw
  obtain ⟨z, out, M⟩ := deals0 (me := 1) (.inl rfl)
  have G : Given grp (strings fun _ => out) := ⟨hw, hg, spread _⟩
  have l0 : Leads .start { State.start with group := some grp } := .one (x := .enrol keys) (en ▸ reach_pure _)
  obtain ⟨s, l1, b, ⟨hx, named⟩, aside⟩ := joins (l := 0) (s := { State.start with group := some grp }) G (by decide)
    ⟨rfl, trivial, id, fun _ => trivial, fun _ => List.nil_subset _, fun _ _ => nofun, fun _ _ => nil_nil, fun _ _ => nil_nil, nofun, rfl, id⟩ rfl
  have away (j) (hj : j ≠ 0) : s.notes κ0 j = .empty := (aside.1 j hj).2
  obtain ⟨req, hv⟩ := slice_of hw (dealReq 1) (by rw [dealReq, List.length_append, zeros_len]; simp [flags])
  obtain ⟨p', r, e, -, go⟩ := host_step (l := 0) hw hg b.group (by decide) (c := .deal req) trivial
    (fun x => for_loud b.still b.streams b.pads _ _ x _) (p := s.hall.proc κ0 0) rfl (b.good 0)
    (fun z c => by cases hx.symm.trans c) (fun z c => by cases hx.symm.trans c)
  replace hx : (s.hall.proc κ0 0).read = .joined (joined0 1) := hx
  rw [hx] at e
  simp only [step, hv, M.deal, next] at e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  obtain ⟨_, s', a1, -, a3, -, a5, led, a6, a7, -⟩ := closes_reach (s := s) (l := 0) (c := .deal req) (p := s.hall.proc κ0 0) (p' := p')
    (r := some (.ok (out.front :: out.back :: out.parcels, none))) trivial b.tried b.streams b.pads
  have all := l0.trans (l1.trans (.one (go _ a1)))
  have mk := unmarked all (silent all fun j _ _ _ c => by
    rw [X, a3, show s.hall.leave Proc.read .gone κ0 0 p' (.deal req) = s.hall.put κ0 0 p' from rfl, Hall.put] at c
    by_cases d : j = 0
    · subst d; simp only [update_self, ← e1] at c; cases c
    · simp only [update_self, update_of_ne d] at c; cases (aside.1 j d).1.symm.trans c).1 (a7.trans b.tried)
  obtain ⟨xs, run⟩ := all
  have mis : s'.misled := led.2 (.inr ⟨_, _, _, hx, rfl, e1.symm, fun c => by
    have := (c _ (by rw [hv, show trio.O = loud from rfl, admit0 (.inl rfl)]; rfl) (1 : Fin 4)
      (fun m => absurd (Finset.mem_singleton.1 m : (1 : Fin 4) = 3) (by decide)) (show 2 ∈ rest 1 by decide)).1
    rw [away (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide)] at this
    cases this⟩)
  have fine : ∀ j, (update (s.notes κ0) 0 (noteAfter s 0 (s.hall.proc κ0 0).read (.deal req) p'.read
      (some (.ok (out.front :: out.back :: out.parcels, none)))) j).hashed ⊆ strings fun _ => out := by
    refine Refine.RangeKeys.Witness.update_all (P := fun t : Notes trio => t.hashed ⊆ strings fun _ => out) b.fine ?_
    simp only [hx, ← e1, noteAfter, Notes.after, replyOf, Option.bind_some, Except.toOption, Option.map_some, Option.getD_some,
      List.getElem!_cons_zero, named, List.append_subset]
    refine ⟨?_, b.fine 0⟩
    rw [frontStrings, M.digests]; simp [strings, head]
  refine ⟨trio, T0, a0, k0, xs ++ [], s', trio_ok hw, k0_drawn, fun _ _ _ c => verify_loud (by omega), (run [] _ (reach_pure _)).fixed,
    a5 ⟨b.sound, hx ▸ trivial, fun j j' e he e' he' => G.spread e (fine j he) e' (fine j' he'), trivial⟩ fun _ _ c c' => ?_,
    a6 ▸ b.whole, mk.1, mk.2.1, mk.2.2, mis, fun _ => .inl (.inr (.inr (.inr (.inr mis))))⟩
  cases hx.symm.trans c; cases c'
  refine hv ▸ unmet0 (.inl rfl) fun j _ c => ?_
  by_cases d : j = 0
  · exact d ▸ named
  · exact absurd (by rw [away j d]; rfl) c

end Refine.Freshet.Whole.Trio
