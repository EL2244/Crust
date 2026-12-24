import MoulinHelped.Adaptive.Proof.LiesGuard
/-! # The step that a reply would bring, in the game and at the box -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Gap
open MoulinHelped.Adaptive.Queue (Lie)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {C : Crowd G} {key : KeyInfo} {F : Flying G}

omit [Bad] in
theorem upcoming_eq (s : State G) (c : ℕ) (r : Broadcast G) : upcoming g s c r = none ∧ (onwardOf g s c r 0).getLeft? = none ∨
    ∃ a F, s.runs[c]? = some a ∧ upcoming g s c r = some (a, F.f) ∧ (onwardOf g s c r 0).getLeft? = some F ∧ F.a = a.on r := by
  unfold upcoming onwardOf
  rcases s.runs[c]? with _ | a
  · exact .inl ⟨rfl, rfl⟩
  rcases s.fast.waits.lookup c with _ | k
  · exact .inl ⟨rfl, rfl⟩
  simp only [Option.bind_some, flying]
  cases (k r 0).head g with
  | send f k' => exact .inr ⟨a, _, rfl, rfl, rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl⟩
/-- Each step with challenges in the log of the run has the challenges of its transcript. -/
theorem test_of_log (hC : (w.crowds ds)[C.no]? = some C) (L : Flies g s C key F) (lg : Logs g s (w.crowds ds))
    (h5 : 5 ≤ C.at F.a.transcript) {y c} (hy : y ∈ F.a.log) (e : y.1.step = .testValue c) : c = C.c' g F.a.transcript key := by
  obtain ⟨S, K, ht⟩ := L.batch
  rcases L.before with ⟨h3, -⟩ | ⟨x, r, hx, ea, sh, -⟩
  · omega
  have nx : x.own.1 = C.no := (congrArg (·.own.1) ea).symm.trans L.no
  have px : x.transcript.Pre F.a.transcript := ea ▸ x.transcript.pre_cons r
  rw [ea] at hy
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  obtain ⟨h1, h2, h3⟩ := lg.steps x (List.mem_of_getElem? hx) C (nx ▸ hC) sh S key K ht n y hn
  have a := Crowd.at_upto h1
  rw [h3] at e
  rcases sent_cases g C x.party (x.transcript.upto (C.len + (3 + n))) key (by omega) (by omega) with ⟨-, f⟩ | ⟨m, f⟩ | ⟨-, f⟩ | ⟨-, f⟩ <;>
    rw [f] at e
  · cases e
  · exact (Step.testValue.inj e).symm.trans (Crowd.c'_pre ((x.transcript.pre_upto _).trans px) m.ge).1
  · cases e
  · cases e

theorem meets : Meets := by
  rintro G g ⟨⟨w, h⟩, b⟩ ⟨⟨w', h'⟩, b', t, fl⟩ hG ⟨ds, p, γ, -, -, W, J, e, -, gd⟩ - dark ⟨c, r⟩
  dsimp only at W J e gd dark ⊢
  have call : callAt g (w', h') (c, r) = (onwardOf g h.s c r 0).getLeft?.map fun F => (F.less γ).call true := by
    rw [callAt, if_neg dark]
    dsimp only
    rw [e, onwardOf_less W.shorts, Sum.getLeft?_map, Option.map_map]; rfl
  rw [call, weighs]
  rcases upcoming_eq (g := g) h.s c r with ⟨e1, e2⟩ | ⟨a, F, ha, e1, e2, ea⟩
  · rw [e2]
    exact ⟨by rw [e1]; rfl, fun ⟨y, hy, _⟩ => nomatch e1.symm.trans hy⟩
  rw [e2]
  refine ⟨by rw [e1]; rfl, fun ⟨y, hy, _, holds, S, key, K, ht, y', hy', ch, ey, lie⟩ => ⟨_, rfl, ?_⟩⟩
  obtain rfl : (a, F.f) = y := Option.some.inj (e1.symm.trans hy)
  obtain ⟨C, hC', key', L⟩ := flights G g w h.s ds (.fastNext c r 0) F hG W e2
  have hC : (w.crowds ds)[C.no]? = some C := L.no ▸ hC'
  have u := L.under.1
  have na : a.own.1 = C.no := (congrArg (·.own.1) ea).symm.trans L.no
  have ta : a.transcript.task = C.t := (congrArg (·.transcript.task) ea).symm.trans u.t
  dsimp only at holds ht hy' lie
  rw [← ea] at ht lie
  obtain ⟨S', K', ht'⟩ := L.batch
  obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans (u.t.trans ht'))
  have tot (x : Output) (h1 : x ≠ .wideMask) (h2 : x ≠ .part) : C.tot x = total h.s a.transcript.task a.own.1 x := by
    rw [total, ta, na]
    exact total_congr fun j hj => (held_points W.tidy hC L.armed j hj x h1 h2).symm
  have mk : maskedOf (total h.s a.transcript.task a.own.1) = (C.pool g key).maskedKey := by
    unfold maskedOf
    rw [← tot .key nofun nofun, ← tot .keyMask nofun nofun]; rfl
  have sg : stage F.f.step = C.at F.a.transcript - 3 := (L.canon (z := false) W.tidy hC J.extra).stage_eq
  have h5 : 5 ≤ C.at F.a.transcript := by
    obtain ⟨τ, -, l⟩ := lie
    revert l sg
    generalize F.f.step = x
    cases x with
    | accept v => intro sg _; change 2 = _ at sg; omega
    | release v => intro sg _; change 3 = _ at sg; omega
    | _ => exact fun _ l => l.elim
  rw [mk, test_of_log hC L gd.logs h5 (ea ▸ hy') ey] at lie
  refine ⟨?_, (lie_iff W hC L J gd.truth).1 (lie.congr tot)⟩
  show F.f.holds ((b'.marks F.a.party (back F.a.transcript 1)).getD 0)
  rw [J.tables.2, ea]
  exact holds
end MoulinHelped.Adaptive.Liar
