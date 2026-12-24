import Gyre.Keyed.Proof.FollowPlain
/-! # Release -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Engine.State p} {α : Type}
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω enc s s' t) (nb : ¬ s.Bad)
include T nb in
theorem first_iff {sid V a W} (hs : trSid s sid = some a) (hv : trView s sid V = some W) :
    (∃ k, (a, W, k) ∈ t.first) ↔ ∃ k, (sid, V, k) ∈ s.state.first := by
  have sh : s.entries.length < q ^ 16 := not_le.1 fun c => nb (.inl c)
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨⟨b, U, k'⟩, hb, h1, h2, h3⟩ := forall₂_some T.first.flip h
    obtain rfl := sid_inj T.listed sh h1 hs; obtain rfl := view_inj T.listed sh h2 hv; exact ⟨k', hb⟩
  · rintro ⟨k, h⟩
    obtain ⟨⟨b, U, k'⟩, hb, h1, h2, h3⟩ := forall₂_some T.first h
    rw [hs] at h1; rw [hv] at h2; cases h1; cases h2; exact ⟨k', hb⟩
include inj T nb in
/-- Both kinds of release. `e` is the event that the process takes, if any. -/
theorem give {n x v M a W V w} {note : Note} {tagged lk : Bool} (h : At g ω Γ H E s s' t n x v M a W) (hV : x.script = some V) (e : Option (Event p))
    (eL : drive enc Γ H E (.release n) s.state = (if tagged then tagsOn x (x.job, M.1) (.shares V w) else pure fun _ => none) >>= fun τ =>
      let b : State p π := { s.state with procs := s.state.procs.set n { x with
        script := some (e.elim V V.push), said := .shares V w :: x.said } }
      pure ({ values := w, tags := τ }, if lk ∧ ¬ ∃ k, ((x.job, M.1), V, k) ∈ s.state.first then
        { b with first := ((x.job, M.1), V, note.length) :: s.state.first } else b))
    (io : idealOn g ω Γ H E (.release n) t = (w, { t with
      procs := t.procs.set n ⟨x.party, a, some M.1, W ++ e.toList, x.halted, ownIdeal x⟩
      said := (x.party, (a, M.1), .shares W w) :: t.said
      first := if lk ∧ ¬ ∃ k, ((a, M.1), W, k) ∈ t.first then ((a, M.1), W, note.length) :: t.first else t.first })) :
    Coupled (Goal g z (widthOf Γ H E) ω enc) 1 0 (lft g (hostSim z keys ω enc Γ H E (.inr (.release n))) s) (rgt g ω Γ H E (do
      let w ← ideal (.release n)
      let τ ← (if tagged then run z (widthOf Γ H E) (tagsOn { x with points := v, mine := x.fill } (x.job, M.1) (.shares V w)) else pure fun _ => none : Sim p π _)
      modify fun s => { s with state := { s.state with procs := s.state.procs.set n { x with
        points := v, mine := x.fill, script := some (e.elim V V.push), said := .shares V w :: x.said } } }
      pure { values := w, tags := τ }) (s', t)) := by
  have sv : sieved s (.release n) = .release n := sieved_eq (by simp) (by simp) (by simp)
  rw [host_other (by simp [Move.kind])]; unfold driveSim
  rw [lft_get, show ahead (.release n) = pure () from rfl, pure_bind, lft_bind, rgt_bind, rgt_ideal, PMF.pure_bind, io, sv]
  generalize ht : ({ t with
      procs := t.procs.set n ⟨x.party, a, some M.1, W ++ e.toList, x.halted, ownIdeal x⟩
      said := (x.party, (a, M.1), .shares W w) :: t.said
      first := if lk ∧ ¬ ∃ k, ((a, M.1), W, k) ∈ t.first then ((a, M.1), W, note.length) :: t.first else t.first } : Engine.State p) = t₁
  let core : Code p π (Tags p) := if tagged then tagsOn x (x.job, M.1) (.shares V w) else pure fun _ => none
  have calm : Calm core := by unfold core; split; exact .tagsOn ..; exact .pure _
  have c := couple_code (g := g) (z := z) (wd := widthOf Γ H E) (ω := ω) (Γ := Γ) (H := H) (E := E) (c := drive enc Γ H E (.release n) s.state) (c' := core)
    (φ := fun y => y.1.tags) (φ' := id) (t := t₁) (by rw [eL]; simp only [map_bind, map_pure, bind_pure, id_map]; rfl) (by rw [eL]; exact calm.bind fun _ => .pure _) (lv_true _)
    T.listed (by subst ht; exact T.shows) T.same
  rw [← T.twin] at c
  dsimp only
  rw [rgt_bind, show (if tagged = true then run z (widthOf Γ H E) (tagsOn { x with points := v, mine := x.fill } (x.job, M.1) (.shares V w)) else pure fun _ => none) = run z (widthOf Γ H E) core by
    unfold core; split <;> rfl]
  refine coupled_bind c ?_
  rintro ⟨y, u⟩ ⟨τ, _⟩ ⟨e1, rfl, m, -, run⟩
  obtain ⟨gd, l⟩ := drive_good inj T.good (by simp [Move.kind]) run
  have gd' := good_on gd m.state (frame_dealer (run.leaves (drive_frame enc Γ H E _ (by simp) s.state)))
  rw [eL] at run; obtain ⟨τ', _, -, run⟩ := run.bind; obtain ⟨rfl, -⟩ := run.pure
  dsimp only at e1 gd' ⊢; subst e1
  rw [lft_modify, if_neg (by simp), rgt_modify]
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  have hv := (h.mirror.script V hV M h.members).1
  have k : x.Keeps { x with script := some (e.elim V V.push), said := .shares V w :: x.said } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl⟩
  have hc : trClaim s (x.job, M.1) (.shares V w) = some (.shares W w) := by simp [trClaim, hv]
  subst ht
  refine T.put m h.left (by split <;> rfl) gd' k ?_ rfl rfl
    (fun u' => ⟨a, _, h.mirror.step u' m.items m.known m.opened k (fun _ h => .tail _ h)
      (by rw [h.members]; exact getElem?_set' h.ideal _) (fun c => by cases c) rfl rfl ?_ (fun M' hM d hd => by
        obtain rfl : M = M' := Option.some.inj (h.members.symm.trans hM)
        exact (List.mem_cons.1 hd).elim (fun e => .inr ⟨_, e ▸ u'.claim hc, .head _⟩) .inl) id
        fun d => .inl ((List.mem_cons.1 d).resolve_left (by simp))⟩)
    (fun _ h => .tail _ h) (fun u' d hd => (List.mem_cons.1 hd).elim
      (fun e => .inr ⟨M, h.members, e ▸ rfl, e ▸ u'.sid h.sid, _, .head _, e ▸ u'.claim hc⟩) .inl)
    (by split <;> exact fun u' => T.diskW u') fun u' => ?_
  · split <;> exact bare_put T.bare n (y := { x with script := some (e.elim V V.push), said := .shares V w :: x.said }) rfl
  · cases e with
    | none => exact .inl ⟨hV.symm, List.append_nil _⟩
    | some e => exact .inr ⟨V, hV, e, rfl, rfl⟩
  · revert u'; simp only [first_iff T nb h.sid hv]; split
    · exact fun u' => .cons ⟨u'.sid h.sid, u'.view hv, rfl⟩ (T.firstW u')
    · exact fun u' => T.firstW u'
include G inj T nb
theorem step_release (n) : Couples g z keys ω enc Γ H E s s' t (.release n) := by
  have sv : sieved s (.release n) = .release n := sieved_eq (by simp) (by simp) (by simp)
  have idle (eL : drive enc Γ H E (.release n) s.state = pure ({}, s.state)) : Coupled (Goal g z (widthOf Γ H E) ω enc) 1 0
      (lft g (hostSim z keys ω enc Γ H E (.inr (.release n))) s) (.pure (({} : Sent p π), s', t)) := by
    rw [host_other (by simp [Move.kind])]; unfold driveSim
    rw [lft_get, sv, eL]; exact Coupled.pure (.inr ⟨rfl, T⟩)
  unfold Couples mimic; rw [rgt_get]
  refine at_cases (mv := .release n) (H := H) (E := E) G T nb trivial (fun a _ c => ?_) fun x v M a W h eL _ => ?_
  · rw [sv] at a
    cases hx : s.state.procs[n]? with
    | none => rw [T.none' hx]; exact idle a
    | some x =>
      obtain ⟨v, hv⟩ := T.proc' hx
      simp only [Move.proc, hx, Option.bind_some] at c
      rw [hv]; dsimp only; rw [c]; exact idle a
  have hr := h.right; simp only [Move.proc] at hr; rw [hr]
  have nd := h.node; have sh := h.shape; have hi := h.ideal; have hM := h.members; simp only [Move.proc] at hi
  rw [sv] at eL; unfold step at eL
  generalize place Γ H E s.state x = c at *; generalize hp : place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  dsimp only at hM; subst hM
  cases hl <;> cases sc <;> try exact idle eL
  dsimp only; rw [hp]
  cases c <;> cases c' <;> try (simp only [Plan.map, reduceCtorEq] at sh; done)
  all_goals dsimp only at eL ⊢
  case show.show =>
    refine give (n := n) inj T nb h rfl none (tagged := true) eL ?_
    simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, Option.toList, List.append_nil]
    rw [set_same hi]
    clear * -; cases lk
    · simp
    · simp only [if_true, true_and, ite_not, ev_map, Bool.false_eq_true, if_false]; rfl
  case tell.tell =>
    refine give (n := n) inj T nb h rfl (some .told) (tagged := false) (note := []) eL ?_
    simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, Option.toList]
    clear * -; cases lk
    · simp
    · simp only [if_true, true_and, ite_not, ev_map, Bool.false_eq_true, if_false]; rfl
  all_goals exact idle eL
end Gyre.Keyed
