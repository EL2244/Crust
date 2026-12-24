import Gyre.Records.Proof.FollowPlain
import Gyre.Records.Proof.FollowGiftless
/-! # Release -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (nb : ¬ s.Bad) [Countable π.kem.EK]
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
    Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr (.release n))) s) (rgt g ω Γ H E (do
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
      first := if lk ∧ ¬ ∃ k, ((a, M.1), W, k) ∈ t.first then ((a, M.1), W, note.length) :: t.first else t.first } : Reshare.State p) = t₁
  let core : Code p π (Tags p) := if tagged then tagsOn x (x.job, M.1) (.shares V w) else pure fun _ => none
  have calm : Calm core := by unfold core; split; exact .tagsOn ..; exact .pure _
  have c := couple_code (g := g) (z := z) (wd := widthOf Γ H E) (ω := ω) (gf := gf) (Γ := Γ) (H := H) (E := E) (c := drive enc Γ H E (.release n) s.state) (c' := core)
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
  have k : x.Keeps { x with script := some (e.elim V V.push), said := .shares V w :: x.said } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl, rfl⟩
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
    (by split <;> exact fun u' => T.diskW u') (fun u' => ?_) l.seeds l.disk
  · split <;> exact bare_put T.bare n (y := { x with script := some (e.elim V V.push), said := .shares V w :: x.said }) rfl
  · cases e with
    | none => exact .inl ⟨hV.symm, List.append_nil _⟩
    | some e => exact .inr ⟨V, hV, e, rfl, rfl⟩
  · revert u'; simp only [first_iff T nb h.sid hv]; split
    · exact fun u' => .cons ⟨u'.sid h.sid, u'.view hv, rfl⟩ (T.firstW u')
    · exact fun u' => T.firstW u'
/-- Both sides sign the same parcels. -/
theorem parcels_eq {i : Party p} {old R r M V links n} {w : List Fq} (hi : i ∉ p.C) (hn : M i = some n) (hw : ∀ l : Party p, (slice w l).length = 1280)
    (hg : gf n = fun l (k : Fin (5 * 256)) => if l ∈ p.C then 0 else (slice w l).getD k 0)
    (hl : ∀ j, ∀ e ∈ links j, j ∈ R.com.members ∧ (j ∉ p.C → secret z (R.keys j) e.1 = some e.2)) :
    parcelsOf g z gf i (.reshare old R r, M) V links (fun l k => (slice w l).getD k 0) =
      parcelsOf g z 0 i (.reshare old R r, M) V links fun l k => if l ∈ p.C ∩ R.com.members then
        ((p.C ∩ R.com.members).toList.flatMap (slice w)).getD (1280 * (p.C ∩ R.com.members).toList.idxOf l + k.val) 0 else 0 := by
  funext j; refine Option.map_congr fun e he => congrArg _ (funext fun k => ?_)
  obtain ⟨a, b⟩ := hl j e he
  dsimp only
  by_cases c : j ∈ p.C
  · rw [if_pos (mem_inter.2 ⟨c, a⟩), getD_slices hw (mem_toList.2 (mem_inter.2 ⟨c, a⟩)),
      giftRead_zero (.inr (by simp only [hn, Option.getD_some, hg, if_pos c]; rfl))]
  · rw [if_neg fun d => c (mem_inter.1 d).1, giftRead_link hi (b c), giftRead_link hi (b c)]
    simp [hn, hg, c]
include inj T nb in
/-- The release of a resharing. -/
theorem hand_over {n x v M a W V w k old R r} (h : At g ω Γ H E s s' t n x v M a W) (hV : x.script = some V) (hh : x.halted = false)
    (hp : (place Γ H E s.state x).1 = .tell w k) (hj : x.job = .reshare old R r) (hg : noted Γ H E s.state gf (.release n) = gf) :
    Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr (.release n))) s) (rgt g ω Γ H E
      (run z (widthOf Γ H E) (reach s.state.seeds x R) >>= fun o => o.elim (pure {}) fun links => do
        let y ← ideal (.release n)
        let o ← run z (widthOf Γ H E) (hand enc x (x.job, M.1) V links fun l k =>
          if l ∈ p.C ∩ R.com.members then y.getD (1280 * (p.C ∩ R.com.members).toList.idxOf l + k.val) 0 else 0)
        modify fun s => { s with state := { s.state with procs := s.state.procs.set n { x with
          points := v, mine := x.fill, script := some (V.push .told), said := .shares V [] :: x.said } } }
        pure o) (s', t)) := by
  have sv : sieved s (.release n) = .release n := sieved_eq (by simp) (by simp) (by simp)
  have eL := drive_some (enc := enc) (Γ := Γ) (H := H) (E := E) (mv := .release n) trivial h.left
  rw [h.members, Option.elim_some, step_hand hV hh hp hj] at eL
  have good {o u} (run : (reader g z (widthOf Γ H E) ω gf).Runs (drive enc Γ H E (.release n) s.state) s o u) (m : Moved g s u) :
      Good (reader g z (widthOf Γ H E) ω gf) enc o.2 (u.on o.2) :=
    good_on (drive_good inj T.good (by simp [Move.kind]) run).1 m.state (frame_dealer (run.leaves (drive_frame enc Γ H E _ (by simp) s.state)))
  rw [host_other (by simp [Move.kind])]; unfold driveSim
  rw [lft_get, show ahead (.release n) = pure () from rfl, pure_bind, sv, eL, trueRun_seq, bind_assoc, lft_bind, rgt_bind]
  rw [eL] at good
  have c := couple_code (g := g) (z := z) (wd := widthOf Γ H E) (ω := ω) (gf := gf) (Γ := Γ) (H := H) (E := E) (c := reach s.state.seeds x R)
    (φ := id) (φ' := id) (t := t) rfl (.reach ..) (lv_true _) T.listed T.shows T.same
  rw [← T.twin] at c
  refine coupled_bind c ?_
  rintro ⟨_ | links, u⟩ ⟨_, _⟩ ⟨⟨⟩, rfl, m, -, run⟩
  · exact Coupled.pure (.inr ⟨rfl, T.stay m (good (o := ({}, s.state)) (run.seq .ret) m)⟩)
  have f := T.good.procs n x h.left
  have hv := (h.mirror.script V hV M h.members).1
  have io : idealOn g ω Γ H E (.release n) t = ((p.C ∩ R.com.members).toList.flatMap (slice w), { t with
      procs := t.procs.set n ⟨x.party, a, some M.1, W ++ [.told], x.halted, ownIdeal x⟩
      said := (x.party, (a, M.1), .shares W []) :: t.said
      first := if ∃ k, ((a, M.1), W, k) ∈ t.first then t.first else ((a, M.1), W, 0) :: t.first }) := by
    obtain ⟨b, -, rfl⟩ := trTask_reshare.1 (hj ▸ h.mirror.task)
    have nd := h.node
    generalize place Γ H E s.state x = c at hp nd
    obtain ⟨c, lk⟩ := c; cases hp
    simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, h.ideal, Option.elim, Reshare.step, nd, hh]; rfl
  have pe := parcels_eq (g := g) (gf := gf) (old := old) (r := r) (V := V) f.honest (f.dealt M h.members).1 (place_tell hj hV hp).2
    (by rw [← hg, noted_tell h.left hp hj, update_self]) fun j e he =>
      let y := reach_runs T.good h.left hj run j; ⟨y.1.1 (by rw [he]; rfl), y.2 e he⟩
  rw [← hj] at pe
  dsimp only [Option.elim, id]
  rw [rgt_bind, rgt_ideal, PMF.pure_bind, io]
  generalize ht : Reshare.State.mk .. = t₁
  have sh : Shows (Disclosed t₁) u := by subst ht; exact T.shows.moved m
  dsimp only
  rw [hand_eq, hand_eq, run_seq, bind_assoc, rgt_bind, rgt_still (plain_wrapUp ..) (still_wrapUp _ _ _ _ _) m.listed sh (m.state ▸ T.same), PMF.pure_bind,
    map_bind, trueRun_seq, bind_assoc, lft_bind, lft_still (still_wrapUp _ _ _ _ _), PMF.pure_bind, ← pe, trueRun_map, bind_map_left, lft_bind, rgt_bind]
  refine coupled_bind (couple_code (gf := gf) (φ := id) (φ' := id) rfl (.map _ (.use _)) (lv_true _) m.listed sh (m.state ▸ T.same)) ?_
  rintro ⟨o, u'⟩ ⟨_, _⟩ ⟨⟨⟩, rfl, m', -, run'⟩
  have m := m.trans m'
  have gd := good (o := (o, s.state.told n x (x.job, M.1) V)) (run.seq (by
    rw [Option.elim_some, hand_eq, map_eq_pure_bind]; exact ((still_wrapUp _ _ _ _ _).runs.seq run').seq .ret)) m
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  have k : x.Keeps { x with script := some (V.push .told), said := .shares V [] :: x.said } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl, rfl⟩
  have hc : trClaim s (x.job, M.1) (.shares V []) = some (.shares W []) := by simp [trClaim, hv]
  subst ht
  refine T.put m h.left rfl gd k (bare_put T.bare n (y := { x with script := some (V.push .told), said := .shares V [] :: x.said }) rfl) rfl rfl
    (fun u' => ⟨_, _, h.mirror.step u' m.items m.known m.opened k (fun _ h => .tail _ h)
      (by rw [h.members]; exact getElem?_set' h.ideal _) (fun c => by cases c) rfl rfl (.inr ⟨V, hV, _, rfl, rfl⟩) (fun M' hM d hd => by
        obtain rfl : M = M' := Option.some.inj (h.members.symm.trans hM)
        exact (List.mem_cons.1 hd).elim (fun e => .inr ⟨_, e ▸ u'.claim hc, .head _⟩) .inl) id
        fun d => .inl ((List.mem_cons.1 d).resolve_left (by simp))⟩)
    (fun _ h => .tail _ h) (fun u' d hd => (List.mem_cons.1 hd).elim
      (fun e => .inr ⟨M, h.members, e ▸ rfl, e ▸ u'.sid h.sid, _, .head _, e ▸ u'.claim hc⟩) .inl) T.diskW fun u' => ?_
  revert u'; simp only [State.told, first_iff T nb h.sid hv]; split
  · exact fun u' => T.firstW u'
  · exact fun u' => .cons ⟨u'.sid h.sid, u'.view hv, rfl⟩ (T.firstW u')
include G inj T nb
theorem step_release (n) (hg : noted Γ H E s.state gf (.release n) = gf) : Couples g z keys ω gf enc Γ H E s s' t (.release n) := by
  have sv : sieved s (.release n) = .release n := sieved_eq (by simp) (by simp) (by simp)
  have idle (eL : drive enc Γ H E (.release n) s.state = pure ({}, s.state)) : Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0
      (lft g (hostSim z keys ω gf enc Γ H E (.inr (.release n))) s) (.pure (({} : Sent p π), s', t)) := by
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
  have ho := fun V w k old R r a b c d => hand_over (keys := keys) (V := V) (w := w) (k := k) (old := old) (R := R) (r := r) inj T nb h a b c d hg
  have same := T.seeds
  generalize place Γ H E s.state x = c at *; generalize hp : place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  dsimp only at hM; subst hM
  cases hl <;> cases sc <;> try exact idle eL
  dsimp only; rw [hp]
  cases c <;> cases c' <;> try (simp only [Plan.map, reduceCtorEq] at sh; done)
  all_goals dsimp only at eL ⊢
  case show.show =>
    refine give (n := n) inj T nb h rfl none (tagged := true) eL ?_
    simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, Option.toList, List.append_nil]
    rw [set_same hi]
    clear * -; cases lk
    · simp
    · simp only [if_true, true_and, ite_not, ev_map, Bool.false_eq_true, if_false]; rfl
  case tell.tell =>
    have tk := h.mirror.task
    cases job
    case reshare =>
      rw [same]
      refine Eq.mpr (congrArg (fun c => Coupled _ 1 0 _ (rgt g ω Γ H E c (s', t))) ?_) (ho _ _ _ _ _ _ rfl rfl rfl rfl)
      refine congrArg (run z (widthOf Γ H E) (reach s.state.seeds _ _) >>= ·) (funext fun o => ?_)
      cases o <;> rfl
    all_goals
      first | obtain rfl : _ = a := Option.some.inj (trTask_keygen.symm.trans tk) | obtain ⟨_, -, rfl⟩ := trTask_sign.1 tk
      refine give (n := n) inj T nb h rfl (some .told) (tagged := false) (note := []) eL ?_
      simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, Option.toList]
      clear * -; cases lk
      · simp
      · simp only [if_true, true_and, ite_not, ev_map, Bool.false_eq_true, if_false]; rfl
  all_goals exact idle eL
end Gyre.Records
