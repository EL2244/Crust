import Refine.Rime87.Proof.GameKeys
import Refine.Rime87.Proof.Wire
/-! # The calls of a session keep the relation -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Masked
open Common hiding fixed
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → Links φ κ} {Z : Finset (Fin ρ.n)} {vk : Model.Keys ρ (φ.world87 κ)} {s : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world87 κ)}
  (τ : Key × Seed)

/-- Process n on the three sides, or on none. -/
theorem Sim.process (M : Meets O D L) (h : Sim O L Z vk s f m) (n : ℕ) :
    (s.processes[n]? = none ∧ m.processes[n]? = none ∧ f.processes[n]? = none) ∨ ∃ x g a p, s.processes[n]? = some (x, a.i, g) ∧
      m.processes[n]? = some (g, a) ∧ f.processes[n]? = some a.i ∧ m.description = some p ∧ ∀ st, Signs O (L p) x g a st := by
  obtain e | ⟨⟨x, i, g⟩, ⟨g', a⟩, j, e1, e2, e3, c1, c2, c3, p, hp, hx⟩ := h.processes.cases n
  · exact .inl e
  · dsimp only at c1 c2 c3 hx; subst c1 c2 c3
    exact .inr ⟨x, _, a, p, e1, e2, e3, hp, fun st => (M p (h.names p hp).1).2.2 x _ a st hx⟩
omit X in
theorem handle_eq {b : Slice U8} {hd : Dig} {rest : Bytes} (h : bytes b.val = hd.bytes ++ rest) : handle b = hd := by
  rw [handle, fixed, h, fix_append]
omit X in
theorem at_of {n p g a} {P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop} (hp : m.description = some p)
    (e : m.processes[n]? = some (g, a)) (h : P (L p) g a) : At L m n P := ⟨p, hp, (g, a), e, h⟩
omit X in
theorem sign_decodes {b : Bytes} (l : b.length = 64 + 48 * ρ.t) (S : SignerSet (G φ κ)) : ∃ sd, b = signBytes (fix 64 b) S sd := by
  have hc : (chunks 48 (b.drop 64)).length = (listOf S.1).length := by
    rw [chunks_length, listOf_length, S.2]; simp [l]
  refine ⟨fun j => (chunks 48 (b.drop 64)).getD ((listOf S.1).idxOf j) 0, ?_⟩
  rw [signBytes, bytes_fix _ (by simp [l]), ← List.flatMap_map (f := fun j => (chunks 48 (b.drop 64)).getD
    ((listOf S.1).idxOf j) 0) (g := B.bytes), show (listOf S.1).map _ = chunks 48 (b.drop 64) from
      List.ext_getElem (by simp [hc]) fun k h1 h2 => by
        simp [(listOf_nodup _).idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2],
    flatMap_chunks (n := ρ.t) _ (by simp [l]), List.take_append_drop]
section
variable {α β : Type} {g : Group (G φ κ)} {a : Held (G φ κ)} {st : Model.Store ρ (φ.world87 κ)} {hd : Dig} {R : Links φ κ}
omit X in
theorem map_ok (F : α → β) (x : α) : (F <$> ok x : Result β) = ok (F x) := by rw [map_eq_pure_bind, bind_tc_ok]; rfl
omit X in
theorem OnSign.refuses {z b} {r : Res α} {P} (h : OnSign O g a st hd z b r P) (no : ∀ sd, b ≠ signBytes hd z.S sd) : ∃ e, r = .Err e := by
  by_cases l : b.length ≠ 64 + 48 * ρ.t
  · exact (h.1 l).imp fun _ e => e.1
  obtain ⟨sd, e⟩ := sign_decodes (not_not.1 l) z.S
  have := h.2 _ sd e
  split at this
  · exact this.imp fun _ e => e.1
  · rename_i c; rw [not_not.1 c] at e; exact absurd e (no sd)
omit X in
theorem OnSign.matches {z b sd} {r : Res α} {P} (h : OnSign O g a st hd z b r P) (e : b = signBytes hd z.S sd) :
    Matches r (step O g a () (.sign hd sd) st).1 (signBlame O g.gid z sd) (P sd) := by
  have := h.2 hd sd e; rwa [if_neg (not_not.2 rfl)] at this
omit X in
/-- The result o of a Sign call shows the model's responses y after the bytes first, and keeps them for Respond where accept
bits go first. -/
def Shows (R : Links φ κ) (g : Group (G φ κ)) (a : Held (G φ κ)) (hd : Dig) (first : Bytes) (want : Fin ρ.K → Bool)
    (o : Option (alloc.vec.Vec U8 × Option session.Flagged)) : Option (Fin ρ.K → Option (Vec 7 Fq)) → Prop
  | none => o = none
  | some y => ∃ out next, o = some (out, next) ∧ bytes out.val = first ++ shown want y ∧
      Slot next ((some y).filter fun _ => Form.mode = .flags) false fun c y => R.flagged g a c hd y
theorem signing_spec {x c z} (S : Signs O R x g a st) (hz : R.revealed g a c hd z) (hs : st.revealed hd = some z) (b : Slice U8) :
    ∃ o, signing x c b = ok o ∧ ((∀ w, ¬ IsSign hd z.2.S (bytes b.val) w) → o = none) ∧
      ∀ w, IsSign hd z.2.S (bytes b.val) w → Shows R g a hd [] w.2 o (step O g a () (.sign hd w.1) st).1 := by
  unfold signing IsSign
  cases e : Form.mode
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.sign c hd z b hz hs)
    rw [if_neg (by simp [e])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun w hw => ?_⟩
    · obtain ⟨_, rfl⟩ := h.refuses fun sd a => no (sd, fun _ => true) (by simpa using a); rfl
    · have := h.matches (by simpa using hw)
      cases ho : (step O g a () (.sign hd w.1) st).1 <;> rw [ho] at this <;> obtain ⟨y, rfl, hy⟩ := this
      · rfl
      · exact ⟨y, none, rfl, by simp only [shown, e, hy, List.nil_append], by simp [Slot, e]⟩
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.flag c hd z b hz hs)
    rw [if_neg (by simp [e])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun w hw => ?_⟩
    · obtain ⟨_, rfl⟩ := h.refuses fun sd a => no (sd, fun _ => true) (by simpa using a); rfl
    · have := h.matches (by simpa using hw)
      cases ho : (step O g a () (.sign hd w.1) st).1 <;> rw [ho] at this <;> obtain ⟨y, rfl, hy⟩ := this
      · rfl
      · exact ⟨y.2, some y.1, rfl, by simp only [shown, e, hy.1, List.nil_append], by simp [Slot, e, hy.2]⟩
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.wants c hd z b hz hs)
    rw [if_neg (by simp [e])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun w hw => ?_⟩
    · by_cases d : ∃ b' want, bytes b.val = b' ++ flagBytes (K := ρ.K) want
      · obtain ⟨b', want, d⟩ := d
        obtain ⟨_, rfl⟩ := (h.2 b' want d).refuses fun sd a => no (sd, want) (by simp [d, a]); rfl
      · obtain ⟨_, rfl, -⟩ := h.1 fun b' want a => d ⟨b', want, a⟩; rfl
    · have := (h.2 _ w.2 (by simpa using hw)).matches rfl
      cases ho : (step O g a () (.sign hd w.1) st).1 <;> rw [ho] at this <;> obtain ⟨y, rfl, hy⟩ := this
      · rfl
      · exact ⟨y.1, none, rfl, by simp only [shown, e, hy.1, List.nil_append], by simp [Slot, e]⟩
omit X in
theorem answer_read (c : Session ρ (φ.world87 κ)) (sd) (want : Fin ρ.K → Bool) (y : Fin ρ.K → Option (Vec 7 Fq)) :
    [Note.answer (G := G φ κ) c.ssid (answered O g c sd (shown want y))].filter read =
      [Note.answer c.ssid (answered O g c sd (answerBytes y))].filter read := by
  unfold shown
  cases e : Form.mode
  · rfl
  · have := flag_bit (fun k => (y k).isSome) []
    simp only [List.append_nil] at this
    simp only [answered, answerBytes, flag_bit, this]
  · simp [List.filter, read, e]
end
variable (M : Meets O D L) (h : Sim O L Z vk s f m)
include M h

theorem keeps_offer (n) : Keeps O L Z vk τ (.offer n) s f m := by
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_none]) (by simp only [front, under_map, at_request_none O τ m n _ e2]; rfl) h
  obtain ⟨⟨o, out⟩, e, hd, h1, h2, h3⟩ := WP.spec_imp_exists ((S (m.kept n)).offer (arr 48#usize τ.2))
  rw [seed_arr, step_offer] at h1; cases h1
  have ho : fixed 64 out.val = hs O (.handle τ.2) := by rw [fixed, h2]; exact fix_ofFn _
  refine .of τ (r := some (hs O (.handle τ.2)).bytes) (by simp only [serve, e1, Option.elim_some, e, bind_tc_ok]; rw [← h2, ← ho]; rfl)
    (by simp only [front, under_map, at_request O τ m n _ g a e2]; rw [step_offer]; rfl)
    (h.step n g.gid a.i [.offer] (k := { s.kept n with offered := update (s.kept n).offered (hs O (.handle τ.2)) o })
      (st := { m.kept n with offered := update (m.kept n).offered (hs O (.handle τ.2)) true })
      (f' := f.mark n 0 (hs O (.handle τ.2)) false) rfl rfl rfl (mark_other f n 0 _ false) ?_)
  have k := h.kept n
  rw [mark_self]
  exact ⟨by rw [update_self, flagged_update]; exact k.1.put _ (at_of hp e2 h3), by rw [update_of_ne (by decide)]; exact k.2,
    by rw [update_of_ne (by decide)]; exact k.3⟩

theorem keeps_commit (n b) : Keeps O L Z vk τ (.commit n b) s f m := by
  have k := h.kept n
  -- the code keeps no offer under the handle
  have idle (c : (s.kept n).offered (handle b) = none) (e : serve O τ.1 τ.2 (.commit n b) s = ok (none, s)) :
      Keeps O L Z vk τ (.commit n b) s f m := by
    by_cases t : b.length ≠ 96 ∨ f.dropped n 0 (handle b) = true
    · exact .of τ e (by simp only [front, if_pos t, under_pure]) (h.mark n 0 _ (fun _ => c) nofun nofun)
    refine .of τ e (f' := f) (m' := m) ?_ h
    simp only [front, if_neg t, under_map]
    cases e2 : m.processes[n]? with
    | none => rw [at_request_none O τ m n _ e2]; rfl
    | some y =>
      have := k.1 (handle b); rw [c] at this
      have no : ¬ (m.kept n).offered (handle b) = true := fun a => by
        simp only [Slot, flagged, a, if_true, reduceCtorEq, false_or] at this; exact t (.inr this)
      rw [at_request O τ m n _ y.1 y.2 e2, step_commit, if_neg no]; simp only [after_nil]; rfl
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).1 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).offered (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some o =>
    have := k.1 (handle b); rw [c] at this
    obtain ⟨d, u, hu, ho⟩ := this
    have live : (m.kept n).offered (handle b) = true := by by_contra a; simp [flagged, a] at hu
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).commit o _ b (arr 48#usize τ.2) (ho.get hp e2) live)
    by_cases l : b.length ≠ 96
    · obtain ⟨w, rfl, hw⟩ := h1 l
      have nw : why w ≠ .nobody := by rw [hw]; split <;> nofun
      refine .of τ (r := none) (s' := s.note n { s.kept n with offered := update (s.kept n).offered (handle b) none } g.gid a.i [])
        (f' := f.mark n 0 (handle b) true) (m' := m) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, if_neg nw])
        (by simp only [front, if_pos (Or.inl l), under_pure]) ?_
      have := h.step n g.gid a.i [] (k := { s.kept n with offered := update (s.kept n).offered (handle b) none }) (st := m.kept n)
        (f' := f.mark n 0 (handle b) true) rfl rfl rfl (mark_other f n 0 _ true) (by
          rw [mark_self]; exact ⟨by rw [update_self]; exact k.1.drop _, by rw [update_of_ne (by decide)]; exact k.2,
            by rw [update_of_ne (by decide)]; exact k.3⟩)
      rwa [after_nil] at this
    have l' : b.val.length = 96 := not_not.1 l
    have hb : bytes b.val = (handle b).bytes ++ B.bytes (fixed 32 (b.val.drop 64)) := by
      rw [bytes_fixed _ (by simp [l']), handle, fixed, bytes_fix _ (by simp [l']), bytes_drop, List.take_append_drop]
    have h3 := h2 _ _ hb
    have t : ¬ (b.length ≠ 96 ∨ f.dropped n 0 (handle b) = true) := by simp [l', d]
    rw [if_neg (not_not.2 rfl), seed_arr, step_commit, if_pos live] at h3
    by_cases good : ∀ j, ((valuesAt O g a (handle b) (fixed 32 (b.val.drop 64))).nonce j).isSome
    · rw [if_pos good] at h3
      obtain ⟨⟨cc, o', out⟩, rfl, h4, h5, v, hv, h6⟩ := h3
      dsimp only at h4 h5 hv h6
      rw [update_self] at hv; cases hv
      have ho : fixed 64 (out.val.drop (out.length - 64)) = hs O (.handle τ.2) := by
        have := congrArg List.length h4
        rw [fixed, bytes_drop, h4, commitBytes, List.drop_append_of_le_length (by simp [B.bytes, commitBytes] at this ⊢; omega),
          List.drop_of_length_le (by simp [B.bytes, commitBytes] at this ⊢; omega)]
        exact fix_ofFn _
      refine .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, ho])
        (by simp only [front, if_neg t, under_map, at_request O τ m n _ g a e2, h4]; rw [step_commit, if_pos live, if_pos good]; rfl)
        (h.step n g.gid a.i [.offer, .commit] (k := ⟨update (update (s.kept n).offered (handle b) none) (hs O (.handle τ.2)) o',
          update (s.kept n).committed (handle b) cc, (s.kept n).revealed, (s.kept n).flagged⟩) (st := ⟨update (update (m.kept n).offered (handle b) false)
          (hs O (.handle τ.2)) true, update (m.kept n).committed (handle b) (some (valuesAt O g a (handle b) (fixed 32 (b.val.drop 64)))),
          (m.kept n).revealed⟩) (f' := (f.mark n 0 (hs O (.handle τ.2)) false).mark n 1 (handle b) false) rfl rfl rfl (fun n' e => ⟨by rw [(mark_other _ n 1 _ false n' e).1, (mark_other f n 0 _ false n' e).1], rfl⟩) ?_)
      rw [mark_self, mark_self]
      refine ⟨?_, ?_, ?_⟩
      · rw [update_of_ne (by decide), update_self, flagged_update, flagged_update]; exact (k.1.both _).put _ (at_of hp e2 h5)
      · rw [update_self, update_of_ne (by decide)]; exact k.2.put _ (at_of hp e2 h6)
      · rw [update_of_ne (by decide), update_of_ne (by decide)]; exact k.3
    · rw [if_neg good] at h3
      obtain ⟨w, rfl, hw⟩ := h3
      refine .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, if_pos hw])
        (by simp only [front, if_neg t, under_map, at_request O τ m n _ g a e2]; rw [step_commit, if_pos live, if_neg good]; rfl)
        (h.step n g.gid a.i [.commit] (k := { s.kept n with offered := update (s.kept n).offered (handle b) none })
          (st := { m.kept n with offered := update (m.kept n).offered (handle b) false }) (f' := f) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨by rw [flagged_update]; exact k.1.both _, k.2, k.3⟩)

theorem keeps_sign (n b) : Keeps O L Z vk τ (.sign n b) s f m := by
  have k := h.kept n
  have idle (c : (s.kept n).revealed (handle b) = none) (e : serve O τ.1 τ.2 (.sign n b) s = ok (none, s)) :
      Keeps O L Z vk τ (.sign n b) s f m := by
    unfold Keeps; simp only [front]; split
    · rename_i w d _
      have : answerAt O τ (.request n (.sign (handle b) w.1)) m = (none, m) := by
        cases e2 : m.processes[n]? with
        | none => exact at_request_none O τ m n _ e2
        | some y =>
          have := k.3 (handle b); rw [c, d] at this
          rw [at_request O τ m n _ y.1 y.2 e2, step_sign, this.resolve_right nofun]; simp only [Option.elim_none, after_nil]
      rw [under_map, this]; exact ⟨s, e, h⟩
    · exact ⟨s, e, h.mark n 2 _ nofun nofun fun _ => c⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.2 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).revealed (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some z =>
    have := k.3 (handle b); rw [c] at this
    obtain ⟨d, ⟨v, cs⟩, hu, rfl, sg, hz⟩ := this
    obtain ⟨o, e, h1, h2⟩ := signing_spec (S (m.kept n)) (hz.get hp e2) hu b
    cases hd : decode (ReadsSign (handle b) z.2.S (bytes b.val)) with
    | none =>
      obtain rfl := h1 (sign_none hd)
      refine .of τ (r := none) (s' := s.note n { s.kept n with revealed := update (s.kept n).revealed (handle b) none } g.gid a.i [])
        (f' := f.mark n 2 (handle b) true) (m' := m) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, d, sg, Option.bind_some, hd, under_pure]) ?_
      have := h.step n g.gid a.i [] (k := { s.kept n with revealed := update (s.kept n).revealed (handle b) none }) (st := m.kept n)
        (f' := f.mark n 2 (handle b) true) rfl rfl rfl (mark_other f n 2 _ true) (by
          rw [mark_self]; exact ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_of_ne (by decide)]; exact k.2,
            by rw [update_self]; exact k.3.drop _⟩)
      rwa [after_nil] at this
    | some w =>
      have h3 := h2 w (decode_some hd).1
      rw [step_sign, show (m.kept n).revealed (handle b) = _ from hu, Option.elim_some] at h3
      have e' : under O τ (front vk (.inr (.sign n b)) f) m = (((signAt O g a z.2 v w.1).map (shown w.2),
          (signAt O g a z.2 v w.1).elim f fun y => f.hold n (handle b) y), after m n g.gid a.i
          { m.kept n with revealed := update (m.kept n).revealed (handle b) none }
          ((signAt O g a z.2 v w.1).elim [] fun y => [.answer z.2.ssid (answered O g z.2 w.1 (answerBytes y))])) := by
        simp only [front, d, sg, Option.bind_some, hd, under_map, at_request O τ m n _ g a e2]
        rw [step_sign, show (m.kept n).revealed (handle b) = _ from hu]; rfl
      cases ho : signAt O g a z.2 v w.1 with
      | none =>
        rw [ho] at h3 e'; obtain rfl : o = none := h3
        exact .of τ (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok]; rfl) e'
          (h.step n g.gid a.i _ (k := { s.kept n with revealed := update (s.kept n).revealed (handle b) none }) rfl rfl rfl
            (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2, k.3.both _⟩)
      | some y =>
        rw [ho] at h3 e'; obtain ⟨out, next, rfl, h4, h5⟩ := h3
        rw [List.nil_append] at h4
        exact .of τ (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rw [h4]; rfl) e'
          (h.move n g.gid a.i _ _ (k := { s.kept n with
              revealed := update (s.kept n).revealed (handle b) none, flagged := update (s.kept n).flagged (handle b) next })
            (f' := f.hold n (handle b) y) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2, k.3.both _⟩ (hold_other f n _ _)
            (by rw [hold_self]; exact (h.held n).swap _ (h5.mono fun _ _ a => at_of hp e2 a)) (answer_read ..))

theorem keeps_respond (n b) : Keeps O L Z vk τ (.respond n b) s f m := by
  have k := h.held n (handle b)
  have none' : (none : Option (Fin ρ.K → Option (Vec 7 Fq))).filter (fun _ => decide (Form.mode = .flags)) = none := rfl
  have idle (c : (s.kept n).flagged (handle b) = none) (e : serve O τ.1 τ.2 (.respond n b) s = ok (none, s)) :
      Keeps O L Z vk τ (.respond n b) s f m := by
    rw [c] at k
    have k : f.held n (handle b) = none := k.resolve_right nofun
    refine .of τ e (f' := f) (m' := m) ?_ h
    simp only [front, under_pure, k, Option.bind_none, Front.hold, none']
    rw [← k, update_eq_self, update_eq_self]
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · refine idle ?_ (by simp only [serve, e1, Option.elim_none])
    cases c : (s.kept n).flagged (handle b) with
    | none => rfl
    | some z => rw [c] at k; obtain ⟨-, _, -, _, -, _, a, -⟩ := k; rw [e2] at a; cases a
  cases c : (s.kept n).flagged (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some z =>
    rw [c] at k
    obtain ⟨-, y, hy, hz⟩ := k
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).respond z _ y b (hz.get hp e2))
    have next := h.move n g.gid a.i [] [] (k := { s.kept n with flagged := update (s.kept n).flagged (handle b) none }) (st := m.kept n)
      (f' := f.hold n (handle b) none) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨(h.kept n).1, (h.kept n).2, (h.kept n).3⟩ (hold_other f n _ _)
      (by rw [hold_self]; exact (h.held n).both _) rfl
    rw [after_nil] at next
    cases hd : decode fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want ∧ (Finset.univ.filter (want ·)).card ≤ 4 with
    | none =>
      have : ∃ w, r = .Err w := by
        by_cases d : ∃ (hd' : Dig) (want : Fin ρ.K → Bool), bytes b.val = hd'.bytes ++ flagBytes want
        · obtain ⟨hd', want, d⟩ := d
          have := h2 hd' want d
          obtain rfl := handle_eq d
          rw [if_pos (.inr (not_le.1 fun a => decode_none hd want ⟨d, a⟩))] at this
          exact this.imp fun _ a => a.1
        · exact (h1 fun hd' want a => d ⟨hd', want, a⟩).imp fun _ a => a.1
      obtain ⟨w, rfl⟩ := this
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, under_pure, show f.held n (handle b) = _ from hy, Option.bind_some, hd]; rfl) next
    | some want =>
      have d := decode_some hd
      have := h2 _ want d.1
      rw [if_neg (not_or.2 ⟨not_not.2 rfl, not_lt.2 d.2⟩)] at this
      obtain ⟨out, rfl, ho⟩ := this
      exact .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, under_pure, show f.held n (handle b) = _ from hy, Option.bind_some, hd, ho]; rfl) next
end Rime.Mldsa87.MaskedForm.Tie
