import Refine.Rime.Abs
import Refine.Rime.Proof.Gated.GameKeys
/-! # Bound sessions: Offer, Commit, Sign and Respond keep the relation -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → Links φ κ} {vk : Model.Keys ρ (φ.world κ)} {s : Tie.State φ κ} {l : ℕ → Dig → Fin ρ.n → Dig} {f : Front φ κ}
  {m : Table φ κ} (τ : Key × Seed)

omit X in
theorem row_decodes {n w : ℕ} (hw : 0 < w) (u : List (Fin n)) (nd : u.Nodup) (b : Bytes) (h : b.length = w * u.length) :
    ∃ y : Fin n → B w, b = u.flatMap fun j => (y j).bytes := by
  have hc : (chunks w b).length = u.length := by rw [chunks_length, h, Nat.mul_div_cancel_left _ hw]
  refine ⟨fun j => (chunks w b).getD (u.idxOf j) 0, ?_⟩
  rw [← List.flatMap_map (f := fun j => (chunks w b).getD (u.idxOf j) 0) (g := B.bytes), show u.map _ = chunks w b from
    List.ext_getElem (by simp [hc]) fun k h1 h2 => by
      simp [nd.idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2], flatMap_chunks (n := u.length) _ h]
omit X in
theorem beside_length {i : Fin ρ.n} {S : SignerSet (G φ κ)} (hi : i ∈ S.1) : (beside i S).length + 1 = ρ.t := by
  rw [beside, listOf_length, Finset.card_erase_add_one hi]; exact S.2
section
variable {α : Type} {g : Group (G φ κ)} {a : Held (G φ κ)} {st : Store φ κ} {hd : Dig} {R : Links φ κ}
omit X in
theorem refuses {z b} {r : Res α} {P} (h : OnSign O g a st hd z b r P) (hi : a.i ∈ z.S.1) (no : ∀ sd tags, b ≠ signRequest a.i hd z.S sd tags) :
    ∃ e, r = .Err e := by
  by_cases c : b.length ≠ 32 + 80 * ρ.t
  · exact (h.1 c).imp fun _ e => e.1
  have := beside_length hi
  obtain ⟨sd, e⟩ := sign_decodes (b := b.take (64 + 48 * ρ.t)) (by rw [List.length_take]; omega) z.S
  obtain ⟨tags, e'⟩ := row_decodes (w := 32) (by decide) (beside a.i z.S) (listOf_nodup _) (b.drop (64 + 48 * ρ.t)) (by rw [List.length_drop]; omega)
  have eb : b = signRequest a.i (fix 64 (b.take (64 + 48 * ρ.t))) z.S sd tags := by rw [signRequest, ← e, ← e', List.take_append_drop]
  have := h.2 _ sd tags eb
  split at this
  · exact this.imp fun _ e => e.1
  · rename_i c; rw [not_not.1 c] at eb; exact absurd eb (no sd tags)
theorem signing_spec [Gates] {x c z} (S : Signs O R x g a st) (hi : a.i ∈ z.2.S.1) (hz : R.opened g a c hd z) (hs : st.revealed hd = some z)
    (b : Slice U8) : ∃ o, signing x c b = ok o ∧ ((∀ sd tags, bytes b.val ≠ signRequest a.i hd z.2.S sd tags) → o = none) ∧
      ∀ sd tags, bytes b.val = signRequest a.i hd z.2.S sd tags →
        Shows R.toLinks g a hd [] (fun _ => true) o (step O g a () (.sign hd sd tags) st).1 := by
  unfold signing
  cases e : Form.mode
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.sign c hd z b hz hs)
    rw [if_neg (by simp [e])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun sd tags hw => ?_⟩
    · obtain ⟨_, rfl⟩ := refuses h hi no; rfl
    · have := h.2 _ _ _ hw
      rw [if_neg (not_not.2 rfl)] at this
      cases ho : (step O g a () (.sign hd sd tags) st).1 <;> rw [ho] at this <;> obtain ⟨y, rfl, hy⟩ := this
      · rfl
      · exact ⟨y, none, rfl, by simp only [shown, e, hy, List.nil_append], by simp [Slot, e]⟩
  · obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.flag c hd z b hz hs)
    rw [if_neg (by simp [e])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun sd tags hw => ?_⟩
    · obtain ⟨_, rfl⟩ := refuses h hi no; rfl
    · have := h.2 _ _ _ hw
      rw [if_neg (not_not.2 rfl)] at this
      cases ho : (step O g a () (.sign hd sd tags) st).1 <;> rw [ho] at this <;> obtain ⟨y, rfl, hy⟩ := this
      · rfl
      · exact ⟨y.2, some y.1, rfl, by simp only [shown, e, hy.1, List.nil_append], by simp [Slot, e, hy.2]⟩
  · exact absurd e Gates.mode
omit X in
theorem answered_shown [Gates] (c : Masked.Session ρ (φ.world κ)) (sd) (y : Fin ρ.K → Option (Vec 5 Fq)) :
    answered O g c sd (shown (fun _ => true) y) = answered O g c sd (answerBytes y) := by
  unfold shown
  cases e : Form.mode
  · rfl
  · have := flag_bit (fun k => (y k).isSome) []
    simp only [List.append_nil] at this
    simp only [answered, answerBytes, flag_bit, this]
  · exact absurd e Gates.mode
end
theorem commit_idle {n b s'} (e : Tie.serve O τ.1 τ.2 (.commit n b) s = ok (none, s')) : serve O τ.1 τ.2 (.commit n b) (s, l) = ok (none, s', l) := by
  simp only [serve, e, bind_tc_ok]
variable (M : Meets O D L) (h : Sim O L vk s l f m)
include M h

theorem keeps_offer (n) : Keeps O L vk τ (.offer n) s l f m := by
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · exact .pass τ (r := none) (by simp only [Tie.serve, e1, Option.elim_none]) (by simp only [front, under_map, at_request_none O τ m n _ e2]; rfl) h
  obtain ⟨⟨o, out⟩, e, hd, h1, h2, h3⟩ := WP.spec_imp_exists ((S (m.kept n)).offer (arr 48#usize τ.2))
  rw [seed_arr, step_offer] at h1; cases h1
  have ho : fixed 64 out.val = hs O (.handle τ.2) := by rw [fixed, h2]; exact fix_ofFn _
  refine .pass τ (r := some (hs O (.handle τ.2)).bytes) (by simp only [Tie.serve, e1, Option.elim_some, e, bind_tc_ok]; rw [← h2, ← ho]; rfl)
    (by simp only [front, under_map, at_request O τ m n _ g a e2]; rw [step_offer]; rfl)
    (h.step n g.gid a.i [.offer] (k := { s.kept n with offered := update (s.kept n).offered (hs O (.handle τ.2)) o })
      (st := { m.kept n with offered := update (m.kept n).offered (hs O (.handle τ.2)) true })
      (f' := f.mark n 0 (hs O (.handle τ.2)) false) rfl rfl rfl (mark_other f n 0 _ false) ?_)
  have k := h.kept n
  rw [mark_self]
  exact ⟨by rw [update_self, flagged_update]; exact k.1.put _ (at_of hp e2 h3), by rw [update_of_ne (by decide)]; exact k.2,
    by rw [update_of_ne (by decide)]; exact k.3⟩

theorem keeps_commit (n b) : Keeps O L vk τ (.commit n b) s l f m := by
  have k := h.kept n
  have idle (c : (s.kept n).offered (handle b) = none) (e : Tie.serve O τ.1 τ.2 (.commit n b) s = ok (none, s)) :
      Keeps O L vk τ (.commit n b) s l f m := by
    unfold Keeps; simp only [front]; split
    · rename_i w d a
      obtain ⟨i, a1, a2⟩ := Option.bind_eq_some_iff.1 a
      have : answerAt O τ (.request n (.commit (handle b) w.1 w.2.1 w.2.2)) m = (none, m) := by
        obtain ⟨-, e2, -⟩ | ⟨x, g, a, p, -, e2, e3, -⟩ := h.process M n
        · exact at_request_none O τ m n _ e2
        rw [a1] at e3; cases e3
        have := k.1 (handle b); rw [c, d] at this
        have no : ¬ (m.kept n).offered (handle b) = true := fun a => by simp [Slot, flagged, a] at this
        rw [at_request O τ m n _ g a e2, step_commit _ _ _ _ _ _ _ _ _ ⟨(decode_some a2).2.1, (decode_some a2).2.2.1⟩, if_neg no]
        simp only [after_nil]
      rw [under_map, this]; exact ⟨s, l, commit_idle τ e, h⟩
    · exact ⟨s, l, commit_idle τ e, h.mark n 0 _ (fun _ => c) nofun nofun⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).1 (by simp only [Tie.serve, e1, Option.elim_none])
  cases c : (s.kept n).offered (handle b) with
  | none => exact idle c (by simp only [Tie.serve, e1, Option.elim_some, c, Option.elim_none])
  | some o =>
    have := k.1 (handle b); rw [c] at this
    obtain ⟨d, u, hu, ho⟩ := this
    have live : (m.kept n).offered (handle b) = true := by by_contra a; simp [flagged, a] at hu
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).commit o _ b (arr 48#usize τ.2) (ho.get hp e2) live)
    cases hd : decode (ReadsCommit (φ := φ) (κ := κ) a.i (handle b) (bytes b.val)) with
    | none =>
      obtain ⟨w, rfl, nw⟩ : ∃ w, r = .Err w ∧ why w ≠ .nobody := by
        by_cases q : ∃ hd' salt, ∃ (T : SignerSet (G φ κ)), ∃ hds, bytes b.val = commitRequest hd' salt T hds
        · obtain ⟨hd', salt, T, hds, q⟩ := q
          have := h2 _ _ _ _ q
          obtain rfl : handle b = hd' := handle_eq (by rw [q, commitRequest, List.append_assoc, List.append_assoc])
          rw [if_pos (by by_contra z; simp only [not_or, not_not] at z; exact commit_none hd salt T hds z.2.1 z.2.2 q)] at this
          exact this.imp fun _ z => ⟨z.1, by rw [z.2]; nofun⟩
        · exact (h1 fun hd' salt T hds z => q ⟨hd', salt, T, hds, z⟩).imp fun _ z => ⟨z.1, by rw [z.2]; split <;> nofun⟩
      refine .of τ (r := none) (s' := s.note n { s.kept n with offered := update (s.kept n).offered (handle b) none } g.gid a.i [])
        (f' := f.mark n 0 (handle b) true) (m' := m)
        (commit_idle τ (by simp only [Tie.serve, e1, Option.elim_some, c, e, bind_tc_ok, if_neg nw]))
        (by simp only [front, d, e3, Option.bind_some, hd, under_pure]) ?_
      have := h.step n g.gid a.i [] (k := { s.kept n with offered := update (s.kept n).offered (handle b) none }) (st := m.kept n)
        (f' := f.mark n 0 (handle b) true) rfl rfl rfl (mark_other f n 0 _ true) (by
          rw [mark_self]; exact ⟨by rw [update_self]; exact k.1.drop _, by rw [update_of_ne (by decide)]; exact k.2,
            by rw [update_of_ne (by decide)]; exact k.3⟩)
      rwa [after_nil] at this
    | some w =>
      obtain ⟨q, q1, q2, -⟩ := decode_some hd
      have h3 := h2 _ _ _ _ q
      have st := step_commit O g a (m.kept n) τ.2 (handle b) w.1 w.2.1 w.2.2 ⟨q1, q2⟩
      rw [if_neg (by simp [q1, q2]), seed_arr, st, if_pos live] at h3
      rw [if_pos live] at st
      generalize valuesOf O g a τ.2 (handle b) w.1 w.2.1 w.2.2 = v at h3 st
      by_cases good : ∀ j, (v.nonce j).isSome
      · rw [if_pos good] at h3 st
        obtain ⟨⟨cc, o', out⟩, rfl, h4, h5, v', hv, h6⟩ := h3
        dsimp only at h4 h5 hv h6
        rw [update_self] at hv; cases hv
        have ho : fixed 64 (out.val.drop (out.length - 64)) = hs O (.handle τ.2) := by
          have := congrArg List.length h4
          rw [fixed, bytes_drop, h4, commitBytes, List.drop_append_of_le_length (by simp [B.bytes, commitBytes] at this ⊢; omega),
            List.drop_of_length_le (by simp [B.bytes, commitBytes] at this ⊢; omega)]
          exact fix_ofFn _
        refine .of τ (r := some (bytes out.val)) (by simp only [serve, Tie.serve, e1, Option.elim_some, c, e, bind_tc_ok, ho, Option.bind_some, hd])
          (by simp only [front, d, e3, Option.bind_some, hd, under_map, at_request O τ m n _ g a e2, h4]; rw [st]; rfl)
          (h.move n g.gid a.i [.offer, .commit] (k := ⟨update (update (s.kept n).offered (handle b) none) (hs O (.handle τ.2)) o',
            update (s.kept n).committed (handle b) cc, (s.kept n).revealed, (s.kept n).flagged⟩)
            (l' := update l n (update (l n) (handle b) w.2.2)) (st := ⟨update (update (m.kept n).offered (handle b) false)
            (hs O (.handle τ.2)) true, update (m.kept n).committed (handle b) (some (v, w.2.1, w.2.2)), (m.kept n).revealed⟩)
            (f' := (f.mark n 0 (hs O (.handle τ.2)) false).mark n 1 (handle b) false) rfl rfl rfl
            (fun n' e => ⟨by rw [(mark_other _ n 1 _ false n' e).1, (mark_other f n 0 _ false n' e).1], rfl⟩) ?_ (fun _ _ => rfl) (h.held n)
            fun _ e => update_of_ne e ..)
        rw [mark_self, mark_self, update_self]
        refine ⟨?_, ?_, ?_⟩
        · rw [update_of_ne (by decide), update_self, flagged_update, flagged_update]; exact (k.1.both _).put _ (at_of hp e2 h5)
        · rw [update_self, update_of_ne (by decide)]
          intro j; by_cases ej : j = handle b
          · subst ej; simp only [update_self]; exact ⟨rfl, _, rfl, rfl, at_of hp e2 h6⟩
          · simp only [update_of_ne ej]; exact k.2 j
        · rw [update_of_ne (by decide), update_of_ne (by decide)]; exact k.3
      · rw [if_neg good] at h3 st
        obtain ⟨z, rfl, hw⟩ := h3
        exact .of τ (r := none) (commit_idle τ (by simp only [Tie.serve, e1, Option.elim_some, c, e, bind_tc_ok, if_pos hw]))
          (by simp only [front, d, e3, Option.bind_some, hd, under_map, at_request O τ m n _ g a e2]; rw [st]; rfl)
          (h.step n g.gid a.i [.commit] (k := { s.kept n with offered := update (s.kept n).offered (handle b) none })
            (st := { m.kept n with offered := update (m.kept n).offered (handle b) false }) (f' := f) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
            ⟨by rw [flagged_update]; exact k.1.both _, k.2, k.3⟩)

theorem keeps_sign [Gates] (n b) : Keeps O L vk τ (.sign n b) s l f m := by
  have k := h.kept n
  have idle (c : (s.kept n).revealed (handle b) = none) (e : serve O τ.1 τ.2 (.sign n b) (s, l) = ok (none, s, l)) :
      Keeps O L vk τ (.sign n b) s l f m := by
    unfold Keeps; simp only [front]; split
    · rename_i w d _
      have : answerAt O τ (.request n (.sign (handle b) w.1 w.2)) m = (none, m) := by
        cases e2 : m.processes[n]? with
        | none => exact at_request_none O τ m n _ e2
        | some y =>
          have := k.3 (handle b); rw [c, d] at this
          rw [at_request O τ m n _ y.1 (loose y.2) e2, step_sign, this.resolve_right nofun]; simp only [Option.elim_none, after_nil]
      rw [under_map, this]; exact ⟨s, l, e, h⟩
    · exact ⟨s, l, e, h.mark n 2 _ nofun nofun fun _ => c⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.2 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).revealed (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some z =>
    have := k.3 (handle b); rw [c] at this
    obtain ⟨d, ⟨v, cs⟩, hu, ez, sg, hz⟩ := this
    obtain ⟨z, _⟩ := z
    obtain rfl : bare cs = _ := ez
    obtain ⟨o, e, h1, h2⟩ := signing_spec (S (m.kept n)) (hz.get hp e2).1 (hz.get hp e2).2 hu b
    cases hd : decode (ReadsSign a.i (handle b) (bare cs).S (bytes b.val)) with
    | none =>
      obtain rfl := h1 (sign_none hd)
      refine .of τ (r := none) (s' := s.note n { s.kept n with revealed := update (s.kept n).revealed (handle b) none } g.gid a.i [])
        (l' := l) (f' := f.mark n 2 (handle b) true) (m' := m) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, d, e3, sg, Option.bind_some, hd, under_pure]) ?_
      have := h.step n g.gid a.i [] (k := { s.kept n with revealed := update (s.kept n).revealed (handle b) none }) (st := m.kept n)
        (f' := f.mark n 2 (handle b) true) rfl rfl rfl (mark_other f n 2 _ true) (by
          rw [mark_self]; exact ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_of_ne (by decide)]; exact k.2,
            by rw [update_self]; exact k.3.drop _⟩)
      rwa [after_nil] at this
    | some w =>
      have h3 := h2 w.1 w.2 (decode_some hd).1
      have st := step_sign O g a τ.2 (m.kept n) (handle b) w.1 w.2
      rw [show (m.kept n).revealed (handle b) = _ from hu, Option.elim_some] at st
      generalize (step O g a () (.sign (handle b) w.1 w.2) (m.kept n)).1 = y at h3 st
      cases y with
      | none =>
        obtain rfl : o = none := h3
        exact .of τ (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok]; rfl)
          (by simp only [front, d, e3, sg, Option.bind_some, hd, under_map, at_request O τ m n _ g a e2]; rw [st]; rfl)
          (h.step n g.gid a.i [] (k := { s.kept n with revealed := update (s.kept n).revealed (handle b) none }) (f' := f)
            (st := { m.kept n with revealed := update (m.kept n).revealed (handle b) none }) rfl rfl rfl
            (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2, k.3.both _⟩)
      | some y =>
        obtain ⟨out, next, rfl, h4, h5⟩ := h3
        rw [List.nil_append] at h4
        exact .of τ (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rw [h4, answered_shown]; rfl)
          (by simp only [front, d, e3, sg, Option.bind_some, hd, under_map, at_request O τ m n _ g a e2]; rw [st]; rfl)
          (h.move n g.gid a.i [.answer cs.ssid (answered O g (bare cs) w.1 (answerBytes y))] (l' := l) (k := { s.kept n with
              revealed := update (s.kept n).revealed (handle b) none, flagged := update (s.kept n).flagged (handle b) next })
            (st := { m.kept n with revealed := update (m.kept n).revealed (handle b) none })
            (f' := f.hold n (handle b) y) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2, k.3.both _⟩ (hold_other f n _ _)
            (by rw [hold_self]; exact (h.held n).swap _ (h5.mono fun _ _ a => at_of hp e2 a)) fun _ _ => rfl)

theorem keeps_respond (n b) : Keeps O L vk τ (.respond n b) s l f m := by
  have k := h.held n (handle b)
  have none' : (none : Option (Fin ρ.K → Option (Vec 5 Fq))).filter (fun _ => decide (Form.mode = .flags)) = none := rfl
  have idle (c : (s.kept n).flagged (handle b) = none) (e : Tie.serve O τ.1 τ.2 (.respond n b) s = ok (none, s)) :
      Keeps O L vk τ (.respond n b) s l f m := by
    rw [c] at k
    have k : f.held n (handle b) = none := k.resolve_right nofun
    refine .pass τ e (f' := f) (m' := m) ?_ h
    simp only [front, under_pure, k, Option.bind_none, Front.hold, none']
    rw [← k, update_eq_self, update_eq_self]
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · refine idle ?_ (by simp only [Tie.serve, e1, Option.elim_none])
    cases c : (s.kept n).flagged (handle b) with
    | none => rfl
    | some z => rw [c] at k; obtain ⟨-, _, -, _, -, _, a, -⟩ := k; rw [e2] at a; cases a
  cases c : (s.kept n).flagged (handle b) with
  | none => exact idle c (by simp only [Tie.serve, e1, Option.elim_some, c, Option.elim_none])
  | some z =>
    rw [c] at k
    obtain ⟨-, y, hy, hz⟩ := k
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).respond z _ y b (hz.get hp e2))
    have next := h.move n g.gid a.i [] (l' := l) (k := { s.kept n with flagged := update (s.kept n).flagged (handle b) none }) (st := m.kept n)
      (f' := f.hold n (handle b) none) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨(h.kept n).1, (h.kept n).2, (h.kept n).3⟩ (hold_other f n _ _)
      (by rw [hold_self]; exact (h.held n).both _) fun _ _ => rfl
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
      exact .pass τ (r := none) (by simp only [Tie.serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, under_pure, show f.held n (handle b) = _ from hy, Option.bind_some, hd]; rfl) next
    | some want =>
      have d := decode_some hd
      have := h2 _ want d.1
      rw [if_neg (not_or.2 ⟨not_not.2 rfl, not_lt.2 d.2⟩)] at this
      obtain ⟨out, rfl, ho⟩ := this
      exact .pass τ (r := some (bytes out.val)) (by simp only [Tie.serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, under_pure, show f.held n (handle b) = _ from hy, Option.bind_some, hd, ho]; rfl) next
end Rime.Tie.Gated.Play
