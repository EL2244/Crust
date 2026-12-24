import Refine.Rime.Proof.GameSession
import Refine.Rime.Proof.Served
/-! # Reveal, alone and with Sign, keeps the relation -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Masked
open Common hiding fixed
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → Links φ κ} {Z : Finset (Fin ρ.n)} {vk : Model.Keys ρ (φ.world κ)} {s : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world κ)}
  (τ : Key × Seed)

omit X in
theorem reveal_handle {i : Fin ρ.n} {b : Slice U8} {l : ℕ} {hd S cms sum ctx msg}
    (h : IsReveal (φ := φ) (κ := κ) i ((bytes b.val).take l) (.reveal hd S cms sum ctx msg)) : handle b = hd := by
  have e := h.2.2
  rw [revealBytes] at e; simp only [List.append_assoc] at e
  exact handle_eq (rest := _ ++ (bytes b.val).drop l) (by rw [← List.append_assoc, ← e, List.take_append_drop])
omit X in
theorem decode_reveal {i : Fin ρ.n} {b : Bytes} {y} (h : decode (ReadsReveal (φ := φ) (κ := κ) i b) = some y) :
    ∃ hd S cms sum ctx msg, y = .reveal hd S cms sum ctx msg ∧ IsReveal (φ := φ) (κ := κ) i b (.reveal hd S cms sum ctx msg) := by
  have := (decode_some h).1
  cases y <;> first | exact this.elim | exact ⟨_, _, _, _, _, _, rfl, this⟩
omit X in
/-- The code drops its state after Commit, and the front marks the handle. -/
theorem Sim.dropped (h : Sim O L Z vk s f m) (n gid i hd) :
    Sim O L Z vk (s.note n { s.kept n with committed := update (s.kept n).committed hd none } gid i []) (f.mark n 1 hd true) m := by
  have k := h.kept n
  have := h.step n gid i [] (k := { s.kept n with committed := update (s.kept n).committed hd none }) (st := m.kept n)
    (f' := f.mark n 1 hd true) rfl rfl rfl (mark_other f n 1 _ true) (by
      rw [mark_self]; exact ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_self]; exact k.2.drop _,
        by rw [update_of_ne (by decide)]; exact k.3⟩)
  rwa [after_nil] at this
omit X in
/-- Where neither side keeps a state after Commit, the model ignores a Reveal request. -/
theorem Sim.ignored (h : Sim O L Z vk s f m) {n i b hd S cms sum ctx msg} (e : f.processes[n]? = some i)
    (y : IsReveal (φ := φ) (κ := κ) i b (.reveal hd S cms sum ctx msg)) (c : (s.kept n).committed hd = none)
    (d : f.dropped n 1 hd = false) : answerAt O τ (.request n (.reveal hd S cms sum ctx msg)) m = (none, m) := by
  obtain ⟨-, e2, -⟩ | ⟨x, z, j, -, e2, e3, -, -, c3, -⟩ := h.processes.cases n
  · exact at_request_none O τ m n _ e2
  · rw [e] at e3; cases e3; subst c3
    have := (h.kept n).2 hd; rw [c, d] at this
    rw [at_request O τ m n _ z.1 z.2 e2, step_reveal _ _ _ _ _ _ _ _ _ _ _ y.1 y.2.1, this.resolve_right nofun]
    simp only [Option.elim_none, after_nil]
theorem pairing_spec (hρ : ρ ∈ served) {R : Links φ κ} {x g a st q v hd T cms sum ctx msg} (S : Signs O R x g a st)
    (hq : R.pending g a q v (.reveal hd T cms sum ctx msg)) (hv : st.committed hd = some v) (u c e other) (t2 : ρ.t = 2)
    (lo : other.length = 48) : ∃ o, pairing x q (arr 64#usize g.gid) u c e other = ok o ∧ (¬ Approves u c e T ctx msg → o = none) ∧
      (Approves u c e T ctx msg → Shows R g a hd v.sd.bytes (fun _ => true) o (step O g a () (.sign hd fun j =>
        if j = a.i then v.sd else fixed 48 other.val) (step O g a () (.reveal hd T cms sum ctx msg) st).2.1).1) := by
  unfold pairing
  split
  · rename_i em
    obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.flagPair q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e other hq hv)
    rw [(propext (and_iff_right (Tie.dig_arr g.gid))), OnPair, if_neg (by simp [t2, lo])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun ap => ?_⟩
    · rw [if_pos (.inl no)] at h; obtain ⟨_, rfl, -⟩ := h; rfl
    · rw [if_neg (by simp [ap, em])] at h
      obtain ⟨_, -, h⟩ := h
      revert h; generalize (step O g a () (.sign hd _) _).1 = w; intro h
      cases w <;> obtain ⟨y, rfl, hy⟩ := h
      · rfl
      · exact ⟨y.2, some y.1, rfl, by simp only [shown, em, hy.1], by simp [Slot, em, hy.2]⟩
  · rename_i em
    have ep : Form.mode = .plain := by
      obtain ⟨a, -⟩ | ⟨-, -, a⟩ := served_cases hρ
      · exact absurd a em
      · cases e : Form.mode
        exacts [rfl, absurd e em, absurd (a e) (by omega)]
    obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.signPair q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e other hq hv)
    rw [(propext (and_iff_right (Tie.dig_arr g.gid))), OnPair, if_neg (by simp [t2, lo])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun ap => ?_⟩
    · rw [if_pos (.inl no)] at h; obtain ⟨_, rfl, -⟩ := h; rfl
    · rw [if_neg (by simp [ap, ep])] at h
      obtain ⟨_, -, h⟩ := h
      revert h; generalize (step O g a () (.sign hd _) _).1 = w; intro h
      cases w <;> obtain ⟨y, rfl, hy⟩ := h
      · rfl
      · exact ⟨y, none, rfl, by simp only [shown, ep, hy], by simp [Slot, ep]⟩
variable (M : Meets O D L) (h : Sim O L Z vk s f m)
include M h

theorem keeps_reveal (n b u c e) : Keeps O L Z vk τ (.reveal n b u c e) s f m := by
  have k := h.kept n
  have tk : (bytes b.val).take b.length = bytes b.val := List.take_of_length_le (by simp)
  have idle (c0 : (s.kept n).committed (handle b) = none) (e0 : serve O τ.1 τ.2 (.reveal n b u c e) s = ok (none, s)) :
      Keeps O L Z vk τ (.reveal n b u c e) s f m := by
    have mk := h.mark n 1 (handle b) nofun (fun _ => c0) nofun
    unfold Keeps; simp only [front]; split
    · rename_i hd S cms sum ctx msg a
      obtain ⟨i, a1, a2⟩ := Option.bind_eq_some_iff.1 a
      have y := (decode_some a2).1
      split
      · rename_i t
        rw [under_map, h.ignored τ a1 y (by rw [← show handle b = hd from reveal_handle (l := b.length) (by rw [tk]; exact y)]; exact c0) t.2]; exact ⟨s, e0, h⟩
      · exact ⟨s, e0, mk⟩
    · exact ⟨s, e0, mk⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).committed (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some w =>
    have := k.2 (handle b); rw [c0] at this
    obtain ⟨d, v, hv, hw⟩ := this
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).read w _ v b (hw.get hp e2))
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val)) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (reveal_none hd)
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
        (by simp only [front, e3, Option.bind_some, hd, under_pure]) (h.dropped n g.gid a.i (handle b))
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle (l := b.length) (by rw [tk]; exact y)
      have h3 := h2 _ _ _ _ _ _ y
      rw [if_neg (not_not.2 rfl)] at h3
      have st := step_reveal O g a τ.2 (m.kept n) (handle b) T cms sum ctx msg y.1 y.2.1
      rw [show (m.kept n).committed (handle b) = _ from hv, Option.elim_some] at st
      by_cases ap : Approves u c e T ctx msg
      swap
      · refine .of τ (r := none) ?_ (by simp only [front, e3, Option.bind_some, hd, ap, false_and, if_false, under_pure])
          (h.dropped n g.gid a.i (handle b))
        split at h3
        · obtain ⟨_, rfl, -⟩ := h3; simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]
        · obtain ⟨q, rfl, hq⟩ := h3
          obtain ⟨r', er', h4⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq hv)
          replace h4 := Tie.own_key (Tie.dig_arr _) h4
          rw [if_pos ap] at h4; obtain ⟨_, rfl, -⟩ := h4
          simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er']
      by_cases own : cms a.i = v.commit
      · rw [if_neg (not_not.2 own)] at h3; rw [if_pos own] at st
        obtain ⟨q, rfl, hq⟩ := h3
        obtain ⟨r', er', h4⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq hv)
        replace h4 := Tie.own_key (Tie.dig_arr _) h4
        rw [if_neg (not_not.2 ap), step_reveal _ _ _ _ _ _ _ _ _ _ _ y.1 y.2.1, show (m.kept n).committed (handle b) = _ from hv,
          Option.elim_some, if_pos own] at h4
        obtain ⟨sd, a1, z, a2, ⟨next, out⟩, rfl, a3, a4⟩ := h4
        cases a1; dsimp only at a2 a3 a4; rw [update_self] at a2; cases a2
        refine .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', ap.2.1, ap.2.2])
          (by simp only [front, e3, Option.bind_some, hd, ap, d, and_self, if_true, under_map, at_request O τ m n _ g a e2, a3]; rw [st]; rfl)
          (h.step n g.gid a.i [.bind T (named O g T cms sum ctx msg).ssid (format ctx msg)]
            (k := ⟨(s.kept n).offered, update (s.kept n).committed (handle b) none,
              update (s.kept n).revealed (handle b) (some (next, named O g T cms sum ctx msg)), (s.kept n).flagged⟩)
            (st := ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none,
              update (m.kept n).revealed (handle b) (some (v, named O g T cms sum ctx msg))⟩)
            (f' := { f.mark n 2 (handle b) false with signers := update f.signers n (update (f.signers n) (handle b) T) })
            rfl rfl rfl (fun n' e => ⟨(mark_other f n 2 _ false n' e).1, update_of_ne e ..⟩) ?_)
        show KeptIs L m n _ _ ((f.mark n 2 (handle b) false).dropped n) (update f.signers n _ n)
        rw [mark_self, update_self]
        refine ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_of_ne (by decide)]; exact k.2.both _, ?_⟩
        rw [update_self]
        intro j; by_cases ej : j = handle b
        · subst ej; simp only [update_self]; exact ⟨rfl, _, rfl, rfl, rfl, at_of hp e2 a4⟩
        · simp only [update_of_ne ej]; exact k.3 j
      · rw [if_pos own] at h3; rw [if_neg own] at st
        obtain ⟨_, rfl, -⟩ := h3
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
          (by simp only [front, e3, Option.bind_some, hd, ap, d, and_self, if_true, under_map, at_request O τ m n _ g a e2]; rw [st]; rfl)
          (h.step n g.gid a.i [] (k := { s.kept n with committed := update (s.kept n).committed (handle b) none })
            (st := { m.kept n with committed := update (m.kept n).committed (handle b) none }) (f' := f) rfl rfl rfl
            (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2.both _, k.3⟩)

theorem keeps_pair (hρ : ρ ∈ served) (n b u c e) : Keeps O L Z vk τ (.pair n b u c e) s f m := by
  have k := h.kept n
  have idle (c0 : (s.kept n).committed (handle b) = none) (e0 : serve O τ.1 τ.2 (.pair n b u c e) s = ok (none, s)) :
      Keeps O L Z vk τ (.pair n b u c e) s f m := by
    have mk := h.mark n 1 (handle b) nofun (fun _ => c0) nofun
    unfold Keeps; simp only [front]; split
    · rename_i i hd S cms sum ctx msg a
      obtain ⟨i', a1, a2⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨_, a3, a4⟩ := Option.map_eq_some_iff.1 a2
      cases a4
      have y := (decode_some a3).1
      split
      · rename_i t
        rw [under_bind, h.ignored τ a1 y (by rw [← reveal_handle y]; exact c0) t.2.1]; exact ⟨s, e0, h⟩
      · exact ⟨s, e0, mk⟩
    · exact ⟨s, e0, mk⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).committed (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some w =>
    have := k.2 (handle b); rw [c0] at this
    obtain ⟨d, v, hv, hw⟩ := this
    obtain ⟨r, er, h0⟩ := WP.spec_imp_exists ((S (m.kept n)).readPair w _ v b (hw.get hp e2))
    by_cases two : ρ.t ≠ 2 ∨ b.length < 48
    · rw [if_pos two] at h0; obtain ⟨_, rfl, -⟩ := h0
      refine .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]) ?_ (h.dropped n g.gid a.i (handle b))
      simp only [front]; split
      · rw [if_neg fun t => by omega]; rfl
      · rfl
    rw [if_neg two] at h0; obtain ⟨h1, h2⟩ := h0
    have t2 : ρ.t = 2 := by omega
    have l48 : 48 ≤ b.length := by omega
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i ((bytes b.val).take (b.length - 48))) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (reveal_none hd)
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
        (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_none, under_pure]) (h.dropped n g.gid a.i (handle b))
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle y
      have h3 := h2 _ _ _ _ _ _ y
      rw [if_neg (not_not.2 rfl)] at h3
      have st {δ : Type} (t : δ) := step_reveal O g a t (m.kept n) (handle b) T cms sum ctx msg y.1 y.2.1
      simp only [show (m.kept n).committed (handle b) = _ from hv, Option.elim_some] at st
      by_cases own : cms a.i = v.commit
      swap
      · rw [if_pos own] at h3; simp only [if_neg own] at st
        obtain ⟨_, rfl, -⟩ := h3
        by_cases ap : Approves u c e T ctx msg
        · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
            (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, d, t2, l48, and_self, if_true,
              under_bind, at_request O τ m n _ g a e2]; rw [st]; rfl)
            (h.step n g.gid a.i [] (k := { s.kept n with committed := update (s.kept n).committed (handle b) none })
              (st := { m.kept n with committed := update (m.kept n).committed (handle b) none }) (f' := f) rfl rfl rfl
              (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2.both _, k.3⟩)
        · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
            (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, false_and, if_false, under_pure])
            (h.dropped n g.gid a.i (handle b))
      rw [if_neg (not_not.2 own)] at h3; simp only [if_pos own] at st
      obtain ⟨⟨q, other⟩, rfl, hq, ho⟩ := h3
      dsimp only at hq ho
      have dv : other.deref.val = other.val := by simp [alloc.vec.Vec.deref]
      have lo : other.deref.length = 48 := by
        have := congrArg List.length ho; simp only [Rust.bytes_length, List.length_drop] at this
        show other.deref.val.length = 48; rw [dv, this]; have : b.val.length = b.length := rfl; omega
      obtain ⟨o, er', h4, h5⟩ := pairing_spec hρ (S (m.kept n)) hq hv u c e other.deref t2 lo
      by_cases ap : Approves u c e T ctx msg
      swap
      · obtain rfl := h4 ap
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', if_neg ap])
          (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, false_and, if_false, under_pure])
          (h.dropped n g.gid a.i (handle b))
      replace h5 := h5 ap
      have fo : fixed 48 other.deref.val = fixed 48 (b.val.drop (b.length - 48)) := by rw [dv, fixed, fixed, ho, bytes_drop]
      rw [st, fo, step_sign] at h5; simp only [update_self, Option.elim_some] at h5
      generalize hsd : (fun j : Fin ρ.n => if j = a.i then v.sd else fixed 48 (b.val.drop (b.length - 48))) = sd at h5
      have h6 := h.step n g.gid a.i [.bind T (named O g T cms sum ctx msg).ssid (format ctx msg)]
        (k := ⟨(s.kept n).offered, update (s.kept n).committed (handle b) none, update (s.kept n).revealed (handle b) none, (s.kept n).flagged⟩)
        (st := ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩)
        (f' := f) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2.both _, k.3.both _⟩
      have e' : under O τ (front vk (.inr (.pair n b u c e)) f) m = (((signAt O g a (named O g T cms sum ctx msg) v sd).map
          fun z => v.sd.bytes ++ shown (fun _ => true) z, (signAt O g a (named O g T cms sum ctx msg) v sd).elim f fun z => f.hold n (handle b) z),
            after (after m n g.gid a.i ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none,
            update (m.kept n).revealed (handle b) none⟩ [.bind T (named O g T cms sum ctx msg).ssid (format ctx msg)]) n g.gid a.i
            ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩
            ((signAt O g a (named O g T cms sum ctx msg) v sd).elim [] fun z => [.answer (named O g T cms sum ctx msg).ssid
              (answered O g (named O g T cms sum ctx msg) sd (answerBytes z))])) := by
        simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, d, t2, l48, and_self, if_true,
          under_bind, at_request O τ m n _ g a e2]
        rw [st]; simp only [Option.elim_some, under_map]
        erw [hsd]
        rw [at_request O τ (after m n g.gid a.i _ _) n _ g a e2, step_sign]
        simp only [after, update_self, update_idem, Option.elim_some]
      cases hz : signAt O g a (named O g T cms sum ctx msg) v sd with
      | none =>
        rw [hz] at h5 e'; obtain rfl : o = none := h5
        refine .of τ (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', if_pos ap, ap.2.1, ap.2.2]; rfl) e' ?_
        simpa only [after, update_idem, Option.elim_none, List.map_nil, List.nil_append] using h6
      | some z =>
        rw [hz] at h5 e'; obtain ⟨out, next, rfl, h7, h8⟩ := h5
        have o1 : fixed 48 out.val = v.sd := by rw [fixed, h7, fix_append]
        have o2 : bytes (out.val.drop 48) = shown (fun _ => true) z := by rw [bytes_drop, h7, List.drop_left' (length_B _)]
        refine .of τ (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', ap.2.1, ap.2.2, o1, o2, ← dv, fo, hsd, h7]; rfl) e' ?_
        refine h6.move n g.gid a.i _ _ (f' := f.hold n (handle b) z) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ?_ (hold_other f n _ _) ?_ (answer_read ..)
        · have := h6.kept n
          simp only [after, update_self] at this
          exact ⟨this.1, this.2, this.3⟩
        · rw [hold_self]; exact (h.held n).swap _ (h8.mono fun _ _ a => at_of hp e2 a)
end Rime.Tie
