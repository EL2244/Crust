import Refine.RimeOpen.Proof.GameSession
/-! # Reveal, alone and with Sign, keeps the relation -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → KeyLinks φ κ × Links φ κ} {vk : Outer.Keys ℓ (φ.world κ)} {s : State φ κ} {f : Front φ κ} {m : Outer.State ℓ (φ.world κ)}
  (τ : Key × Seed)

omit X in
theorem approved_eq {n hd S b' u c e} (h : f.committed n hd = some S) : approved f n hd b' u c e = (decode (ReadsAsk hd S b')).bind fun y =>
    if u.val = setNo S.1 ∧ bytes c.val = y.ctx ∧ bytes e.val = y.msg then some (S, y) else none := by
  rw [approved, h, Option.bind_some]
  cases decode (ReadsAsk hd S b') <;> simp [Option.filter_some]
omit X in
theorem quiet_step (g a) (y : Asked ℓ) (hd l) : step O g a () (y.req hd) l = step O g a τ.2 (y.req hd) l :=
  value_noDraw _ _ _ _ (Hop.noDraw_via (still_step _ _ _ _ (by simp)) (still_answer _))
omit X in
/-- The code and the model drop the commitment under the handle. -/
theorem Sim.dropped (h : Sim O L vk s f m) (n gid i hd) :
    Sim O L vk (s.note n { s.kept n with committed := update (s.kept n).committed hd none } gid i []) f (after m n gid i ((m.kept n).drop hd 1) []) :=
  h.same n gid i [] ⟨(h.kept n).1, (h.kept n).2.drop _, (h.kept n).3⟩
omit X in
theorem at_sign {n g a tk cn} (e : m.processes[n]? = some (g, a)) (c : (m.kept n).revealed tk.u = some (tk, cn)) (y) :
    answerAt O τ (.request n (.sign tk.u y.1 y.2)) m = ((step O g a τ.2 (.sign tk.u y.1 y.2) (ofToken tk (some cn))).1,
      after m n g.gid a.i { m.kept n with revealed := update (m.kept n).revealed tk.u none } (given O g a.i tk.S cn y)) := by
  simp only [at_request O τ m n _ g a e, Outer.Store.take, c, Option.map_some]
  erw [sign_shape O g a τ.2 tk cn y]; rfl
variable (M : Meets O D L) (h : Sim O L vk s f m)
include M h

theorem keeps_reveal (n b u c e) : Keeps O L vk τ (.reveal n b u c e) s f m := by
  have k := h.kept n
  have all : (bytes b.val).take b.val.length = bytes b.val := List.take_of_length_le (by simp)
  have idle (c0 : (s.kept n).committed (handle b) = none) (e0 : serve O τ.1 τ.2 (.reveal n b u c e) s = ok (none, s)) :
      Keeps O L vk τ (.reveal n b u c e) s f m := by
    have c' := k.2.none c0
    cases hd : approved f n (handle b) (bytes b.val) u c e with
    | none => exact .of τ e0 (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 1 b 0 κ.h)
                (h.idle n _ _ (by simp only [Outer.Store.drop, none_eq c']))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := w.2.req (handle b)) (by simp) (by simp only [Outer.Store.take, c', none_eq c']; rfl)
      exact .of τ e0 (by simp only [front, hd, Option.elim_some, under_map, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).committed (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some w =>
    obtain ⟨w, T⟩ := w
    obtain ⟨tk, c', hu, rfl, sg, hw⟩ := k.2.some c0
    dsimp only at sg hw
    obtain ⟨mem, hw⟩ := hw.get hp e2
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists (S.read w tk b hw)
    have gone (e0 : serve O τ.1 τ.2 (.reveal n b u c e) s = ok (none, s.note n { s.kept n with committed := update (s.kept n).committed (handle b) none } g.gid a.i []))
        (ap : approved f n (handle b) (bytes b.val) u c e = none) : Keeps O L vk τ (.reveal n b u c e) s f m :=
      .of τ e0 (by simp only [front, ap, Option.elim_none]; exact under_drop O τ m f n 1 b g.gid a.i) (h.dropped n g.gid a.i _)
    cases hd : decode (ReadsAsk (handle b) tk.S (bytes b.val)) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (all ▸ ask_none (l := b.val.length) (all.symm ▸ hd))
      exact gone (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]) (by rw [approved_eq sg, hd]; rfl)
    | some y =>
      have h3 := h2 _ _ _ _ _ _ (decode_some hd).1
      rw [if_neg (not_not.2 hu.symm)] at h3
      have tke : ((m.kept n).take (y.req (handle b))).2.1 = ofToken tk none := by simp only [Outer.Store.take, c']; rfl
      have sh := reveal_shape O g a τ.2 tk y (decode_some hd).1.1
      rw [hu] at sh
      by_cases ap : u.val = setNo tk.S.1 ∧ bytes c.val = y.ctx ∧ bytes e.val = y.msg
      swap
      · refine gone ?_ (by rw [approved_eq sg, hd, Option.bind_some, if_neg ap])
        split at h3
        · obtain ⟨_, rfl, -⟩ := h3; simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]
        · obtain ⟨q, rfl, hq⟩ := h3
          obtain ⟨r', er', h4⟩ := WP.spec_imp_exists (S.reveal q tk _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq)
          replace h4 := Tie.own_key (Tie.dig_arr _) h4
          rw [if_pos ap] at h4; obtain ⟨_, rfl, -⟩ := h4
          simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er']
      have ap' : approved f n (handle b) (bytes b.val) u c e = some (tk.S, y) := by rw [approved_eq sg, hd, Option.bind_some, if_pos ap]
      have lost (st : step O g a τ.2 (y.req (handle b)) (ofToken tk none) = (none, ⟨none, none⟩, []))
          (e0 : serve O τ.1 τ.2 (.reveal n b u c e) s = ok (none, s.note n { s.kept n with committed := update (s.kept n).committed (handle b) none } g.gid a.i [])) :
          Keeps O L vk τ (.reveal n b u c e) s f m :=
        .of τ e0 (by simp only [front, ap', Option.elim_some, under_map, at_request O τ m n _ g a e2, tke, st]; rfl) (h.dropped n g.gid a.i _)
      split at h3
      · rename_i own
        obtain ⟨_, rfl, -⟩ := h3
        exact lost (sh.resolve_right fun a => own a.1) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
      obtain ⟨q, rfl, hq⟩ := h3
      obtain ⟨r', er', h4⟩ := WP.spec_imp_exists (S.reveal q tk _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq)
      replace h4 := Tie.own_key (Tie.dig_arr _) h4
      rw [if_neg (not_not.2 ap), quiet_step τ g a y] at h4
      obtain st | ⟨-, rep, st⟩ := sh <;> rw [st] at h4
      · obtain ⟨_, rfl, -⟩ := h4
        exact lost st (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er'])
      obtain ⟨⟨next, out⟩, rfl, h5, _, ⟨⟩, h6⟩ := h4
      dsimp only at h5 h6
      have := h.step n g.gid a.i [.bind tk.S (named O g tk.S y).ct (format y.ctx y.msg)] (c := f.committed n) (r := update (f.revealed n) (handle b) tk.S)
        (k := ⟨(s.kept n).offered, update (s.kept n).committed (handle b) none, update (s.kept n).revealed (handle b) (some (next, tk.S, named O g tk.S y))⟩)
        (st := ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) (some (tk, named O g tk.S y))⟩)
        ⟨k.1, k.2.drop _, k.3.put _ (fun _ _ _ e a => ⟨a.1, a.2.1, a.2.2.1, (update_of_ne e ..).trans a.2.2.2.1, a.2.2.2.2⟩)
          ⟨hu, rfl, rfl, update_self .., at_of hp e2 ⟨mem, h6⟩⟩⟩
      rw [update_eq_self] at this
      exact .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', ap.1, ap.2.1, ap.2.2, ne_eq, not_true, if_false])
        (by simp only [front, ap', Option.elim_some, under_map, at_request O τ m n _ g a e2, tke, st, h5]; rfl) this

theorem keeps_pair (n b u c e) : Keeps O L vk τ (.pair n b u c e) s f m := by
  have k := h.kept n
  have idle (c0 : (s.kept n).committed (handle b) = none) (e0 : serve O τ.1 τ.2 (.pair n b u c e) s = ok (none, s)) :
      Keeps O L vk τ (.pair n b u c e) s f m := by
    have c' := k.2.none c0
    cases hd : (f.processes[n]?).bind fun i => (i, ·) <$> (approved f n (handle b) ((bytes b.val).take (b.length - 4675)) u c e).filter
      fun _ => ℓ.t = 2 ∧ 4675 ≤ b.length with
    | none => exact .of τ e0 (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 1 b 0 κ.h)
                (h.idle n _ _ (by simp only [Outer.Store.drop, none_eq c']))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := w.2.2.req (handle b)) (by simp) (by simp only [Outer.Store.take, c', none_eq c']; rfl)
      exact .of τ e0 (by simp only [front, hd, Option.elim_some, under_bind, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).committed (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some w =>
    obtain ⟨w, T⟩ := w
    obtain ⟨tk, c', hu, rfl, sg, hw⟩ := k.2.some c0
    dsimp only at sg hw
    obtain ⟨mem, hw⟩ := hw.get hp e2
    obtain ⟨r, er, h0⟩ := WP.spec_imp_exists (S.readPair w tk b hw)
    have gone (e0 : serve O τ.1 τ.2 (.pair n b u c e) s = ok (none, s.note n { s.kept n with committed := update (s.kept n).committed (handle b) none } g.gid a.i []))
        (ap : (approved f n (handle b) ((bytes b.val).take (b.length - 4675)) u c e).filter (fun _ => ℓ.t = 2 ∧ 4675 ≤ b.length) = none) :
        Keeps O L vk τ (.pair n b u c e) s f m :=
      .of τ e0 (by simp only [front, e3, Option.bind_some, ap, Option.map_eq_map, Option.map_none, Option.elim_none]
                   exact under_drop O τ m f n 1 b g.gid a.i) (h.dropped n g.gid a.i _)
    by_cases two : ℓ.t ≠ 2 ∨ b.length < 4675
    · rw [if_pos two] at h0; obtain ⟨_, rfl, -⟩ := h0
      exact gone (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]) (Option.filter_eq_none_iff.2 fun _ _ a => by
        have := of_decide_eq_true a; omega)
    rw [if_neg two] at h0; obtain ⟨h1, h2⟩ := h0
    have t2 : ℓ.t = 2 := by omega
    have ll : 4675 ≤ b.length := by omega
    cases hd : decode (ReadsAsk (handle b) tk.S ((bytes b.val).take (b.length - 4675))) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (ask_none hd)
      exact gone (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]) (by rw [approved_eq sg, hd]; rfl)
    | some y =>
      have h3 := h2 _ _ _ _ _ _ (decode_some hd).1
      rw [if_neg (not_not.2 hu.symm)] at h3
      have tke : ((m.kept n).take (y.req (handle b))).2.1 = ofToken tk none := by simp only [Outer.Store.take, c']; rfl
      have sh := reveal_shape O g a τ.2 tk y (decode_some hd).1.1
      rw [hu] at sh
      have lost (st : step O g a τ.2 (y.req (handle b)) (ofToken tk none) = (none, ⟨none, none⟩, []) ∨
            ¬ (u.val = setNo tk.S.1 ∧ bytes c.val = y.ctx ∧ bytes e.val = y.msg))
          (e0 : serve O τ.1 τ.2 (.pair n b u c e) s = ok (none, s.note n { s.kept n with committed := update (s.kept n).committed (handle b) none } g.gid a.i [])) :
          Keeps O L vk τ (.pair n b u c e) s f m := by
        by_cases ap : u.val = setNo tk.S.1 ∧ bytes c.val = y.ctx ∧ bytes e.val = y.msg
        swap
        · exact gone e0 (by rw [approved_eq sg, hd, Option.bind_some, if_neg ap]; rfl)
        exact .of τ e0 (by
          simp only [front, e3, approved_eq sg, hd, Option.bind_some, if_pos ap, Option.filter_some, t2, ll, and_self, decide_true, if_true,
            Option.map_eq_map, Option.map_some, Option.elim_some, under_bind, at_request O τ m n _ g a e2, tke, st.resolve_right (not_not.2 ap)]
          rfl) (h.dropped n g.gid a.i _)
      split at h3
      · rename_i own
        obtain ⟨_, rfl, -⟩ := h3
        exact lost (.inl (sh.resolve_right fun a => own a.1)) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
      obtain ⟨⟨q, other⟩, rfl, hq, ho⟩ := h3
      dsimp only at hq ho
      have dv : other.deref.val = other.val := by simp [alloc.vec.Vec.deref]
      have eo : other.val = b.val.drop (b.length - 4675) := Rust.bytes_injective (by rw [ho, bytes_drop])
      have lo : other.deref.length = 4675 := by
        show other.deref.val.length = _; rw [dv, eo, List.length_drop]; have : b.val.length = b.length := rfl; omega
      obtain ⟨r1, er1, h4⟩ := WP.spec_imp_exists (S.reveal q tk _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq)
      replace h4 := Tie.own_key (Tie.dig_arr _) h4
      obtain ⟨r2, er2, h5⟩ := WP.spec_imp_exists (S.signPair q tk _ _ _ _ _ _ (arr 64#usize g.gid) u c e other.deref hq)
      rw [if_neg (not_not.2 lo)] at h5
      replace h5 := Tie.own_key (Tie.dig_arr _) h5
      by_cases ap : u.val = setNo tk.S.1 ∧ bytes c.val = y.ctx ∧ bytes e.val = y.msg
      swap
      · rw [if_pos ap] at h4 h5; obtain ⟨_, rfl, -⟩ := h4; obtain ⟨_, rfl, -⟩ := h5
        exact lost (.inr ap) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er1, er2, Bool.false_eq_true, false_and, if_false])
      rw [if_neg (not_not.2 ap), quiet_step τ g a y] at h4 h5
      obtain st | ⟨-, rep, st⟩ := sh <;> rw [st] at h4 h5
      · obtain ⟨_, rfl, -⟩ := h4; obtain ⟨_, rfl, -⟩ := h5
        exact lost (.inl st) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er1, er2, Bool.false_eq_true, false_and, if_false])
      obtain ⟨⟨next, own⟩, rfl, h6, -⟩ := h4
      dsimp only at h6
      simp only [Option.elim_some, if_neg (not_not.2 t2)] at h5
      obtain ⟨_, -, h5⟩ := h5
      rw [dv] at h5
      have o1 : fixed 48 own.val = rep.1 := by rw [fixed, h6, revealBytes, List.append_assoc, fix_append]
      erw [show step O g a () _ _ = step O g a τ.2 (.sign (handle b) (paired a.i rep.1 other.val).1 (paired a.i rep.1 other.val).2) (ofToken tk (some (named O g tk.S y))) from
        value_noDraw _ _ _ _ (Hop.noDraw_via (still_step _ _ _ _ (by simp)) (still_answer _))] at h5
      have e' : under O τ (front vk (.inr (.pair n b u c e)) f) m = (((step O g a τ.2 (.sign (handle b) (paired a.i rep.1 other.val).1
          (paired a.i rep.1 other.val).2) (ofToken tk (some (named O g tk.S y)))).1.map fun r => revealBytes rep ++ signBytes r, f),
          after m n g.gid a.i ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩
            (given O g a.i tk.S (named O g tk.S y) (paired a.i rep.1 other.val) ++ [.bind tk.S (named O g tk.S y).ct (format y.ctx y.msg)])) := by
        simp only [front, e3, approved_eq sg, hd, Option.bind_some, if_pos ap, Option.filter_some, t2, ll, and_self, decide_true, if_true,
          Option.map_eq_map, Option.map_some, Option.elim_some, under_bind, at_request O τ m n _ g a e2, tke, st, under_map]
        rw [← hu, at_sign τ (m := after m n g.gid a.i _ _) (cn := named O g tk.S y) e2 (by simp only [after, update_self, Outer.Store.put, ofToken, Outer.Store.take])]
        simp only [after, update_self, Outer.Store.take, Outer.Store.put, ofToken, Option.elim_none, update_idem, List.map_append, List.append_assoc]
        rw [eo]
      have sim := h.same n g.gid a.i (given O g a.i tk.S (named O g tk.S y) (paired a.i rep.1 other.val) ++ [.bind tk.S (named O g tk.S y).ct (format y.ctx y.msg)])
        (k := ⟨(s.kept n).offered, update (s.kept n).committed (handle b) none, update (s.kept n).revealed (handle b) none⟩)
        (st := ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩) ⟨k.1, k.2.drop _, k.3.drop _⟩
      generalize (step O g a τ.2 (.sign (handle b) _ _) (ofToken tk (some (named O g tk.S y)))).1 = o at h5 e'
      cases o with
      | none =>
        obtain ⟨_, rfl, -⟩ := h5
        exact .of τ (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er1, er2, o1, ap.1, ap.2.1, ap.2.2, ne_eq, not_true, and_false, if_false]; rfl) e' sim
      | some z =>
        obtain ⟨out, rfl, h7⟩ := h5
        exact .of τ (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er1, er2, o1, ap.1, ap.2.1, ap.2.2, ne_eq, not_true, and_false, if_false]; rw [h7]; rfl) e' sim
end Rime.Tie.OpenTie.Code
