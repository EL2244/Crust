import Refine.RimeStamped.Proof.GameKeys
/-! # The calls of a session keep the relation -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm someShown
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → Links φ κ} {vk : Model.Keys ρ (φ.world87 κ)} {s : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world87 κ)}
  (τ : Key × Seed)

/-- Process n on the three sides, or on none. -/
theorem Sim.process (M : Meets O D L) (h : Sim O L vk s f m) (n : ℕ) :
    (s.processes[n]? = none ∧ m.processes[n]? = none ∧ f.processes[n]? = none) ∨ ∃ x g a p, s.processes[n]? = some (x, a.i, g) ∧
      m.processes[n]? = some (g, a) ∧ f.processes[n]? = some a.i ∧ m.description = some p ∧ Signs O (L p) x g a := by
  obtain e | ⟨⟨x, i, g⟩, ⟨g', a⟩, j, e1, e2, e3, c1, c2, c3, p, hp, hx⟩ := h.processes.cases n
  · exact .inl e
  · dsimp only at c1 c2 c3 hx; subst c1 c2 c3
    exact .inr ⟨x, _, a, p, e1, e2, e3, hp, (M p (h.names p hp).1).2.2 x _ a hx⟩
omit X in
theorem at_of {n p g a} {P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop} (hp : m.description = some p)
    (e : m.processes[n]? = some (g, a)) (h : P (L p) g a) : At L m n P := ⟨p, hp, (g, a), e, h⟩
omit X in
theorem none_eq {α : Type} {x : Dig → Option α} {hd} (h : x hd = none) : update x hd none = x := by rw [← h, update_eq_self]
omit X in
/-- The model ignores a request for a state that it does not keep. -/
theorem ignored (h : Sim O L vk s f m) (n) {y : Stamped.Req ρ (φ.world87 κ)} (hy : ¬ (y matches .offer)) (e : ((m.kept n).take y).2 = (⟨none, none⟩, m.kept n)) :
    ∃ m', answerAt O τ (.request n y) m = (none, m') ∧ Sim O L vk s f m' := by
  cases c : m.processes[n]? with
  | none => exact ⟨m, at_request_none O τ m n y c, h⟩
  | some z =>
    refine ⟨_, ?_, h.idle n z.1.gid z.2.i rfl⟩
    rw [at_request O τ m n y z.1 z.2 c]; simp only [e, step_none O z.1 z.2 τ.2 y hy]; rfl
omit X in
theorem unflagged {x : Dig → Bool} {hd} (h : flagged x hd = none) : x hd = false ∧ update x hd false = x := by
  have e : x hd = false := by simpa [flagged] using h
  exact ⟨e, by rw [← e, update_eq_self]⟩
omit X in
theorem answered_eq (g S c y) (z : Fin ρ.K → Option (Vec 7 Fq)) : answered O g S c y (answerBytes z) = noted O g S c y z := by
  simp only [answered, noted, answerBytes, flag_bit]
  refine congrArg (fun l => [_, Note.answer _ l]) (List.filterMap_congr fun k _ => ?_)
  cases z k <;> simp
variable (M : Meets O D L) (h : Sim O L vk s f m)
include M h

theorem keeps_offer (n) : Keeps O L vk τ (.offer n) s f m := by
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_none]) (by simp only [front, under_map, at_request_none O τ m n _ e2]; rfl) h
  obtain ⟨⟨o, out⟩, e, hr⟩ := WP.spec_imp_exists (S.offer (arr 48#usize τ.2))
  have st : step O g a τ.2 .offer ⟨none, none⟩ = (_, ⟨_, none⟩, _) := step_offer O g a τ.2 _
  generalize hs O (.handle τ.2) = u at st
  rw [seed_arr, st] at hr
  obtain ⟨_, ⟨⟩, h2, h3⟩ := hr
  have ho : fixed 64 out.val = u := by rw [fixed, show bytes out.val = _ from h2]; exact fix_B _
  have k := h.kept n
  refine .of τ (r := some u.bytes) (by simp only [serve, e1, Option.elim_some, e, bind_tc_ok]; rw [← (h2 : bytes out.val = u.bytes), ← ho]; rfl)
    (by simp only [front, under_map, at_request O τ m n _ g a e2, Model.Store.take, st]; rfl)
    (h.same n g.gid a.i (.refl [.offer]) (k := { s.kept n with offered := update (s.kept n).offered u o })
      (st := { m.kept n with offered := update (m.kept n).offered u true }) ⟨?_, k.2, k.3⟩)
  rw [flagged_update]; exact k.1.put u (fun _ _ _ _ a => a) (at_of hp e2 h3)

theorem keeps_commit (n b) : Keeps O L vk τ (.commit n b) s f m := by
  have k := h.kept n
  have idle (c : (s.kept n).offered (handle b) = none) (e : serve O τ.1 τ.2 (.commit n b) s = ok (none, s)) : Keeps O L vk τ (.commit n b) s f m := by
    obtain ⟨c1, c2⟩ := unflagged (k.1.none c)
    cases hd : (f.processes[n]?).bind fun i => decode (ReadsCommit (φ := φ) (κ := κ) (handle b) i (bytes b.val)) with
    | none => exact .of τ e (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 0 b 0 κ.h)
                (h.idle n _ _ (by simp only [Model.Store.drop, c2]))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := .commit (handle b) w.1 w.2) (by simp) (by simp only [Model.Store.take, c1, c2]; rfl)
      exact .of τ e (by simp only [front, hd, Option.elim_some, under_map, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).1 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).offered (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some o =>
    obtain ⟨fr, c', ho⟩ := k.1.some c
    have c1 : (m.kept n).offered (handle b) = true := by simpa [flagged] using c'
    have off : Both (update (s.kept n).offered (handle b) none) (flagged (update (m.kept n).offered (handle b) false))
        fun hd o _ => At L m n fun R g a => R.offer g a o hd := by
      rw [flagged_update]; exact k.1.drop _
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.commit o _ b (arr 48#usize τ.2) (ho.get hp e2))
    cases hd : decode (ReadsCommit (φ := φ) (κ := κ) (handle b) a.i (bytes b.val)) with
    | none =>
      obtain ⟨w, rfl, -⟩ := h1 fun u salt T i y => by
        obtain rfl : handle b = u := head_eq (by rw [y, commitRequestBytes, List.append_assoc])
        exact decode_none hd (salt, T) ⟨y, i⟩
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rfl)
        (by simp only [front, e3, Option.bind_some, hd, Option.elim_none]; exact under_drop O τ m f n 0 b g.gid a.i)
        (h.same n g.gid a.i (.refl []) (k := { s.kept n with offered := update (s.kept n).offered (handle b) none })
          (st := (m.kept n).drop (handle b) 0) ⟨off, k.2, k.3⟩)
    | some w =>
      obtain ⟨y, mem⟩ := decode_some hd
      have h3 := h2 _ _ _ mem y
      rw [if_neg (not_not.2 rfl), seed_arr] at h3
      have tk : ((m.kept n).take (.commit (handle b) w.1 w.2)).2.1 = ⟨some (handle b), none⟩ := by simp only [Model.Store.take, c1]; rfl
      obtain st | ⟨z, x2, u', z1, z2, st⟩ := commit_shape O g a τ.2 (handle b) w.1 w.2 mem <;> rw [st] at h3
      · obtain ⟨_, rfl, -⟩ := h3
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd])
          (by simp only [front, e3, Option.bind_some, hd, Option.elim_some, under_map, at_request O τ m n _ g a e2, tk, st]; rfl)
          (h.same n g.gid a.i (.refl [.commit]) (k := { s.kept n with offered := update (s.kept n).offered (handle b) none })
            (st := { m.kept n with offered := update (m.kept n).offered (handle b) false }) ⟨off, k.2, k.3⟩)
      · obtain ⟨⟨cc, o', out⟩, rfl, h4, h6, _, ⟨⟩, h5⟩ := h3
        dsimp only at h4 h5 h6
        have ho : fixed 64 (out.val.drop (out.length - 64)) = u' := by
          have := congrArg List.length h4
          rw [Rust.bytes_length, commitBytes, List.length_append, length_B] at this
          rw [fixed, bytes_drop, h4, commitBytes, List.drop_left' (by show _ = out.val.length - 64; omega), fix_B]
        have := h.step n g.gid a.i (.refl [.offer, .commit]) (c := update (f.drawn n) (handle b) w.2) (r := f.bound n)
          (k := ⟨update (update (s.kept n).offered (handle b) none) u' o', update (s.kept n).drawn (handle b) (some (cc, w.2)), (s.kept n).bound⟩)
          (st := ⟨update (update (m.kept n).offered (handle b) false) u' true, update (m.kept n).drawn (handle b) (some z), (m.kept n).bound⟩)
          ⟨by rw [flagged_update]; exact off.put _ (fun _ _ _ _ a => a) (at_of hp e2 h6),
            k.2.put _ (fun _ _ _ e a => ⟨a.1, a.2.1, (update_of_ne e ..).trans a.2.2.1, a.2.2.2⟩) ⟨z1, z2, update_self .., at_of hp e2 h5⟩, k.3⟩
        rw [update_eq_self] at this
        exact .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd, ho])
          (by simp only [front, e3, Option.bind_some, hd, Option.elim_some, under_map, at_request O τ m n _ g a e2, tk, st, h4]; rfl) this

theorem keeps_bind (n b) : Keeps O L vk τ (.bind n b) s f m := by
  have k := h.kept n
  have idle (c : (s.kept n).drawn (handle b) = none) (e : serve O τ.1 τ.2 (.bind n b) s = ok (none, s)) : Keeps O L vk τ (.bind n b) s f m := by
    have c' := k.2.none c
    cases hd : (f.drawn n (handle b)).bind fun S => (S, ·) <$> decode (ReadsBind (handle b) S (bytes b.val)) with
    | none => exact .of τ e (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 1 b 0 κ.h)
                (h.idle n _ _ (by simp only [Model.Store.drop, none_eq c']))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := .bind (handle b) w.2.cms w.2.total) (by simp) (by simp only [Model.Store.take, c', none_eq c']; rfl)
      exact .of τ e (by simp only [front, hd, Option.elim_some, under_map, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).drawn (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some z =>
    obtain ⟨z, T⟩ := z
    obtain ⟨tk, c', u, rfl, sg, hz⟩ := k.2.some c
    dsimp only at sg hz
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.bind z tk b (hz.get hp e2))
    have gone := h.same n g.gid a.i (.refl []) (k := { s.kept n with drawn := update (s.kept n).drawn (handle b) none })
      (st := (m.kept n).drop (handle b) 1) ⟨k.1, k.2.drop _, k.3⟩
    cases hd : decode (ReadsBind (handle b) tk.S (bytes b.val)) with
    | none =>
      obtain ⟨w, rfl, -⟩ := h1 (bind_none hd)
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok])
        (by simp only [front, sg, Option.bind_some, hd]; exact under_drop O τ m f n 1 b g.gid a.i) gone
    | some w =>
      have h3 := h2 _ _ (decode_some hd).1
      have st := step_bind O g a τ.2 tk w.cms w.total
      have tke : ((m.kept n).take (.bind (handle b) w.cms w.total)).2.1 = ⟨none, some (tk, none)⟩ := by simp only [Model.Store.take, c']; rfl
      rw [if_neg (not_not.2 u.symm), ← step_quiet O g a τ.2 (by trivial)] at h3
      rw [u] at st
      by_cases own : w.cms a.i = tk.cm
      · rw [if_pos own] at st; rw [st] at h3
        obtain ⟨⟨nx, out⟩, rfl, h4, h5⟩ := h3
        dsimp only at h4 h5
        have := h.step n g.gid a.i (.refl []) (c := f.drawn n) (r := update (f.bound n) (handle b) tk.S)
          (k := ⟨(s.kept n).offered, update (s.kept n).drawn (handle b) none, update (s.kept n).bound (handle b) (some (nx, tk.S, w))⟩)
          (st := ⟨(m.kept n).offered, update (m.kept n).drawn (handle b) none, update (m.kept n).bound (handle b) (some (tk, w))⟩)
          ⟨k.1, k.2.drop _, k.3.put _ (fun _ _ _ e a => ⟨a.1, a.2.1, a.2.2.1, (update_of_ne e ..).trans a.2.2.2.1, a.2.2.2.2⟩)
            ⟨u, rfl, rfl, update_self .., at_of hp e2 h5⟩⟩
        rw [update_eq_self] at this
        exact .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd])
          (by simp only [front, sg, Option.bind_some, hd, Option.map_eq_map, Option.map_some, Option.elim_some, under_map,
            at_request O τ m n _ g a e2, tke, st, h4]; rfl) this
      · rw [if_neg own] at st; rw [st] at h3
        obtain ⟨_, rfl, -⟩ := h3
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok])
          (by simp only [front, sg, Option.bind_some, hd, Option.map_eq_map, Option.map_some, Option.elim_some, under_map,
            at_request O τ m n _ g a e2, tke, st]; rfl) gone

theorem keeps_sign (hρ : ρ ∈ served) (n b u c e) : Keeps O L vk τ (.sign n b u c e) s f m := by
  have k := h.kept n
  have idle (c0 : (s.kept n).bound (handle b) = none) (e0 : serve O τ.1 τ.2 (.sign n b u c e) s = ok (none, s)) :
      Keeps O L vk τ (.sign n b u c e) s f m := by
    have c' := k.3.none c0
    cases hd : (f.bound n (handle b)).bind fun S => (decode (ReadsAsk (handle b) S (bytes b.val))).filter fun a => Approves u c e S a with
    | none => exact .of τ e0 (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 2 b 0 κ.h)
                (h.idle n _ _ (by simp only [Model.Store.drop, none_eq c']))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := w.req (handle b)) (by simp) (by simp only [Model.Store.take, c', none_eq c']; rfl)
      exact .of τ e0 (by simp only [front, hd, Option.elim_some, under_map, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.2 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).bound (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some z =>
    obtain ⟨z, T, cn'⟩ := z
    obtain ⟨⟨tk, cn⟩, c', hu, rfl, rfl, sg, hz⟩ := k.3.some c0
    dsimp only at hu sg hz
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists (S.ask z tk cn b (hz.get hp e2))
    have sim {l l'} (hl : Among φ ρ l' l) := h.same n g.gid a.i hl (k := { s.kept n with bound := update (s.kept n).bound (handle b) none })
      (st := (m.kept n).drop (handle b) 2) ⟨k.1, k.2, k.3.drop _⟩
    have gone (e0 : serve O τ.1 τ.2 (.sign n b u c e) s =
          ok (none, s.note n { s.kept n with bound := update (s.kept n).bound (handle b) none } g.gid a.i []))
        (ap : (decode (ReadsAsk (handle b) tk.S (bytes b.val))).filter (fun y => Approves u c e tk.S y) = none) :
        Keeps O L vk τ (.sign n b u c e) s f m :=
      .of τ e0 (by simp only [front, sg, Option.bind_some, ap, Option.elim_none]; exact under_drop O τ m f n 2 b g.gid a.i) (sim (.refl []))
    cases hd : decode (ReadsAsk (handle b) tk.S (bytes b.val)) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (ask_none hd)
      exact gone (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]) (by rw [hd]; rfl)
    | some y =>
      obtain ⟨ask, -⟩ := decode_some hd
      have h3 := h2 _ _ ask
      have most : y.msg.length ≤ ρ.most := by
        have := congrArg List.length ask.2
        have l : b.val.length ≤ Usize.max := b.property
        have : Usize.max < 2 ^ 64 := by rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
        rw [(sizes ρ hρ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        simp only [askedBytes, List.length_append, List.length_cons, Rust.bytes_length] at *; omega
      obtain ⟨o, l, st, hl⟩ := sign_shape O g a () tk cn y ask.1 most
      rw [if_neg (not_not.2 hu.symm), ← hu, st] at h3
      by_cases ap : Approves u c e tk.S y
      swap
      · refine gone ?_ (by rw [hd]; simp [Option.filter_some, ap])
        cases o with
        | none => obtain ⟨_, rfl, -⟩ := h3; simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]
        | some _ =>
          obtain ⟨q, rfl, hq⟩ := h3
          obtain ⟨r', er', h4⟩ := WP.spec_imp_exists (S.sign q tk cn y (arr _ g.gid) u c e hq)
          rw [if_pos fun w => ap w.2] at h4; obtain ⟨_, rfl, -⟩ := h4
          simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er']
      have e' : under O τ (front vk (.inr (.sign n b u c e)) f) m = ((o.map answerBytes, f), after m n g.gid a.i ((m.kept n).drop (handle b) 2) l) := by
        have tke : ((m.kept n).take (y.req (handle b))).2.1 = ⟨none, some (tk, some cn)⟩ := by simp only [Model.Store.take, c']; rfl
        rw [← step_quiet O g a τ.2 (by trivial), hu] at st
        simp only [front, sg, Option.bind_some, hd, Option.filter_some, ap, decide_true, if_true, Option.elim_some, under_map,
          at_request O τ m n _ g a e2, tke, st]; rfl
      cases o with
      | none =>
        obtain ⟨_, rfl, -⟩ := h3
        obtain ⟨rfl, -⟩ | ⟨-, _, ⟨⟩, -⟩ := hl
        exact .of τ (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]; rfl) e' (sim (.refl []))
      | some w =>
        obtain ⟨q, rfl, hq⟩ := h3
        obtain ⟨r', er', h4⟩ := WP.spec_imp_exists (S.sign q tk cn y (arr _ g.gid) u c e hq)
        rw [if_neg (not_not.2 ⟨MaskedForm.Tie.dig_arr _, ap⟩), st] at h4
        obtain ⟨_, ⟨⟩, out, rfl, h5⟩ := h4
        obtain ⟨co, ec, hc⟩ := WP.spec_imp_exists (S.coin q tk cn y hq)
        have two : (if returned (once.Signer.stays x q.b.x.tk) = some 0#u8 then [] else answered O g tk.S cn y (answerBytes w)) = l := by
          rw [ec, returned_ok, answered_eq]
          obtain ⟨rfl, no⟩ | ⟨no, _, ⟨⟩, rfl⟩ := hl
          exacts [if_pos (congrArg some (hc.2 (no.resolve_left nofun))), if_neg fun c => no (hc.1 (Option.some.inj c))]
        refine .of τ (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', ap, not_true, if_false, h5, two]; rw [h5]; rfl) e'
          (sim (l := answered O g tk.S cn y (answerBytes w)) ?_)
        rw [answered_eq]
        obtain ⟨rfl, no⟩ | ⟨-, _, ⟨⟩, rfl⟩ := hl
        exacts [⟨List.nil_sublist _, fun e => absurd ((e a.rootKey tk.tau).symm.trans (no.resolve_left nofun)) Bool.false_ne_true⟩, .refl _]
end Rime.Mldsa87.StampedTie
