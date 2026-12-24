import Refine.RimeOpen.Proof.GameKeys
/-! # The calls of a session keep the relation -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → KeyLinks φ κ × Links φ κ} {vk : Outer.Keys ℓ (φ.world κ)} {s : State φ κ} {f : Front φ κ} {m : Outer.State ℓ (φ.world κ)}
  (τ : Key × Seed)

/-- Process n on the three sides, or on none. -/
theorem Sim.process (M : Meets O D L) (h : Sim O L vk s f m) (n : ℕ) :
    (s.processes[n]? = none ∧ m.processes[n]? = none ∧ f.processes[n]? = none) ∨ ∃ x g a p, s.processes[n]? = some (x, a.i, g) ∧
      m.processes[n]? = some (g, a) ∧ f.processes[n]? = some a.i ∧ m.description = some p ∧ Signs O (L p).2 x g a := by
  obtain e | ⟨⟨x, i, g⟩, ⟨g', a⟩, j, e1, e2, e3, c1, c2, c3, p, hp, hx⟩ := h.processes.cases n
  · exact .inl e
  · dsimp only at c1 c2 c3 hx; subst c1 c2 c3
    exact .inr ⟨x, _, a, p, e1, e2, e3, hp, (M p (h.names p hp).1).2.2 x _ a hx⟩
omit X in
theorem at_of {n p g a} {P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop} (hp : m.description = some p)
    (e : m.processes[n]? = some (g, a)) (h : P (L p).2 g a) : At L m n P := ⟨p, hp, (g, a), e, h⟩
omit X in
theorem none_eq {α : Type} {x : Dig → Option α} {hd} (h : x hd = none) : update x hd none = x := by rw [← h, update_eq_self]
omit X in
/-- The model ignores a request for a state that it does not keep. -/
theorem ignored (h : Sim O L vk s f m) (n) {y : Req ℓ (φ.world κ)} (hy : ¬ (y matches .offer)) (e : ((m.kept n).take y).2 = (⟨none, none⟩, m.kept n)) :
    ∃ m', answerAt O τ (.request n y) m = (none, m') ∧ Sim O L vk s f m' := by
  cases c : m.processes[n]? with
  | none => exact ⟨m, at_request_none O τ m n y c, h⟩
  | some z =>
    refine ⟨_, ?_, h.idle n z.1.gid z.2.i rfl⟩
    rw [at_request O τ m n y z.1 z.2 c]; simp only [e, step_none O z.1 z.2 τ.2 y hy]; rfl
variable (M : Meets O D L) (h : Sim O L vk s f m)
include M h

theorem keeps_offer (n) : Keeps O L vk τ (.offer n) s f m := by
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_none]) (by simp only [front, under_map, at_request_none O τ m n _ e2]; rfl) h
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (S.offer (arr 48#usize τ.2))
  obtain ⟨fr, u, st⟩ := offer_shape O g a τ.2
  rw [seed_arr, st] at hr
  obtain ⟨_, ⟨⟩, _, ⟨⟩, ⟨o, out⟩, rfl, h2, h3⟩ := hr
  have ho : fixed 64 out.val = u := by rw [fixed, show bytes out.val = _ from h2]; exact fix_B _
  have k := h.kept n
  refine .of τ (r := some u.bytes) (by simp only [serve, e1, Option.elim_some, e, bind_tc_ok, ho]; rw [show bytes out.val = _ from h2])
    (by simp only [front, under_map, at_request O τ m n _ g a e2, Outer.Store.take, st]; rfl)
    (h.same n g.gid a.i [.offer] (k := { s.kept n with offered := update (s.kept n).offered u o })
      (st := { m.kept n with offered := update (m.kept n).offered u fr }) ⟨k.1.put u (fun _ _ _ _ a => a) (at_of hp e2 h3), k.2, k.3⟩)

theorem keeps_commit (n b) : Keeps O L vk τ (.commit n b) s f m := by
  have k := h.kept n
  have idle (c : (s.kept n).offered (handle b) = none) (e : serve O τ.1 τ.2 (.commit n b) s = ok (none, s)) : Keeps O L vk τ (.commit n b) s f m := by
    have c' := k.1.none c
    cases hd : (f.processes[n]?).bind fun i => decode (ReadsCommit (φ := φ) (κ := κ) (handle b) i (bytes b.val)) with
    | none => exact .of τ e (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 0 b 0 κ.h)
                (h.idle n _ _ (by simp only [Outer.Store.drop, none_eq c']))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := .commit (handle b) w.1 w.2) (by simp) (by simp only [Outer.Store.take, c', none_eq c']; rfl)
      exact .of τ e (by simp only [front, hd, Option.elim_some, under_map, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).1 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).offered (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some o =>
    obtain ⟨fr, c', ho⟩ := k.1.some c
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.commit o _ b (arr 48#usize τ.2) (ho.get hp e2))
    cases hd : decode (ReadsCommit (φ := φ) (κ := κ) (handle b) a.i (bytes b.val)) with
    | none =>
      have : ∃ w, Refuses r w := by
        by_cases y : ∃ u salt, ∃ T : SignerSet (G φ κ), bytes b.val = commitRequestBytes u salt T
        · obtain ⟨u, salt, T, y⟩ := y
          obtain rfl : handle b = u := head_eq (l := b.val.length) (by
            rw [List.take_of_length_le (by simp), y, commitRequestBytes, List.append_assoc])
          have := h2 _ _ _ y
          rw [if_pos fun i => decode_none hd (salt, T) ⟨y, i⟩] at this; exact ⟨_, this⟩
        · exact ⟨_, h1 fun u salt T e => y ⟨u, salt, T, e⟩⟩
      obtain ⟨_, w, rfl, -⟩ := this
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rfl)
        (by simp only [front, e3, Option.bind_some, hd, Option.elim_none]; exact under_drop O τ m f n 0 b g.gid a.i)
        (h.same n g.gid a.i [] (k := { s.kept n with offered := update (s.kept n).offered (handle b) none })
          (st := (m.kept n).drop (handle b) 0) ⟨k.1.drop _, k.2, k.3⟩)
    | some w =>
      obtain ⟨y, mem⟩ := decode_some hd
      have h3 := h2 _ _ _ y
      rw [if_neg (not_not.2 mem), if_neg (not_not.2 rfl), seed_arr] at h3
      have tk : ((m.kept n).take (.commit (handle b) w.1 w.2)).2.1 = ofOffer (fr, handle b) := by simp only [Outer.Store.take, c']; rfl
      obtain st | ⟨x1, x2, x3, f', u', st⟩ := commit_shape O g a τ.2 fr (handle b) w.1 w.2 mem <;> rw [st] at h3
      · obtain ⟨_, rfl, -⟩ := h3
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd])
          (by simp only [front, e3, Option.bind_some, hd, Option.elim_some, under_map, at_request O τ m n _ g a e2, tk, st]; rfl)
          (h.same n g.gid a.i [.commit] (k := { s.kept n with offered := update (s.kept n).offered (handle b) none })
            (st := { m.kept n with offered := update (m.kept n).offered (handle b) none }) ⟨k.1.drop _, k.2, k.3⟩)
      · obtain ⟨⟨cc, o', out⟩, rfl, h4, ⟨_, ⟨⟩, h5⟩, _, ⟨⟩, h6⟩ := h3
        dsimp only at h4 h5 h6
        have ho : fixed 64 (out.val.drop (out.length - 64)) = u' := by
          have := congrArg List.length h4
          rw [Rust.bytes_length, commitBytes, List.length_append, length_B] at this
          rw [fixed, bytes_drop, h4, commitBytes, List.drop_left' (by show _ = out.val.length - 64; omega), fix_B]
        have := h.step n g.gid a.i [.offer, .commit] (c := update (f.committed n) (handle b) w.2) (r := f.revealed n)
          (k := ⟨update (update (s.kept n).offered (handle b) none) u' o', update (s.kept n).committed (handle b) (some (cc, w.2)), (s.kept n).revealed⟩)
          (st := ⟨update (update (m.kept n).offered (handle b) none) u' f', update (m.kept n).committed (handle b) (some ⟨fr, handle b, w.1, w.2⟩),
            (m.kept n).revealed⟩) ⟨(k.1.drop _).put _ (fun _ _ _ _ a => a) (at_of hp e2 h6),
            k.2.put _ (fun _ _ _ e a => ⟨a.1, a.2.1, (update_of_ne e ..).trans a.2.2.1, a.2.2.2⟩) ⟨rfl, rfl, update_self .., at_of hp e2 ⟨mem, h5⟩⟩, k.3⟩
        rw [update_eq_self] at this
        exact .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd, ho])
          (by simp only [front, e3, Option.bind_some, hd, Option.elim_some, under_map, at_request O τ m n _ g a e2, tk, st, h4]; rfl) this

theorem keeps_sign (n b) : Keeps O L vk τ (.sign n b) s f m := by
  have k := h.kept n
  have idle (c : (s.kept n).revealed (handle b) = none) (e : serve O τ.1 τ.2 (.sign n b) s = ok (none, s)) : Keeps O L vk τ (.sign n b) s f m := by
    have c' := k.3.none c
    cases hd : (f.processes[n]?).bind fun i => (f.revealed n (handle b)).bind fun S => decode (ReadsSign (handle b) S i (bytes b.val)) with
    | none => exact .of τ e (by simp only [front, hd, Option.elim_none]; exact under_drop O τ m f n 2 b 0 κ.h)
                (h.idle n _ _ (by simp only [Outer.Store.drop, none_eq c']))
    | some w =>
      obtain ⟨m', e1, e2⟩ := ignored τ h n (y := .sign (handle b) w.1 w.2) (by simp) (by simp only [Outer.Store.take, c', none_eq c']; rfl)
      exact .of τ e (by simp only [front, hd, Option.elim_some, under_map, e1]; rfl) e2
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.2 (by simp only [serve, e1, Option.elim_none])
  cases c : (s.kept n).revealed (handle b) with
  | none => exact idle c (by simp only [serve, e1, Option.elim_some, c, Option.elim_none])
  | some z =>
    obtain ⟨z, T, cn'⟩ := z
    obtain ⟨⟨tk, cn⟩, c', u, rfl, rfl, sg, hz⟩ := k.3.some c
    dsimp only at u sg hz
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.sign z tk cn b (hz.get hp e2).2)
    cases hd : decode (ReadsSign (handle b) tk.S a.i (bytes b.val)) with
    | none =>
      obtain ⟨w, rfl, -⟩ := h1 fun l => (sign_reads (hz.get hp e2).1 l).elim (decode_none hd)
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rfl)
        (by simp only [front, e3, sg, Option.bind_some, hd, Option.elim_none]; exact under_drop O τ m f n 2 b g.gid a.i)
        (h.same n g.gid a.i [] (k := { s.kept n with revealed := update (s.kept n).revealed (handle b) none })
          (st := (m.kept n).drop (handle b) 2) ⟨k.1, k.2, k.3.drop _⟩)
    | some w =>
      have h3 := h2 _ _ _ (decode_some hd).1
      have sh := sign_shape O g a τ.2 tk cn w
      rw [if_neg (not_not.2 u.symm), show step O g a () _ _ = step O g a τ.2 _ _ from
        value_noDraw _ _ _ _ (Hop.noDraw_via (still_step _ _ _ _ (by simp)) (still_answer _))] at h3
      rw [u] at sh
      have e' : under O τ (front vk (.inr (.sign n b)) f) m = (((step O g a τ.2 (.sign (handle b) w.1 w.2) (ofToken tk (some cn))).1.map signBytes, f),
          after m n g.gid a.i { m.kept n with revealed := update (m.kept n).revealed (handle b) none } (given O g a.i tk.S cn w)) := by
        simp only [front, e3, sg, Option.bind_some, hd, Option.elim_some, under_map, at_request O τ m n _ g a e2, Outer.Store.take, c', Option.map_some]
        erw [sh]; rfl
      have sim := h.same n g.gid a.i (given O g a.i tk.S cn w) (k := { s.kept n with revealed := update (s.kept n).revealed (handle b) none })
        (st := { m.kept n with revealed := update (m.kept n).revealed (handle b) none }) ⟨k.1, k.2, k.3.drop _⟩
      generalize (step O g a τ.2 (.sign (handle b) w.1 w.2) (ofToken tk (some cn))).1 = o at h3 e'
      cases o with
      | none => obtain ⟨_, rfl, -⟩ := h3; exact .of τ (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rfl) e' sim
      | some y => obtain ⟨out, rfl, h4⟩ := h3; exact .of τ (by simp only [serve, e1, Option.elim_some, c, e, bind_tc_ok, hd]; rw [h4]; rfl) e' sim
end Rime.Tie.OpenTie.Code
