import Refine.Yedoma.Proof.Script.FollowBase
/-! # Fetch and Shift follow their steps -/
noncomputable section
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64)
variable [X : Engine] {c : sign.Script} {t : Script}

/-- A loop on the script that follows forM. -/
theorem for_follows {γ : Type} (body : Span × sign.Script → Result (ControlFlow (Span × sign.Script) sign.Script)) (g : γ → Grows PUnit)
    (l : List γ) (b : Usize) (len : b.val = l.length) {u} (run : l.forM g (.of c) = some (u, t)) (hk : ∀ x, Keeps (g x))
    (hs : ∀ (i : Usize) it it' c' t' (h : i.val < l.length), nextOf it = ok (some i, it') → Same (.of c) (.of c') →
      g l[i.val] (.of c') = some ((), t') → body (it, c') ⦃ r => ∃ c'', r = .cont (it', c'') ∧ IsScript c'' t' ⦄)
    (hd : ∀ it it' c', nextOf it = ok (none, it') → body (it, c') = ok (.done c')) :
    loop body (⟨0#usize, b⟩, c) ⦃ c' => IsScript c' t ⦄ := by
  rw [forM_as_fold] at run
  refine list_follows body _ l (fun _ x _ s => IsScript x s ∧ Same (.of c) s) _ 0#usize b c (by simp [len]) run ⟨rfl, .refl _⟩ ?_ ?_
  · rintro i it it' x _ _ _ s - hi e ⟨rfl, hx⟩ h e'
    refine spec_mono (hs i it it' x s (by omega) e hx (by simpa using e')) ?_
    rintro _ ⟨x', rfl, h'⟩
    exact ⟨x', rfl, h', hx.trans (hk _ e')⟩
  · rintro it it' x e ⟨h, -⟩
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨x, rfl, h⟩
theorem Same.code {c c' : sign.Script} (h : Same (.of c) (.of c')) : c'.p = c.p ∧ c'.online = c.online ∧ c'.done = c.done :=
  ⟨Profile.of_inj h.p, h.online, UScalar.eq_of_val_eq h.done⟩

/-- One slot of fetch. -/
def fetchIn (p : Profile) (online : U32) (done a part : ℕ) (keep : Bool) (r : ℕ) : Grows Unit := do
  let k := partShape part
  let cols := ((← attempt a).facts.heldIn p part r).length
  need (part < 3)
  on (Build.turnTo r)
  let e ← want .Short k.places (.shifts a part r)
  let b ← want .Short (cols * 2 ^ k.inner) (.inner a part r)
  let d : Product := (plain e (2 ^ k.inner), plain b (2 ^ k.inner), ⟨1, k.rows, cols, 2 ^ k.inner⟩)
  edit a part fun x => { x with fetch := x.fetch ++ [d] }
  if keep then do
    let w ← on (Build.keepDot d.1 d.2.1 d.2.2 online done)
    edit a part fun x => { x with fetched := x.fetched ++ [w] }

theorem fetchIn_follows (h64 : Words64) (hc : (Script.of c).Fine) (a part s : Usize) (keep : Bool) {u}
    (h : fetchIn (.of c.p) c.online c.done.val a.val part.val keep s.val (.of c) = some (u, t)) :
    sign.Script.fetch_in c a part s keep ⦃ c' => IsScript c' t ⦄ := by
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := attempt_of e rfl; obtain ⟨ha, rfl, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := run_need.1 e; obtain ⟨hp, e⟩ := e; cases e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := turn_call e rfl; obtain ⟨p, ep, rfl⟩ := e
  have hs := shape_small part.val
  obtain ⟨k, sh, ek, es, e1, e2, -⟩ := parts_shape part hp
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (held_word h64 _ c.p part s hc.1 hp (hc.fits ha))
  have hcols : v.len.val = ((Try.of c.tries.val[a.val]).facts.heldIn (.of c.p) part.val s.val).length := by
    simpa [nats, Try.of] using congrArg List.length hv
  have hb : sh.inner.val < System.Platform.numBits := by rw [show System.Platform.numBits = 64 from h64]; omega
  obtain ⟨rows, er, hr⟩ : ∃ r, profile.Shape.rows sh = ok r ∧ r.val = (partShape part.val).rows := by
    refine spec_imp_exists ?_
    unfold profile.Shape.rows
    step as ⟨rows, hrows⟩
    rw [hrows, e1, e2, Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨inner, ei, hin⟩ : ∃ r, 1#usize <<< sh.inner = ok r ∧ r.val = 2 ^ (partShape part.val).inner := by
    refine spec_imp_exists ?_
    step as ⟨r, hr⟩
    have : 2 ^ sh.inner.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hr, ← e2, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
  have h31 : inner.val < 2 ^ 31 := by rw [hin]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  replace h := run_bind.1 h; obtain ⟨w1, _, e, h⟩ := h
  replace e := want_call (w := .Shifts a part s) e e1 rfl; obtain ⟨-, p1, v1, ew1, rfl⟩ := e
  dsimp only at h ew1
  replace h := run_bind.1 h; obtain ⟨w2, _, e, h⟩ := h
  obtain ⟨i, em, hi⟩ : ∃ i, v.len * inner = ok i ∧ i.val = v.len.val * inner.val := by
    obtain ⟨_, e, -⟩ := run_want.1 e
    have := (run_answers.1 e).1.1
    have := lanes_le
    exact spec_imp_exists (Usize.mul_spec (by rw [hcols, hin]; omega))
  replace e := want_call (n := i) (w := .Inner a part s) e (by rw [hi, hcols, hin]) rfl; obtain ⟨-, p2, v2, ew2, rfl⟩ := e
  dsimp only at h ew2
  obtain ⟨l, el, hl⟩ := spec_imp_exists (plain_word w1 inner h31)
  obtain ⟨r, er', hr'⟩ := spec_imp_exists (plain_word w2 inner h31)
  have hd := product_mk l r 1#usize rows v.len inner
  rw [hl, hr', hr, hcols, hin] at hd
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := edit_of e rfl rfl; obtain ⟨ha', hp', hsm, ed⟩ := e
  dsimp only at hp' hsm ed
  obtain ⟨v3, e3, hv3⟩ := vec_push c.tries.val[a.val].parts.val[part.val].fetch ⟨l, r, 1#usize, rows, v.len, inner⟩
    (by have := hsm.1; simp [Places.of] at this; omega)
  obtain rfl := ed { c.tries.val[a.val].parts.val[part.val] with fetch := v3 } (by simp [Places.of, hv3, hd])
  unfold sign.Script.fetch_in
  simp only [ek, es, vec_get _ _ ha, ev, er, ei, ep, ew1, em, ew2, el, er', vec_mut _ _ ha, arr_mut _ _ hp', e3, bind_tc_ok, uncurry_apply_pair]
  cases keep
  · cases h; simp
  replace h := run_bind.1 h; obtain ⟨w, _, e, h⟩ := h
  replace e := keep_dot_call (r := c.done) e hd rfl; obtain ⟨p3, ek, rfl⟩ := e
  dsimp only at h ek
  replace h := edit_of h rfl rfl; obtain ⟨ha2, hp2, hsm, ed⟩ := h
  dsimp only at ha2 hp2 hsm ed
  obtain ⟨v5, e5, hv5⟩ := vec_push _ w (by have := hsm.2.1; simp only [Places.of, List.length_append] at this; exact Nat.lt_of_succ_lt this)
  simp only [if_true, ek, vec_mut _ _ ha2, arr_mut _ _ hp2, e5, bind_tc_ok, uncurry_apply_pair, spec_ok]
  exact (ed _ (by simp only [Places.of, hv5])).symm

theorem keeps_fetchIn (p online done a part keep r) : Keeps (fetchIn p online done a part keep r) :=
  (keeps_attempt _).bind fun _ => (Keeps.need _).bind fun _ => (Keeps.on _).bind fun _ =>
    (keeps_want ..).bind fun _ => (keeps_want ..).bind fun _ => (keeps_edit ..).bind fun _ =>
      .ite ((Keeps.on _).bind fun _ => keeps_edit ..) (.pure _)
omit X in
theorem add_zero_word (part : Usize) : sign.FETCH + part = ok part := by
  have : sign.FETCH + part ⦃ x => x = part ⦄ := by
    unfold sign.FETCH; step as ⟨x, hx⟩; scalar_tac
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e

theorem fetch_follows (h64 : Words64) (hc : (Script.of c).Fine) (a part : Usize) (keep : Bool) :
    Moves (sign.Script.fetch c a part keep) (fetch a.val part.val keep (.of c)) IsScript := by
  intro t h
  unfold fetch at h; rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := named_call e rfl rfl; obtain ⟨p, ep, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
  unfold sign.Script.fetch
  simp only [add_zero_word, ep, bind_tc_ok]
  refine spec_bind (Pₘ := fun c' => IsScript c' t1) ?_ ?_
  · refine for_follows _ (fetchIn (.of c.p) c.online c.done.val a.val part.val keep) _ _ (by simp [Script.of, Profile.of]) e
      (keeps_fetchIn _ _ _ _ _ _) ?_ fun it it' c' e => by simp [sign.Script.fetch_loop.body, e]
    intro i it it' c' t' hi e hs run
    obtain ⟨e1, e2, e3⟩ := hs.code
    simp only [List.getElem_range] at run
    simp only [sign.Script.fetch_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with fetchIn_follows h64 (hs.fine hc) a part i keep (by rw [e1, e2, e3]; exact run) as ⟨c2, h2⟩
    exact ⟨_, rfl, h2⟩
  · rintro c1 rfl
    step with rules.1 as ⟨r, hr⟩
    obtain ⟨p, e, rfl⟩ := tagged_call h hr (by norm_num)
    simp [e]

/-- One slot of shift. -/
def shiftIn (flat : Bool) (online : U32) (done a part r : ℕ) : Grows Unit := do
  let (e, b, z) ← entry (← places a part).fetch r
  on (Build.turnTo r)
  let left ← want .Short (z.rows * z.cols) (.outer a part r)
  let zeta ← want .Short z.cols (.masks a part r)
  if flat then do
    let (early, v) ← on (Build.early (plain left 0) e b z zeta (done + 1))
    edit a part fun x => { x with early := x.early ++ [early], shift := x.shift ++ [v] }
  else do
    let kept ← entry (← places a part).fetched r
    let v ← on (Build.openDot (plain left 0) (plain kept 0) ⟨z.cols, 1, 1, z.rows⟩ zeta online done)
    edit a part fun x => { x with shift := x.shift ++ [v] }
theorem keeps_shiftIn (flat online done a part r) : Keeps (shiftIn flat online done a part r) :=
  (keeps_places ..).bind fun _ => (Keeps.entry ..).bind fun ⟨_, _, _⟩ => (Keeps.on _).bind fun _ =>
    (keeps_want ..).bind fun _ => (keeps_want ..).bind fun _ => .ite ((Keeps.on _).bind fun ⟨_, _⟩ => keeps_edit ..)
      ((keeps_places ..).bind fun _ => (Keeps.entry ..).bind fun _ => (Keeps.on _).bind fun _ => keeps_edit ..)

theorem shiftIn_follows (hc : (Script.of c).Fine) (a part s : Usize) {u}
    (h : shiftIn c.p.flat c.online c.done.val a.val part.val s.val (.of c) = some (u, t)) :
    sign.Script.shift_in c a part s ⦃ c' => IsScript c' t ⦄ := by
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := places_of e rfl rfl; obtain ⟨ha, hp, rfl, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := run_entry.1 e; obtain ⟨hs, e⟩ := e; cases e
  have hs' : s.val < c.tries.val[a.val].parts.val[part.val].fetch.val.length := by simpa [Places.of] using hs
  generalize hd : c.tries.val[a.val].parts.val[part.val].fetch.val[s.val] = d
  have ed : (Places.of c.tries.val[a.val].parts.val[part.val]).fetch[s.val] = product d := by simp [Places.of, hd]
  rw [ed] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := turn_call e rfl; obtain ⟨p, ep, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨w1, _, e, h⟩ := h
  obtain ⟨i, em, hi⟩ : ∃ i, d.rows * d.cols = ok i ∧ i.val = d.rows.val * d.cols.val := by
    obtain ⟨_, e, -⟩ := run_want.1 e
    have : d.rows.val * d.cols.val < lanes := (run_answers.1 e).1.1
    have := lanes_le
    exact spec_imp_exists (Usize.mul_spec (by omega))
  replace e := want_call (n := i) (w := .Outer a part s) e hi rfl; obtain ⟨-, p1, v1, ew1, rfl⟩ := e
  dsimp only at h ew1
  replace h := run_bind.1 h; obtain ⟨w2, _, e, h⟩ := h
  replace e := want_call (n := d.cols) (w := .Masks a part s) e rfl rfl; obtain ⟨-, p2, v2, ew2, rfl⟩ := e
  dsimp only at h ew2
  obtain ⟨l, el, hl⟩ := spec_imp_exists (plain_word w1 0#usize (by simp))
  unfold sign.Script.shift_in
  simp only [vec_get _ _ ha, arr_get _ _ hp, vec_get _ _ hs', hd, ep, em, ew1, el, ew2, bind_tc_ok, uncurry_apply_pair]
  split
  · next hf =>
    rw [if_pos hf] at h
    replace h := run_bind.1 h; obtain ⟨⟨x, v⟩, _, e, h⟩ := h
    obtain ⟨j, ej, hj⟩ := succ_word c.done hc.2.2.1
    replace e := early_call (d := d) (v := l) (r := j) e rfl (by rw [← view_side l, hl]; rfl) hj; obtain ⟨p3, ek, rfl⟩ := e
    dsimp only at h ek
    replace h := edit_of h rfl rfl; obtain ⟨ha', hp', hsm, ed⟩ := h
    dsimp only at ha' hp' hsm ed
    obtain ⟨v3, e3, hv3⟩ := vec_push c.tries.val[a.val].parts.val[part.val].early x (by have := hsm.2.2.1; simp [Places.of] at this; omega)
    obtain ⟨v4, e4, hv4⟩ := vec_push c.tries.val[a.val].parts.val[part.val].shift v (by have := hsm.2.2.2; simp [Places.of] at this; omega)
    obtain rfl := ed { c.tries.val[a.val].parts.val[part.val] with early := v3, shift := v4 } (by simp [Places.of, hv3, hv4])
    simp only [ej, ek, vec_mut _ _ ha, arr_mut _ _ hp, e3, bind_tc_ok, uncurry_apply_pair]
    rw [vec_mut _ _ (by simpa using ha)]
    simp only [bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.set_val_eq, List.getElem_set_self]
    rw [arr_mut _ _ (by simpa using hp)]
    simp only [bind_tc_ok, uncurry_apply_pair, Array.set_val_eq, List.getElem_set_self, e4, spec_ok]
    simp [IsScript, Script.of, Try.of, List.map_set]
  · next hf =>
    rw [if_neg hf] at h
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    replace e := places_of e rfl rfl; obtain ⟨ha', hp', rfl, rfl⟩ := e
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    replace e := run_entry.1 e; obtain ⟨hk, e⟩ := e; cases e
    dsimp only [Places.of] at h hk
    obtain ⟨r, er, hr⟩ := spec_imp_exists (plain_word c.tries.val[a.val].parts.val[part.val].fetched.val[s.val] 0#usize (by simp))
    replace h := run_bind.1 h; obtain ⟨v, _, e, h⟩ := h
    replace e := open_dot_call (d := ⟨l, r, d.cols, 1#usize, 1#usize, d.rows⟩) (r := c.done) e (by rw [product_mk, hl, hr]; rfl) rfl
    obtain ⟨p3, ek, rfl⟩ := e
    dsimp only at h ek
    replace h := edit_of h rfl rfl; obtain ⟨ha', hp', hsm, ed⟩ := h
    dsimp only at ha' hp' hsm ed
    obtain ⟨v4, e4, hv4⟩ := vec_push c.tries.val[a.val].parts.val[part.val].shift v (by have := hsm.2.2.2; simp [Places.of] at this; omega)
    obtain rfl := ed { c.tries.val[a.val].parts.val[part.val] with shift := v4 } (by simp [Places.of, hv4])
    simp only [vec_get _ _ hk, er, ek, vec_mut _ _ ha, arr_mut _ _ hp, e4, bind_tc_ok, uncurry_apply_pair, spec_ok]

theorem shift_follows (h64 : Words64) (hc : (Script.of c).Fine) (a part : Usize) :
    Moves (sign.Script.shift c a part) (shift a.val part.val (.of c)) IsScript := by
  intro t h
  have rest (c1 : sign.Script) (hs : Same (.of c) (.of c1)) (h : (do
      on (Build.named a.val 6)
      (List.range c.p.slots.val).forM (shiftIn c.p.flat c.online c.done.val a.val part.val)
      tagged 45 : Grows Unit) (.of c1) = some ((), t)) : (do
        let p ← yedoma.seed_engine.program.runs.Program.named c1.program a sign.OPEN
        let c2 ← sign.Script.shift_loop ⟨0#usize, c1.p.slots⟩ { c1 with program := p } a part
        let i ← rule.SHIFT_ROWS
        let p1 ← yedoma.seed_engine.program.runs.Program.tag c2.program i
        ok { c2 with program := p1 }) ⦃ c' => IsScript c' t ⦄ := by
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    replace e := named_call (i := sign.OPEN) e rfl (by simp [sign.OPEN]); obtain ⟨p, ep, rfl⟩ := e
    replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
    simp only [ep, bind_tc_ok]
    refine spec_bind (Pₘ := fun c' => IsScript c' t1) ?_ ?_
    · refine for_follows _ _ _ _ (by simp [hs.code.1]) e (keeps_shiftIn _ _ _ _ _) ?_
        fun it it' c' e => by simp [sign.Script.shift_loop.body, e]
      intro i it it' c' t' hi e hs' run
      have hs2 : Same (.of c) (.of c') := (hs.trans (t := .of c1) same_rfl).trans hs'
      obtain ⟨e1, e2, e3⟩ := hs2.code
      simp only [List.getElem_range] at run
      simp only [sign.Script.shift_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with shiftIn_follows (hs2.fine hc) a part i (by rw [e1, e2, e3]; exact run) as ⟨c2, h2⟩
      exact ⟨_, rfl, h2⟩
    · rintro c1 rfl
      step with rules.2.1 as ⟨r, hr⟩
      obtain ⟨p, e, rfl⟩ := tagged_call h hr (by norm_num)
      simp [e]
  unfold shift at h; rw [get_bind] at h
  unfold sign.Script.shift
  by_cases hf : c.p.flat = true
  · rw [if_pos hf]
    replace h := (if_pos hf ▸ h :); replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
    refine spec_bind (fetch_follows h64 hc a part false t1 e) ?_
    rintro c1 rfl
    exact rest c1 (keeps_fetch _ _ _ e) h
  · rw [if_neg hf, bind_tc_ok]
    exact rest c (.refl _) (if_neg hf ▸ h :)

end Refine.Yedoma.Sign
