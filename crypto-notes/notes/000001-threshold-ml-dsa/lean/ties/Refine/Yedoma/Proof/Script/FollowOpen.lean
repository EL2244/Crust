import Refine.Yedoma.Proof.Script.FollowMark
/-! # Checks and the openings modulo q follow their steps -/
noncomputable section
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64 Matches)
variable [X : Engine] {c : sign.Script} {t : Script}

theorem checks_follows (number : Usize) : Moves (sign.Script.impl.check c number) (checks number.val (.of c)) IsScript := by
  intro t h
  unfold checks at h; rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := run_need.1 e; obtain ⟨hn, e⟩ := e; cases e
  obtain ⟨i, ei, hi⟩ : ∃ i, sign.CHECK + number = ok i ∧ i.val = 3 + number.val :=
    spec_imp_exists (spec_mono (Usize.add_spec (by simp [sign.CHECK]; scalar_tac)) fun i hi => by simpa [sign.CHECK] using hi)
  obtain ⟨j, ej, hj⟩ : ∃ j, i - 1#usize = ok j ∧ j.val = 2 + number.val :=
    spec_imp_exists (spec_mono (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac)) fun j hj => by scalar_tac)
  obtain ⟨k, ek, hk⟩ : ∃ k, number - 1#usize = ok k ∧ k.val = number.val - 1 :=
    spec_imp_exists (spec_mono (Usize.sub_spec (x := number) (y := 1#usize) (by scalar_tac)) fun j hj => by scalar_tac)
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := named_call (a := c.current) e rfl hj; obtain ⟨p, ep, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨x, _, e, h⟩ := h
  replace e := (on_answers e).2; obtain ⟨p1, ep1, rfl⟩ := e
  replace ep1 : yedoma.seed_engine.program.runs.Program.check p c.done = ok (x, p1) := by
    simp only [Script.of, word_of_val] at ep1; exact ep1
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  cases e
  obtain ⟨a, ea, ha⟩ := spec_imp_exists rules.2.2.2.2.2.2
  have hl : k.val < a.val.length := by simp; omega
  have hr : a.val[k.val].val = 2 ^ (47 + number.val) := by
    have : a.val[k.val].val = (nats a.val)[k.val]! := by simp [nats, List.getElem?_eq_getElem hl]
    rw [this, ha, hk]
    obtain h | h | h : number.val = 1 ∨ number.val = 2 ∨ number.val = 3 := by omega
    all_goals simp [h]
  obtain ⟨p2, e2, rfl⟩ := tagged_call (c := { c with program := p1, check := some x }) h hr (by omega)
  dsimp only at e2
  simp only [sign.Script.impl.check, ei, ej, ep, ep1, ea, ek, arr_get _ _ hl, e2, bind_tc_ok, uncurry_apply_pair, spec_ok]

theorem begin_follows (hc : (Script.of c).Fine) : Follows (sign.Script.begin c) (begin (.of c)) Eq IsScript := by
  intro b t h
  unfold begin at h; rw [get_bind] at h
  obtain ⟨all, el, hall⟩ := spec_imp_exists (living_follows c 0#usize hc.count)
  obtain ⟨rl, erl, -⟩ := spec_imp_exists rules.2.2.2.2.1
  obtain ⟨_, eh, rfl⟩ := spec_imp_exists (holds_spec c.limits rl)
  replace hall : pairs all.val = (Script.of c).living 0 := hall
  rw [← hall] at h
  unfold sign.Script.begin
  simp only [el, alloc.vec.Vec.is_empty, erl, eh, bind_tc_ok, if_true]
  rcases hv : all.val with _ | ⟨⟨a, b⟩, l⟩
  · rw [hv] at h; cases h; simp
  rw [hv] at h
  simp only [pairs, List.map_cons] at h
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
  split
  · next hg => rw [if_pos (show (Script.of c).begun = (Script.of c).gates from congrArg UScalar.val hg)] at h; cases h; simp
  next hg =>
  rw [if_neg (show ¬ (Script.of c).begun = (Script.of c).gates from mt UScalar.eq_of_val_eq hg)] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := run_need.1 e; obtain ⟨hn, e⟩ := e; cases e
  obtain ⟨j, ej, hj⟩ := succ_word c.begun (by simp [Script.of, lanes] at hn; omega)
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  cases e
  replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
  cases h
  obtain ⟨c1, e1, rfl⟩ := spec_imp_exists (checks_follows (c := { c with current := a, begun := j }) 1#usize t
    (by rw [← e]; simp [Script.of, hj]))
  rw [vec_get _ _ (by simp [hv])]
  simp [hv, ej, e1]

theorem due_of {o} (h : due (.of c) = some (o, t)) : t = .of c ∧ (c.check = none ∧ o = none ∨
    ∃ x v, c.check = some x ∧ yedoma.seed_engine.program.runs.Program.verdict c.program x = ok v ∧ o = some v.val) := by
  unfold due at h; rw [get_bind] at h
  cases hx : c.check with
  | none => rw [show (Script.of c).check = none from hx] at h; cases h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | some x =>
    rw [show (Script.of c).check = some x from hx] at h
    obtain ⟨k, _, e, h⟩ := run_map.1 h
    replace e := verdict_call e; obtain ⟨v, e, rfl, rfl⟩ := e
    cases h
    exact ⟨rfl, .inr ⟨x, v, rfl, e, rfl⟩⟩

/-- What a piece of a stage wants. -/
def asked (stage : Stage) (a r first n : ℕ) : Want := match stage with
  | .low => .low a r first n | .band => .band first n | _ => .release a r first n
omit X in
theorem wanted_word (stage : sign.Stage) (a r first n : Usize) :
    ∃ w, sign.wanted stage a r first n = ok w ∧ Want.of w = asked (.of stage) a.val r.val first.val n.val := by
  cases stage <;> exact ⟨_, rfl, rfl⟩
def partsOf (stage : Stage) (a first n : ℕ) (slots : List ℕ) : Grows (List Wire) :=
  slots.foldlM (init := []) fun out r => do
    on (Build.turnTo r)
    if n = 0 then pure out else (out ++ [·]) <$> want .Residue n (asked stage a r first n)
theorem parts_follows (stage : sign.Stage) (slots : Slice Usize) (first n : Usize) (hs : slots.val.length ≤ 32) {l}
    (h : partsOf (.of stage) c.current.val first.val n.val (nats slots.val) (.of c) = some (l, t)) :
    sign.Script.parts c stage slots first n ⦃ v c' => v.val = l ∧ l.length ≤ 32 ∧ IsScript c' t ∧ ∃ p w, c' = { c with program := p, wants := w } ⦄ := by
  refine list_follows _ _ (nats slots.val) (fun k (x : sign.Script × alloc.vec.Vec Wire) y s => x.2.val = y ∧ y.length ≤ k ∧ IsScript x.1 s ∧
    ∃ p w, x.1 = { c with program := p, wants := w }) _ 0#usize _ _ (by simp [nats]) h ⟨rfl, by simp, rfl, _, _, rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, out⟩ _ _ z s - hi e ⟨rfl, hl, rfl, p0, w0, rfl⟩ hk h
    have hi' : i.val < slots.val.length := by simpa using hi
    replace h := run_bind.1 h; obtain ⟨_, _, e1, h⟩ := h
    replace e1 := turn_call (a := slots.val[i.val]) e1 (by simp [nats]); obtain ⟨p, ep, rfl⟩ := e1
    dsimp only at h ep hl
    simp only [sign.Script.parts_loop.body, e, slice_get _ _ hi', ep, bind_tc_ok, uncurry_apply_pair]
    split
    · next hn =>
      rw [if_neg (by scalar_tac)] at h
      obtain ⟨w, _, e1, h⟩ := run_map.1 h
      cases h
      obtain ⟨x, ex, hx⟩ := wanted_word stage c.current slots.val[i.val] first n
      replace e1 := want_call (w := x) e1 rfl (by rw [hx]; simp [nats]); obtain ⟨-, p1, v1, ew, rfl⟩ := e1
      dsimp only at ew
      obtain ⟨v, ev, hv⟩ := vec_push out w (by simp only [lanes]; omega)
      simp only [ex, ew, ev, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hv, by simp; omega, rfl, _, _, rfl⟩
    · next hn =>
      rw [if_pos (by scalar_tac)] at h
      cases h
      exact (spec_ok _).2 ⟨_, rfl, rfl, by omega, rfl, _, _, rfl⟩
  · rintro it it' ⟨_, out⟩ e ⟨rfl, hl, h1, h2⟩
    simp only [sign.Script.parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by simp at hl; omega, h1, h2⟩

/-- The opening of one piece. -/
def openPiece (online : U32) (f done i : ℕ) (parts : List Wire) : Grows Unit := do
  on (Build.turnTo 0)
  if parts ≠ [] then do
    let senders := panel online i (f + 1)
    let u ← on (if parts.length = 1 then Build.open [] parts.head? senders done else Build.openParts parts senders done)
    modify fun s => { s with pieces := s.pieces ++ [u] }
theorem openPiece_follows (h64 : Words64) (hc : (Script.of c).Fine) (i : Usize) (hi : i.val < 32) (parts : Slice Wire)
    (hp : c.pieces.val.length ≤ i.val) {u} (h : openPiece c.online c.p.f.val c.done.val i.val parts.val (.of c) = some (u, t)) :
    sign.Script.open_piece c i parts ⦃ c' => IsScript c' t ∧ c'.pieces.val.length ≤ i.val + 1 ∧ c'.current = c.current ⦄ := by
  have hf : c.p.f.val ≤ 12 := hc.1.sizes.2.1
  obtain ⟨j, ej, hj⟩ := succ_word c.p.f (by omega)
  obtain ⟨_, eu, rfl⟩ := spec_imp_exists (panel_spec h64 c.online i j (.inr hc.2.1) (by omega))
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := turn_call (a := 0#usize) e rfl; obtain ⟨p, ep, rfl⟩ := e
  unfold sign.Script.open_piece
  simp only [ej, eu, ep, hj, bind_tc_ok]
  rcases hv : parts.val with _ | ⟨w, l⟩
  · rw [hv] at h; cases h
    rw [if_neg (by scalar_tac +split), if_neg (by scalar_tac +split)]
    exact (spec_ok _).2 ⟨rfl, by simp; omega, rfl⟩
  rw [if_pos (by simp [hv])] at h
  replace h := run_bind.1 h; obtain ⟨x, _, e, h⟩ := h
  obtain ⟨v, ev, hv'⟩ := vec_push c.pieces x (by simp only [lanes]; omega)
  split
  · next h1 =>
    have h1' : parts.val.length = 1 := by scalar_tac
    rw [if_pos h1', show parts.val.head? = some w by simp [hv]] at e
    obtain ⟨p2, e2, rfl⟩ := open_call (r := c.done) e rfl
    cases h
    rw [slice_get _ _ (by simp [hv])]
    dsimp only at e2
    simp only [hv, List.getElem_cons_zero, UScalar.ofNatCore_val_eq, form_linear, e2, ev, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨by simp [IsScript, Script.of, hv'], by simp [hv']; omega, trivial⟩
  · next h1 =>
    have h1' : parts.val.length ≠ 1 := by scalar_tac
    rw [if_neg h1'] at e
    obtain ⟨p2, e2, rfl⟩ := (on_answers e).2
    cases h
    simp only [word_of_val, slice_of_val] at e2
    have h2 : parts.len > 1#usize := by have : parts.val.length ≠ 0 := by simp [hv]
                                        scalar_tac
    simp only [if_pos h2, yedoma.seed_engine.program.Program.open_parts, e2, ev, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨by simp [IsScript, Script.of, hv'], by simp [hv']; omega, trivial⟩

omit X in
theorem stage_eq (a b : sign.Stage) : sign.Stage.Insts.CoreCmpPartialEqStage.eq a b ⦃ r => b = .Band ∨ b = .Release → (r = true ↔ Stage.of a = .of b) ⦄ := by
  unfold sign.Stage.Insts.CoreCmpPartialEqStage.eq
  cases a <;> cases b <;> simp [Stage.of, read_discriminant, sign.Stage.read_discriminant, lift]
/-- One piece of an opening. -/
def pieceOf (stage : Stage) (total parts a : ℕ) (online : U32) (f done : ℕ) (slots : List ℕ) (i : ℕ) : Grows Unit := do
  openPiece online f done i (← partsOf stage a (cut total i parts) (cut total (i + 1) parts - cut total i parts) slots)
theorem keeps_partsOf (stage a first n slots) : Keeps (partsOf stage a first n slots) :=
  .foldlM (fun _ _ => (Keeps.on _).bind fun _ => .ite (.pure _) (keeps_want ..).map) _ _
theorem keeps_pieceOf (stage total parts a online f done slots i) : Keeps (pieceOf stage total parts a online f done slots i) :=
  (keeps_partsOf _ _ _ _ _).bind fun _ => (Keeps.on _).bind fun _ => .ite ((Keeps.on _).bind fun _ => .modify fun _ => same_rfl) (.pure _)

theorem opens_follows (h64 : Words64) (hc : (Script.of c).Fine) (stage : sign.Stage) (total : Usize) :
    Moves (sign.Script.open c stage total) (opens (.of stage) total.val (.of c)) IsScript := by
  intro t h
  have rest (slots : alloc.vec.Vec Usize) (hs : slots.val.length ≤ 32) (h : (do
      need (total.val < lanes)
      on (Build.named c.current.val 6)
      modify ({ · with pieces := [] })
      (List.range c.p.t.val).forM (pieceOf (.of stage) total.val c.p.t.val c.current.val c.online c.p.f.val c.done.val (nats slots.val))
      on (Build.tag 0#u64)
      modify ({ · with stage := .of stage }) : Grows Unit) (.of c) = some ((), t)) : (do
        let p ← yedoma.seed_engine.program.runs.Program.named c.program c.current sign.OPEN
        let v ← alloc.vec.Vec.clear Global c.pieces
        let c1 ← sign.Script.open_loop ⟨0#usize, c.p.t⟩ { c with program := p, pieces := v } stage total c.p.t slots
        let p1 ← yedoma.seed_engine.program.runs.Program.tag c1.program 0#u64
        ok { c1 with program := p1, stage }) ⦃ c' => IsScript c' t ⦄ := by
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    replace e := run_need.1 e; obtain ⟨hn, e⟩ := e; cases e
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    replace e := named_call (a := c.current) (i := sign.OPEN) e rfl (by simp [sign.OPEN]); obtain ⟨p, ep, rfl⟩ := e
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    cases e
    replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
    have ht : c.p.t.val ≤ 31 := by have := hc.1.sizes; simp only [Script.of, Profile.of] at this; omega
    simp only [ep, alloc.vec.Vec.clear, bind_tc_ok]
    refine spec_bind (Pₘ := fun c' => IsScript c' t1) ?_ ?_
    · rw [forM_as_fold] at e
      refine range_follows _ _ (fun k x _ s => IsScript x s ∧ Same (.of c) s ∧ x.current = c.current ∧ x.pieces.val.length ≤ k) _ _ _ rfl e
        ⟨rfl, same_rfl, rfl, by simp⟩ ?_ fun it it' x e0 h => by
          simp only [sign.Script.open_loop.body, e0, bind_tc_ok, uncurry_apply_pair, spec_ok]; exact ⟨_, rfl, h.1⟩
      rintro i it it' x _ _ _ s hi e0 ⟨rfl, hx, ec, hp⟩ run
      obtain ⟨e1, e2, e3⟩ := hx.code
      obtain ⟨a, ea, ha⟩ := spec_imp_exists (cut_word h64 total i c.p.t hn (by omega) (by omega))
      obtain ⟨j, ej, hj⟩ := succ_word i (by omega)
      obtain ⟨b, eb, hb⟩ := spec_imp_exists (cut_word h64 total j c.p.t hn (by omega) (by omega))
      have := cut_le total.val i.val c.p.t.val hi
      obtain ⟨n, en, hn', -⟩ := spec_imp_exists (Usize.sub_spec (x := b) (y := a) (by rw [ha, hb, hj]; exact this))
      have keep := keeps_pieceOf _ _ _ _ _ _ _ _ _ run
      obtain ⟨l, s1, r1, r2⟩ := run_bind.1 run
      obtain ⟨⟨v, x1⟩, ev, rfl, hl, rfl, p1, w1, rfl⟩ := spec_imp_exists (parts_follows (c := x) stage (alloc.vec.Vec.deref slots) a n
        (by simpa [alloc.vec.Vec.deref] using hs) (by rw [ec, hn', ha, hb, hj]; simpa [alloc.vec.Vec.deref] using r1))
      obtain ⟨x2, ex, rfl, hp2, ec2⟩ := spec_imp_exists (openPiece_follows (c := { x with program := p1, wants := w1 }) h64
        ((hx.trans (keeps_partsOf _ _ _ _ _ r1)).fine hc) i (by omega) (alloc.vec.Vec.deref v) hp
        (by rw [← e1, ← e2, ← e3] at r2; simpa [alloc.vec.Vec.deref] using r2))
      simp only [sign.Script.open_loop.body, e0, ea, ej, eb, en, ev, ex, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, hx.trans keep, ec2.trans ec, hp2⟩
    · rintro c1 rfl
      replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
      replace e := tag_call e; obtain ⟨p, e, rfl⟩ := e
      cases h
      simp only [e, bind_tc_ok, spec_ok]
      rfl
  unfold opens at h; rw [get_bind] at h
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (stage_eq stage .Band)
  replace hb := hb (.inl rfl)
  unfold sign.Script.open
  simp only [eb, bind_tc_ok]
  split
  · next h1 =>
    replace h := (if_pos (hb.1 h1) ▸ h :)
    refine spec_bind (Pₘ := fun v => v.val = [0#usize]) (by simp [lift, Array.to_slice, alloc.slice.Slice.into_vec]) fun v hv => ?_
    exact rest v (by simp [hv]) (by rw [hv]; exact h)
  · next h1 =>
    replace h := (if_neg (mt hb.2 h1) ▸ h :)
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    obtain ⟨_, _, e, e'⟩ := run_map.1 e
    cases e'
    obtain ⟨ha, rfl, rfl⟩ := attempt_of (a := c.current) e rfl
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (slots_word h64 c.tries.val[c.current.val].facts)
    simp only [vec_get _ _ ha, ev, bind_tc_ok]
    refine rest v ?_ (by rw [hv]; exact h)
    have hf := hc.fits ha
    have := hc.1.slots
    have hl := congrArg List.length hv
    have := List.length_filter_le (fun s => decide (s = 0 ∨ s = (Facts.of c.tries.val[c.current.val].facts).long.1 ∨
      s = (Facts.of c.tries.val[c.current.val].facts).long.2)) (List.range (max (Facts.of c.tries.val[c.current.val].facts).long.1
        (Facts.of c.tries.val[c.current.val].facts).long.2 + 1))
    have h1 := hf.2.2.2.2
    simp only [nats, List.length_map, Facts.slots, List.length_range, Script.of] at *
    omega

end Refine.Yedoma.Sign
