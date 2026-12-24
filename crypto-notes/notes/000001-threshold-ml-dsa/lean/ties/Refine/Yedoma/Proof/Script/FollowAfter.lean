import Refine.Yedoma.Proof.Script.FollowOpen
/-! # The steps after a check and the first step on a side follow their steps -/
noncomputable section
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64 Matches)
variable [X : Engine] {c : sign.Script} {t : Script} {S : Type}

theorem single_word (c : sign.Script) : sign.Script.single c = ok (decide (Script.of c).single) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (single_follows c)
  rw [e]; congr 1
  exact Bool.eq_iff_iff.2 (by simpa using hb)
theorem sealLow_follows (c : sign.Script) (b) : Moves (sign.Script.seal_low c b) (sealLow b (.of c)) IsScript := by
  intro t h
  obtain ⟨r, er, -⟩ := spec_imp_exists (show sealed.SEAL_LOW ⦃ _ => True ⦄ by unfold sealed.SEAL_LOW; step)
  obtain ⟨_, eh, rfl⟩ := spec_imp_exists (holds_spec c.limits r)
  simp only [sign.Script.seal_low, profile_sealed, er, eh, bind_tc_ok, decide_eq_true_eq, if_true]
  rw [sealLow, get_bind, run_ite] at h
  split at h
  · next q =>
    obtain ⟨-, p, e, rfl⟩ := on_changes h
    rw [if_pos (show (Profile.of c.p).Sealed from q.1), if_pos (show c.p.flat = true from q.2.1), if_pos (show c.p.fixed = true from q.2.2),
      show yedoma.seed_engine.program.sealed.Program.seal c.program b = ok p from e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · next q =>
    cases h
    repeat' split
    all_goals first | exact (spec_ok _).2 rfl | exact absurd ⟨‹_›, ‹_›, ‹_›⟩ q
theorem after_follows (h64 : Words64) (hc : (Script.of c).Fine) (number : Usize) :
    Moves (sign.Script.after c number) (after number.val (.of c)) IsScript := by
  intro t h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  cases e
  rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨o, _, e, h⟩ := h
  replace e := due_of (c := { c with stage := .Check number }) e; obtain ⟨rfl, e⟩ := e
  have hw : sign.Script.waits { c with stage := .Check number } = ok (decide (∃ v ∈ o, c.done.val < v)) := by
    obtain ⟨e, rfl⟩ | ⟨x, v, e, ev, rfl⟩ := e
    · dsimp only at e; simp [sign.Script.waits, e]
    · dsimp only at e ev; simp [sign.Script.waits, e, ev]
  unfold sign.Script.after
  simp only [hw, bind_tc_ok, decide_eq_true_eq]
  split
  · next h1 => replace h := (if_pos h1 ▸ h :); cases h; exact (spec_ok _).2 rfl
  next h1 =>
  replace h := (if_neg h1 ▸ h :)
  split
  · next h2 =>
    subst h2
    replace h := (if_pos rfl ▸ h :)
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    cases e
    replace h := run_bind.1 h; obtain ⟨_, t0, e0, h⟩ := h
    replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
    replace h := run_bind.1 h; obtain ⟨_, t2, e', h⟩ := h
    have hs := ((keeps_sealLow _ e0).trans (keeps_opens _ _ e)).trans (keeps_sealLow _ e')
    have hc1 : (Script.of { c with stage := .Check 1#usize, spend_gate := true }).Fine := hc
    refine spec_bind (sealLow_follows { c with stage := .Check 1#usize, spend_gate := true } true t0 e0) ?_
    rintro c0 rfl
    refine spec_bind (opens_follows h64 ((keeps_sealLow _ e0).fine hc1) .Low profile.LOW t1
      (by rw [show profile.LOW.val = 1536 by simp [profile.LOW]]; exact e)) ?_
    rintro c2 rfl
    refine spec_bind (sealLow_follows c2 false t2 e') ?_
    rintro c1 rfl
    have e1 : c1.p = c.p := (Same.code (c := { c with stage := .Check 1#usize, spend_gate := true }) hs).1
    have e2 : (Script.of c1).single ↔ (Script.of c).single := hs.single
    simp only [single_word, bind_tc_ok, decide_eq_true_eq, e1, e2]
    by_cases h3 : c.p.flat = true ∧ (Script.of c).single
    · rw [if_pos h3.1, if_pos h3.2]
      exact afterwards_follows (hs.fine hc1) 1#usize t (if_pos h3 ▸ h :)
    · replace h := (if_neg h3 ▸ h :); cases h
      split
      · rw [if_neg (by tauto)]; exact (spec_ok _).2 rfl
      · exact (spec_ok _).2 rfl
  next h2 =>
  replace h := (if_neg (fun e : number.val = 1 => h2 (by scalar_tac)) ▸ h :)
  have hc1 : (Script.of { c with stage := .Check number }).Fine := hc
  have hN : sign.NONCE.val = 1280 := by simp [sign.NONCE]
  have last (h : opens .release 1280 (.of { c with stage := .Check number }) = some ((), t)) :=
    opens_follows h64 hc1 .Release sign.NONCE t (by rw [hN]; exact h)
  cases hk : c.count with
  | Closed => simp only [Script.of, hk, Tally.of] at h last; simpa only [sign.in_doubt, bind_tc_ok, hk] using last h
  | Decided => simp only [Script.of, hk, Tally.of] at h last; simpa only [sign.in_doubt, bind_tc_ok, hk] using last h
  | Band sure doubt =>
    simp only [sign.in_doubt, bind_tc_ok]
    split
    · next h3 =>
      obtain rfl : number = 2#usize := UScalar.eq_of_val_eq h3
      rw [← hk]
      refine opens_follows h64 hc1 .Band doubt.len t ?_
      simp only [Script.of, hk, Tally.of] at h ⊢
      simpa [nats, Stage.of] using h
    · next h3 =>
      rw [← hk]
      refine last ?_
      rw [← h]
      refine congrFun ?_ _
      simp only [Script.of, hk, Tally.of]
      split
      · next _ h4 => exact absurd h4 h3
      · rfl

theorem counted_follows (h64 : Words64) (hc : (Script.of c).Fine) (goes : Bool) {P : Prop} (hP : goes = true ↔ P) (number : Usize) :
    Follows (sign.Script.counted c goes number) (counted P number.val (.of c)) Eq IsScript := by
  intro b t h
  unfold counted at h
  unfold sign.Script.counted
  split
  · next h1 =>
    replace h := (if_pos (hP.1 h1) ▸ h :)
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    obtain ⟨c1, e1, rfl⟩ := spec_imp_exists (checks_follows number _ e)
    replace h := run_bind.1 h; obtain ⟨_, _, e', h⟩ := h
    obtain ⟨c2, e2, rfl⟩ := spec_imp_exists (after_follows h64 ((keeps_checks _ e).fine hc) number _ e')
    cases h
    simp [e1, e2]
  next h1 =>
  replace h := (if_neg (mt hP.2 h1) ▸ h :)
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  cases e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := attempt_of (a := c.current) e rfl; obtain ⟨ha, rfl, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, s1, e, h⟩ := h
  have hs : Same (.of c) s1 := by cases e; exact same_set (by simpa [Script.of] using ha) (by simp [Script.of])
  obtain rfl : s1 = .of { c with tries := c.tries.set c.current { c.tries.val[c.current.val] with alive := false } } := by
    cases e; simp [Script.of, Try.of, List.map_set]
  replace h := run_bind.1 h; obtain ⟨more, _, e', h⟩ := h
  obtain ⟨⟨_, c1⟩, e1, rfl, rfl⟩ := spec_imp_exists (begin_follows (hs.fine hc) _ _ e')
  simp only [sign.Script.pass_on, vec_mut _ _ ha, e1, bind_tc_ok, uncurry_apply_pair]
  split
  · next h2 =>
    replace h := (if_pos h2 ▸ h :)
    replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl⟩ := spec_imp_exists (after_follows h64 ((keeps_begin e').fine (hs.fine hc)) 1#usize _ e2)
    cases h
    simp [e3, h2]
  · next h2 =>
    replace h := (if_neg h2 ▸ h :)
    cases h
    simpa using h2

/-- The first step on one part. -/
def enterOn (flat : Bool) (x : ℕ × ℕ) : Grows Unit := do
  if x.2 = 1 then do
    need ((← get).spend.length < lanes)
    modify fun s => { s with spend := s.spend ++ [x.1] }
  if flat then shift x.1 x.2 else fetch x.1 x.2 true
theorem keeps_enterOn (flat x) : Keeps (enterOn flat x) :=
  have h : Keeps (if flat then shift x.1 x.2 else fetch x.1 x.2 true) := .ite (keeps_shift ..) (keeps_fetch ..)
  .ite (Keeps.get.bind fun _ => (Keeps.need _).bind fun _ => (Keeps.modify fun _ => same_rfl).bind fun _ => h) h
theorem enter_follows (h64 : Words64) (hc : (Script.of c).Fine) (side : Usize) :
    Moves (sign.Script.enter c side) (enter side.val (.of c)) IsScript := by
  intro t h
  unfold enter at h; rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
  obtain ⟨all, el, hall⟩ := spec_imp_exists (living_follows c side hc.count)
  have hs : Same (.of c) t1 := Keeps.forM (keeps_enterOn c.p.flat) _ e
  unfold sign.Script.enter
  simp only [el, bind_tc_ok]
  refine spec_bind (Pₘ := fun c' => IsScript c' t1) ?_ ?_
  · rw [← hall] at e
    refine for_follows _ (enterOn c.p.flat) _ _ (by simp) e (keeps_enterOn _) ?_ fun it it' c' e => by simp [sign.Script.enter_loop.body, e]
    intro i it it' c' t' hi e hs run
    have hi' : i.val < all.val.length := by simpa using hi
    obtain ⟨a, b, hy⟩ : ∃ a b, all.val[i.val] = (a, b) := ⟨_, _, rfl⟩
    simp only [List.getElem_map, hy] at run
    unfold enterOn at run
    have rest (c1 : sign.Script) (hs : Same (.of c) (.of c1))
        (run : (if c.p.flat then shift a.val b.val else fetch a.val b.val true) (.of c1) = some ((), t')) :
        (if c1.p.flat then (do let c2 ← sign.Script.shift c1 a b; ok (ControlFlow.cont (it', c2)))
          else do let c2 ← sign.Script.fetch c1 a b true; ok (ControlFlow.cont (it', c2)) :
            Result (ControlFlow (Span × sign.Script) sign.Script)) ⦃ r => ∃ c'', r = .cont (it', c'') ∧ IsScript c'' t' ⦄ := by
      rw [hs.code.1]
      split
      · next hf => exact spec_bind (shift_follows h64 (hs.fine hc) a b _ (if_pos hf ▸ run :)) fun c2 h2 => (spec_ok _).2 ⟨_, rfl, h2⟩
      · next hf => exact spec_bind (fetch_follows h64 (hs.fine hc) a b true _ (if_neg hf ▸ run :)) fun c2 h2 => (spec_ok _).2 ⟨_, rfl, h2⟩
    simp only [sign.Script.enter_loop.body, e, vec_get _ _ hi', hy, bind_tc_ok, uncurry_apply_pair]
    split
    · next hb =>
      subst hb
      replace run := (if_pos rfl ▸ run :)
      replace run := run_bind.1 run; obtain ⟨_, _, e1, run⟩ := run
      cases e1
      replace run := run_bind.1 run; obtain ⟨_, _, e1, run⟩ := run
      replace e1 := run_need.1 e1; obtain ⟨hn, e1⟩ := e1; cases e1
      replace run := run_bind.1 run; obtain ⟨_, _, e1, run⟩ := run
      cases e1
      obtain ⟨v, ev, hv⟩ := vec_push c'.spend a (by simpa [Script.of, nats] using hn)
      simp only [ev, bind_tc_ok]
      exact rest { c' with spend := v } (hs.trans same_rfl) (by rw [← run]; simp [Script.of, hv, nats])
    · next hb =>
      simp only [bind_tc_ok]
      exact rest c' hs (if_neg (fun e : b.val = 1 => hb (by scalar_tac)) ▸ run :)
  rintro c1 rfl
  have last (c2 : sign.Script) (e2 : c2.p = c.p) (h : t = { Script.of c2 with stage := if c.p.flat then .shift side.val else .fetch side.val }) :
      (if c2.p.flat then ok { c2 with stage := .Shift side } else ok { c2 with stage := .Fetch side }) ⦃ c' => IsScript c' t ⦄ := by
    rw [h, ← e2]; split <;> exact (spec_ok _).2 rfl
  rw [hs.code.1]
  by_cases h3 : c.p.flat = true ∧ side.val = 1
  · rw [if_pos h3.1, if_pos (UScalar.eq_of_val_eq h3.2)]
    replace h := (if_pos h3 ▸ h :)
    replace h := run_bind.1 h; obtain ⟨_, _, e1, h⟩ := h
    refine spec_bind (afterwards_follows (hs.fine hc) 0#usize _ e1) ?_
    rintro c2 rfl
    exact last c2 (hs.trans (keeps_afterwards _ e1)).code.1 (by cases h; rfl)
  · replace h := (if_neg h3 ▸ h :)
    have : (if c.p.flat then (if side = 1#usize then sign.Script.late c1 0#usize else ok c1) else ok c1) = ok c1 := by
      split
      · next hf => rw [if_neg fun e => h3 ⟨hf, congrArg UScalar.val e⟩]
      · rfl
    rw [this, bind_tc_ok]
    exact last c1 hs.code.1 (by cases h; rfl)

end Refine.Yedoma.Sign
