import Cost.Proof.Nilas.Moves
/-! # Nilas on the machine: Offers, other signatures, corruptions, and the whole host -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_up ev_sf ev_ff ev_both ev_at ev_fst)
variable {E : Library} {v w : Val} {c : Code} {m L U : ℕ} (P : Params) [Ok P]

omit [Ok P] in
theorem key_part {x : (stock L).PK × (stock L).SK} (h : Ev E v x keyPair c m) : Ev E v x asCode c m := h.as fun _ u => u.1
omit [Ok P] in
theorem offer_host (a p C i) (s : State P (stock L)) : host P (stock L) a (.offer p C i) s = s.keys[p]?.elim (pure (.error .malformed, s)) fun k =>
    if p ∉ s.corrupt ∧ C.Ok ∧ C.t = P.T ∧ C.key i = some k.1 then sample P.share >>= fun y => sample (unif Seed) >>= fun op =>
      lift P (stock L) (offer P a p C i y op) >>= fun x => pure (.ok x.2, { s with runs := update s.runs s.next (some x.1), next := s.next + 1 })
    else pure (.error .malformed, s) := by
  simp only [host]; split <;> rename_i h <;> conv_rhs => rw [h]
  all_goals rfl
omit [Ok P] in
theorem other_host (a p ctx M) (s : State P (stock L)) : host P (stock L) a (.other p ctx M) s = s.keys[p]?.elim (pure (none, s)) fun _ =>
    if p ∉ s.corrupt ∧ ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M then signBy P (stock L) p (formatted ctx M) >>= fun y => pure (y, s) else pure (none, s) := by
  simp only [host]; split <;> rename_i h <;> conv_rhs => rw [h]
  all_goals rfl
omit [Ok P] in
theorem corrupt_host (a p) (s : State P (stock L)) : host P (stock L) a (.corrupt p) s = s.keys[p]?.elim (pure (none, s)) fun k =>
    pure (some (k.2, (List.range s.next).filterMap fun ℓ => (s.runs ℓ).filter (·.p = p)), { s with corrupt := p :: s.corrupt }) := by
  simp only [host]; split <;> rename_i h <;> conv_rhs => rw [h]
  all_goals rfl
variable (hU : U < 2 ^ 64)
include hU
theorem offer_move : Made 40000 fun c => ∀ L p C i, Plays P U c (L := L) (.offer p C i) := by
  have : Sized (.num U) 65 := ⟨size_nat hU⟩
  apply Exists.intro
  refine ⟨fun L p C i g σ hσ a s u w q t => ?_, ?_⟩
  · let x : Move P (stock L) := .offer p C i
    have e : (code x).size = Nat.size 1 + 1 + ((code p).size + ((code C).size + (code i).size + 1) + 1) + 1 := rfl
    have e' : (code (p, C, i)).size = (code p).size + ((code C).size + (code i).size + 1) + 1 := rfl
    let v := pair (code x) (pair u w)
    have S : Var v s (state U) atState 3 := ⟨fun _ => ⟨_, _, rfl, t, le_rfl⟩⟩
    have aP : Var v p (sized (code x).size) atRun 5 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, by change (code p).size ≤ _; omega⟩, le_rfl⟩⟩
    have n := ev_next (S.out lib) hU
    have n' : Ev lib v U (sized 65) (.num U) 65 := ev_num U 65 (size_nat hU)
    have t0 := (Ev.want (E := lib) (v := v) (e := U ≤ min s.next U) (r := sized 2)).test (p' := U ≤ s.next) (by simp)
    change Ex lib 0 _ v ((if U ≤ s.next then pure (.error .state, s) else host P (stock L) a (.offer p C i) s).via onFull) _ _ _
    rw [offer_host]
    refine Ex.mono (r := both (sized (2 ^ 16)) (state U)) (via_if t0 (fun _ => via_pure (refuse inferInstance (S.out _))) fun h0 =>
      via_opt (ev_at (ev_keys (S.out lib)) (aP.out lib)) (fun _ => via_pure (refuse inferInstance (S.out _))) fun k hk => by
        have S' : Ev lib (pair v k.w) s (state U) _ _ := Ev.want
        have a1 := ev_corrupt S'
        have a2 : Ev lib (pair v k.w) (C.Ok ∧ C.t = P.T ∧ C.key i = some k.a.1) (sized 2) (.comp (seat_made P).code
            (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))
              (.comp .fst .snd)))) _ :=
          evAfter ((seat_made P).spec lib L C i k.a.1 (code x).size (by omega) (by omega)) (by rw [k.ok.1]; rfl)
        exact via_if (Ev.want (r := sized 2)) (fun h1 => via_then (x := sample P.share) ((Ok.share (P := P)).spec _ _ _ _) fun y =>
          via_then (x := sample (unif Seed)) (r := sized 386)
            (show Ex lib 0 _ _ (sample (unif Seed)) _ _ _ from Ex.mono inferInstance (fun _ _ => id) (show _ ≤ 5000 by decide +kernel)) fun z =>
          via_then (ex_lift (j := (code x).size) (step_after ((offer_made P).spec L _ a p C i _ _ _ _ u (small_party t hk) ⟨h1.2.1, h1.2.2.1⟩ (by
              have h := h1.2.2.2; have := h1.2.1.2.2.1; have := h1.2.1.2.2.2.2
              unfold Committee.key at h; split_ifs at h with u
              have := (List.getElem?_eq_some_iff.1 h).1; omega) y.ok z.ok q)
            (c' := .pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (.pair (.pair (.comp .snd .fst) .snd)
              (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))) rfl (by omega))) fun r => by
            let v' := pair (pair (pair (pair v k.w) y.w) z.w) r.w
            have S'' : Ev lib v' s (state U) _ _ := Ev.want
            have l : min s.next U = s.next := min_eq_left (not_le.1 h0).le
            have n := (ev_next S'' hU).as (e' := s.next) (r' := sized 65) fun _ i => l ▸ i
            have n1 : Ev lib v' (s.next + 1) (sized _) _ _ := Ev.wantCode
            exact via_pure (accept (⟨_, _, rfl, r.ok.2, le_rfl⟩ : Ev lib v' r.a.2 _ (.comp .snd .snd) 3) (ev_state S'' (ev_corrupt S'')
              (put_run S'' n (⟨_, _, rfl, r.ok.1, le_rfl⟩ : Ev lib v' r.a.1 _ (.comp .fst .snd) 3))
              (n1.as fun _ i => by rwa [min_eq_left (show s.next + 1 ≤ U from not_le.1 h0)]) fun ℓ hl =>
                (update_of_ne (by omega) ..).trans (t.2.2.2.2 ℓ hl)))) fun _ => via_pure (refuse inferInstance S'))
      (fun _ _ t => ⟨wide_reply P t.1, t.2⟩) (le_trans ?_ ((lift_le g σ (code x).size).trans (Nat.le_add_right ..)))
    generalize liftFee g (code x).size = y; generalize (code x).size = j; generalize toll g (j + 2 ^ 19) = z
    norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
omit hU in
theorem other_move (hr : ReservedCode) : Made 2600 fun c => ∀ U L p ctx M, Plays P U c (L := L) (.other p ctx M) := by
  have hR := hr P.T (Ok.T (P := P))
  apply Exists.intro
  refine ⟨fun U L p ctx M g σ hσ a s u w q t => ?_, ?_⟩
  · let x : Move P (stock L) := .other p ctx M
    have e : (code x).size = Nat.size 7 + 1 + ((code p).size + ((code ctx).size + (code M).size + 1) + 1) + 1 := rfl
    have e' : (code (ctx, M)).size = (code ctx).size + (code M).size + 1 := rfl
    let v := pair (code x) (pair u w)
    have S : Var v s (state U) atState 3 := ⟨fun _ => ⟨_, _, rfl, t, le_rfl⟩⟩
    have aP : Var v p (sized (code x).size) atRun 5 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, by change (code p).size ≤ _; omega⟩, le_rfl⟩⟩
    have aC : Var v ctx (sized (code ctx).size) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩⟩
    have aM : Var v M (sized (code M).size) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩⟩
    have none' {v c m} (h : Ev lib v s (state U) c m) : Ev lib v ((none : Option Sig), s) (both (sized (2 ^ 16)) (state U)) (.pair (.num 0) c) (1 + m + 1) :=
      ev_both ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ h
    change Ex lib 0 _ v ((host P (stock L) a (.other p ctx M) s).via onFull) _ _ _
    rw [other_host]
    refine Ex.mono (r := both (sized (2 ^ 16)) (state U)) (via_opt (k := fun _ => _) (ev_at (ev_keys (S.out lib)) (aP.out lib))
      (fun _ => via_pure (none' (S.out _))) fun k hk => by
        have S' : Ev lib (pair v k.w) s (state U) _ _ := Ev.want
        have a1 := ev_corrupt S'
        have a2 : Ev lib (pair v k.w) (Reserved P.T ctx M) (sized 2) (.comp hR.code (.comp .snd (.comp .snd (.comp .fst .fst)))) _ :=
          evAfter (hR.spec lib ctx M) rfl
        have a3 := (Ev.want (E := lib) (v := pair v k.w) (e := p ∉ s.corrupt ∧ ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M) (r := sized 2)).le
          (n := 6000 + 40 * (code x).size) (by have := wd_le (code ctx).size; generalize wd (code ctx).size = y at *; norm_num [wd_eq, size_log]; omega)
        exact via_if a3 (fun _ => via_then (ex_sign hσ (a := (code ctx).size + (code M).size + 16) (k := (code x).size + 2 ^ 19) ((Ev.want (e := p) (r := sized (code x).size)).tight
          (size_nat (small_party t hk))) ((Ev.want (e := ctx)).via (Ev.want (e := M)) (format_made.spec lib ctx M _ _)) (by omega)) fun y =>
            via_pure (ev_both (ev_snd y.ok) (ev_up S'))) fun _ => via_pure (none' S'))
      (fun _ _ t => ⟨wide_reply P t.1, t.2⟩) (le_trans ?_ ((lift_le g σ (code x).size).trans (Nat.le_add_right ..)))
    have := hσ (show (code ctx).size + (code M).size + 16 + 34 ≤ (code x).size + 2 ^ 16 by omega)
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem corrupt_move : Made 1200 fun c => ∀ L p, Plays P U c (L := L) (.corrupt p) := by
  apply Exists.intro
  refine ⟨fun L p g σ hσ a s u w q t => ?_, ?_⟩
  · let x : Move P (stock L) := .corrupt p
    have e : (code x).size = Nat.size 8 + 1 + (code p).size + 1 := rfl
    let v := pair (code x) (pair u w)
    have S : Var v s (state U) atState 3 := ⟨fun _ => ⟨_, _, rfl, t, le_rfl⟩⟩
    have aP : Var v p (sized (code x).size) (.comp .snd .fst) 3 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, by change (code p).size ≤ _; omega⟩, le_rfl⟩⟩
    change Ex lib 0 _ v ((host P (stock L) a (.corrupt p) s).via onFull) _ _ _
    rw [corrupt_host]
    refine Ex.mono (r := leaves P U x) (via_opt (ev_at (ev_keys (S.out lib)) (aP.out lib))
      (fun _ => via_pure (c := .pair (.num 0) atState) ⟨_, 5, rfl, ⟨wide_reply P (b := 1) ⟨rfl, le_rfl⟩, t⟩, le_rfl⟩) fun k hk => by
        have S' : Ev lib (pair v k.w) s (state U) _ _ := Ev.want
        have a0 := (Ev.want (E := lib) (v := pair v k.w) (e := p) (r := sized (code x).size)).tight (size_nat (small_party t hk))
        have a1 := a0.via S' fun y z y' z' => shown_made.spec lib P L U s p y z hU y' z'
        have a2 := sized_of_code (b := replyBits U x) (code_some (code_pair (code_snd (key_part (ev_snd k.ok))) (code_of_sized a1))) (by
          have := a1.bound; have := size_seed k.a.2.1; have := size_pair k.ok.2
          have : U * ((P.cap + 1) * 2 ^ 27) = U * ((P.cap + 1) * 2 ^ 26) * 2 := by ring
          change 2 + ((code k.a.2.1).size + (code k.a.2.2).size + 1 +
            (code (((List.range s.next).filterMap fun ℓ => (s.runs ℓ).filter (·.p = p)).map view)).size + 1) + 1 ≤ _
          simp only [replyBits, isCorrupt, x, if_true]; omega)
        exact via_pure ((ev_both a2 (ev_state S' ((ev_corrupt S').insert a0 (by simp)) (ev_runs S') (ev_next S' hU) t.2.2.2.2)).as fun _ => id))
      (fun _ _ => id) ?_
    have := lift_le g σ (code x).size
    change _ ≤ playFee g σ (code x).size + U * ((P.cap + 1) * 2 ^ 12)
    omega
  · exact Sized.out.trans (by decide +kernel)
omit hU in
theorem hostCode (hr : ReservedCode) : HostCode P := fun U hU => by
  refine ⟨pick (.comp .fst .fst) [.id, (offer_move P hU).code, (open_move P hU).code, (commit_move P hU).code, (finish_move P hU).code,
    (reveal_move P hU).code, (answer_move P hU).code, (other_move P hr).code, (corrupt_move P hU).code] 0, fun L g σ a s u w x hσ hx q t => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have fin (k : ℕ) {c cs} (h : Plays P U c x) (e : (code x).fst = num k) (hk : k ≤ 8) (hc : cs[k]? = some c) := (Ex.pick (tag := .comp .fst .fst) (v := pair (code x) (pair u w)) (m := 3)
    (congrArg (fun y => (pure (y, 3) : Run _)) e) hc (h g σ hσ a s u w q t)).mono (fun _ _ => id) (show _ ≤ hostFee g σ (code x).size +
      if isCorrupt x then U * ((P.cap + 1) * 2 ^ 12) else 0 by
        have := play_le g σ (code x).size; have := Nat.size_le.2 (show k < 2 ^ 4 by omega)
        have := Nat.mul_le_mul (show k + 1 ≤ 9 by omega) (show 3 + 3 * k.size + 6 ≤ 21 by omega); omega)
  cases x
  · cases hx rfl
  · exact fin 1 ((offer_move P hU).spec _ _ _ _) rfl (by decide) rfl
  · exact fin 2 ((open_move P hU).spec _ _ _ _ _ _ _) rfl (by decide) rfl
  · exact fin 3 ((commit_move P hU).spec _ _) rfl (by decide) rfl
  · exact fin 4 ((finish_move P hU).spec _ _ _) rfl (by decide) rfl
  · exact fin 5 ((reveal_move P hU).spec _ _ _ _ _ _ _ _) rfl (by decide) rfl
  · exact fin 6 ((answer_move P hU).spec _ _ _ _) rfl (by decide) rfl
  · exact fin 7 ((other_move P hr).spec _ _ _ _ _) rfl (by decide) rfl
  · exact fin 8 ((corrupt_move P hU).spec _ _) rfl (by decide) rfl
end Cost.Nilas
