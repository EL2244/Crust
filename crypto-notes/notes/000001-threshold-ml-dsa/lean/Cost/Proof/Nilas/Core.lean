import Cost.Proof.Nilas.Binds
import Cost.Proof.Switch
/-! # The host of `toCore`, as code -/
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
namespace Core
open Cost.Short (ev_fst ev_at ev_both ev_up)
variable {α β : Type} {P : Params} {L U ℓ k m m' m'' n n' b g γ : ℕ} {E : Library} {v w t₀ : Val} {c c' c'' : Code} {a : Rho × Mat} {d : Desk P (stock L)}

abbrev gameFee (g L j : ℕ) : ℕ := hostFee (dearer g) (fun _ => signFee (dearer g) L + 2 ^ 10) j + 100
theorem answered_eq (u j : ℕ) (ops) : coreHost P (stock L) U u a (.answer ℓ j ops) d = generic P (stock L) a (.answer ℓ j ops) d >>= fun y =>
    byCase (fun e => pure (.error e, y.2)) (fun z => if ℓ = u then (fun z : Option (Vec 5 ℤ) => (z.elim (.error .budget) .ok, y.2)) <$> core P (stock L) (.answer (d.slots j))
      else pure (.ok z, y.2)) y.1 := by
  unfold coreHost; dsimp only
  refine congrArg (Prog.bind _) (funext fun y => ?_)
  obtain ⟨_ | z, d'⟩ := y
  · rfl
  · by_cases h : ℓ = u
    · simp only [h, ne_eq, not_true, if_false, if_true, byCase]; rfl
    · simp only [h, ne_eq, not_false_iff, if_false, if_true, byCase]
variable (hs : SignCode) (P) [Ok P] (h₂ : HostCode P) (L) (hL : L < 2 ^ 16) (U) (hU : U < 2 ^ 64)
include hs h₂ hL hU
/-- On (the code of the move, the desk). -/
theorem answered_made (u : ℕ) (hu : u < 2 ^ 64) : Made (2 ^ 18 + 54300) fun c => ∀ g γ a t₀ n (d : Desk P (stock L)) ℓ j ops w, deskAt U a t₀ n d w →
    let x : Move P (stock L) := .answer ℓ j ops
    Ex lib 0 (LP P L g γ) (pair (code x) w) (coreHost P (stock L) U u a x d) (replied U n t₀ a x) c (gameFee g L (code x).size + γ + toll g 32 + 4 * (code x).size + 300) := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  apply Exists.intro
  refine ⟨fun g γ a t₀ n d ℓ j ops w p => ?_, ?_⟩
  · intro x
    have sz : (code x).size = (num 6).size + ((code ℓ).size + ((code j).size + (code ops).size + 1) + 1) + 1 := rfl
    have pl : sized (code x).size ℓ (code ℓ) := ⟨rfl, by omega⟩
    have pj : sized (code x).size j (code j) := ⟨rfl, by omega⟩
    have key := ex_then (r' := replied U n t₀ a x) (f := fun y => byCase (fun e => pure (.error e, y.2)) (fun z => if ℓ = u then
      (fun z : Option (Vec 5 ℤ) => (z.elim (.error .budget) .ok, y.2)) <$> core P (stock L) (.answer (d.slots j)) else pure (.ok z, y.2)) y.1)
      ((generic_made hs P h₂ L hL U hU).spec g γ a t₀ n d x w nofun nofun p) fun y => by
      obtain ⟨⟨e, d'⟩, yw, pe, pd⟩ := y
      let v := pair (pair (code x) w) yw
      have same : Ev lib v (e, d') (replied U n t₀ a x) .snd 1 := ev_snd ⟨pe, pd⟩
      exact ex_out (α := Vec 5 ℤ) (ev_in (E := lib) (v := v) (.comp .fst .snd) 3 rfl pe) (fun _ z => by subst z; exact ex_pure same) fun s z => by
        subst z
        have call : Ev lib v (.answer (d.slots j) : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) (sized 32) _ _ :=
          (ev_at (get_slots (ev_in (E := lib) (.comp .snd .fst) 3 rfl p)) (ev_in (E := lib) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl pj)).tag 3 fun _ u =>
            ⟨by rw [u.1]; rfl, by have := u.2; simp only [Val.size, size_log] at *; norm_num; omega⟩
        have asked : Ex lib 0 (LP P L g γ) v (core P (stock L) (.answer (d.slots j))) (sized (2 ^ 17)) _ _ := Ex.from call (n' := γ + toll g 32 + 40) fun _ u => by
          obtain ⟨rfl, l⟩ := u
          exact (core_ex _).mono (fun _ _ => id) (by have := toll_mono g l; omega)
        exact ex_ifs (ev_eq (ev_in (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl pl) (ev_num64 hu)) (fun _ => Ex.mapBy asked (m' := 16)
          (c' := .pair (.ite .snd .snd (.pair (.num 0) (.num 6))) (.comp .snd (.comp .snd .fst))) fun t => by
            obtain ⟨_ | t, _, rfl, l⟩ := t
            · exact ⟨pair (pair (num 0) (num 6)) yw.snd, _, run_pair (run_else (run_at .snd 1 rfl) (run_at _ (1 + (Nat.size 6 + 1) + 1) rfl)) (run_at _ 5 rfl), ⟨⟨rfl, le_trans (show (pair (num 0) (num 6)).size ≤ 2 ^ 19 by decide) (Nat.le_add_right _ _)⟩, pd⟩, by decide⟩
            · exact ⟨pair (code (some t)) yw.snd, _, run_pair (run_then (run_at .snd 1 rfl) nofun (run_at .snd 1 rfl)) (run_at _ 5 rfl), ⟨⟨rfl, l.trans (le_trans (by decide) (Nat.le_add_right (2 ^ 19) _))⟩, pd⟩, by decide⟩) fun _ => ex_pure same
    rw [answered_eq]
    exact key.mono (fun _ _ => id) (by simp only [isCorrupt, x, Bool.false_eq_true, if_false, gameFee, show Nat.size 3 = 2 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hs h₂ hL hU [Ok P] in
theorem filter_range {F : ℕ → Bool} (h : ∀ ℓ, U ≤ ℓ → ¬ F ℓ) (j : ℕ) : (List.range j).filter F = (List.range (min j U)).filter F := by
  rcases le_total j U with l | l
  · rw [min_eq_left l]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [min_eq_right l, List.range_add, List.filter_append, (List.filter_eq_nil_iff (l := List.map _ _)).2 fun x hx => ?_, List.append_nil]
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact h _ (Nat.le_add_right _ _)
omit hs h₂ hL [Ok P] in
/-- The runs that a corruption shows. On (the party, the state). -/
theorem owned_made : Made 700 fun c => ∀ E (s : State P (stock L)) (p : ℕ) (F : ℕ → Bool) w, state U s w →
    (∀ ℓ, F ℓ ↔ p ∉ s.corrupt ∧ ∃ r, s.runs ℓ = some r ∧ r.p = p) →
    Ev E (pair (code p) w) ((List.range s.next).filter F) (many (sized 65) U) c (U * 2000 + 8 * (code p).size + 1000) := by
  have : Sized (.num (2 ^ 32)) 34 := ⟨by decide +kernel⟩
  apply Exists.intro
  refine ⟨fun E s p F w h hF => ?_, ?_⟩
  · let v := pair (code p) w
    have sU : U.size ≤ 64 := Nat.size_le.2 hU
    have hp : Ev E v p (sized (code p).size) .fst 1 := ev_fst ⟨rfl, le_rfl⟩
    have top := ev_num (E := E) (v := v) (2 ^ 32) 34 (by decide +kernel)
    have mem := evMem (h := state_corrupt (ev_snd (v := code p) h)) (h' := hp)
    have free : Ev E v (¬ p ∈ s.corrupt) (sized 2) _ _ := inferInstance
    have low := (inferInstance : Ev E v (min p (2 ^ 32)) (sized _) _ _).tight (size_nat (k := 33) ((min_le_right _ _).trans_lt (by decide)))
    rw [filter_range U fun ℓ l e => by obtain ⟨-, r, e, -⟩ := (hF ℓ).1 e; rw [h.2.2.2.2 ℓ l] at e; cases e]
    have key := (ev_both free low).keep (y := (List.range (min s.next U)).filter F) (r' := many (sized 65) U) (m' := U * 2000 + 300) fun z hz => by
      have hl := (state_next (ev_in (E := E) (v := pair v z) (.comp .snd .fst) 3 rfl h)).comp fun _ e => e.1 ▸ range_made.spec E U _ (min_le_right _ _) hU
      have test (y : Held (sized 65 : Rep ℕ)) : Ev E (pair (pair v z) y.w) (F y.a) (sized 2) _ _ :=
        ((ev_in (.comp .fst (.comp .snd .fst)) 5 rfl hz.1).andThen fun _ => Ev.caseOption (fun o : Option (Party P L) => ∃ r, o = some r ∧ r.p = p)
          (ev_at (state_runs (ev_in (.comp .snd (.comp .fst .fst)) 5 rfl h)) (ev_snd y.ok)) (ev_false fun ⟨_, e, _⟩ => nomatch e) fun r =>
          (ev_eq (field_p (ev_snd r.ok)) (ev_in (.comp .snd (.comp .snd (.comp .fst .fst))) 7 rfl hz.2)).test (by
            have := r.ok.2.2.p; simp only [Option.some.injEq, exists_eq_left']; omega)).bool (hF y.a)
      have test' (y) := (test y).le (n := 300) (by decide)
      clear test
      have a := Nat.mul_le_mul_left U (show 5 + (300 + max 4 1 + 1) + 1 + 3 + 1 + 7 + 1 + U.size + 23 ≤ 500 by omega)
      have b := Nat.mul_le_mul_left U (show 5 + U.size + 23 ≤ 100 by omega)
      exact (inferInstance : Ev E (pair v z) ((List.range (min s.next U)).filter F) (many (sized 65) U) _ _).le (by omega)
    exact key.le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem corrupt_made (u : ℕ) : Made (2 ^ 18 + 71000) fun c => ∀ g γ a t₀ (d : Desk P (stock L)) p w, deskAt U a t₀ 0 d w → let x : Move P (stock L) := .corrupt p
    Ex lib 0 (LP P L g γ) (pair (code x) w) (coreHost P (stock L) U u a x d) (replied U (U * (P.cap + 1)) t₀ a x) c
      (gameFee g L (code x).size + 8 * (code x).size + 2000 + U * ((P.cap + 1) * 2 ^ 30)) := by
  apply Exists.intro
  refine ⟨fun g γ a t₀ d p w pd => ?_, ?_⟩
  · intro x
    have sz : (code x).size = (num 8).size + (code p).size + 1 := rfl
    have sU : U.size ≤ 64 := Nat.size_le.2 hU
    let F : ℕ → Bool := fun ℓ => p ∉ d.g.corrupt ∧ ∃ r, d.g.runs ℓ = some r ∧ r.p = p
    have hl := evAfter (v := pair (code x) w) (c' := .pair (.comp .snd .fst) (.comp .fst (.comp .snd (.comp .snd .snd)))) (k := 11) ((owned_made P L U hU).spec lib d.g p F _ pd.1.2.2.2.2.1 fun _ => decide_eq_true_iff) rfl
    have long := hl.long
    generalize e : (List.range d.g.next).filter F = l at hl long
    have fold := Ex.fold (δ := 0) (J := LP P L g γ) (f := showRun P (stock L) a) (fun i => deskAt U a t₀ ((l.length - i) * (P.cap + 1))) hl
      (later (ev_snd pd) (Nat.zero_le _)) fun i hi y z => (((showRun_made P).spec L g γ U a t₀ _ y.a z.a _ _ y.ok z.ok).after (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl).mono
        (fun _ _ u => u.mono (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))) le_rfl
    have key := ex_then (f := generic P (stock L) a x) fold fun y => ((generic_made hs P h₂ L hL U hU).spec g γ a t₀ (U * (P.cap + 1)) y.a x _ nofun nofun
      (y.ok.mono (Nat.mul_le_mul_right _ (by omega)))).after (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl
    subst e
    have := Nat.mul_le_mul_left U (show (P.cap + 1) * 330000000 + 5 + 1 + U.size + 23 + 2000 + (P.cap + 1) * 2 ^ 12 ≤ (P.cap + 1) * 2 ^ 30 by omega)
    rw [Nat.mul_add, Nat.mul_add] at this
    exact key.mono (fun _ _ => id) (by simp only [isCorrupt, x, if_true, gameFee] at *; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hs h₂ hL hU [Ok P] in
theorem ex_pick {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : Rep α} {cs : List Code} {x : Val} (hk : k < 16) (hc : cs[k]? = some c)
    (h : Ex E 0 J (pair (pair (num k) x) w) p r c m) : Ex E 0 J (pair (pair (num k) x) w) p r (pick (.comp .fst .fst) cs 0) (m + 400) :=
  ⟨Sim.pick (m := 3) rfl hc (fun f H => h.out.right f H) fun a y g d hd ⟨u, u'⟩ => ⟨u, by
    have : k.size ≤ 4 := Nat.size_le.2 hk
    have := Nat.mul_le_mul (show k + 1 ≤ 16 by omega) (show 3 + 3 * k.size + 6 ≤ 21 by omega)
    simp only; omega⟩⟩
omit hs h₂ hL hU [Ok P] in
theorem fee_le (g γ L j : ℕ) : gameFee g L j + γ + toll g 32 + 8 * j + 2400 ≤ coreFee g γ L j ∧
    stepFee (dearer g) j + 128 * toll g (2 ^ 11) + toll g (j + 2 ^ 19) + γ + 100 * j + 2 ^ 30 + 410 ≤ coreFee g γ L j ∧
    2 ^ 31 + toll g (j + 8) + 420 * j + 410 ≤ coreFee g γ L j := by
  have a := toll_dearer g (2 ^ 11); have b := toll_dearer g (j + 2 ^ 19); have c := toll_dearer g (2 ^ 14); have d := toll_dearer g (2 ^ 13)
  have e := toll_mono g (show 2 ^ 14 ≤ j + 2 ^ 19 by omega); have f := toll_mono g (show 32 ≤ 2 ^ 11 by omega); have i := toll_mono g (show j + 8 ≤ j + 2 ^ 19 by omega)
  have l := Nat.mul_le_mul_left L (show 2 ^ 30 + 2 * toll (dearer g) (2 ^ 13) ≤ 2 ^ 30 + 2 ^ 22 + 2 ^ 3 * toll g (2 ^ 13) by omega)
  unfold gameFee hostFee signFee stepFee coreFee
  beta_reduce
  omega
end Core
open Cost.Nilas.Core
theorem coreCode (hs : SignCode) (P : Params) [Ok P] (h₁ : StepCodes P) (h₂ : HostCode P) : CoreCode P := fun L hL U hU u lt => by
  have hu := lt.trans hU
  let args : Code := .pair (.comp .snd .fst) .snd
  let game := (generic_made hs P h₂ L hL U hU).code
  refine ⟨desk U, .pair (.pair (.num 0) (.num 0)) (.pair .fst (.pair (.pair .snd (.pair (.num 0) (.pair (.num 0) (.num 0)))) (.pair (.num 0) (.pair (.num 0)
      (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.num 0)))))))), pick (.comp .fst .fst) [.id, .comp (offer_made P U u hU hu).code args,
      .comp (Core.open_made P h₁ u hu).code args, .comp (Core.commit_made P u hu).code args, game, .comp (Core.reveal_made P h₁ u hu).code args,
      (Core.answered_made P L U hs h₂ hL hU u hu).code, game, (corrupt_made P L U hs h₂ hL hU u).code] 0, by decide, Sized.out.trans (by decide +kernel),
    fun a d w h => ⟨_, _, _, h.1, h.2.1, h.2.2.1⟩, fun a keys v w hv hw => ⟨_, _, rfl, ⟨⟨rfl, cells.blank, cells.blank, hv,
      ⟨hw, asSet_zero (by simp [fresh]), fun _ => get_zero _, congrArg num (Nat.zero_min U).symm, fun _ _ => rfl⟩, fun _ i => ?_, fun _ i => ?_,
      fun _ => get_zero _, fun _ => get_zero _, fun _ => ?_⟩, rfl⟩, by decide⟩, fun g γ a d w x hx h => ?_⟩
  · simp only [Val.fst, Val.snd, get_zero]; exact ⟨rfl, by rw [wd_eq]; exact Nat.le_add_left 1 _⟩
  · simp only [Val.fst, Val.snd, get_zero]; exact ⟨congrArg num ZMod.val_zero.symm, by rw [wd_eq]; exact Nat.le_add_left 1 _⟩
  · simp only [Val.fst, Val.snd, get_zero]; exact ⟨rfl, by decide⟩
  obtain ⟨f₁, f₂, f₃⟩ := fee_le g γ L (code x).size
  have done {n : ℕ} {y : x.Reply × Desk P (stock L)} {z : Val} (e : n ≤ if isCorrupt x then U * (P.cap + 1) else 1) (p : replied U n w.fst a x y z) :
      sized (replyBits U x) (seen x y.1) z.fst ∧ desk U a y.2 z.snd ∧
        (twin P.b).Writes Circuit.keyBits w.fst z.snd.fst ((if isCorrupt x then U * (P.cap + 1) else 1) * (2 ^ 18 - 4) + 2) := ⟨p.1, p.2.1, (p.2.mono e).writes⟩
  have wide : 2 ^ 19 ≤ replyBits U x := Nat.le_add_right _ _
  have part (j : ℕ) (y : Val) : y.size ≤ (pair (num j) y).size := by simp only [Val.size]; omega
  have step {i j : ℕ} (e : i ≤ j) : stepFee (dearer g) i ≤ stepFee (dearer g) j := by
    have := toll_mono (dearer g) (Nat.add_le_add_right e (2 ^ 19)); unfold stepFee; omega
  cases x with
  | point => exact absurd rfl hx
  | offer p C i =>
    have s : (code (p, C, i)).size ≤ (code (.offer p C i : Move P (stock L))).size := part 1 _
    have := toll_mono g (Nat.add_le_add_right s 8)
    exact (ex_pick (k := 1) (by decide) rfl (((offer_made P U u hU hu).spec L g γ a _ 0 d p C i w h.at).after (k := 5) rfl)).mono
      (fun _ _ p => done (Nat.zero_le _) ⟨sized_le wide p.1, p.2⟩) (by omega)
  | «open» ℓ S ds salt sum terms =>
    have s : (code (ℓ, S, ds, salt, sum, terms)).size ≤ (code (.open ℓ S ds salt sum terms : Move P (stock L))).size := part 2 _
    have := step s; have := toll_mono g (show 2 ^ 16 ≤ (code (.open ℓ S ds salt sum terms : Move P (stock L))).size + 2 ^ 19 by omega)
    exact (ex_pick (k := 2) (by decide) rfl (((Core.open_made P h₁ u hu).spec L g γ U a _ 0 d ℓ S ds salt sum terms w h.at).after (k := 5) rfl)).mono
      (fun _ _ p => done le_rfl ⟨sized_le wide p.1, p.2⟩) (by omega)
  | commit ℓ =>
    have s : (code ℓ).size ≤ (code (.commit ℓ : Move P (stock L))).size := part 3 _
    exact (ex_pick (k := 3) (by decide) rfl (((Core.commit_made P u hu).spec L g γ U a _ 0 d ℓ w h.at).after (k := 5) rfl)).mono
      (fun _ _ p => done (Nat.zero_le _) ⟨sized_le wide p.1, p.2⟩) (by omega)
  | finish ℓ ops =>
    exact (ex_pick (k := 4) (by decide) rfl ((generic_made hs P h₂ L hL U hU).spec g γ a _ 0 d (.finish ℓ ops) w nofun nofun h.at)).mono
      (fun _ _ => done (Nat.zero_le _)) (by simp only [isCorrupt, Bool.false_eq_true, if_false]; unfold gameFee at f₁; omega)
  | reveal ℓ j salt ds sum ctx M =>
    have s : (code (ℓ, j, salt, ds, sum, ctx, M)).size ≤ (code (.reveal ℓ j salt ds sum ctx M : Move P (stock L))).size := part 5 _
    have := step s; have := toll_mono g (Nat.add_le_add_right s (2 ^ 19))
    exact (ex_pick (k := 5) (by decide) rfl (((Core.reveal_made P h₁ u hu).spec L g γ U a _ 0 d ℓ j salt ds sum ctx M w h.at).after (k := 5) rfl)).mono
      (fun _ _ p => done le_rfl ⟨sized_le wide p.1, p.2⟩) (by omega)
  | answer ℓ j ops =>
    exact (ex_pick (k := 6) (by decide) rfl ((Core.answered_made P L U hs h₂ hL hU u hu).spec g γ a _ 0 d ℓ j ops w h.at)).mono
      (fun _ _ => done (Nat.zero_le _)) (by omega)
  | other p ctx M =>
    exact (ex_pick (k := 7) (by decide) rfl ((generic_made hs P h₂ L hL U hU).spec g γ a _ 0 d (.other p ctx M) w nofun nofun h.at)).mono
      (fun _ _ => done (Nat.zero_le _)) (by simp only [isCorrupt, Bool.false_eq_true, if_false]; unfold gameFee at f₁; omega)
  | corrupt p =>
    exact (ex_pick (k := 8) (by decide) rfl ((corrupt_made P L U hs h₂ hL hU u).spec g γ a _ d p w h.at)).mono
      (fun _ _ => done le_rfl) (by simp only [isCorrupt, if_true]; omega)
end Cost.Nilas
