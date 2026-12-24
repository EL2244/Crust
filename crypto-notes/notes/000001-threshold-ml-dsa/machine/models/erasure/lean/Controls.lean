import Witness.Handover
/-! Further theorems on keys and holders, and schedules that break a claim once a clause of the reading is dropped. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

/-- The keys beside a stored share go by a fault, or on a key file of the same key with a higher order. -/
theorem keys_stay (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) {a : Act H D K R}
    (g : guard S o s a) (x : H) (c : D) (r : R) (h0 : s.share x c = some r)
    (h1 : s.keys x c = true) (h2 : (eff S o s a).keys x c = false) :
    a = .loseKey x c ∨ ∃ q, a = .ret2 x c q ∧ S.key q = S.key r ∧ S.ord c < S.ord (S.tgt q) ∧ s.kf q = true := by
  have I := inv_reach W P h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have r0 := I.r0
  have fl := I.fl
  have sh1 := I.sh1
  have u2 := I.u2
  have r1 := W.rule1
  clear I h W
  cases a
  case ret2 h' c' q =>
    have : x = h' ∧ c = c' := by
      simp only [eff, up2, eraseKeys, endAgain, p4, Bool.false_eq_true, if_false] at h2; grind
    obtain ⟨rfl, rfl⟩ := this
    refine Or.inr ⟨q, rfl, ?_⟩
    simp only [guard, otherKey] at g; grind
  case loseKey h' c' =>
    have : x = h' ∧ c = c' := by simp only [eff, up2, eraseKeys] at h2; grind
    obtain ⟨rfl, rfl⟩ := this
    exact Or.inl rfl
  all_goals (exfalso; simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, otherKey] at * <;> grind)

/-- A sharing whose key file has the greatest order of its key stands, and all places of its committee but f and those
whose disks failed are honest and hold it undamaged. -/
theorem highest_file (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) (r : R)
    (hp : S.prot (S.key r) = true) (hk : s.kf r = true)
    (top : ∀ r', s.kf r' = true → S.key r' = S.key r → S.ord (S.tgt r') ≤ S.ord (S.tgt r)) :
    stands S s r ∧ (S.mem (S.tgt r)).length ≤
      (S.mem (S.tgt r)).countP (fun x => !s.adv x (S.tgt r) && decide (s.share x (S.tgt r) = some r) && !s.dmg x (S.tgt r)) +
      S.f (S.tgt r) + (S.mem (S.tgt r)).countP (fun x => s.lost x r || s.dmg x (S.tgt r)) := by
  have I := inv_reach W P h
  have hw : whole S s r := by
    rcases whole_or_higher I r (I.k1 r hp hk) with a | ⟨r', a, b, c⟩
    · exact a
    · have := top r' a b; omega
  refine ⟨⟨hw, I.k2 r hp hk, I.k1 r hp hk⟩, ?_⟩
  have c3 := I.c3 _ (I.k2 r hp hk)
  have split : ∀ (L : List H) (p q : H → Bool), L.countP (fun x => p x || q x) ≤ L.countP p + L.countP q := by
    intro L p q
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega
  have a1 := split (S.mem (S.tgt r)) (fun x => s.cnt x (S.tgt r)) (fun x => s.lost x r || s.dmg x (S.tgt r))
  have a2 : (S.mem (S.tgt r)).countP (fun x => s.cnt x (S.tgt r) || s.lost x r || s.dmg x (S.tgt r)) ≤ (S.mem (S.tgt r)).length :=
    List.countP_le_length
  have a3 := whole_has_holders r ((S.mem (S.tgt r)).length -
    (S.mem (S.tgt r)).countP (fun x => s.cnt x (S.tgt r) || s.lost x r || s.dmg x (S.tgt r))) hw (by omega)
  simp only [Bool.or_assoc] at a2 a3
  omega

end Lc
namespace Lc.Ex

/-- More than f places of the fit committee c have given a secret away. -/
def shown (c : Fin 3) (t : St (Fin 7) (Fin 3) (Fin 2) (Fin 4)) : Bool :=
  decide (S.f c < (S.mem c).countP fun x => t.cap x c)
/-- Sharing q has a key file, and no sharing of its key is whole or has T honest holders. -/
def gone (q : Fin 4) (t : St (Fin 7) (Fin 3) (Fin 2) (Fin 4)) : Bool :=
  t.kf q && decide (∀ r, S.key r = S.key q → ¬ whole S t r ∧
    ((S.mem (S.tgt r)).countP fun x => !t.adv x (S.tgt r) && decide (t.share x (S.tgt r) = some r)) < S.T (S.tgt r))

/-- Under the reading neither state can be reached. -/
theorem never_shown {o : Opts} (P : o.Primary) {t} (h : Reach S o t) (c : Fin 3) : shown c t = false := by
  have a := captured_le_f wf P h c rfl ((S.mem c).filter fun x => t.cap x c)
    ((wf.nodup c).sublist List.filter_sublist) (fun x hx => (List.mem_filter.1 hx).1) (fun x hx => (List.mem_filter.1 hx).2)
  rw [← List.countP_eq_length_filter] at a
  simp only [shown, decide_eq_false_iff_not]; omega
theorem never_gone {o : Opts} (P : o.Primary) {t} (h : Reach S o t) (q : Fin 4) : gone q t = false := by
  cases hk : t.kf q
  · simp [gone, hk]
  · obtain ⟨r, a, _, b, _⟩ := whole_stands wf P h q rfl (Or.inl hk)
    simp only [gone, hk, Bool.true_and, decide_eq_false_iff_not]
    exact fun n => (n r a).1 b.1

def news : List (Fin 7) := [3, 4, 5, 6]
def moved : List A := keygen ++ start 1 news ++ deals 1 ++ finish 1 news [3, 4, 5]
def retireAll : List A := retire 0 0 1 ++ retire 1 0 1 ++ retire 2 0 1
def giveUp (l : List (Fin 7)) : List A := [.giveUp 1] ++ each l fun h => [.gA h 1, .gB h 1, .gC h 1]

theorem no_mark : ∃ t, Reach S { prim with noMark := true } t ∧ gone 0 t = true :=
  check_reach S _ _ (keygen ++ [.corrupt 5 1 true true] ++ start 1 [3, 4, 6] ++ deals 1 ++
    each [3, 4] (fun h => [.store h 1 olds, .echoS h 1, .admitB h 1]) ++ [.crash 6, .sign 1 [3, 4, 5]] ++ retireAll)
    init .init (by decide +kernel)
theorem timer : ∃ t, Reach S { prim with timer := true } t ∧ gone 0 t = true :=
  check_reach S _ _ (keygen ++ [.corrupt 5 1 true true] ++ start 1 [3, 4, 6] ++ deals 1 ++
    [.store 6 1 olds, .timer 6 1, .echoS 6 1] ++ finish 1 [3, 4] [3, 4, 5] ++ retireAll) init .init (by decide +kernel)
theorem share_first : ∃ t, Reach S { prim with shareFirst := true } t ∧ shown 0 t = true :=
  check_reach S _ _ (moved ++ each [0, 1] fun h =>
    [.getFile h 1, .ret1 h 0 1, .ret2 h 0 1, .crash h, .corrupt h 0 true false]) init .init (by decide +kernel)
theorem counted_to_the_file : ∃ t, Reach S { prim with cntFile := true } t ∧ shown 0 t = true :=
  check_reach S _ _ (moved ++ each [0, 1] fun h => [.getFile h 1, .corrupt h 0 true false]) init .init (by decide +kernel)
theorem erasure_not_durable : ∃ t, Reach S { prim with lazy := true } t ∧ shown 0 t = true :=
  check_reach S _ _ (moved ++ each [0, 1] fun h => retire h 0 1 ++ [.revert h 0, .corrupt h 0 true false])
    init .init (by decide +kernel)
theorem cut_write_stays : ∃ t, Reach S { prim with clearRes := false } t ∧ shown 1 t = true :=
  check_reach S _ _ (keygen ++ start 1 news ++ deals 1 ++ [.cut 3 1 olds, .cut 4 1 olds] ++ giveUp news ++
    [.corrupt 3 1 true false, .corrupt 4 1 true false]) init .init (by decide +kernel)
theorem batch_outlives_give_up : ∃ t, Reach S { prim with lose := true, rEnd := true } t ∧ shown 1 t = true :=
  check_reach S _ _ (keygen ++ [.corrupt 5 1 true true] ++ start 1 [3, 4, 6] ++ deals 1 ++
    [.store 3 1 olds, .admitB 3 1, .lose 3 1] ++ giveUp [3, 4, 6] ++ [.corrupt 3 1 true false]) init .init (by decide +kernel)
theorem run_outlives_retiring : ∃ t, Reach S { prim with lose := true, gEnd := true } t ∧ shown 0 t = true :=
  check_reach S _ _ (moved ++ [.corrupt 1 0 true true, .lose 0 0, .getFile 0 1, .ret1 0 0 1, .apprKG 0 3, .admitN 0 3,
    .ret2 0 0 1, .ret3 0 0 1, .corrupt 0 0 true false]) init .init (by decide +kernel)
theorem write_beside_record : ∃ t, Reach S { prim with lose := true, gEnd := true, rEnd := true, recGo := true } t ∧
    gone 3 t = true :=
  check_reach S _ _ (each olds (fun h => [.apprKG h 3, .admitN h 3]) ++ each olds (fun h => [.echoN h 3]) ++ moved ++
    each olds (fun h => [.lose h 0, .store h 3 [], .echoS h 3]) ++ each olds (fun h => [.mark h 3, .report h 3, .admitB h 3]) ++
    [.make 3 [], .sign 3 olds] ++ each olds (fun h => [.damage h 0]) ++ retireAll) init .init (by decide +kernel)
/-- A move with a lost share, under the clauses for lost shares. -/
theorem move_with_loss : ∃ t, Reach S { prim with lose := true, gEnd := true, rEnd := true } t ∧
    (decide (stands S t 1) && t.lost 6 1 && decide (∀ h ∈ olds, t.share h 0 = none ∧ t.keys h 0 = false)) = true :=
  check_reach S _ _ (moved ++ [.lose 6 1] ++ retireAll) init .init (by decide +kernel)

end Lc.Ex
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

/-- On disks that keep their shares, a key generation that finds its keys and no share finds no record. -/
theorem record_test_idle (W : S.WF) (P : o.Primary) (keep : o.lose = false) {s : St H D K R} (h : Reach S o s)
    (x : H) (r : R) (kg : S.src r = none) (h1 : s.keys x (S.tgt r) = true) (h2 : s.share x (S.tgt r) = none) :
    s.recd x (S.tgt r) = none := by
  have I := inv_reach W P h
  cases e : s.recd x (S.tgt r) with
  | none => rfl
  | some k =>
    obtain ⟨q, a, _, b⟩ := I.rk _ _ _ e
    have c : S.src q = none := Classical.byContradiction fun n => (W.rule1 q r a n).1 kg
    have d := I.e1 x q (b c) (I.lz keep x q)
    rw [a] at d
    rcases d with d | d <;> simp_all

end Lc
