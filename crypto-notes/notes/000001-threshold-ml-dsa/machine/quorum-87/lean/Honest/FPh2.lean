import Honest.FEcho
/-! The second reply and the key of an honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq}
  {P : Place → SP} {q : Req} {L : List (Sig.NP Int)} {th : Y}

theorem p2_vals {n : Nat} {z : List FP} (h : z.length = n) : valsRead n (encP z) = some z := by
  have ex : ∃ y : List FP, y.length = n ∧ encP y = encP z := ⟨z, h, rfl⟩
  unfold valsRead
  rw [dif_pos ex, encP_inj' ((choose_spec ex).1.trans h.symm) (choose_spec ex).2]
theorem p2_set_snoc {α : Type} (l : List α) (a b : α) : (l ++ [a]).set l.length b = l ++ [b] := by simp
theorem p2_call_phase {Q : SP} {rid : Y} {cs : List Common} {k : Key} {φ : RPhase} {p t r : Nat} (b : Bytes) (h1 : Q.dead = false)
    (h0 : Q.rid = some rid) (h2 : Q.cs = some cs) (h3 : Q.hd.kh = some k) (h5 : phaseAt Q p = some (φ, t)) :
    call o U Q .phase (p :: r :: b) [] = steps o U Q rid cs k φ t r b := by
  unfold call
  simp only [h1, h0, h2, h3, h5, Bool.false_eq_true, if_false, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.getD_cons_succ, List.getD_cons_zero]
theorem p2_call_free {Q : SP} {φ : RPhase} {p t g : Nat} (bit : Bool) {z : List FP} (h1 : Q.dead = false) (h5 : phaseAt Q p = some (φ, t))
    (hz : z.length = 10) : call o U Q .free (p :: g :: bit.toNat :: encP z) [] = free o Q t φ g bit z := by
  unfold call
  simp only [h1, Bool.false_eq_true, if_false, List.headD_cons, List.drop_succ_cons, List.drop_zero, p2_vals hz, h5,
    List.getD_cons_succ, List.getD_cons_zero]
  cases bit <;> rfl
theorem p2_fit_v (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) :
    FitVec (U.par hd).f (U.par hd).S (fun i => vV o (U.par hd) rs q L (P i)) ⟨(rows (U.par hd) rs q.I L).map (vOf x d), []⟩ := by
  have r := (rows_facts h hq hL).2.2.2.2.2
  have f : FitVec (U.par hd).f (U.par hd).S
      (fun i => form o.E (P i).out (P i).share.sec (.v (tab 3840 fun n => (x n : FP) - (d.sh n : FP)) q.I (rows (U.par hd) rs q.I L)))
      (form o.E (lowOf a) (keySec x) (.v (tab 3840 fun n => (x n : FP) - (d.sh n : FP)) q.I (rows (U.par hd) rs q.I L))) :=
    fitVec_congr (fitVec_form o.E h.low h.key.2.2.2 _ rfl) fun j _ =>
      PB.form_low (o := (P j).out) (o' := lowOf (P j).out) o.E _ (fun _ c => (if_pos c).symm) (Eq.refl (P j).out.q) _ rfl
        fun z hz => ⟨by have := (r z hz).1; omega, by have := (r z hz).2.1; omega⟩
  have e : form o.E (lowOf a) (keySec x) (.v (tab 3840 fun n => (x n : FP) - (d.sh n : FP)) q.I (rows (U.par hd) rs q.I L)) =
      ⟨(rows (U.par hd) rs q.I L).map (vOf x d), []⟩ := by
    show Vec.mk _ _ = _
    rw [List.map_congr_left fun z hz => v_value h.draw.2 (r z hz).1 (r z hz).2.1 (r z hz).2.2 z.2.2]
  rw [e] at f
  exact fitVec_congr f fun j hj => by unfold vV; rw [(h.partySlot j hj).2.2.2.2.2.2.2.2.2.1]
theorem p2_step2 {Q : SP} {rid : Y} {cs : List Common} {φ : RPhase} {t lk : Nat} {b : Bytes} {y : RReply} (r2 : φ.r = 2)
    (hl : lk < 4 ^ (nonces φ.I).length) (rd : (echoPlan U Q (2 * (nonces φ.I).length, 0) 0 0).read b = some (y, [], []))
    (ok : Counted (U.par Q.hd) Q.i φ.sent (2 * (nonces φ.I).length) y.x.com (checks o Q φ.th (.gv φ.picks) (U.par Q.hd).S y.x.com.ents y.tags))
    {Z : List (Nat × FP)} (hZ : (U.par Q.hd).opens cs φ.I y.x.com.ents = Z) : steps o U Q rid cs k φ t 2 (lk :: b) =
      (.msg { ent := ⟨partOf ((U.par Q.hd).partySlot Q.i) Q.out φ.I Z 0, []⟩ } [] ((shuts ((U.par Q.hd).partySlot Q.i) φ.I Z φ.picks).map fun y =>
        sent lk y (evalH o.H (shut Q.out Q.share.sec φ.I y))), { Q with phases := Q.phases.set t { φ with r := 3 } }, none) := by
  have pl : (phasePlan U Q φ).read ((lk :: b).drop (2 - 1)) = some (y, [], []) := by
    unfold phasePlan; rw [if_neg (by omega)]; exact rd
  subst hZ
  unfold steps
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by rw [List.headD_cons]; omega), pl]
  dsimp only
  unfold Spec.online
  dsimp only
  rw [if_neg (by omega), if_pos r2, if_neg (fun z => z ok)]
  rfl

theorem ph_second (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ q.X2, m i = outOf (ans2 o U (U.par hd) rs q L th (P i))) {i : Place} (hi : i ∈ q.X2) :
    call o U (stAt o U rs q (P i) (ph2 o (U.par hd) k rs q L th (P i))) .phase (reply2 (U.par hd) q m i) [] =
      (ans3 o (U.par hd) x d rs q L (P i), stAt o U rs q (P i) (ph3 o (U.par hd) k rs q L th (P i)), none) := by
  have h1 := hq.form.2.2.2.2.1 hi
  have hs := hq.form.2.2.2.2.2.1 h1
  obtain ⟨s1, s2, s3, s4, -, -, ⟨c, c', s7⟩, s8, -⟩ := h.partySlot i hs
  obtain ⟨rid, hr⟩ := Option.isSome_iff_exists.1 s4
  obtain ⟨r0, -, l6, -⟩ := rows_facts h hq hL
  have many : 2 * (U.par hd).f < q.X2.length :=
    Nat.lt_of_lt_of_le hq.many.1 (hq.nodup.2.2.length_le_of_subset hq.form.2.2.2.1)
  obtain ⟨-, val, rd⟩ := echo_counted (th := th) h (X := q.X2) ⟨hq.nodup.2.1, fun _ z => hq.form.2.2.2.2.2.1 (hq.form.2.2.2.2.1 z), many⟩
    (len := 2 * (nonces q.I).length) (key := 0) (b := m) (sum := []) (e := fun i => vV o (U.par hd) rs q L (P i)) (nm := .gv L) (by omega)
    (by rw [List.length_map, r0, hL]) (fun j _ => ⟨by show (List.map _ _).length = _; rw [List.length_map, r0, hL], rfl⟩) (p2_fit_v h hq hL)
    (fun j hj => ⟨[], by rw [hm j hj]; simp [ans2, outOf, Text.enc]⟩) ⟨rfl, by simp⟩
  obtain ⟨y, y2, y3, y4⟩ := rd i hi (stAt o U rs q (P i) (ph2 o (U.par hd) k rs q L th (P i))) s1 s2 rfl
  rw [← y3] at y4 val
  have ts : (U.par hd).opens (rs.cs ++ [c, c']) q.I y.x.com.ents = opens (U.par hd) x d rs q L := by
    unfold Par.opens opens
    rw [(cs_ext _ s8 _ o.E (o.E.xa k.ρ) [] (fun _ => 0) [] q.I).1, val]
  unfold reply2
  rw [p2_call_phase (Q := stAt o U rs q (P i) (ph2 o (U.par hd) k rs q L th (P i))) (k := k) _ s3 hr s7
    (by show (P i).hd.kh = _; rw [s1]; exact h.ok.2.2) (phaseAt_new h hq h1 rfl rfl)]
  subst s1
  refine (p2_step2 (Q := stAt o U rs q (P i) (ph2 o (U.par (P i).hd) k rs q L th (P i))) (φ := ph2 o (U.par (P i).hd) k rs q L th (P i)) (y := y) rfl
    (hq.form.2.2.2.2.2.2 i) y2 (by show Counted _ (P i).i _ _ _ _; rw [s2]; exact y4) ts).trans ?_
  have e : (stAt o U rs q (P i) (ph2 o (U.par (P i).hd) k rs q L th (P i))).phases.set (P i).phases.length
      { ph2 o (U.par (P i).hd) k rs q L th (P i) with r := 3 } = (P i).phases ++ [ph3 o (U.par (P i).hd) k rs q L th (P i)] := p2_set_snoc _ _ _
  rw [e]
  unfold ans3
  rw [show q.lk (P i).i = q.lk i by rw [s2]]
  rfl
/-- Without a pair, the later calls change the mark of the end at most. -/
theorem ph_idle (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {i : Place} (hi : i ∈ q.X1) (m m' : Place → Bytes) : let Q := stAt o U rs q (P i) (ph0 o k rs q)
    (call o U Q .phase (reply2 (U.par hd) q m i) []).2.1 = Q ∧
      ∃ φ : RPhase, φ.I = q.I ∧ (call o U Q .free (freeIn o (U.par hd) q m' i) []).2.1 = stAt o U rs q (P i) φ := by
  obtain ⟨s1, -, s3, s4, -, -, ⟨c, c', s7⟩, -⟩ := h.partySlot i (hq.form.2.2.2.2.2.1 hi)
  obtain ⟨rid, hr⟩ := Option.isSome_iff_exists.1 s4
  intro Q
  have pa : phaseAt Q (phNo q.I) = some (ph0 o k rs q, (P i).phases.length) := phaseAt_new h hq hi rfl rfl
  have fr : ∀ g bit z, ∃ φ : RPhase, φ.I = q.I ∧ (free o Q (P i).phases.length (ph0 o k rs q) g bit z).2.1 = stAt o U rs q (P i) φ := fun g bit z => by
    unfold free
    dsimp only
    split
    · refine ⟨{ ph0 o k rs q with over := true }, rfl, ?_⟩
      have e : Q.phases.set (P i).phases.length { ph0 o k rs q with over := true } = (P i).phases ++ [{ ph0 o k rs q with over := true }] :=
        p2_set_snoc _ _ _
      show { Q with phases := Q.phases.set (P i).phases.length { ph0 o k rs q with over := true } } = _
      rw [e]; rfl
    · rw [if_pos (show (ph0 o k rs q).r ≠ 3 from (by decide : (1 : Nat) ≠ 3))]; exact ⟨_, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · unfold reply2
    rw [p2_call_phase (Q := Q) (k := k) _ s3 hr s7 (by show (P i).hd.kh = _; rw [s1]; exact h.ok.2.2) pa]
    unfold steps
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos (.inl (show 2 ≠ (ph0 o k rs q).r from (by decide : (2 : Nat) ≠ 1)))]
    rfl
  · unfold freeIn
    split
    · next g _ =>
      rw [p2_call_free (Q := Q) q.bit s3 pa (show (keyUp o (U.par hd) q m' (g / 2 + 1) i).length = 10 by rw [keyUp]; exact PB.Alg.tab_len _ _)]
      exact fr _ _ _
    · rw [show (0 : Nat) = false.toNat from rfl, p2_call_free (Q := Q) false s3 pa (List.length_replicate ..)]
      exact fr _ _ _
/-- The key ends the phase; at a challenge it returns the later nonces, with the encrypted share of the response if bit is set. -/
theorem ph_free (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {i : Place} (hi : i ∈ q.X1) :
    let φ := ph3 o (U.par hd) k rs q L th (P i); let Q := stAt o U rs q (P i) φ; let Q' := stAt o U rs q (P i) { φ with over := true }
    (call o U Q .free (phNo q.I :: 6 :: 0 :: encP (List.replicate 10 0)) []).2.1 = Q' ∧ ∀ g, g < 2 * (nonces q.I).length →
      let r := call o U Q .free (phNo q.I :: g :: q.bit.toNat :: encP (keyOf (P i).out (phNo q.I) g)) []
      r.2.1 = { Q' with unused := returns ((P i).phases.flatMap (·.I) ++ q.I) ((P i).unused.filter (· ∉ q.I)) q.I g } ∧
        (q.bit = true → outOf r.1 = shutOf o q (P i) (.encResp g (L.getD g 0))) := by
  have s3 := (h.partySlot i (hq.form.2.2.2.2.2.1 hi)).2.2.1
  intro φ Q Q'
  have n3 : (nonces q.I).length ≤ 3 := by have := hq.form.1.2.2.1; simp [nonces]; omega
  have pa : phaseAt Q (phNo q.I) = some (φ, (P i).phases.length) := phaseAt_new h hq hi rfl rfl
  have st : Q.phases.set (P i).phases.length { φ with over := true } = Q'.phases := p2_set_snoc _ _ _
  refine ⟨?_, fun g hg => ?_⟩
  · have := p2_call_free (o := o) (U := U) (Q := Q) (g := 6) (z := List.replicate 10 0) false s3 pa (List.length_replicate ..)
    refine (congrArg (·.2.1) this).trans ?_
    unfold free
    dsimp only
    rw [if_pos (show 2 * (nonces φ.I).length ≤ 6 from (by omega : 2 * (nonces q.I).length ≤ 6)), st]
    rfl
  · intro r
    have u1 : Q.phases.flatMap (·.I) = (P i).phases.flatMap (·.I) ++ q.I := by
      show ((P i).phases ++ [φ]).flatMap _ = _; rw [List.flatMap_append, List.flatMap_singleton]; rfl
    have e : r = (.msg {} [] (if q.bit then [shutOf o q (P i) (.encResp g (L.getD g 0))] else []),
        { Q' with unused := returns ((P i).phases.flatMap (·.I) ++ q.I) ((P i).unused.filter (· ∉ q.I)) q.I g }, none) := by
      refine (p2_call_free (Q := Q) (z := keyOf (P i).out (phNo q.I) g) q.bit s3 pa (PB.Alg.tab_len _ _)).trans ?_
      unfold free
      dsimp only
      rw [if_neg (show ¬ 2 * (nonces φ.I).length ≤ g from (by omega : ¬ 2 * (nonces q.I).length ≤ g)),
        if_neg (show ¬ φ.r ≠ 3 from fun z => z rfl), if_pos (show keyOf (P i).out (phNo q.I) g = keyOf Q.out (phNo φ.I) g from rfl), st, u1]
      rfl
    rw [e]
    refine ⟨rfl, fun b => ?_⟩
    have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
    have w : encM (({} : Msg), []) = [] := by
      show body .nil ++ body .nil ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ [] = _
      rw [z]; rfl
    show encM (({} : Msg), []) ++ List.flatten (if q.bit = true then _ else _) = _
    rw [w, if_pos b]; simp
end
end Threshold.Moulin.Hon
