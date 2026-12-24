import Moulin.NRedDef
import Moulin.NEnd
import Moulin.JTop
/-! From refinement to the statement on disputes. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}

theorem plead_gives {R w s t b gs fs u} (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {o : Plea} {x d}
    (a : Loads W (setup W hW) t b o.1 o.2.1.nat x d)
    (c : (o.2.1.nat[65]? = some 3 ∧ Honest W (o.1.1, o.2.1.nat.getD 131 0) ∧ hear (opsOf Ω E) (W o.1.1) (party o.1) x o.2.1.nat ≠ .quiet) ∨
      ∃ y, o.2.2 ≠ o.1.2 ∧ w.input W (o.1.1, o.2.2) .batch 0 o.2.1.nat = some y ∧ keyTo (fileSec W (party o.1) x) o.2.2 ≠ keyTo y.2 o.1.2) :
    ∃ v b', Gives Ω (playR codec L (setup W hW) E (plead (setup W hW) (pleaOf W o)) t b) ((v, t), b') ∧ Ext b b' ∧ (v = true ∨ Coll b'.1.ro) := by
  obtain ⟨p, inp, l⟩ := o
  have cm : (setup W hW).com (party p).1 = cmtOf (W p.1) p.1 := st_com_at p.1
  have pv := st_party_val hW a.hon.1
  obtain ⟨_, b1, g1, e1, o1, rfl⟩ := a.ask (L := L) (E := E) h.good
    (hear_on (E := E) _ _ _ x (a.keys (.refl b)) ((hearRead (W p.1) p.2 inp.nat).getD .row))
  simp only [plead, pleaOf, a.name.2, cm]
  by_cases op : Opened (cmtOf (W p.1) p.1) ((hearRead (W p.1) p.2 inp.nat).getD .row)
    (disputeCall (opsOf Ω E) (cmtOf (W p.1) p.1) p.1 (oldId (party p).2) x ((hearRead (W p.1) p.2 inp.nat).getD .row))
  · exact ⟨true, b1, st_play_ask g1 (by rw [if_pos op]; rfl), e1.ext, .inl rfl⟩
  rcases c with ⟨k, hon, ne⟩ | ⟨y, ne, hy, df⟩
  · refine absurd ?_ op
    unfold hear at ne
    rw [pv] at ne
    cases r : hearRead (W p.1) p.2 inp.nat with
    | none => rw [r] at ne; exact absurd rfl ne
    | some y =>
      rw [r] at ne
      obtain ⟨st, sl, rfl, e⟩ := read_show k r
      refine ⟨ne, fun i ei => ?_⟩
      rw [e, ei] at hon
      rw [Cmt.bad, show (cmtOf (W p.1) p.1).cor i = false from decide_eq_false hon.2, Bool.and_false]
  obtain ⟨x', d', a', rfl⟩ := loads h hW (st_isBytes_nat inp) hy
  have lv := st_party_val hW a'.hon.1
  have n1 : (party (p.1, l)).2 ≠ (party p).2 := fun z => ne (lv.symm.trans ((congrArg Fin.val z).trans pv))
  have l1 : (party (p.1, l)).2.val < (W p.1).N := lv.symm ▸ a'.hon.1
  have l2 : (party p).2.val < (W p.1).N := pv.symm ▸ a.hon.1
  obtain ⟨r, b2, g2, e2, o2, q2⟩ := a.ask (L := L) (E := E) o1 (y_row E _ _ _ l1 n1 (a.keys e1.ext))
  obtain ⟨r', b3, g3, e3, -, q3⟩ := a'.ask (L := L) (E := E) o2 (y_row E _ _ _ l2 n1.symm (a'.keys (e1.trans e2).ext))
  rw [a'.name.2.symm.trans a.name.2] at g3 q3
  apply Exists.intro
  refine ⟨b3, st_play_ask g1 ?_, ((e1.trans e2).trans e3).ext, ?_⟩
  · rw [if_neg op]; exact st_play_ask g2 (st_play_ask g3 rfl)
  refine Classical.or_iff_not_imp_right.2 fun no => decide_eq_true ⟨n1, q2.1, q3.1, fun z => no ((q2.2.ext e3.ext).coll q3.2 z fun k => df ?_)⟩
  have k1 := keyTo_file a.ok (l := (party (p.1, l)).2) ((comAt_val W p.1).symm ▸ l1) n1
  have k2 := keyTo_file a'.ok (l := (party p).2) ((comAt_val W p.1).symm ▸ l2) n1.symm
  rw [lv] at k1; rw [pv] at k2
  exact k1.trans (k.trans k2.symm)
theorem ind_le_of {p : Prop} {_ : Decidable p} {x : Rat} (h0 : 0 ≤ x) (h : p → 1 ≤ x) : ind (decide p) ≤ x := by
  by_cases c : p
  · rw [decide_eq_true c]; exact h c
  · rw [decide_eq_false c]; exact h0
/-- The last call of the game. -/
noncomputable def lastN (code : Entry → Lang.Proc) (W : Num → Com) (s : Plea × World Lang.Store) : Orc Bool :=
  (step (codeMachine code) W s.2 (.hear s.1.1 s.1.2.1)).map fun t => decide (exposed W t.2 s.1 t.1)
theorem last_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {R w s t b gs fs u}
    (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (o : Plea) : (under Ω (onto (askE E pad) (lastN code W (o, w)))).E ind ≤
      (under Ω ((playR codec L (setup W hW) E (plead (setup W hW) (pleaOf W o)) t b).bind fun r =>
        (if Borne (setup W hW) r.1.2 then asSaid E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  unfold lastN
  cases h2 : w.input W o.1 .batch 0 o.2.1.nat with
  | none =>
    simp only [step, h2, Prog.map, Prog.bind, onto, under_ret]
    rw [decide_eq_false]
    · exact E_nonneg _ z
    rintro (c | ⟨-, ⟨-, -, l, e, c⟩ | ⟨_, _, -, c, -⟩⟩)
    · rw [h.flag] at c; cases c
    · cases e; rcases c with ⟨_, c, -⟩ | ⟨_, c, -⟩ <;> cases c
    · exact nomatch h2.symm.trans c
  | some y =>
  obtain ⟨x, d, a, rfl⟩ := loads h hW (st_isBytes_nat o.2.1) h2
  obtain ⟨a1, a2, a3, a4⟩ := hR.hear W _ _ hW (tied Ω hE hp) o.1.1 (party o.1).2 x o.2.1.nat ((st_party_val hW a.hon.1).symm ▸ a.hon.1) a.ok
    a.name.1 (st_isBytes_nat o.2.1)
  have k1 := (st_both (L := L) (U := setup W hW) (t := t) hR .hear _ _ _ _ _ _ a1 a2 h.good).1
  unfold Lang.marks at a1 a2 a3 a4
  rw [reveals_noLeak] at a2; rw [replies_noLeak] at a3
  generalize Lang.trace _ _ _ = l at a1 a2 a3 a4 k1
  simp only [step, h2]
  rw [st_onto_map', st_onto_map']
  refine Rat.le_trans (le_of_eq' (gives_under ((k1.map _).map _) ind)) (ind_le_of (E_nonneg _ z) fun c => ?_)
  obtain ⟨nb, c⟩ := c.resolve_left (Bool.eq_false_iff.1 (by
    simp only [h.flag, any_fault (fault_noLeak a1), orderly_noLeak a4, not_true_eq_false, decide_false] <;> rfl))
  obtain ⟨v, b', g, e, k⟩ := plead_gives (L := L) h a (c.imp (fun ⟨c1, c2, l', e, c3⟩ => ⟨c1, c2, fun q => by
      obtain rfl : l.map (see (codeMachine code)) = l' := Threshold.Ans.seen.inj e
      replace q : hear (opsOf Ω E) (W o.1.1) (o.1.1.val, (party o.1).2) x o.2.1.nat = .quiet := q
      rw [q] at a2 a3
      rw [show shown .hear .quiet = [[0]] from if_neg (by decide)] at a2
      rcases c3 with ⟨r, m, n⟩ | ⟨r, m, n⟩
      · rw [replies_see, a3] at m; cases List.mem_singleton.1 m; exact n rfl
      · obtain ⟨v, m, e⟩ := List.mem_map.1 m
        refine n (List.mem_singleton.1 (a2.subset (List.mem_filterMap.2 ⟨v, m, ?_⟩)))
        cases v <;> cases e <;> rfl⟩)
    fun ⟨_, y, c1, c2, c3, c4⟩ => ⟨y, c1, c3, by cases h2.symm.trans c2; exact c4⟩)
  rw [under_bind, gives_under g]
  have one : ∀ v : Bool, v = true ∨ Coll b'.1.ro → 1 ≤ (under Ω ((Prog.ret v : BP K Bool).via (boxP codec L.k L.r) b')).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := fun v k => by
    rw [show (Prog.ret v : BP K Bool).via (boxP codec L.k L.r) b' = .ret (v, b') from rfl, under_ret]
    have := ind_nonneg v; have := ind_nonneg (decide (Coll b'.1.ro))
    rcases k with rfl | k
    · simp only [ind, if_true] at *; grind
    · rw [decide_eq_true k] at *; simp only [ind, if_true] at *; grind
  dsimp only
  split
  · exact one v k
  · next hb =>
    obtain ⟨_, _, _, _, q1, q2, q⟩ : Coll b.1.ro := Classical.byContradiction fun hc => hb (borne h hc nb)
    exact one _ (.inr ⟨_, _, _, _, e.ro _ _ q1, e.ro _ _ q2, q⟩)

noncomputable def gameN (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) (A : Prog (Cmd XQ) Threshold.Ans Plea) : PP Bool :=
  (A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lastN code W r)
noncomputable def modelN (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Prog (Cmd XQ) Threshold.Ans Plea) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => ((A.via (red code room W U E pad) .init).map fun r => pleaOf W r.1).bind (plead U)) asSaid E
theorem modelN_eq (U : Setup) (A) : (modelN code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E (A.via (red code room W U E pad) .init) {} ({}, {})).bind fun x =>
      (playR codec L U E (plead U (pleaOf W x.1.1.1)) x.1.2 x.2).bind
        fun r => (if Borne U r.1.2 then asSaid E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  rw [← bind_bind, ← playR_bind codec L U E _ fun x : Plea × Shadow => plead U (pleaOf W x.1)]
  unfold modelN rprog playR
  dsimp only
  rw [map_bind', via_bind]
theorem plea_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameN code W E pad A) ind ≤ runP ((modelN code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  rw [modelN_eq, gameN, under_bind, under_bind]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u h => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  dsimp only
  exact last_le hR hE hp h o
theorem to_plea (hW : ∀ d, (W d).Fit) (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : Prog (Cmd XQ) Threshold.Ans Plea) (q n : Nat)
    (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    (((A.via (step (codeMachine code) W) (start _)).bind (lastN code W)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      fac (q + C * n + (0 + C * 1)) * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameN code W E pad A) ind) +
        1 / 2 ^ 278 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have hT : Budget (fun _ => 1) ((A.via (step (codeMachine code) W) (start _)).bind (lastN code W)) (q + C * n + (0 + C * 1)) :=
    (Budget.via (Blk.step_budget _ W C hK) (hq.add (hn.scale C)) _).bind fun r => budget_map (Blk.step_budget _ W C hK _ _) _
  unfold Dist.Pr
  refine env_pt _ hT ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via]
  unfold runP gameN
  exact Blk.coins_le hW E pad A (lastN code W) _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
attribute [local irreducible] rprog in
theorem to_modelN (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Cmd XQ) Threshold.Ans Plea) (L : Lim) {qH qR qM qA : Nat}
    (b : RWithin (fun E => (advN code room W (setup W hW) A E).bind (plead (setup W hW))) qH qR qM qA) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameN code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advN code room W (setup W hW) A E).bind (plead (setup W hW))) asSaid
        (boxSys K codec L.k L.r) + ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameN code W E pad A) ind ≤
      ((modelN code room W (setup W hW) L A E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have s := (Orc.goodPads_supp hp).1
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _
      (fun E => ((A.via (red code room W (setup W hW) E pad) .init).map fun r => pleaOf W r.1).bind (plead (setup W hW))) asSaid
      (fun _ _ _ => trivial)).2 E _ _ _ ((b E).2.1 pad s) ((b E).2.2.1 pad s) ((b E).2.2.2 pad s)).2.2.1
    refine Rat.le_trans (plea_le (hW := hW) hR hE hp A h1 h2 h3 h4) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameN code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advN code room W (setup W hW) A E).bind (plead (setup W hW)))
        asSaid E).out (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold modelN rprog advN Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem final' {s F X a b r k l c D : Rat} (h1 : s ≤ F * X + a) (h2 : F * X ≤ 21 / 20 * X) (h3 : 0 ≤ a) (h4 : X ≤ 0 + (k + l) + c)
    (h5 : r + l + c + (a + b) ≤ D) (h6 : 0 ≤ r) (h7 : 0 ≤ b) : s ≤ 21 / 20 * (k + D) := by grind
theorem heard_of (hR : Refines code room Rep) : Heard code (reduceN code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : ∀ m, n ≤ m → RWithin (fun E => (advN code room W (setup W hW) A E).bind (plead (setup W hW))) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n)
      (2 * (n + 2)) m := fun m hm E =>
    have b := adv_budget code room W (setup W hW) _ hR.cost A (fun r => pleaOf W r.1) q n h0 h1 E
    ⟨b.1.bind (SR.plead_budget _ (m := 0) fun _ _ _ => rfl), b.2.1.bind (SR.plead_budget _ (m := 0) fun _ _ _ => rfl),
      (b.2.2.1.bind (SR.plead_budget _ (m := 1) fun _ _ _ => rfl)).mono (by omega),
      (b.2.2.2.bind (SR.plead_budget _ (m := 0) fun _ _ _ => rfl)).mono hm⟩
  have s1 := add_left_le (to_store (hops2 K) true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (by dsimp only; omega) G _ asSaid
    (fun _ _ _ => trivial) (b (n + 2) (by omega))) (SR.never_set _ _ _ _ _ _ (by dsimp only; omega) _)
  have s3 := kemCalls K codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ asSaid
    _ _ _ _ (fun _ _ _ => trivial) (b n (Nat.le_refl n))
  simp only [reduceN, e]
  refine ⟨?_, (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_plea hW _ hR.cost_le A q n h0 h1
  have t2 := to_modelN hR hW A ⟨n, k, r, g⟩ (b n (Nat.le_refl n)) h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * (n + 2))) (a := q + 2 ^ 33 * (n + 3)) (x := 0) (n := n + 2)
    (c := k * r) (by omega) (by omega) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameN code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right (factor_le (m := q + 2 ^ 31 * n + (0 + 2 ^ 31 * 1)) (by omega)) x0
  simp only [rsucc, storeLoss, if_true, roLoss, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ (n + 2) (k * r) = D at *
  generalize fac (q + 2 ^ 31 * n + (0 + 2 ^ 31 * 1)) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameN code W E pad A) ind) = X at *
  unfold lastN at t1
  exact final' t1 t5 (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
    (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) (by decide +kernel)
end Threshold.Moulin
