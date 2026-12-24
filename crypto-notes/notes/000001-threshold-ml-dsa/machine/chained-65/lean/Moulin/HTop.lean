import Moulin.HRedDef
import Moulin.UTop
import Model.PH.Top
/-! From refinement to the secrecy of shares. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}

theorem encP_append : ∀ (n : Nat) {a : List FP} (b : List FP), a.length = 2 * n → encP (a ++ b) = encP a ++ encP b
  | 0, [], _, _ => rfl
  | n + 1, x :: y :: a, b, h => by
    simp only [List.cons_append, encP, List.append_assoc]
    rw [encP_append n b (by simp only [List.length_cons] at h; omega)]
  | 0, _ :: _, _, h | _ + 1, [], _, h | _ + 1, [_], _, h => by simp only [List.length_cons, List.length_nil] at h; omega
theorem hit_of {p : Party} {x : File} (h : FileOk W p x) {o : Guess}
    (e : o.2.2.nat = (fileSec W p x).take 5760 ∨ o.2.2.nat = ((fileSec W p x).drop 13248).take 3840) : Hit2 x.share (guessOf o).2 := by
  have l1 : (x.share.p.take 1280).length = 1280 := by rw [List.length_take, h.share.1]; rfl
  rcases e with e | e
  · have z : encP (x.share.p.take 1280) = o.2.2.nat := by
      rw [e, fileSec, body, ← List.take_append_drop 1280 x.share.p, encP_append 640 _ l1, List.take_append_drop, List.append_assoc,
        List.append_assoc, List.take_left' (by rw [length_encP, l1]; rfl)]
    have y : ∃ l : List FP, l.length = 1280 ∧ encP l = o.2.2.nat := ⟨_, l1, z⟩
    refine .inl ?_
    simp only [guessOf, dif_pos y]
    rw [encP_inj' ((choose_spec y).1.trans l1.symm) ((choose_spec y).2.trans z.symm), List.take_take, Nat.min_self]
  · have z : encQ x.share.q = o.2.2.nat := by
      rw [e, fileSec, body, List.append_assoc, List.drop_left' (by rw [length_encP, h.share.1]; rfl),
        List.take_left' (by rw [length_encQ, h.share.2]; rfl)]
    have y : ∃ l, encQ l = o.2.2.nat := ⟨_, z⟩
    refine .inr ?_
    simp only [guessOf, dif_pos y]
    exact encQ_inj' ((choose_spec y).trans z.symm)
theorem found_le {w s t b gs fs u} (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) {l} (x : Extra code W Ω s.keys t l) (o : Guess) :
    (under Ω (onto (askE E pad) (.ret (decide (found (codeMachine code) W (w, l) o)) : Orc Bool))).E ind ≤ (under Ω ((if Borne (setup W hW) t then rfound E (guessOf o) t else .ret false).via (boxP codec L.k L.r) b)).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  rw [show onto (askE E pad) (.ret (decide (found (codeMachine code) W (w, l) o)) : Orc Bool) = .ret (decide (found (codeMachine code) W (w, l) o)) from rfl, under_ret]
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  by_cases c : found (codeMachine code) W (w, l) o
  case neg => rw [decide_eq_false c]; exact E_nonneg _ z
  obtain ⟨nb, v, v1, ⟨u, hu, who, pk, rp⟩, v2⟩ := c.resolve_left (by show ¬ w.flag = true; rw [h.flag]; nofun)
  dsimp only at nb v1 hu
  have one : ∀ x y : Bool, x = true ∨ y = true → ind (decide (found (codeMachine code) W (w, l) o)) ≤ ind x + ind y := fun x y e => by
    have := ind_nonneg x; have := ind_nonneg y; have := (test_ind id (decide (found (codeMachine code) W (w, l) o))).2
    rcases e with rfl | rfl <;> simp only [ind, if_true, id] at * <;> grind
  split
  · rw [show (rfound E (guessOf o) t).via (boxP codec L.k L.r) b = .ret (_, b) from rfl, under_ret]
    refine one _ _ (.inl (decide_eq_true ?_))
    rw [h.files.1, List.filter_map, List.getElem?_map] at v1
    obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 v1
    have m := List.mem_filter.1 (List.mem_of_getElem? y1)
    have e : y.1 = o.1 := by simpa using m.2
    have hon := (h.files.2 y m.1).1
    rw [e] at hon
    obtain ⟨k1, k2⟩ := h.disk o.1 hon
    have y1 : (fs.filter (·.1 = o.1))[o.2.1]? = some y := y1
    have n2 := List.getElem?_eq_getElem (k1 ▸ st_lt_of_get y1 : o.2.1 < (t.disk (party o.1)).length)
    have r := k2 (_, y) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨n2, y1⟩))
    obtain ⟨_, nm, _, e1, _, mk, _⟩ := x.reports u hu _ pk rp
    have e2 : y.2.name = nm := bytesOf_inj ((name_filePub ..).symm.trans e1)
    refine ⟨_, n2, r.same.2.2 ▸ hit_of (h.files.2 y m.1).2 v2, (party u.P.who).2, ?_⟩
    rw [r.same.1, e2, show (guessOf o).1.1.1 = (party u.P.who).1 by simp only [guessOf, party, who]]; exact mk
  · next hb =>
    rw [show (Prog.ret false : BP K Bool).via (boxP codec L.k L.r) b = .ret (false, b) from rfl, under_ret]
    exact one _ _ (.inr (decide_eq_true (Classical.byContradiction fun hc => hb (borne h hc nb))))

noncomputable def gameH (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) (A : Prog (Cmd XQ) Threshold.Ans Guess) : PP Bool :=
  (A.via (withNote (stepP code W E pad)) (start _, [])).bind fun r => onto (askE E pad) (.ret (decide (found (codeMachine code) W r.2 r.1)))
noncomputable def modelH (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Prog (Cmd XQ) Threshold.Ans Guess) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => (A.via (red code room W U E pad) .init).map fun r => guessOf r.1) rfound E
theorem modelH_eq (U : Setup) (A) : (modelH code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E ((A.via (red code room W U E pad) .init).bind fun r => .ret (guessOf r.1)) {} ({}, {})).bind
      fun r => (if Borne U r.1.2 then rfound E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  unfold modelH rprog playR Prog.map
  rw [via_bind]
theorem guess_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameH code W E pad A) ind ≤ runP ((modelH code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  rw [modelH_eq, gameH, under_bind, under_bind, playR_bind, under_bind]
  simp only [playR_ret, under_ret]
  refine sim_note (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w l s t b gs fs u h x => ?_) A (start _) [] .init {} ({}, {}) [] []
    ⟨0, 0, 0, 0⟩ rel_init ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun⟩ L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
  exact found_le h x.1 o

theorem to_guess (hW : ∀ d, (W d).Fit) (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : Prog (Cmd XQ) Threshold.Ans Guess) (q n : Nat)
    (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    (((A.via (stepL (codeMachine code) W) (start _, [])).map fun s => decide (found (codeMachine code) W s.2 s.1)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      (1 + 1 / 2 ^ 125) ^ (q + C * n + 0) * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameH code W E pad A) ind) + 1 / 2 ^ 279 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have hT : Budget (fun _ => 1) ((A.via (withNote (step (codeMachine code) W)) (start _, [])).bind fun r => (.ret (decide (found (codeMachine code) W r.2 r.1)) : Orc Bool))
      (q + C * n + 0) := (Budget.via (fun (s : World Lang.Store × List (Past Lang.Store)) c => Orc.budget_map (Blk.step_budget _ W C hK s.1 c) _)
        (hq.add (hn.scale C)) _).bind fun _ => trivial
  have e1 := Orc.env_le id (fun _ _ h => h)
    ((A.via (withNote (step (codeMachine code) W)) (start _, [])).bind fun r => (.ret (decide (found (codeMachine code) W r.2 r.1)) : Orc Bool)) ind (test_ind id)
  rw [stepL_eq]
  unfold Dist.Pr
  refine Rat.le_trans e1 (Rat.add_le_add_right.2 ?_)
  rw [← E_mul_left]
  refine E_mono _ fun E => ?_
  rw [← E_mul_left]
  refine E_mono _ fun pad => Rat.le_trans (blocks_le _ _ (Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) hT) ind ind_nonneg) ?_
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.pow_nonneg (by decide +kernel))
  rw [Blk.onto_tr, Blk.onto_bind, Blk.onto_via, show (fun t c => onto (askE E pad) (withNote (step (codeMachine code) W) t c)) =
    withNote fun w c => onto (askE E pad) (step (codeMachine code) W w c) from funext fun _ => funext fun _ => Blk.onto_map ..]
  unfold runP gameH
  exact coins_note hW E pad A (fun r => .ret (decide (found (codeMachine code) W r.2 r.1))) _ _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩

attribute [local irreducible] rprog in
theorem to_modelH (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Cmd XQ) Threshold.Ans Guess) (L : Lim) {q : Nat}
    (h0 : A.Budget Cmd.isXof q) (h1 : A.Budget Cmd.isCall L.n) (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r)
    (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameH code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (advH code room W (setup W hW) A) rfound
        (boxSys K codec L.k L.r) + ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameH code W E pad A) ind ≤
      ((modelH code room W (setup W hW) L A E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have b := adv_budget code room W (setup W hW) _ hR.cost A (fun r => guessOf r.1) q L.n h0 h1 E
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _
      (fun E => (A.via (red code room W (setup W hW) E pad) .init).map fun r => guessOf r.1) rfound
      (fun _ _ _ => trivial)).2 E _ _ _ (b.2.1 pad (Orc.goodPads_supp hp).1) (b.2.2.1 pad (Orc.goodPads_supp hp).1)
      (b.2.2.2 pad (Orc.goodPads_supp hp).1)).2.2.1
    refine Rat.le_trans (guess_le (hW := hW) hR hE hp A h1 h2 h3 h4) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameH code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (advH code room W (setup W hW) A) rfound E).out
        (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold modelH rprog advH Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem join_terms {G r cl z : Rat} {g n : Nat} (h : cl ≤ n * (1 / 2 ^ 249) + g * (1 / 2 ^ 146)) :
    G + (r + (cl + z)) ≤ G + (g / 2 ^ 146 + n / 2 ^ 249) + r + z := by
  rw [Rat.div_def (g : Rat), Rat.div_def (n : Rat)]; rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul] at h; grind
theorem hidden_of (hR : Refines code room Rep) : Hidden code (reduceH code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : RWithin (advH code room W (setup W hW) A) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * n) n :=
    adv_budget code room W (setup W hW) _ hR.cost A _ q n h0 h1
  have S := sealed62 K
  have s1 := found_bound codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ G (by simp only [Lim.cap]; omega)
    (by dsimp only; omega) (by omega) (by omega) b
  have s2 := (found_asks codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ (by dsimp only; omega) b).2.1
  have s4 := consLoss_le (Lim.cap ⟨n, k, r, g⟩) (qR := q + 2 ^ 31 * n) (qM := 2 * n) (by omega)
  have s3 := S.2.2.2 codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ rfound
    _ _ _ _ (fun _ _ _ => trivial) b
  simp only [reduceH, e]
  refine ⟨?_, fun sb M t => (s2 sb M t).mono (by omega), (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_guess hW _ hR.cost_le A q n h0 h1
  have t2 := to_modelH hR hW A ⟨n, k, r, g⟩ h0 h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) (a := q + 2 ^ 33 * (n + 1)) (x := 0) (n := n)
    (c := k * r) (by omega) (by omega) (by omega)
  have t4 := factor_le (m := q + 2 ^ 31 * n + 0) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameH code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right t4 x0
  rw [Rat.add_assoc, Rat.add_assoc] at s1
  replace s1 := more Rat.natCast_nonneg (seeds_le (a := q + 2 ^ 33 * (n + 1)) (n := n) rfl (by omega) (by omega) _ _) s1
  generalize consLoss _ _ _ = cl at s1 s4
  simp only [storeLoss, if_true, roLoss, hard, kemGap, Lim.cap] at s1 t2 s4
  simp only [advKem, Lim.cap]
  generalize delta γ _ n (k * r) = D at *
  generalize (1 + 1 / 2 ^ 125 : Rat) ^ (q + 2 ^ 31 * n + 0) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameH code W E pad A) ind) = X at *
  refine final (a := 1 / 2 ^ 279) (b := ((0 : Nat) : Rat) / 2 ^ 400) (r := n * (1 / 2 ^ 249)) (Rat.le_trans t1 (le_of_eq' (by simp [Rat.div_def, Rat.zero_mul, Rat.add_zero]))) t5
    (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 (Rat.le_trans s1 (join_terms s4)))) t3
end Threshold.Moulin
