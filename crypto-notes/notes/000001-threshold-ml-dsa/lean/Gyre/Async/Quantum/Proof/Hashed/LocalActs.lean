import Gyre.Async.Quantum.Proof.Hashed.LocalAct
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Base.Luck Gyre.Async.Luck Gyre.Async.Luck.Vec
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {D D' : Digs P A} {x : Proc P A} {way : Way A} {au : P → Signed P A → Bool}
theorem guard_deal {s n keys N} : guard c x way D (.deal (.deal s n keys N)) := ⟨nofun, nofun, nofun, nofun, nofun⟩
theorem valid_parts {s i H l h lf} (k : valid D c way s i H l h lf = true) :
    lf.h = h ∧ leads D way s i H l (stub D lf) = true ∧ rooted D c way s i H l = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at k
  exact ⟨k.1.1.1.1, k.1.1.1.2, k.1.2⟩
theorem pass_parts {s i H l key item} (k : pass D c way s i H l key item = true) : rooted D c way s i H l = true ∧
    way.total l = c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N l item) ∧
    rootOf H l = rootOn D s H.b i l (c.mkRoot s i H.prev H.N l key item) := by
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at k
  exact ⟨k.1.1.1.1.1.1.2, k.1.1.1.1.1.1.1.1, k.1.1.2⟩
theorem guard_good {s i H y H' key item} (hy : c.live x s = some y) (hp : x.frame s i (1, none, H.b, 0) = some (.deal H' key item))
    (hH : H = H' ∨ countedHere .none x s H.b i = some H) (hr : rooted D c way s i H y.1 = true) (ht : way.total y.1 = c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N y.1 item)) :
    guard c x way D (.deal (.good s i H)) := by
  refine ⟨nofun, nofun, fun z hz => ?_, nofun, fun s i H y H' key item e h1 h2 => ?_⟩
  · simp only [summed, tested, stubs, hy, List.append_nil, List.map_nil, List.nil_append, Option.map_some, Option.toList_some,
      List.mem_singleton] at hz
    exact hz ▸ hr
  · cases e
    cases hy.symm.trans h1
    cases hp.symm.trans h2
    exact ⟨hH, ht⟩
theorem guard_valid {b} (hb : (∃ s n i hs, b = .deal (.rebuild s n i hs)) ∨ ∃ s n i l hs, b = .deal (.relay s n i l hs))
    (hv : ∀ z ∈ tested c x b, valid D c way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2 = true) : guard c x way D b := by
  rcases hb with ⟨s, n, i, hs, rfl⟩ | ⟨s, n, i, l, hs, rfl⟩ <;> refine ⟨hv, nofun, fun z hz => ?_, nofun, nofun⟩ <;>
    simp only [summed, stubs, List.append_nil, List.mem_map] at hz <;> obtain ⟨w, hw, rfl⟩ := hz <;>
    exact (valid_parts (hv w hw)).2.2
theorem key_mem {b s i H l lvs} (hv : placesOk .none s lvs = true)
    (ht : tested c x b ++ stubs x b = (lvs.take (s.f + 1)).map (s, i, H, l, ·))
    (hb : ∃ n, (∃ hs, b = .deal (.rebuild s n i hs)) ∨ b = .deal (.confirm s n i l)) :
    (s, i, H, l, (lvs.map (·.h)).headD 0, (c.keyFrom s lvs).headD 0) ∈ keyed c x b := by
  obtain ⟨h1, h2⟩ := places_take hv
  rw [h1] at ht
  obtain ⟨a, lvs, rfl⟩ := List.exists_cons_of_ne_nil h2
  have e : (tested c x b ++ stubs x b).map (·.2.2.2.2) = a :: lvs := by simp [ht, Function.comp_def]
  have e' : (tested c x b ++ stubs x b).head? = some (s, i, H, l, a) := by simp [ht]
  obtain ⟨n, ⟨hs, rfl⟩ | rfl⟩ := hb <;> simp only [keyed, e, e', Option.filter_some, hv, if_true, Option.map_some,
    Option.toList_some, List.mem_singleton, List.map_cons, List.headD_cons]
theorem testHere_congr (e : Alike c c') {b s i H l lvs} (g : Agree c c' D D' x way b) (hg : guard c x way D b)
    (hv : placesOk .none s lvs = true) (ht : tested c x b ++ stubs x b = (lvs.take (s.f + 1)).map (s, i, H, l, ·))
    (hb : ∃ n, (∃ hs, b = .deal (.rebuild s n i hs)) ∨ b = .deal (.confirm s n i l)) :
    testHere D' c' x way s i H l lvs = testHere D c x way s i H l lvs := by
  obtain ⟨h1, h2⟩ := places_take hv
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h2
  have hz : (s, i, H, l, a) ∈ tested c x b ++ stubs x b := by rw [ht, h1]; exact List.mem_map_of_mem ha
  rw [testHere, testHere, e.onHeld, e.keyFrom,
    e.agree (g.hd _ (mem_summed (List.mem_append.1 hz))) (g.key hg _ (key_mem hv ht hb))]
theorem dealing_congr (e : Alike c c') {a} (g : Agree c c' D D' x way (.deal a)) :
    dealing D' c' au x way a = dealing D c au x way a := by
  cases a with
  | deal s n keys N =>
    by_cases k : (c.actDeal .none x s n keys N).isSome
    swap
    · exact none_of (by rw [deal_some]; simpa using k) (by rw [deal_some, e.deal]; simpa using k)
    simp only [dealing, e.live, e.prevFor, e.layout, e.dealPt, e.mkItem, e.circ]
    refine Option.bind_congr fun y hy => Option.bind_congr fun prev hp => ?_
    rw [g.deal s n keys N y prev rfl hy hp k]
  | good s i H =>
    simp only [dealing, e.live, e.onHeld, e.goodFacts]
    refine Option.bind_congr fun y hy => Option.bind_congr fun pay hp => ?_
    cases pay <;> try rfl
    rename_i H' key item
    have hz : (s, i, H, y.1) ∈ summed c x (.deal (.good s i H)) := by simp [summed, hy]
    by_cases hH : H = H' ∨ countedHere .none x s H.b i = some H
    swap
    · simp only [hH, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
    have : pass D' c' way s i H y.1 key item = pass D c way s i H y.1 key item := by
      by_cases k : guard c x way D (.deal (.good s i H))
      · exact e.pass (g.hd _ hz) (g.tree k (s, H.b, i, y.1, c.mkRoot s i H.prev H.N y.1 key item) (by simp [trees, hy, hp]))
          (g.sum _ hz)
      refine (Bool.eq_false_iff.2 fun w => k (guard_good hy hp hH ((g.sum _ hz).symm.trans (pass_parts w).1) ?_)).trans
        (Bool.eq_false_iff.2 fun w => k (guard_good hy hp hH (pass_parts w).1 (pass_parts w).2.1)).symm
      rw [(pass_parts w).2.1, Alike.weighs (g.hd _ hz), e.total, e.itemAt]
    simp only [this]
  | answer s n h => simp only [dealing, e.live, e.mkLeaf, e.mkItem]
  | forward s n i l =>
    simp only [dealing, e.live]
    refine Option.bind_congr fun y hy => Option.bind_congr fun H hH => Option.bind_congr fun pay hp => ?_
    cases pay <;> try rfl
    rename_i lvs
    dsimp only
    cases hl : lvs.find? fun lf => decide (lf.l = l) with
    | none => rfl
    | some lf =>
      simp only [Option.filter_some, g.valid e (show (s, i, H, l, lf) ∈ _ by simp [tested, hH, hp, hl])]
  | rebuild s n i hs =>
    simp only [dealing, e.live, e.prevFor, e.layout, e.ptFrom, e.keyFrom, e.itemFrom]
    refine Option.bind_congr fun y hy => Option.bind_congr fun H hH => Option.bind_congr fun q _ => ?_
    generalize hl : (hs.filterMap _ : List (Leaf P A)) = lvs
    have ht : tested c x (.deal (.rebuild s n i hs)) = (lvs.take (s.f + 1)).map (s, i, H, y.1, ·) := by
      simp only [tested, hy, hH, Option.bind_some, Option.map_some, Option.getD_some, ← hl]
      rfl
    cases hv : placesOk .none s lvs
    · simp
    have hz : ∀ lf ∈ lvs, (s, i, H, y.1, lf) ∈ tested c x (.deal (.rebuild s n i hs)) := fun lf h => by
      rw [ht, (places_take hv).1]; exact List.mem_map_of_mem h
    rw [all_congr fun lf h => g.valid e (hz lf h) lf.h]
    refine if_ctx_congr Iff.rfl (fun k => ?_) fun _ => rfl
    simp only [Bool.and_eq_true, List.all_eq_true] at k
    have hg : guard c x way D (.deal (.rebuild s n i hs)) := guard_valid (.inl ⟨_, _, _, _, rfl⟩) fun z h => by
      obtain ⟨lf, h', rfl⟩ := List.mem_map.1 (ht ▸ h)
      exact k.1.2.2 lf (List.mem_of_mem_take h')
    rw [testHere_congr e g hg hv ((List.append_nil _).trans ht) ⟨n, .inl ⟨hs, rfl⟩⟩,
      List.map_congr_left fun lf h => (g.path _ (hz lf h)).2 (valid_parts (k.1.2.2 lf h)).2.1]
  | confirm s n i l =>
    simp only [dealing, e.live, e.prevFor]
    refine Option.bind_congr fun y hy => Option.bind_congr fun H hH => Option.bind_congr fun q _ =>
      Option.bind_congr fun zs hp => ?_
    have ht : stubs x (.deal (.confirm s n i l)) = (zs.take (s.f + 1)).map (s, i, H, l, ·) := by
      simp only [stubs, hp, hH, Option.bind_some, Option.map_some, Option.getD_some]
    cases hv : placesOk .none s zs
    · simp
    have hz : ∀ z ∈ zs, (s, i, H, l, z) ∈ stubs x (.deal (.confirm s n i l)) := fun z h => by
      rw [ht, (places_take hv).1]; exact List.mem_map_of_mem h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (places_take hv).2
    rw [all_congr fun z h => g.stub _ (hz z h), g.sum _ (mem_summed (.inr (hz a ha)))]
    cases k : zs.all (leads D way s i H l) && rooted D c way s i H l
    · simp only [Bool.true_and, k, Bool.and_false, Bool.false_and]
    simp only [Bool.and_eq_true, List.all_eq_true] at k
    have hg : guard c x way D (.deal (.confirm s n i l)) := ⟨nofun, fun z h => by
      obtain ⟨w, h', rfl⟩ := List.mem_map.1 (ht ▸ h)
      exact k.1 w (List.mem_of_mem_take h'), fun z h => by
      simp only [summed, tested, ht, List.nil_append, List.append_nil, List.map_map, List.mem_map] at h
      obtain ⟨w, -, rfl⟩ := h
      exact k.2, nofun, nofun⟩
    rw [testHere_congr e g hg hv ((List.nil_append _).trans ht) ⟨n, .inr rfl⟩]
  | relay s n i l hs =>
    simp only [dealing, e.live, e.onHeld, e.cols, e.atPosition]
    refine Option.bind_congr fun y hy => Option.bind_congr fun H hH => Option.bind_congr fun q _ => ?_
    by_cases k : hs.length = s.f + 1
    swap
    · simp [k]
    have mem {h a lf} (hh : h ∈ hs) (hp : x.frame s h (6, none, n, i) = some (.help i n a lf) ∨ ∃ i' n', x.frame s h (6, none, n, i) =
        some (.help i' n' a lf)) : (s, i, H, h, lf) ∈ tested c x (.deal (.relay s n i l hs)) ∧
        (s, i, H, h, lf.h, a) ∈ keyed c x (.deal (.relay s n i l hs)) := by
      obtain ⟨i', n', hp⟩ := hp.elim (fun e => ⟨_, _, e⟩) id
      simp only [tested, keyed, hH, Option.map_some, Option.getD_some, List.take_of_length_le k.le]
      exact ⟨List.mem_filterMap.2 ⟨h, hh, by rw [hp]; rfl⟩, List.mem_filterMap.2 ⟨h, hh, by rw [hp]; rfl⟩⟩
    by_cases hg : guard c x way D (.deal (.relay s n i l hs))
    · have key : ∀ h ∈ hs, helpFrom D' c' x way s n i H y.1 h = helpFrom D c x way s n i H y.1 h := fun h hh => by
        refine Option.bind_congr fun pay hp => ?_
        cases pay <;> try rfl
        have w := mem hh (.inr ⟨_, _, hp⟩)
        simp only [g.valid e w.1, e.agree (g.hd _ (mem_summed (.inl w.1))) (g.key hg _ w.2), e.slice, e.stream]
      rw [all_congr fun h hh => congrArg Option.isSome (key h hh)]
      refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl
      refine congrArg (fun xs => some ({ facts := [toPosition s y.1 l (.relay i n xs)] } : Res P A))
        (List.map_congr_left fun v _ => congrFun (interp_congr c.I fun h hh => ?_) _)
      simp only [key h (List.mem_of_mem_take hh)]
    obtain ⟨z, hz, hn⟩ : ∃ z ∈ tested c x (.deal (.relay s n i l hs)),
        ¬ valid D c way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2 = true := by
      by_contra w
      exact hg (guard_valid (.inr ⟨_, _, _, _, _, rfl⟩) fun z hz => not_not.1 fun n => w ⟨z, hz, n⟩)
    have hz' := hz
    simp only [tested, hH, Option.map_some, Option.getD_some] at hz'
    obtain ⟨h, hh, w⟩ := List.mem_filterMap.1 hz'
    obtain ⟨pay, hp, w⟩ := Option.bind_eq_some_iff.1 w
    cases pay <;> cases w
    rename_i a lf
    have no : valid D c way s i H h y.1 lf = false := Bool.eq_false_iff.2 fun w => hn (by rwa [(valid_parts w).1])
    have none {D'' : Digs P A} {c'' : Ctx K A P} (w : valid D'' c'' way s i H h y.1 lf = false) :
        hs.all (fun h => (helpFrom D'' c'' x way s n i H y.1 h).isSome) = false :=
      List.all_eq_false.2 ⟨h, List.mem_of_mem_take hh, by simp [helpFrom, hp, w]⟩
    simp only [none no, none ((g.valid e hz y.1).trans no), Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
  | help s n i => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
  | helped s n i hs => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
  | state s n l u => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
  | ask s n i => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem mapM_congr {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
section
attribute [local semireducible] Ctx.wire
theorem rest_set {W l} {b : Local P A} (h : ∀ a, b = .arith a → (∀ s st y, a ≠ .mulSend s st y) ∧
    (∀ s st y z, a ≠ .mulKing s st y z) ∧ ∀ s st y z, a ≠ .endsShow s st y z) :
    (setMul c W l).act .none au x b = c.act .none au x b := by
  cases b with
  | arith a =>
    cases a with
    | mulSend s st salts => exact absurd rfl ((h _ rfl).1 _ _ _)
    | endsShow s st run j => exact absurd rfl ((h _ rfl).2.2 _ _ _ _)
    | mulKing s st js m => exact absurd rfl ((h _ rfl).2.1 _ _ _ _)
    | _ =>
      simp only [Ctx.act, Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
        Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actFallback, Ctx.actCheck, Ctx.actTake,
        Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsDec, Mul.gate_set, Mul.mulOn_set, Mul.decodes_set, Mul.stepVals_set,
        Mul.stepPt_set, Mul.listLen_set, Mul.checkOn_set, wires_set, Mul.live_set] <;> rfl
  | out a => cases a <;> simp only [Ctx.act, Ctx.actOut, Ctx.actGive, Mul.gate_set, Mul.giveVals_set, Mul.stepPt_set] <;> rfl
  | attempts a =>
    cases a
    simp only [Ctx.act, Ctx.actAttempt]
    rfl
  | _ => rfl
end
theorem act_congr (e : Alike c c') {b} (g : Agree c c' D D' x way b) :
    act D' c' .none au x way b = act D c .none au x way b := by
  cases b with
  | deal a => exact dealing_congr e g
  | arith a =>
    cases a with
    | mulSend s st salts =>
      by_cases k : (c.actMulSend .none x s st salts).isSome
      swap
      · exact none_of (by rw [act, send_some]; simpa using k) (by rw [act, send_some, e.send]; simpa using k)
      simp only [act, mulSend, e.live, e.gate]
      refine Option.bind_congr fun y hy => Option.bind_congr fun pub hp => ?_
      have := g.send s st salts y pub rfl hy hp k
      simp only [pfOf, hsOf, tsOf] at this
      rw [this]
      simp only [e.colsOn, e.masksOn, e.myPt, e.stepVals]
    | mulKing s st js m =>
      simp only [act, mulKing, e.live, e.mulOn, e.I]
      refine Option.bind_congr fun y hy => Option.bind_congr fun pub hp => ?_
      by_cases k : js.length = 2 * s.f + 1
      swap
      · simp [k]
      rw [mapM_congr fun j hj => congrArg (Option.map _) (?_ : takeVec D' c' x s st y.1 pub.deals m j = takeVec D c x s st y.1 pub.deals m j)]
      refine Option.bind_congr fun pay hf => ?_
      cases pay <;> try rfl
      rename_i xs salt
      refine Option.bind_congr fun pf hs => ?_
      have k1 := g.vec (s, st, j, y.1, xs, salt) (by
        simp only [vecs, hy, Option.map_some, Option.getD_some, List.take_of_length_le k.le]
        exact List.mem_filterMap.2 ⟨j, hj, by rw [hf]; rfl⟩)
      simp only [k1, (g.held s st 2 j pub pf y (by decide) hy hp (Basic.filter_some hs)).1]
    | check s st =>
      simp only [act, Ctx.act, Ctx.actCalc, Ctx.actCheck, e.live, e.mulOn, e.myPt, Basic.none_apply, Bool.false_eq_true, if_false]
      refine Option.bind_congr fun y hy => Option.bind_congr fun pub hp => Option.bind_congr fun dg hd => ?_
      rw [g.check s st y pub dg rfl hy hp hd]
    | take s st js =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e
      refine (rest_set (au := au) (b := .arith (.take s st js)) (by rintro _ ⟨⟩; simp)).trans ?_
      exact actTake_rp (g.take s st js · rfl)
    | endsShow s st run j =>
      simp only [act, Ctx.act, Ctx.actCalc, Ctx.actEndsShow, e.live, e.mulOn, e.myPt, Basic.none_apply, Bool.false_eq_true, if_false]
      refine Option.bind_congr fun y hy => Option.bind_congr fun pub hp => Option.bind_congr fun pf hf => ?_
      have : c'.endsOn .none s pub st run j pf (c.myPt x s) = c.endsOn .none s pub st run j pf (c.myPt x s) := by
        by_cases h1 : run = 1
        · subst h1
          simp only [Ctx.endsOn, if_true, Ctx.chkEnds, e.wires, e.shapeOn, g.ends s st j pub pf y rfl hy hf]
        · simp only [Ctx.endsOn, h1, if_false, e.wires, e.shapes, Ctx.endVals, (g.held s st run j pub pf y h1 hy hp hf).2]
      rw [this]
    | _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e
      simp only [act]
      refine (rest_set (by rintro _ ⟨⟩; simp)).trans ?_
      simp only [Ctx.act]
      apply actCalc_rp <;> simp
  | out a => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; exact (rest_set (au := au) (b := .out a) nofun).trans (actOut_rp au x a)
  | attempts a => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; cases a; simp only [act]; refine (rest_set (by simp)).trans ?_; rfl
  | _ => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
end Gyre.Async.Hashed.Loc
