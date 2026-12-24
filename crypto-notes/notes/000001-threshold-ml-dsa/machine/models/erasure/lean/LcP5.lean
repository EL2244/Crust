import LcInv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem exempt_no_secret (W : S.WF) (P : o.Primary) {s : St H D K R} (I : Inv S o s) {h : H} {c : D}
    (hm : h ∈ S.mem c) (ha : s.adv h c = false) (he : exempt S o s h c) : ¬ hasSecret S s h c := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  intro hs
  have hsd := @sd_inv H D K R _ _ _ _ S
  rcases he.2 with he | ⟨⟨r, hr, hrs⟩, hall⟩ | ⟨hc, _⟩
  · have := I.er h c he
    have := I.ern h
    have := I.ero h
    simp only [hasSecret] at hs; grind
  · have hh := hall h hm
    have r1 := W.rule1
    have ob := I.ob h c
    have oo := I.oo h
    have nrec := I.nrec h
    have rs1 := I.rs1 h c
    rcases hs with hs | hs | hs | hs | ⟨r2, hs | hs⟩
    · grind
    · grind
    · cases hb : s.res h c <;> grind
    · cases hb : s.batch h c <;> grind
    · grind
    · grind
  · simp [p5] at hc

theorem pres_c1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, (eff S o s a).cap h c = true → (eff S o s a).cnt h c = true := by
  have hc1 := I.c1
  have hx := @exempt_no_secret H D K R _ _ _ _ S o W P s I
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_c3 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ c, S.fit c = true → (S.mem c).countP (fun j => (eff S o s a).cnt j c) ≤ S.f c := by
  have hc3 := I.c3
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  cases a <;> try (simp only [eff, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false]; exact hc3)
  rename_i h c b1 b2
  intro c' hfit
  simp only [eff, up2, guard] at *
  by_cases hc : c' = c
  · subst hc
    have := countP_upd (S.mem c') (fun j => s.cnt j c') h b2 (W.nodup c')
    simp only [and_true]
    have h3 := hc3 c' hfit
    have g5 := g.2.2.2.2
    cases b2 <;> simp [hfit] at this g5 ⊢ <;> omega
  · simp only [hc, and_false, if_false]; exact hc3 c' hfit

theorem pres_k1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ r, S.prot (S.key r) = true → (eff S o s a).kf r = true → allNew S (eff S o s a) r 4 := by
  have hk1 := I.k1
  have hc1 := I.c1
  have hc2 := I.c2
  have hsign : ∀ r Ws, guard S o s (.sign r Ws) → S.prot (S.key r) = true → allNew S s r 4 := by
    intro r Ws hg hp
    obtain ⟨hm, hn, hl, hw⟩ := hg hp
    have hf := W.fT (S.tgt r)
    obtain ⟨w, hwW, hwc⟩ := exists_not_of_count Ws (S.mem (S.tgt r)) (fun j => s.cnt j (S.tgt r)) _ hn
      (fun w h => (hw w h).1) (I.c3 _ (I.f1 r hp hm)) (by omega)
    rcases (hw w hwW).2 with h | ⟨_, _, h | h⟩
    · have := hc1 _ _ h; simp_all
    · simp [P.2.2.1] at h
    · exact I.m1 _ _ _ h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  clear I W
  cases a
  case sign r Ws =>
    have := hsign r Ws g
    simp only [eff, allNew] at *; grind
  all_goals (clear hsign; simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, allNew] at * <;> grind)

theorem pres_k2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ r, S.prot (S.key r) = true → (eff S o s a).kf r = true → S.fit (S.tgt r) = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hk2 := I.k2
  have hf1 := I.f1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_f1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ r, S.prot (S.key r) = true → (eff S o s a).made r = true → S.fit (S.tgt r) = true := by
  have hf1 := I.f1
  have hmake : ∀ r Ws, guard S o s (.make r Ws) → S.prot (S.key r) = true → S.fit (S.tgt r) = true := by
    intro r Ws hg hp
    cases hs : S.src r with
    | none => exact W.protKG r hs hp
    | some q =>
      obtain ⟨hn, hl, hw⟩ := hg.2.1 q hs
      have hq : S.fit (S.tgt q) = true := hf1 q (by rw [← W.keySrc r q hs]; exact hp) (hg.2.2 q hs)
      have hf := W.fT (S.tgt q)
      obtain ⟨w, hwW, hwc⟩ := exists_not_of_count Ws (S.mem (S.tgt q)) (fun j => s.cnt j (S.tgt q)) _ hn
        (fun w h => (hw w h).1) (I.c3 _ hq) (by omega)
      rcases (hw w hwW).2 with h | h
      · exact I.f2 w r hp (by omega)
      · have := I.c1 _ _ h; simp_all
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  clear I W
  cases a
  case make r Ws =>
    have := hmake r Ws g
    simp only [eff] at *; grind
  all_goals (simp only [eff, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false]; exact hf1)

theorem pres_f4 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.prot (S.key r) = true → 3 ≤ (eff S o s a).npc h r → S.fit (S.tgt r) = true := by
  have hf4 := I.f4
  have hstore : ∀ x r Ws, guard S o s (.store x r Ws) → S.prot (S.key r) = true → S.fit (S.tgt r) = true := by
    intro x r Ws hg hp
    cases hs : S.src r with
    | none => exact W.protKG r hs hp
    | some q =>
      obtain ⟨hn, hl, hw⟩ := hg.2.2.2.2.1 q hs
      have hq : S.fit (S.tgt q) = true :=
        I.k2 q (by rw [← W.keySrc r q hs]; exact hp) (I.nkf x r q hs (by have := hg.2.2.1; omega))
      have hf := W.fT (S.tgt q)
      obtain ⟨w, hwW, hwc⟩ := exists_not_of_count Ws (S.mem (S.tgt q)) (fun j => s.cnt j (S.tgt q)) _ hn
        (fun w h => (hw w h).1) (I.c3 _ hq) (by omega)
      rcases (hw w hwW).2 with h | h
      · exact I.f2 w r hp (by omega)
      · have := I.c1 _ _ h; simp_all
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  clear I W
  cases a
  case store x r Ws =>
    have := hstore x r Ws g
    simp only [eff, up2] at *; grind
  all_goals (clear hstore; simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind)

theorem pres_bd (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∃ n, ∀ r, (eff S o s a).kf r = true → S.ord (S.tgt r) ≤ n := by
  obtain ⟨n, hn⟩ := I.bd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  cases a
  case sign r Ws =>
    refine ⟨max n (S.ord (S.tgt r)), ?_⟩
    simp only [eff]; grind
  all_goals (refine ⟨n, ?_⟩; simp only [eff, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false]; exact hn)

end Lc
