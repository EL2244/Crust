import Freshet.Proof.Views.InvNotarize
/-! # Two locks: a finalize vote keeps a good state good

A recorded finalize vote stands on a notarization whose honest part is a full digest of its view; with the flag down it
is on that digest's block under its table (no F3a), its salt point is the view's (no F3c), and its pad lands in the
table (`good_finalize`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The state with honest party `i`'s finalize vote in view `v` recorded. -/
def addV3 (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : State St :=
  { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) }

theorem v3_addV3 (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (j : Fin St.N) (w : ℕ) :
    (addV3 i v M s).v3 j w = if j = i ∧ w = v then some M else s.v3 j w := by
  simp only [addV3]
  by_cases hj : j = i
  · subst hj; by_cases hw : w = v <;> simp [hw]
  · simp [hj]

/-- **What a finalize vote leaves.** -/
theorem step_finalize_trace (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : State St) (T : PTab St)
    (y : ((Move.finalize (St := St) i v M φ listed chks).Reply × State St) × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (step St a (.finalize i v M φ listed chks) s) T).support) :
    (y.1.2 = s ∧ Extends T y.2) ∨
    (∃ P k tab ent n w1 dig salt pad, y.1.2 = addV3 i v M s ∧ s.locks v = some P ∧ s.keys (v / St.L) = some k ∧
      s.tabs i (v / St.L) = some (tab, ent) ∧ entAt ent v = some (n, w1) ∧ (s.nonces (v / St.L) n).isSome ∧
      i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none ∧ listed.card = St.T ∧
      (∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j)) ∧
      y.2 (.g (.digest (List.ofFn tab ++ M))) = some dig ∧ y.2 (.g (.salt dig φ)) = some salt ∧
      y.2 (.g (.pad dig i (P 3 0 (St.x i)))) = some pad ∧ Extends T y.2) := by
  have hE := ro_extends Point.law _ T y hy
  simp only [step] at hy
  split at hy
  · rename_i P k tab ent hl hk ht
    split at hy
    · rename_i n w1 he
      split at hy
      · rename_i ny ng nc hn
        split_ifs at hy with hc
        · obtain ⟨dig, hdig, -, -, hy⟩ := ro_call_seq _ hy
          simp only [passes, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at hy
          obtain ⟨oks, -, hy⟩ := ro_skip_seq _ hy
          split_ifs at hy with hok
          · obtain ⟨salt, hsalt, -, -, hy⟩ := ro_call_seq _ hy
            obtain ⟨mu, -, hy⟩ := ro_skip_seq _ hy
            obtain ⟨cc, -, hy⟩ := ro_skip_seq _ hy
            obtain ⟨tags, -, hy⟩ := ro_skip_seq _ hy
            obtain ⟨check, -, -, -, hy⟩ := ro_call_seq _ hy
            obtain ⟨pad, hpad, -, -, hy⟩ := ro_call_seq _ hy
            rw [mem_lawWith_pure] at hy
            subst hy
            exact Or.inr ⟨P, k, tab, ent, n, w1, dig, salt, pad, rfl, hl, hk, ht, he, by simp [hn], hc.1, hc.2.1, hc.2.2,
              hok.1, hok.2.2, hdig, hsalt, hpad, hE⟩
          · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, hE⟩
        · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, hE⟩
      · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, hE⟩
    · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, hE⟩
  · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, hE⟩

theorem honest_listed (hV : St.Valid) {listed : Finset (Fin St.N)} (hc : listed.card = St.T) :
    St.D ≤ (listed.filter fun j => j ∉ St.C).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := listed) (fun j => j ∈ St.C)
  have h2 : (listed.filter fun j => j ∈ St.C).card ≤ St.f := by
    rw [← hV.2.1]; exact card_le_card fun j hj => (mem_filter.1 hj).2
  have h3 := hV.1
  simp only [Setting.D, Setting.T] at hc ⊢
  omega

/-- **A finalize vote keeps a good state good.** -/
theorem good_finalize (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256)
    (s : State St) (T : PTab St) (hG : Good a κ b s T)
    (y : ((Move.finalize (St := St) i v M φ listed chks).Reply × State St) × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (step1Pre St a κ b (.finalize i v M φ listed chks) s) T).support)
    (hbs : ¬ badStep (.finalize i v M φ listed chks) s T y.1.2 y.2) : Good a κ b y.1.2 y.2 := by
  have hsplit : step1Pre St a κ b (.finalize i v M φ listed chks) s =
      step St a (.finalize i v M φ listed chks) s >>= fun r => pure () >>= fun _ => pure r := rfl
  rw [hsplit, mem_lawWith_seq] at hy
  obtain ⟨y1, hy1, hy⟩ := hy
  rw [LawfulMonad.pure_bind, mem_lawWith_pure] at hy
  subst hy
  rcases step_finalize_trace a i v M φ listed chks s T y1 hy1 with ⟨hs1, hE⟩ | ⟨P, k, tab, ent, n, w1, dig, salt, pad, hs1,
    hl, hk, ht, he, hn, hi, hview, h0, hcard, hlist, hdig, hsalt, hpad, hE⟩
  · simp only [hs1]; exact hG.mono hE
  · simp only [hs1] at hbs ⊢
    set s' := addV3 i v M s with hs'
    set T' := y1.2
    have hv3 : ∀ j w, s'.v3 j w = if j = i ∧ w = v then some M else s.v3 j w := v3_addV3 i v M s
    have hd' : digOf s' T' i v M = some dig := by
      simp only [digOf, show s'.tabs = s.tabs from rfl, ht]; exact hdig
    have hs'v3 : s'.v3 i v = some M := by rw [hv3, if_pos ⟨rfl, rfl⟩]
    -- the flag's disjuncts are down
    have hno : ¬ ((¬ Opened s v M ∧ ∃ z, padPoint s' T' i v = some z ∧ T (.g z) ≠ none) ∨
        (∃ z, padPoint s' T' i v = some z ∧ Pending s T z) ∨
        (∃ j M' dig c, j ∉ St.C ∧ s.v1 j v = some (M', dig, c) ∧ digOf s' T' i v M = some dig ∧
          (M' ≠ M ∨ s.tabs j (v / St.L) ≠ s.tabs i (v / St.L))) ∨
        (∃ dig z, digOf s' T' i v M = some dig ∧ saltPoint s' T' v dig = some z ∧ z ≠ .salt dig φ)) :=
      fun h => hbs ⟨h0, hs'v3, h⟩
    have hF3a : ∀ j M' c, j ∉ St.C → s.v1 j v = some (M', dig, c) → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L) :=
      fun j M' c hj h => by
        by_contra h'; rw [not_and_or] at h'
        exact hno (Or.inr (Or.inr (Or.inl ⟨j, M', dig, c, hj, h, hd', h'⟩)))
    have hF3c : ∀ z, saltPoint s' T' v dig = some z → z = .salt dig φ := fun z hz => by
      by_contra h'; exact hno (Or.inr (Or.inr (Or.inr ⟨dig, z, hd', hz, h'⟩)))
    have hb : ∀ X w, bindingOf a s' X w = bindingOf a s X w := fun _ _ => rfl
    have hpad_s' : ∀ X j w, ¬ (j = i ∧ w = v) → padOf s' X j w = padOf s X j w ∧ padPoint s' X j w = padPoint s X j w :=
      fun X j w hjw => by
        have : s'.v3 j w = s.v3 j w := by rw [hv3, if_neg hjw]
        simp only [padOf, padPoint, this]; exact ⟨rfl, rfl⟩
    have hpad_iv : ∀ X, Extends T' X → padOf s' X i v = some pad ∧
        padPoint s' X i v = some (.pad dig i (P 3 0 (St.x i))) := fun X e => by
      have hdX : X (.g (.digest (List.ofFn tab ++ M))) = some dig := e _ _ hdig
      have hpX : X (.g (.pad dig i (P 3 0 (St.x i)))) = some pad := e _ _ hpad
      have hdo : digOf s' X i v M = some dig := by
        simp only [digOf, show s'.tabs = s.tabs from rfl, ht]; exact hdX
      refine ⟨?_, ?_⟩
      · simp only [padOf, hs'v3, show s'.locks = s.locks from rfl, hl, hdo, hpX]
      · simp only [padPoint, hs'v3, show s'.locks = s.locks from rfl, hl, hdo, Option.map_some]
    have hvt : ∀ j w, Voted s' j w → (j = i ∧ w = v) ∨ Voted s j w := fun j w h => by
      by_cases e : j = i ∧ w = v
      · exact Or.inl e
      · right; rcases h with h | h
        · exact Or.inl h
        · right; rw [hv3, if_neg e] at h; exact h
    -- the view is full on dig, through an honest listed party
    have hsubL : listed.filter (fun j => j ∉ St.C) ⊆ notarizers s v dig := fun j hj => by
      rw [mem_filter] at hj; rw [mem_notarizers]; exact ⟨hj.2, M, chks j, hlist j hj.1 hj.2⟩
    have hfullv : St.D ≤ (notarizers s v dig).card := (honest_listed hV hcard).trans (card_le_card hsubL)
    obtain ⟨j0, hj0⟩ := card_pos.1 (lt_of_lt_of_le (D_pos hV) (honest_listed hV hcard))
    rw [mem_filter] at hj0
    have hj0v := hlist j0 hj0.1 hj0.2
    -- a vote that is not the new one, and opened views stay opened
    have hold : ∀ j w M', ¬ (j = i ∧ w = v) → s'.v3 j w = some M' → s.v3 j w = some M' := fun j w M' e h => by
      rwa [hv3, if_neg e] at h
    have hopen : ∀ w M', Opened s w M' → Opened s' w M' := fun w M' h => by
      refine le_trans h (card_le_card fun p hp => ?_)
      simp only [finalizers, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨hp.1, ?_⟩
      by_cases e : p = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := e; rw [h0] at hp; exact absurd hp.2 (by simp)
      · rw [hv3, if_neg e]; exact hp.2
    have hpadPT : ∀ j w z, padPoint s T j w = some z → s.v3 j w ≠ none → padOf s T j w ≠ none → T (.g z) ≠ none :=
      fun j w z hz _ hp => by
        simp only [padPoint, padOf] at hz hp
        split at hz
        · rename_i M' P' h3 hl'
          simp only [h3, hl'] at hp
          rcases hd : digOf s T j w M' with _ | d
          · rw [hd] at hz; cases hz
          · rw [hd] at hz hp; simp only [Option.map_some, Option.some.injEq] at hz; subst hz; exact hp
        · cases hz
    refine ⟨fun T'' e => ⟨fun w hw => ?_, fun j w hw => ?_⟩, fun j w h => ?_, hG.consistent, hG.share, fun h => ?_,
      fun h => ?_, hG.rising, hG.tabsShown, hG.together, fun j w M' d c hj h1 => ?_, fun j w M' hw hj h3 => ?_,
      fun j w M' hw hj h3 => ?_, hG.views, fun j w M0 M' d q hw hj h3 hf => ?_,
      fun j j' w w' M' M'' z hw hw' hj hj' h3 ho h3' hz hz' => ?_, slots_of hV a κ T' hG.consistent hG.rising⟩
    · -- bindings settle
      rw [hb, hb, (hG.settled T'' (hE.trans e)).1 w hw, (hG.settled T' hE).1 w hw]
    · -- pads settle
      by_cases e' : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := e'
        obtain ⟨p1, q1⟩ := hpad_iv T'' e
        obtain ⟨p2, q2⟩ := hpad_iv T' (fun _ _ h => h)
        exact ⟨p1.trans p2.symm, q1.trans q2.symm⟩
      · rw [(hpad_s' T'' j w e').1, (hpad_s' T' j w e').1, (hpad_s' T'' j w e').2, (hpad_s' T' j w e').2]
        obtain ⟨p1, q1⟩ := (hG.settled T'' (hE.trans e)).2 j w hw
        obtain ⟨p2, q2⟩ := (hG.settled T' hE).2 j w hw
        exact ⟨p1.trans p2.symm, q1.trans q2.symm⟩
    · -- votes stand
      rcases hvt j w h with ⟨rfl, rfl⟩ | h'
      · exact ⟨by show s.tabs j (w / St.L) ≠ none; rw [ht]; simp, by show s.locks w ≠ none; rw [hl]; simp⟩
      · exact hG.stand j w h'
    · -- no key: no vote of the target
      obtain ⟨h1, h2, h3⟩ := hG.noKey h
      refine ⟨h1, h2, fun j w hw => ⟨(h3 j w hw).1, ?_⟩⟩
      rw [hv3]; split_ifs with e'
      · obtain ⟨rfl, rfl⟩ := e'; rw [hw] at hk
        have h' : s.keys κ = none := h
        rw [h'] at hk; cases hk
      · exact (h3 j w hw).2
    · -- no table: no vote of the target
      have h3 := hG.noTable h
      intro j w hw
      refine ⟨(h3 j w hw).1, ?_⟩
      rw [hv3]; split_ifs with e'
      · obtain ⟨rfl, rfl⟩ := e'; rw [hw] at hn
        have h' : s.nonces κ n = none := h n
        rw [h'] at hn; cases hn
      · exact (h3 j w hw).2
    · exact fun h' => hG.mults j w M' d c hj h1 (by
        rcases hT : T (.g (.mult d)) with _ | x
        · rfl
        · rw [hE _ _ hT] at h'; cases h')
    · -- pads
      by_cases e' : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := e'; rw [(hpad_iv T' (fun _ _ h => h)).1]; simp
      · rw [(hpad_s' T' j w e').1, ((hG.settled T' hE).2 j w hw).1]
        rw [hv3, if_neg e'] at h3; exact hG.pads j w M' hw hj h3
    · -- bound
      by_cases e' : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := e'
        rw [hv3, if_pos ⟨rfl, rfl⟩] at h3; cases h3
        -- the view is full on dig, through an honest listed party
        have hsub : listed.filter (fun j => j ∉ St.C) ⊆ notarizers s w dig := fun j hj => by
          rw [mem_filter] at hj; rw [mem_notarizers]; exact ⟨hj.2, M, chks j, hlist j hj.1 hj.2⟩
        have hfull : St.D ≤ (notarizers s w dig).card := (honest_listed hV hcard).trans (card_le_card hsub)
        obtain ⟨j0, hj0⟩ := card_pos.1 (lt_of_lt_of_le (D_pos hV) (honest_listed hV hcard))
        rw [mem_filter] at hj0
        have hj0v := hlist j0 hj0.1 hj0.2
        rcases hf : fullOf s w with _ | ⟨M'', d'', q⟩
        · exfalso
          have := fullOf_of (s := s) (v := w) (M, dig, j0) hj0.2 ⟨chks j0, hj0v⟩ hfull
          rw [hf] at this; cases this
        · obtain ⟨hq, ⟨cq, hqv⟩, hqd⟩ := fullOf_spec hf
          have ed := full_unique hV s w hqd hfull
          simp only at ed hqv hq
          subst ed
          obtain ⟨eM, etq⟩ := hG.consistent w q j0 M'' M d'' cq (chks j0) hq hj0.2 hqv hj0v
          obtain ⟨-, eti⟩ := hF3a j0 M (chks j0) hj0.2 hj0v
          have heq : entOf s q w = some (n, w1) := by
            show (s.tabs q (w / St.L)).bind (fun t => entAt t.2 w) = _
            rw [etq, eti, ht]; simpa using he
          obtain ⟨α, hα⟩ : ∃ α, T' (.g (.mult d'')) = some α := by
            obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hG.mults j0 w M d'' (chks j0) hj0.2 hj0v)
            exact ⟨x, hE _ _ hx⟩
          have hsp : saltPoint s' T' w d'' = some (.salt d'' (keyPoly (firstLock P α))) := by
            simp only [saltPoint, show s'.locks = s.locks from rfl, hl, hα]
          have hφ := hF3c _ hsp
          injection hφ with _ hφ
          rw [hb, bindingOf_eq, hf]
          simp only [bindingVia, heq, hk, keyOf, hl, hα, hφ, hsalt, Option.map_some]
          exact ⟨_, _, rfl, (block_view (hG.views _ _ _ _ _ hqv)).trans eM⟩
      · rw [hb, (hG.settled T' hE).1 w hw]
        rw [hv3, if_neg e'] at h3; exact hG.bound j w M' hw hj h3
    · -- v3tab
      show s.tabs j (w / St.L) = s.tabs q (w / St.L)
      have hf' : fullOf s w = some (M', d, q) := hf
      by_cases e' : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := e'
        obtain ⟨hq, ⟨cq, hqv⟩, hqd⟩ := fullOf_spec hf'
        have ed := full_unique hV s w hqd hfullv
        simp only at ed hqv hq
        subst ed
        obtain ⟨-, etq⟩ := hG.consistent w q j0 M' M d cq (chks j0) hq hj0.2 hqv hj0v
        obtain ⟨-, eti⟩ := hF3a j0 M (chks j0) hj0.2 hj0v
        exact (etq.trans eti).symm
      · exact hG.v3tab j w M0 M' d q hw hj (hold j w M0 e' h3) hf'
    · -- padOne
      have hpp : ∀ j w, ¬ (j = i ∧ w = v) → w / St.L = κ → padPoint s' T' j w = padPoint s T j w := fun j w e hw => by
        rw [(hpad_s' T' j w e).2, ((hG.settled T' hE).2 j w hw).2]
      by_cases e1 : j = i ∧ w = v <;> by_cases e2 : j' = i ∧ w' = v
      · exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
      · -- the new vote's pad point was another vote's pad point in the table before
        exfalso
        obtain ⟨rfl, rfl⟩ := e1
        have h3'' := hold j' w' M'' e2 h3'
        rw [hpp j' w' e2 hw'] at hz'
        have hT : T (.g z) ≠ none := hpadPT j' w' z hz' (by simp [h3'']) (hG.pads j' w' M'' hw' hj' h3'')
        have hM : M' = M := by rw [hs'v3] at h3; exact (Option.some.inj h3).symm
        subst hM
        exact hno (Or.inl ⟨fun hh => ho (hopen _ _ hh), z, hz, hT⟩)
      · -- the new vote's pad point is a pending pad point
        exfalso
        obtain ⟨rfl, rfl⟩ := e2
        have h3o := hold j w M' e1 h3
        rw [hpp j w e1 hw] at hz
        exact hno (Or.inr (Or.inl ⟨z, hz', j, w, M', hj, h3o, fun hh => ho (hopen _ _ hh), hz⟩))
      · have h3o := hold j w M' e1 h3
        have h3o' := hold j' w' M'' e2 h3'
        rw [hpp j w e1 hw] at hz; rw [hpp j' w' e2 hw'] at hz'
        exact hG.padOne j j' w w' M' M'' z hw hw' hj hj' h3o (fun hh => ho (hopen _ _ hh)) h3o' hz hz'
end Freshet.Views
