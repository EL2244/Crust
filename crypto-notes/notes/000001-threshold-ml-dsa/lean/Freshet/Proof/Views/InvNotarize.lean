import Freshet.Proof.Views.Stable
/-! # Two locks: a notarize vote keeps a good state good

A recorded notarize vote adds a consistent vote (the flag's collision disjunct is down); if it makes a digest of the
target full, the early reads leave the points of the new binding in the table (`touch_trace`), so the binding settles
(`bindingVia_stable`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- **A recorded notarize vote keeps a good state good**, given the settled bindings and bound blocks of the new state. -/
theorem good_addV1_gen (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T T' : PTab St}
    (hG : Good a κ b s T) (hE : Extends T T') {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256}
    {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    (hl : (s.locks v).isSome) (ht : s.tabs i (v / St.L) = some (tab, ent)) (hview : St.view M = v)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none)
    (hc1 : Consistent (addV1 i v (M, dig, chk) s)) (hm : T' (.g (.mult dig)) ≠ none)
    (hset : Settled a κ (addV1 i v (M, dig, chk) s) T')
    (hbnd : ∀ j w M', w / St.L = κ → j ∉ St.C → (addV1 i v (M, dig, chk) s).v3 j w = some M' →
      ∃ n bd, bindingOf a (addV1 i v (M, dig, chk) s) T' w = some (n, bd) ∧ St.block (w / St.L) bd.msg = M') :
    Good a κ b (addV1 i v (M, dig, chk) s) T' := by
  have hG' := hG.mono hE
  set s1 := addV1 i v (M, dig, chk) s with hs1
  have hv1 : ∀ j w, s1.v1 j w = if j = i ∧ w = v then some (M, dig, chk) else s.v1 j w := fun j w => by
    by_cases e : w = v
    · subst e; rw [v1_addV1]; by_cases hj : j = i <;> simp [hj]
    · rw [v1_addV1_ne i _ s e]; simp [e]
  refine ⟨hset, fun j w hvt => ?_, hc1, hG.share, fun h => ?_, fun h => ?_, hG.rising, hG.tabsShown, hG.together,
    fun j w M' d c hj h => ?_, fun j w M' hw hj h => ?_, hbnd, fun j w M' d c h => ?_,
    fun j w M0 M' d q hw hj h3 hf => ?_, fun j j' w w' M' M'' z hw hw' hj hj' h3 ho h3' hz hz' => ?_,
    slots_of hV a κ T' hc1 hG.rising⟩
  · by_cases e : j = i ∧ w = v
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨by show s.tabs j (w / St.L) ≠ none; rw [ht]; simp, by show s.locks w ≠ none; exact Option.isSome_iff_ne_none.1 hl⟩
    · refine hG.stand j w ?_
      rcases hvt with h | h
      · left; rw [hv1, if_neg e] at h; exact h
      · right; exact h
  · obtain ⟨h1, h2, h3⟩ := hG.noKey h
    refine ⟨h1, h2, fun j w hw => ⟨?_, (h3 j w hw).2⟩⟩
    rw [hv1]; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; rw [hw, h2] at ht; cases ht
    · exact (h3 j w hw).1
  · have h3 := hG.noTable h
    intro j w hw
    refine ⟨?_, (h3 j w hw).2⟩
    rw [hv1]; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [hw] at ht
      obtain ⟨-, hn⟩ := hG.tabsShown j tab ent ht
      have := hn 0 (hV.2.2.2.2.2.2.2.2)
      have h' : s.nonces κ 0 = none := h 0
      rw [h'] at this; cases this
    · exact (h3 j w hw).1
  · rw [hv1] at h; split_ifs at h with e
    · cases h; exact hm
    · exact hG'.mults j w M' d c hj h
  · rw [(hset T' (fun _ _ e => e)).2 j w hw |>.1]
    show padOf s T' j w ≠ none
    rw [((hG.settled T' hE).2 j w hw).1]; exact hG.pads j w M' hw hj h
  · rw [hv1] at h; split_ifs at h with e
    · obtain ⟨-, rfl⟩ := e; cases h; exact hview
    · exact hG.views j w M' d c h
  · -- a finalize vote's table is the table of the full digest's voters
    have h3s : s.v3 j w = some M0 := h3
    obtain ⟨n0, bd0, hb0, -⟩ := hG.bound j w M0 hw hj h3s
    obtain ⟨M0', d0, q0, c0, -, hf0, hq0v, hq0, -, hD0, -⟩ := bindingOf_full hb0
    have e0 := hG.v3tab j w M0 M0' d0 q0 hw hj h3s hf0
    show s.tabs j (w / St.L) = s.tabs q (w / St.L)
    rw [e0]
    obtain ⟨hq, ⟨cq, hqv⟩, hqd⟩ := fullOf_spec hf
    have hq0i : ¬ (q0 = i ∧ w = v) := fun ⟨e1, e2⟩ => by subst e1; subst e2; rw [h0] at hq0v; cases hq0v
    have hq0v1 : s1.v1 q0 w = some (M0', d0, c0) := by rw [hv1, if_neg hq0i]; exact hq0v
    have hD1 : St.D ≤ (notarizers s1 w d0).card := by
      refine hD0.trans (card_le_card fun p hp => ?_)
      rw [mem_notarizers] at hp ⊢
      obtain ⟨hpc, Mp, cp, hpv⟩ := hp
      have hpi : ¬ (p = i ∧ w = v) := fun ⟨e1, e2⟩ => by subst e1; subst e2; rw [h0] at hpv; cases hpv
      exact ⟨hpc, Mp, cp, by rw [hv1, if_neg hpi]; exact hpv⟩
    have ed := full_unique hV s1 w hqd hD1
    simp only at ed hqv
    subst ed
    exact ((hc1 w q0 q M0' M' _ c0 cq hq0 hq hq0v1 hqv).2).symm ▸ rfl
  · -- a pending pad point belongs to one finalize vote
    have hs3 : ∀ j w, s1.v3 j w = s.v3 j w := fun _ _ => rfl
    rw [show padPoint s1 T' j w = padPoint s T' j w from rfl, ((hG.settled T' hE).2 j w hw).2] at hz
    rw [show padPoint s1 T' j' w' = padPoint s T' j' w' from rfl, ((hG.settled T' hE).2 j' w' hw').2] at hz'
    exact hG.padOne j j' w w' M' M'' z hw hw' hj hj' h3 ho h3' hz hz'

/-- The same, with the bindings unchanged. -/
theorem good_addV1 (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T T' : PTab St}
    (hG : Good a κ b s T) (hE : Extends T T') {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256}
    {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    (hl : (s.locks v).isSome) (ht : s.tabs i (v / St.L) = some (tab, ent)) (hview : St.view M = v)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none)
    (hc1 : Consistent (addV1 i v (M, dig, chk) s)) (hm : T' (.g (.mult dig)) ≠ none)
    (hb : ∀ T'' w, w / St.L = κ → bindingOf a (addV1 i v (M, dig, chk) s) T'' w = bindingOf a s T'' w) :
    Good a κ b (addV1 i v (M, dig, chk) s) T' := by
  have hG' := hG.mono hE
  refine good_addV1_gen hV hG hE hl ht hview hi h0 hc1 hm (settled_congr hb (fun _ _ _ _ => ⟨rfl, rfl⟩) hG'.settled)
    (fun j w M' hw hj h => ?_)
  rw [hb T' w hw]; exact hG'.bound j w M' hw hj h

theorem bindingOf_addV1_ne {a : Rho × Mat} {s : State St} {i : Fin St.N} {v : ℕ} (rec : Bytes × Dig × (Fin 32 → Fin 256))
    (X : PTab St) {w : ℕ} (hw : w ≠ v) : bindingOf a (addV1 i v rec s) X w = bindingOf a s X w := by
  rw [bindingOf_eq, bindingOf_eq, fullOf_congr fun j => v1_addV1_ne i rec s hw j]
  rcases fullOf s w with _ | ⟨M, d, q⟩
  · rfl
  · rfl

/-- **The binding of a view that becomes full settles.** -/
theorem settled_addV1_full (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T T' : PTab St}
    (hG : Good a κ b s T) (hE : Extends T T') {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256}
    {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {n : Fin St.L} {w1 : Vec 6 (ZMod 16)} {k : Key St}
    {P : Fin 4 → St.F → St.F → St.F} {α : Fin 2 → St.F} {salt : Core.Salt}
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hc1 : Consistent (addV1 i v (M, dig, chk) s))
    (hfull : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    (ht : s.tabs i (v / St.L) = some (tab, ent)) (hent : entAt ent v = some (n, w1)) (hk : s.keys (v / St.L) = some k)
    (hl : s.locks v = some P) (hm : T' (.g (.mult dig)) = some α)
    (hsalt : T' (.g (.salt dig (keyPoly (firstLock P α)))) = some salt)
    (h1 : T' (.h (PK.of a k.t).encode) ≠ none)
    (h2 : T' (.h (take 64 (lookH T' (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ≠ none)
    (h3 : T' (.h (take 64 (lookH T' (take 64 (lookH T' (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ++ w1Encode w1)) ≠ none)
    (h4 : T' (.h (take 48 (lookH T' (take 64 (lookH T' (take 64 (lookH T' (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ++
      w1Encode w1)))) ≠ none) :
    Settled a κ (addV1 i v (M, dig, chk) s) T' := by
  set s1 := addV1 i v (M, dig, chk) s with hs1
  have hv1i : s1.v1 i v = some (M, dig, chk) := by rw [hs1, v1_addV1, if_pos rfl]
  -- the binding of v read through any voter is read through i
  have hvia : ∀ X, bindingOf a s1 X v = bindingVia a s1 X v M dig i := fun X => by
    rw [bindingOf_eq]
    rcases hf : fullOf s1 v with _ | ⟨M'', d'', q⟩
    · exfalso
      have := fullOf_of (s := s1) (v := v) (M, dig, i) hi ⟨chk, hv1i⟩ hfull.ge
      rw [hf] at this; cases this
    · obtain ⟨hq, ⟨c'', hq1⟩, hqd⟩ := fullOf_spec hf
      have e := full_unique hV s1 v hqd hfull.ge
      simp only at e hq1
      subst e
      exact bindingVia_voter a hc1 X hq hi hq1 hv1i
  have he : entOf s1 i v = some (n, w1) := by
    show (s.tabs i (v / St.L)).bind (fun t => entAt t.2 v) = some (n, w1); rw [ht]; simpa using hent
  intro T'' e
  refine ⟨fun w hw => ?_, fun j w hw => ⟨?_, ?_⟩⟩
  · by_cases hwv : w = v
    · subst hwv
      rw [hvia, hvia]
      exact bindingVia_stable a s1 T' w M dig i n w1 k P α salt he hk hl hm hsalt h1 h2 h3 h4 T'' e
    · rw [bindingOf_addV1_ne _ T'' hwv, bindingOf_addV1_ne _ T' hwv]
      have hb := (hG.settled T'' (hE.trans e)).1 w hw
      have hb' := (hG.settled T' hE).1 w hw
      rw [hb, hb']
  · show padOf s T'' j w = padOf s T' j w
    rw [((hG.settled T'' (hE.trans e)).2 j w hw).1, ((hG.settled T' hE).2 j w hw).1]
  · show padPoint s T'' j w = padPoint s T' j w
    rw [((hG.settled T'' (hE.trans e)).2 j w hw).2, ((hG.settled T' hE).2 j w hw).2]

/-- **The bound blocks after a view becomes full**: it has no finalize vote yet, and the other views keep theirs. -/
theorem bound_addV1_full (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T T' : PTab St}
    (hG : Good a κ b s T) (hE : Extends T T') {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256}
    (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v1 i v = none)
    (hfull : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D) :
    ∀ j w M', w / St.L = κ → j ∉ St.C → (addV1 i v (M, dig, chk) s).v3 j w = some M' →
      ∃ n bd, bindingOf a (addV1 i v (M, dig, chk) s) T' w = some (n, bd) ∧ St.block (w / St.L) bd.msg = M' := by
  intro j w M' hw hj h3
  have h3' : s.v3 j w = some M' := h3
  by_cases hwv : w = v
  · subst hwv
    have := no_v3_before hV hG hv hi h0 hfull j hj
    rw [this] at h3'; cases h3'
  · rw [bindingOf_addV1_ne _ T' hwv, (hG.settled T' hE).1 w hw]
    exact hG.bound j w M' hw hj h3'

theorem hnew_of_not_bad {s : State St} {T T' : PTab St} {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig}
    {chk : Fin 32 → Fin 256} (h0 : s.v1 i v = none)
    (hbs : ¬ badStep (.notarize i v M) s T (addV1 i v (M, dig, chk) s) T') :
    ∀ j M' c', j ∉ St.C → s.v1 j v = some (M', dig, c') → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L) := by
  intro j M' c' hj h
  by_contra hne
  apply hbs
  refine ⟨h0, dig, chk, by rw [v1_addV1, if_pos rfl], Or.inr ⟨j, M', c', hj, h, ?_⟩⟩
  by_contra h'; push Not at h'; exact hne ⟨h'.1, h'.2⟩

/-- **A notarize vote keeps a good state good.** -/
theorem good_notarize (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (s : State St) (T : PTab St) (hG : Good a κ b s T) (y : ((Move.notarize (St := St) i v M).Reply × State St) × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (step1Pre St a κ b (.notarize i v M) s) T).support)
    (hbs : ¬ badStep (.notarize i v M) s T y.1.2 y.2) : Good a κ b y.1.2 y.2 := by
  have hsplit : step1Pre St a κ b (.notarize i v M) s =
      step St a (.notarize i v M) s >>= fun r => extra a (.notarize i v M) r >>= fun _ => pure r := rfl
  rw [hsplit, mem_lawWith_seq] at hy
  obtain ⟨y1, hy1, hy⟩ := hy
  rcases step_notarize_trace a i v M s T y1 hy1 with ⟨hr1, hs1, hT1⟩ | ⟨dig, α, chk, P, tab, ent, hr1, hs1, hl, ht, hent,
    hi, hview, h0, hdig, hmul⟩
  · have : extra a (.notarize i v M) y1.1 = pure () := by simp [extra, hr1]
    rw [this, LawfulMonad.pure_bind, mem_lawWith_pure] at hy
    subst hy; simp only [hs1, hT1]; exact hG
  · have hE1 := ro_extends Point.law _ T y1 hy1
    set s1 := addV1 i v (M, dig, chk) s with hs1'
    have hv1i : s1.v1 i v = some (M, dig, chk) := by rw [hs1', v1_addV1, if_pos rfl]
    obtain ⟨vote, hvote⟩ := Option.isSome_iff_exists.1 hr1
    have hext : extra a (.notarize i v M) y1.1 =
        if (notarizers s1 v dig).card = St.D then touch a s1 i v M dig else pure () := by
      simp only [extra, hvote, hs1, hv1i]
    rw [hext] at hy
    have hys : y.1.2 = s1 ∧ Extends y1.2 y.2 := by
      split_ifs at hy
      · obtain ⟨e, hE, -⟩ := touch_trace a s1 i v M dig y1.2 y1.1 y hy; exact ⟨by rw [e, hs1], hE⟩
      · rw [LawfulMonad.pure_bind, mem_lawWith_pure] at hy; subst hy; exact ⟨hs1, fun _ _ e => e⟩
    rw [hys.1] at hbs ⊢
    have hE : Extends T y.2 := hE1.trans hys.2
    have hc1 : Consistent s1 := consistent_addV1 hG.consistent hi h0 (hnew_of_not_bad h0 hbs)
    have hm : y.2 (.g (.mult dig)) = some α := hys.2 _ _ hmul
    have hl' : (s.locks v).isSome := by simp [hl]
    by_cases hfull : (notarizers s1 v dig).card = St.D
    · by_cases hv : v / St.L = κ
      · -- the view of the target becomes full: its binding settles
        obtain ⟨n, w1, hnw⟩ : ∃ n w1, entAt ent v = some (n, w1) := by
          obtain ⟨⟨n, w1⟩, h⟩ := Option.isSome_iff_exists.1 hent; exact ⟨n, w1, h⟩
        obtain ⟨k, hk⟩ : ∃ k, s.keys (v / St.L) = some k := by
          rw [hv] at ht ⊢; exact Option.isSome_iff_exists.1 (hG.tabsShown i tab ent ht).1
        rw [if_pos hfull] at hy
        obtain ⟨-, -, hpres⟩ := touch_trace a s1 i v M dig y1.2 y1.1 y hy
        obtain ⟨salt, hsalt, h1, h2, h3, h4⟩ := hpres P k tab ent n w1 α hl hk ht hnw hmul
        exact good_addV1_gen hV hG hE hl' ht hview hi h0 hc1 (by rw [hm]; simp)
          (settled_addV1_full hV hG hE hi h0 hc1 hfull ht hnw hk hl hm hsalt h1 h2 h3 h4)
          (bound_addV1_full hV hG hE hv hi h0 hfull)
      · exact good_addV1 hV hG hE hl' ht hview hi h0 hc1 (by rw [hm]; simp) fun T'' w hw =>
          bindingOf_addV1_ne _ T'' (fun e => hv (e ▸ hw))
    · exact good_addV1 hV hG hE hl' ht hview hi h0 hc1 (by rw [hm]; simp) fun T'' w _ =>
        bindingOf_addV1 hV a T'' hi h0 hc1 hfull w
end Freshet.Views
