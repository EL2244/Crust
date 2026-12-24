import Freshet.Proof.Views.Inv
/-! # Two locks: the step of a notarize vote in a view of the target key -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}


/-- A finalize vote in a view of the target needs a full digest of the view. -/
theorem full_of_v3 {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St} (hG : Good a κ b s T) {j : Fin St.N}
    {v : ℕ} {M : Bytes} (hv : v / St.L = κ) (hj : j ∉ St.C) (h3 : s.v3 j v = some M) :
    ∃ d, St.D ≤ (notarizers s v d).card := by
  obtain ⟨n, bd, hb, -⟩ := hG.bound j v M hv hj h3
  rw [bindingOf_eq] at hb
  rcases hf : fullOf s v with _ | ⟨M', d, p⟩
  · rw [hf] at hb; cases hb
  · exact ⟨d, (fullOf_spec hf).2.2⟩

/-- Before the vote that makes its digest full, a view of the target has no honest finalize vote. -/
theorem no_v3_before (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D) :
    ∀ j, j ∉ St.C → s.v3 j v = none := by
  intro j hj
  by_contra h3
  obtain ⟨M', h3'⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨d, hd⟩ := full_of_v3 hG hv hj h3'
  have hd1 : St.D ≤ (notarizers (addV1 i v (M, dig, chk) s) v d).card :=
    hd.trans (card_le_card (notarizers_mono i v _ s h0 d))
  have e := full_unique hV _ v hd1 hf.ge
  subst e
  rw [notarizers_addV1 i v M d chk s hi h0, card_insert_of_notMem] at hf
  · omega
  · rw [mem_notarizers]; rintro ⟨-, M'', c, h⟩; rw [h0] at h; cases h


theorem entAt_inj {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (hr : Rising ent) {w v : ℕ}
    {x y : Fin St.L × Vec 6 (ZMod 16)} (hw : entAt ent w = some x) (hv : entAt ent v = some y) (e : x.1 = y.1) :
    w % St.L = v % St.L := by
  simp only [entAt] at hw hv
  split_ifs at hw hv with h1 h2
  rcases lt_trichotomy (⟨w % St.L, h1⟩ : Fin St.L) ⟨v % St.L, h2⟩ with h | h | h
  · have := hr _ _ h x y hw hv; omega
  · exact congrArg Fin.val h
  · have := hr _ _ h y x hv hw; omega

theorem bindingOf_some {a : Rho × Mat} {s : State St} {T : PTab St} {w : ℕ} {m : Fin St.L} {bd : Core.Binding}
    (h : bindingOf a s T w = some (m, bd)) : ∃ M d q, fullOf s w = some (M, d, q) ∧ ∃ w1, entOf s q w = some (m, w1) := by
  rw [bindingOf_eq] at h
  rcases hf : fullOf s w with _ | ⟨M, d, q⟩
  · rw [hf] at h; cases h
  · rw [hf] at h
    simp only [bindingVia] at h
    rcases he : entOf s q w with _ | ⟨m', w1⟩
    · rw [he] at h; cases h
    · rw [he] at h
      split at h
      · rename_i n w1' k φ h1 h2 h3
        obtain ⟨salt, -, hs⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at hs
        refine ⟨M, d, q, rfl, w1, ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rw [he, h1.1, hs.1]
      · cases h

theorem notarizers_mono_any (i : Fin St.N) (v : ℕ) (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St)
    (h0 : s.v1 i v = none) (w : ℕ) (d : Dig) : notarizers s w d ⊆ notarizers (addV1 i v rec s) w d := by
  by_cases hw : w = v
  · subst hw; exact notarizers_mono i w rec s h0 d
  · intro j hj
    rw [mem_notarizers] at hj ⊢
    obtain ⟨hc, M, c, h⟩ := hj
    exact ⟨hc, M, c, by rw [v1_addV1_ne i rec s hw]; exact h⟩

/-- **The slot of a view that becomes full is free.** -/
theorem slot_free (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St} (hG : Good a κ b s T)
    {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ) (hi : i ∉ St.C)
    (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    (hc1 : Consistent (addV1 i v (M, dig, chk) s)) {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    (htab : s.tabs i (v / St.L) = some (tab, ent)) {n : Fin St.L} {w1 : Vec 6 (ZMod 16)} (hent : entAt ent v = some (n, w1)) :
    slotView a κ s T n = none := by
  simp only [slotView]
  rw [dif_neg]
  rintro ⟨p, hpw, m, hm, hb⟩
  obtain ⟨Mw, dw, q, hfw, w1', heq⟩ := bindingOf_some hb
  obtain ⟨hq, ⟨cq, hqv⟩, hqd⟩ := fullOf_spec hfw
  set s1 := addV1 i v (M, dig, chk) s
  have hqd1 : St.D ≤ (notarizers s1 p.1 dw).card := hqd.trans (card_le_card (notarizers_mono_any i v _ s h0 p.1 dw))
  have hq1 : q ∈ notarizers s1 p.1 dw := notarizers_mono_any i v _ s h0 p.1 dw (mem_notarizers.2 ⟨hq, Mw, cq, hqv⟩)
  have hi1 : i ∈ notarizers s1 v dig := mem_notarizers.2 ⟨hi, M, chk, by simp [s1, v1_addV1]⟩
  have ht := one_table hV hc1 hqd1 hf.ge (by rw [hpw, hv]) hq1 hi1
  have hts : s.tabs q (p.1 / St.L) = some (tab, ent) := by rw [← htab]; exact ht
  have hent' : entOf s q p.1 = entAt ent p.1 := by simp only [entOf, hts, Option.bind_some]
  have hew : entAt ent p.1 = some (m, w1') := hent' ▸ heq
  have hmn : m = n := Fin.ext hm
  have hmod := entAt_inj (hG.rising i _ tab ent htab) hew hent (by rw [hmn])
  have hpv : p.1 = v := calc
    p.1 = St.L * (p.1 / St.L) + p.1 % St.L := (Nat.div_add_mod _ _).symm
    _ = St.L * (v / St.L) + v % St.L := by rw [hpw, hv, hmod]
    _ = v := Nat.div_add_mod _ _
  -- then v was full in s, but its digest had D - 1 votes
  rw [hpv] at hqd1 hqd
  simp only at hqd hqd1
  have e := full_unique hV s1 v hqd1 hf.ge
  subst e
  rw [notarizers_addV1 i v M dw chk s hi h0, card_insert_of_notMem] at hf
  · omega
  · rw [mem_notarizers]; rintro ⟨-, M'', c, h⟩; rw [h0] at h; cases h


theorem extra_full (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (vote : Vote1 St) (s1 : State St)
    {dig : Dig} {chk : Fin 32 → Fin 256} (h1 : s1.v1 i v = some (M, dig, chk)) (hf : (notarizers s1 v dig).card = St.D) :
    extra a (.notarize i v M) (some vote, s1) = touch a s1 i v M dig := by
  simp only [extra, h1, hf, if_true]

theorem touch_eq (a : Rho × Mat) (s1 : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig)
    {P : Fin 4 → St.F → St.F → St.F} {k : Key St} {n : Fin St.L} {w1 : Vec 6 (ZMod 16)} (hl : s1.locks v = some P)
    (hk : s1.keys (v / St.L) = some k) (he : (s1.tabs i (v / St.L)).bind (fun t => entAt t.2 v) = some (n, w1)) :
    touch a s1 i v M dig = (do
      let α ← hashG (.mult dig)
      let salt ← hashG (.salt dig (keyPoly (firstLock P α)))
      let mu ← digest hashH (PK.of a k.t) (Core.formatted salt (St.body M))
      let _ ← challengeOf hashH mu w1
      pure ()) := by
  simp only [touch, hl, hk, he]

theorem postN_full (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (vote : Vote1 St) (s1 : State St)
    (e : Extra St) {dig : Dig} {chk : Fin 32 → Fin 256} {P : Fin 4 → St.F → St.F → St.F} {k : Key St} {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {n : Fin St.L} {w1 : Vec 6 (ZMod 16)}
    (h1 : s1.v1 i v = some (M, dig, chk)) (hl : s1.locks v = some P) (hk : (eraseK κ s1).keys (v / St.L) = some k)
    (ht : s1.tabs i (v / St.L) = some (tab, ent)) (he : entAt ent v = some (n, w1)) (hf : (notarizers s1 v dig).card = St.D)
    (hv : v / St.L = κ) :
    postN a κ i v M (some vote, (eraseK κ s1, e)) = (do
      let α ← tabG (.mult dig)
      let rep ← call (Call.core (Core.Move.bind n (St.body M) w1))
      match rep with
      | some salt => do
        call (Call.write (.salt dig (keyPoly (firstLock P α))) salt)
        pure (some vote, (eraseK κ s1, e))
      | none => pure (some vote, (eraseK κ s1, e))) := by
  have hn : notarizers (eraseK κ s1) v dig = notarizers s1 v dig := rfl
  simp only [postN, eraseK_v1, eraseK_locks, eraseK_tabs, h1, hl, hk, ht]
  simp only [he, hn, hf, if_true, hv]
  rfl
end Freshet.Views
