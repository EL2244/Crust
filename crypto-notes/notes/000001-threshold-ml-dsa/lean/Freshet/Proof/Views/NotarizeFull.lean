import Freshet.Proof.Views.NotarizeObl
import Freshet.Proof.Views.RoH
/-! # Two locks: a notarize vote that makes a digest of the target's view full

The game reads `G` at the multipliers and at the salt point, then `H` at the salted message. The reduction reads the
multipliers and asks the core to bind the view's slot, which draws a fresh salt and makes the same calls of `H`, then it
writes the salt at the salt point. While the flag stays down the salt point was new, so the two draw the salt alike,
and the reduction's state is read off the game's (`notarize_full_tail`). The step of a notarize vote in a view of the
target follows (`obl_notarize_target`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The calls of `H` that bind a salted message: `μ` and the challenge. -/
def Hq (pk : PK) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (x : Core.Salt) : Prg (Bytes × (Fin 256 → ℤ)) := do
  let mu ← digest call pk (Core.formatted x M)
  let cc ← challengeOf call mu w1
  pure (mu, cc.2)

/-- The table of `H` read at a point, or 0 where it holds nothing. -/
def lookHH (TH : HTab) (y : Bytes) : Out := (TH y).getD 0

theorem Hq_via (pk : PK) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (x : Core.Salt) {β : Type} (K : O St β) :
    (do let mu ← digest hashH pk (Core.formatted x M); let _ ← challengeOf hashH mu w1; K) =
      ((Hq pk M w1 x).via fun y => (call (Point.h y) : O St Out)) >>= fun _ => K := by
  simp only [Hq, via_bind, via_pure, digest, challengeOf, via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl

theorem ro_call_facts {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r : V z × Tab V}
    (hr : r ∈ (ro ν z T).support) : Extends T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, hv⟩ := mem_ro ν hr
  refine ⟨fun y w hy => ?_, by rw [e]; simp⟩
  rw [e]
  by_cases hyz : y = z
  · subst hyz; rw [hv w hy]; simp
  · rw [update_of_ne hyz]; exact hy

theorem extends_look {TH TH' : HTab} (h : Extends TH TH') {y : Bytes} {o : Out} (hy : TH y = some o) :
    lookHH TH' y = o := by simp [lookHH, h y o hy]

/-- **What the calls of `H` leave**: the table grows, and `μ` and `c` read back from it. -/
theorem Hq_support (pk : PK) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (x : Core.Salt) (TH : HTab) :
    ∀ t ∈ (lawWith (ro fun _ : Bytes => unif Out) (Hq pk M w1 x) TH).support, Extends TH t.2 ∧
      t.1.1 = take 64 (lookHH t.2 (take 64 (lookHH t.2 pk.encode) ++ Core.formatted x M)) ∧
      t.1.2 = sampleInBall (lookHH t.2 (take 48 (lookHH t.2 (t.1.1 ++ w1Encode w1)))) := by
  intro t ht
  simp only [Hq, digest, challengeOf, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at ht
  rw [mem_lawWith_seq] at ht
  obtain ⟨r1, hr1, ht⟩ := ht
  rw [lawWith_call] at hr1
  obtain ⟨e1, h1⟩ := ro_call_facts _ hr1
  rw [mem_lawWith_seq] at ht
  obtain ⟨r2, hr2, ht⟩ := ht
  rw [lawWith_call] at hr2
  obtain ⟨e2, h2⟩ := ro_call_facts _ hr2
  rw [mem_lawWith_seq] at ht
  obtain ⟨r3, hr3, ht⟩ := ht
  rw [lawWith_call] at hr3
  obtain ⟨e3, h3⟩ := ro_call_facts _ hr3
  rw [mem_lawWith_seq] at ht
  obtain ⟨r4, hr4, ht⟩ := ht
  rw [lawWith_call] at hr4
  obtain ⟨e4, h4⟩ := ro_call_facts _ hr4
  rw [mem_lawWith_pure] at ht
  subst ht
  have E4 : Extends r1.2 r4.2 := e2.trans (e3.trans e4)
  refine ⟨e1.trans E4, ?_, ?_⟩
  · simp only
    rw [extends_look E4 h1, extends_look (e3.trans e4) h2]
  · simp only
    rw [extends_look e4 h3, extends_look (fun y w h => h) h4]

/-- **The binding of the view that became full.** -/
theorem bindingOf_full_view (hV : St.Valid) (a : Rho × Mat) {s1 : State St} (hc1 : Consistent s1) {i : Fin St.N}
    {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hi : i ∉ St.C) (h1 : s1.v1 i v = some (M, dig, chk))
    (hf : St.D ≤ (notarizers s1 v dig).card) {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    (htab : s1.tabs i (v / St.L) = some (tab, ent)) {n : Fin St.L} {w1 : Vec 6 (ZMod 16)} (hent : entAt ent v = some (n, w1))
    {P : Fin 4 → St.F → St.F → St.F} (hl : s1.locks v = some P) {k : Key St} (hk : s1.keys (v / St.L) = some k)
    {T2 : PTab St} {α : Fin 2 → St.F} (hα : T2 (.g (.mult dig)) = some α) {x : Core.Salt}
    (hx : T2 (.g (.salt dig (keyPoly (firstLock P α)))) = some x) :
    bindingOf a s1 T2 v = some (n, ⟨St.body M, w1, x,
      take 64 (lookH T2 (take 64 (lookH T2 (PK.of a k.t).encode) ++ Core.formatted x (St.body M))),
      sampleInBall (lookH T2 (take 48 (lookH T2 (take 64 (lookH T2 (take 64 (lookH T2 (PK.of a k.t).encode) ++
        Core.formatted x (St.body M))) ++ w1Encode w1))))⟩) := by
  have hsome := fullOf_of (s := s1) (v := v) (M, dig, i) hi ⟨chk, h1⟩ hf
  obtain ⟨⟨M', d', q⟩, hq⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hqc, ⟨c', hqv⟩, hqd⟩ := fullOf_spec hq
  simp only at hqc hqv hqd
  have hd : d' = dig := full_unique hV s1 v hqd hf
  subst hd
  obtain ⟨hM, ht⟩ := hc1 v q i M' M d' c' chk hqc hi hqv h1
  subst hM
  rw [bindingOf_eq, hq]
  simp only [bindingVia, entOf, ht, htab, Option.bind_some, hent, hk, keyOf, hl, hα, hx, Option.map_some]

/-- Before the vote, the view was not full: it had no binding. -/
theorem bindingOf_before (hV : St.Valid) (a : Rho × Mat) {s : State St} (T : PTab St) {i : Fin St.N} {v : ℕ}
    {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hi : i ∉ St.C) (h0 : s.v1 i v = none)
    (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D) : bindingOf a s T v = none := by
  rw [bindingOf_eq]
  rcases hq : fullOf s v with _ | ⟨M', d', q⟩
  · rfl
  · exfalso
    obtain ⟨-, -, hqd⟩ := fullOf_spec hq
    simp only at hqd
    have hqd1 : St.D ≤ (notarizers (addV1 i v (M, dig, chk) s) v d').card :=
      hqd.trans (card_le_card (notarizers_mono i v _ s h0 d'))
    have e := full_unique hV _ v hqd1 hf.ge
    subst e
    rw [notarizers_addV1 i v M d' chk s hi h0, card_insert_of_notMem] at hf
    · omega
    · rw [mem_notarizers]; rintro ⟨-, M'', c, h⟩; rw [h0] at h; cases h

/-- The other views of the target keep their bindings. -/
theorem bindingOf_other {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St} (hG : Good a κ b s T)
    {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} {T2 : PTab St} (hE : Extends T T2) {w : ℕ}
    (hw : w / St.L = κ) (hwv : w ≠ v) : bindingOf a (addV1 i v (M, dig, chk) s) T2 w = bindingOf a s T w := by
  have hfo : fullOf (addV1 i v (M, dig, chk) s) w = fullOf s w := fullOf_congr fun j => v1_addV1_ne i _ s hwv j
  have h2 : bindingOf a (addV1 i v (M, dig, chk) s) T2 w = bindingOf a s T2 w := by
    rw [bindingOf_eq, bindingOf_eq, hfo]
    rcases fullOf s w with _ | ⟨M', d', q⟩ <;> rfl
  rw [h2]; exact (hG.settled T2 hE).1 w hw

/-- The pads and pad points of the target's views stay. -/
theorem pads_stay {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St} (hG : Good a κ b s T)
    {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} {T2 : PTab St} (hE : Extends T T2)
    (j : Fin St.N) {w : ℕ} (hw : w / St.L = κ) :
    padOf (addV1 i v (M, dig, chk) s) T2 j w = padOf s T j w ∧
      padPoint (addV1 i v (M, dig, chk) s) T2 j w = padPoint s T j w :=
  (hG.settled T2 hE).2 j w hw

theorem not_opened_full (hV : St.Valid) {s : State St} {v : ℕ} (h3 : ∀ j, j ∉ St.C → s.v3 j v = none) (M : Bytes) :
    ¬ Opened s v M := by
  intro ho
  have hz : finalizers s v M = ∅ := by
    ext j; simp only [finalizers, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hj h; rw [h3 j hj] at h; cases h
  simp only [Opened, hz, card_empty] at ho
  have := D_pos hV; omega

/-- **The notes stay after the vote that makes the view full**: it has no finalize vote yet. -/
theorem extraOf_full (hV : St.Valid) (a : Rho × Mat) {κ : ℕ} (b : Pair) {s : State St} {T : PTab St}
    (hG : Good a κ b s T) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    {T2 : PTab St} (hE : Extends T T2) :
    extraOf St a κ b (addV1 i v (M, dig, chk) s) T2 = extraOf St a κ b s T := by
  have h3 := no_v3_before hV hG hv hi h0 hf
  have hb0 := bindingOf_before hV a T hi h0 hf
  simp only [extraOf]
  congr 1
  · funext w; split_ifs with hw
    · by_cases hwv : w = v
      · subst hwv
        rw [hb0]
        rcases bindingOf a (addV1 i w (M, dig, chk) s) T2 w with _ | ⟨n, bd⟩
        · rfl
        · simp only
          rcases (addV1 i w (M, dig, chk) s).keys κ with _ | k
          · rfl
          · simp only
            rcases (addV1 i w (M, dig, chk) s).nonces κ n with _ | nn
            · rfl
            · simp only [show ¬ Opened (addV1 i w (M, dig, chk) s) w (St.block (w / St.L) bd.msg) from not_opened_full hV h3 _, if_false]
      · rw [bindingOf_other hG hE hw hwv]; rfl
    · rfl
  · funext j w; split_ifs with hw
    · by_cases hwv : w = v
      · subst hwv
        have e1 : (addV1 i w (M, dig, chk) s).v3 j w = none := h3 j hw.2
        simp only [e1, h3 j hw.2]
      · rw [bindingOf_other hG hE hw.1 hwv, (pads_stay hG hE j hw.1).1]; rfl
    · rfl

/-- The pending pads stay after the vote. -/
theorem pending_full {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St} (hG : Good a κ b s T)
    {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} {T2 : PTab St} (hE : Extends T T2)
    (z : GIn St) : TargetPending St κ (addV1 i v (M, dig, chk) s) T2 z ↔ TargetPending St κ s T z :=
  (absParts_stable a κ b hG.settled hE).2.2 z

/-- The views that bind a slot, after the vote, are those before it, and the full view at its slot. -/
theorem slotPred_full (hV : St.Valid) (a : Rho × Mat) {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    {T2 : PTab St} (hE : Extends T T2) {n : Fin St.L} {bd : Core.Binding}
    (hbv : bindingOf a (addV1 i v (M, dig, chk) s) T2 v = some (n, bd)) (p : ℕ × Core.Binding) (m : ℕ) :
    (p.1 / St.L = κ ∧ ∃ m' : Fin St.L, (m' : ℕ) = m ∧ bindingOf a (addV1 i v (M, dig, chk) s) T2 p.1 = some (m', p.2)) ↔
      ((p.1 / St.L = κ ∧ ∃ m' : Fin St.L, (m' : ℕ) = m ∧ bindingOf a s T p.1 = some (m', p.2)) ∨
        (p.1 = v ∧ (n : ℕ) = m ∧ p.2 = bd)) := by
  have hb0 := bindingOf_before hV a T hi h0 hf
  by_cases hpv : p.1 = v
  · rw [hpv, hbv, hb0]
    constructor
    · rintro ⟨-, m', hm, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨rfl, h.1 ▸ hm, h.2.symm⟩
    · rintro (⟨-, m', -, h⟩ | ⟨-, hm, hb⟩)
      · cases h
      · exact ⟨hv, n, hm, by rw [hb]⟩
  · constructor
    · rintro ⟨hw, m', hm, h⟩
      exact Or.inl ⟨hw, m', hm, (bindingOf_other hG hE hw hpv) ▸ h⟩
    · rintro (⟨hw, m', hm, h⟩ | ⟨h, -⟩)
      · exact ⟨hw, m', hm, (bindingOf_other hG hE hw hpv).symm ▸ h⟩
      · exact absurd h hpv

theorem slotView_full_ne (hV : St.Valid) (a : Rho × Mat) {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    {T2 : PTab St} (hE : Extends T T2) {n : Fin St.L} {bd : Core.Binding}
    (hbv : bindingOf a (addV1 i v (M, dig, chk) s) T2 v = some (n, bd)) {m : ℕ} (hm : m ≠ n) :
    slotView a κ (addV1 i v (M, dig, chk) s) T2 m = slotView a κ s T m := by
  have e : (fun p : ℕ × Core.Binding => p.1 / St.L = κ ∧ ∃ m' : Fin St.L, (m' : ℕ) = m ∧
      bindingOf a (addV1 i v (M, dig, chk) s) T2 p.1 = some (m', p.2)) =
      (fun p => p.1 / St.L = κ ∧ ∃ m' : Fin St.L, (m' : ℕ) = m ∧ bindingOf a s T p.1 = some (m', p.2)) := by
    funext p; apply propext
    rw [slotPred_full hV a hG hv hi h0 hf hE hbv p m]
    constructor
    · rintro (h | ⟨-, h, -⟩)
      · exact h
      · exact absurd h.symm hm
    · exact Or.inl
  simp only [slotView, e]

theorem slotView_full_eq (hV : St.Valid) (a : Rho × Mat) {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    (hc1 : Consistent (addV1 i v (M, dig, chk) s)) {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    (htab : s.tabs i (v / St.L) = some (tab, ent)) {w1 : Vec 6 (ZMod 16)} {T2 : PTab St} (hE : Extends T T2)
    {n : Fin St.L} (hent : entAt ent v = some (n, w1)) {bd : Core.Binding}
    (hbv : bindingOf a (addV1 i v (M, dig, chk) s) T2 v = some (n, bd)) :
    slotView a κ (addV1 i v (M, dig, chk) s) T2 n = some (v, bd) := by
  have hfree := slot_free hV hG hv hi h0 hf hc1 htab hent (a := a)
  have hex : ∃ p : ℕ × Core.Binding, p.1 / St.L = κ ∧ ∃ m' : Fin St.L, (m' : ℕ) = n ∧
      bindingOf a (addV1 i v (M, dig, chk) s) T2 p.1 = some (m', p.2) := ⟨(v, bd), hv, n, rfl, hbv⟩
  simp only [slotView, dif_pos hex]
  congr 1
  have hc := Classical.choose_spec hex
  rcases (slotPred_full hV a hG hv hi h0 hf hE hbv _ n).1 hc with h | ⟨h1, -, h2⟩
  · exfalso
    have : slotView a κ s T n ≠ none := by
      simp only [slotView]; rw [dif_pos ⟨_, h⟩]; simp
    exact this hfree
  · exact Prod.ext h1 h2

/-- **The core's state after the vote that makes the view full**: its slot is bound. -/
theorem coreOf_full (hV : St.Valid) (a : Rho × Mat) {κ : ℕ} (b : Pair) {s : State St} {T : PTab St}
    (hG : Good a κ b s T) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {chk : Fin 32 → Fin 256} (hv : v / St.L = κ)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    (hc1 : Consistent (addV1 i v (M, dig, chk) s)) {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    (htab : s.tabs i (v / St.L) = some (tab, ent)) {w1 : Vec 6 (ZMod 16)} {T2 : PTab St} (hE : Extends T T2)
    {n : Fin St.L} (hent : entAt ent v = some (n, w1)) {bd : Core.Binding}
    (hbv : bindingOf a (addV1 i v (M, dig, chk) s) T2 v = some (n, bd)) {nn : Nonce St} (hnn : s.nonces κ n = some nn) :
    coreOf St a κ b (addV1 i v (M, dig, chk) s) T2 =
      ⟨(coreOf St a κ b s T).s, (coreOf St a κ b s T).t, (coreOf St a κ b s T).r,
        update (coreOf St a κ b s T).slots n (some ⟨nn.y, nn.g, some bd, false⟩)⟩ := by
  have h3 := no_v3_before hV hG hv hi h0 hf
  simp only [coreOf]
  congr 1
  funext m
  by_cases hm : m = (n : ℕ)
  · subst hm
    rw [update_self, if_pos n.isLt]
    have hnn' : (addV1 i v (M, dig, chk) s).nonces κ n = some nn := hnn
    rw [hnn', slotView_full_eq hV a hG hv hi h0 hf hc1 htab hE hent hbv]
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    simp only [exists_eq_left', decide_eq_false_iff_not]
    exact not_opened_full hV h3 _
  · rw [update_of_ne hm, slotView_full_ne hV a hG hv hi h0 hf hE hbv hm]
    rfl

/-- The reduction's tail after the core's bind: the salt written, if the core gave one. -/
def contN {β : Type} (r : β) (dig : Dig) (φ : Fin (St.f + 1) → St.F) : Option Core.Salt → Prog (Call St) Call.Reply β
  | some salt => call (Call.write (.salt dig φ) salt) >>= fun _ => pure r
  | none => pure r

theorem postN_full' (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (vote : Vote1 St) (s1 : State St)
    (e : Extra St) {dig : Dig} {chk : Fin 32 → Fin 256} {P : Fin 4 → St.F → St.F → St.F} {k : Key St} {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {n : Fin St.L} {w1 : Vec 6 (ZMod 16)}
    (h1 : s1.v1 i v = some (M, dig, chk)) (hl : s1.locks v = some P) (hk : (eraseK κ s1).keys (v / St.L) = some k)
    (ht : s1.tabs i (v / St.L) = some (tab, ent)) (he : entAt ent v = some (n, w1)) (hf : (notarizers s1 v dig).card = St.D)
    (hv : v / St.L = κ) :
    postN a κ i v M (some vote, (eraseK κ s1, e)) = (tabG (.mult dig) >>= fun α =>
      call (Call.core (Core.Move.bind n (St.body M) w1)) >>= contN (some vote, (eraseK κ s1, e)) dig (keyPoly (firstLock P α))) := by
  rw [postN_full a κ i v M vote s1 e h1 hl hk ht he hf hv]
  congr 1; funext α; congr 1; funext rep; cases rep <;> rfl

/-- The reduction's tail that first reads `G`. -/
theorem runC_tabG (a : Rho × Mat) {β : Type} (z : GIn St) (K : z.Ans → Prog (Call St) Call.Reply β) (TG : GTab St)
    (cs : Core.State St.S) (TH : HTab) :
    runC a (tabG z >>= K) TG cs TH = (gRead z TG).bind fun p => runC a (K p.1) p.2 cs TH := by
  simp only [runC, tabG, serve_seq, serve_call, tabHost, gRead]
  rcases h : TG z with _ | w
  · simp only [serve_seq, serve_sample, serve_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left]
    rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_map]
    rfl
  · simp only [serve_pure, LawfulMonad.pure_bind, PMF.pure_bind]

/-- The reduction's tail from the core's bind: a fresh salt, the calls of `H`, and the salt written. -/
theorem runC_bind (a : Rho × Mat) {β : Type} (n : Fin St.L) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (dig : Dig)
    (φ : Fin (St.f + 1) → St.F) (r : β) (TG : GTab St) (cs : Core.State St.S)
    (TH : HTab) {t : Vec 6 Fq} (ht : cs.t = some t) {e' : Core.Slot} (hs : cs.slots n = some e') (hb : e'.bound = none) :
    runC a (call (Call.core (Core.Move.bind n (St.body M) w1)) >>= contN r dig φ) TG cs TH = (unif Core.Salt).bind fun x =>
        (lawWith (ro fun _ : Bytes => unif Out) (Hq (PK.of a t) (St.body M) w1 x) TH).map fun u =>
          ((r, update TG (.salt dig φ) (some x)),
            ⟨cs.s, cs.t, cs.r, update cs.slots n (some ⟨e'.y, e'.g, some ⟨St.body M, w1, x, u.1.1, u.1.2⟩, e'.answered⟩)⟩, u.2) := by
  simp only [runC, serve_seq, serve_call, tabHost, bind_map_left, Core.step, ht, hs, hb]
  simp only [serve_seq, serve_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, contN, serve_call, tabHost]
  rw [lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Hq]
  simp only [lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]

/-- The core's state with slot `n` bound. -/
def boundCore (cs : Core.State St.S) (n : ℕ) (y : Pair) (g : ZMod 512) (bd : Core.Binding) : Core.State St.S :=
  ⟨cs.s, cs.t, cs.r, update cs.slots n (some ⟨y, g, some bd, false⟩)⟩

/-- **The tails after a notarize vote that makes its digest full in a view of the target.** -/
theorem notarize_full_tail (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (hv : v / St.L = κ) (s : State St) (T : PTab St) (hG : Good a κ b s T) (vote : Vote1 St) (dig : Dig)
    (chk : Fin 32 → Fin 256) (T1 : PTab St)
    (hy : ((some vote, addV1 i v (M, dig, chk) s), T1) ∈ (lawWith (ro Point.law) (step St a (.notarize i v M) s) T).support)
    (h0 : s.v1 i v = none) (hi : i ∉ St.C) {P : Fin 4 → St.F → St.F → St.F} (hl : s.locks v = some P) {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (htab : s.tabs i (v / St.L) = some (tab, ent))
    (hent : (entAt ent v).isSome) (hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D)
    (F : (Move.notarize (St := St) i v M).Reply × RAll St → ℝ≥0∞) :
    mean (lawWith (ro Point.law) (extra a (.notarize i v M) (some vote, addV1 i v (M, dig, chk) s) >>= fun _ =>
        pure (some vote, addV1 i v (M, dig, chk) s)) T1) (fun r =>
        ind (¬ badStep (.notarize i v M) s T r.1.2 r.2) * F (r.1.1, absR St a κ b (r.1.2, r.2, False))) ≤
      mean (runC a (postN a κ i v M (some vote, (eraseK κ (addV1 i v (M, dig, chk) s), extraOf St a κ b s T)))
        (splitOut {z | TargetPending St κ s T z} T1).1 (coreOf St a κ b s T) (splitOut {z | TargetPending St κ s T z} T1).2)
        (fun r => F (r.1.1.1, ((((r.1.1.2.1, r.1.1.2.2), r.1.2), r.2.1), r.2.2))) := by
  set s1 := addV1 i v (M, dig, chk) s with hs1
  have hE1 : Extends T T1 := ro_extends Point.law _ T _ hy
  have h1 : s1.v1 i v = some (M, dig, chk) := by rw [hs1, v1_addV1, if_pos rfl]
  -- the tail leaves the state as the step made it
  have hst : ∀ r ∈ (lawWith (ro Point.law) (extra a (.notarize i v M) (some vote, s1) >>= fun _ =>
      pure (some vote, s1)) T1).support, r.1 = (some vote, s1) := fun r hr =>
    lawWith_leaves (P := fun y => y = (some vote, s1)) (leaves_bind_all _ fun _ => leaves_pure rfl) T1 r hr
  by_cases hnew : ∀ j M' c', j ∉ St.C → s.v1 j v = some (M', dig, c') → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L)
  swap
  · -- an inconsistent vote raises the flag on every outcome
    refine le_trans (le_of_eq ?_) zero_le
    rw [← mean_const (lawWith (ro Point.law) (extra a (.notarize i v M) (some vote, s1) >>= fun _ =>
      pure (some vote, s1)) T1) 0]
    refine mean_congr _ fun r hr => ?_
    have hbs : badStep (.notarize i v M) s T r.1.2 r.2 := by
      rw [hst r hr]
      push Not at hnew
      obtain ⟨j, M', c', hj, hjv, hne⟩ := hnew
      refine ⟨h0, dig, chk, h1, Or.inr ⟨j, M', c', hj, hjv, ?_⟩⟩
      by_contra hh; push Not at hh; exact hne hh.1 hh.2
    simp [hbs]
  · have hc1 := consistent_addV1 (chk := chk) hG.consistent hi h0 hnew
    obtain ⟨⟨n, w1⟩, hent'⟩ := Option.isSome_iff_exists.1 hent
    have htabκ : s.tabs i κ = some (tab, ent) := hv ▸ htab
    obtain ⟨hks, hns⟩ := hG.tabsShown i tab ent htabκ
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hks
    obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.1 (hns n n.isLt)
    have hfree := slot_free hV hG hv hi h0 hf hc1 htab hent' (a := a)
    have hl1 : s1.locks v = some P := hl
    have hk1 : s1.keys (v / St.L) = some k := by rw [hv]; exact hk
    have hkE : (eraseK κ s1).keys (v / St.L) = some { k with s := 0 } := by
      rw [hv]; simp [eraseK, hs1, addV1, hk]
    have ht1 : s1.tabs i (v / St.L) = some (tab, ent) := htab
    have he1 : (s1.tabs i (v / St.L)).bind (fun t => entAt t.2 v) = some (n, w1) := by rw [ht1]; exact hent'
    rw [extra_full a i v M vote s1 h1 hf, touch_eq a s1 i v M dig hl1 hk1 he1,
      postN_full' a κ i v M vote s1 _ h1 hl1 hkE ht1 hent' hf hv, runC_tabG]
    have hct : (coreOf St a κ b s T).t = some k.t := by simp [coreOf, hk]
    have hcs : (coreOf St a κ b s T).slots n = some ⟨nn.y, nn.g, none, false⟩ := by
      simp [coreOf, n.isLt, hnn, hfree]
    simp only [runC_bind a n M w1 dig _ _ _ _ _ hct hcs rfl, mean_bind, mean_map]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Hq_via]
    simp only [hashG, mean_lawWith_seq, lawWith_call, lawWith_pure, mean_pure, ro_h, mean_map]
    set prot : Set (GIn St) := {z | TargetPending St κ s T z} with hprot
    have hmult : ∀ d : Dig, GIn.mult d ∉ prot := fun d h => by
      obtain ⟨d', j, e, he⟩ := targetPending_pad h; cases he
    -- the game's step calls no salt point
    have hsalt1 : ∀ d φ, T1 (.g (.salt d φ)) = T (.g (.salt d φ)) := by
      intro d φ
      refine ro_keeps {z | ∃ d φ, z = Point.g (GIn.salt d φ)} _ ?_ T _ hy (.g (.salt d φ)) ⟨d, φ, rfl⟩
      simp only [step, hashG]
      repeat
        first
        | exact calls0_pure _
        | exact calls0_sample _
        | refine calls0_bind ?_ (fun _ => ?_)
        | refine calls0_each (fun _ => ?_)
        | refine calls0_map ?_
        | refine calls0_ite ?_ ?_
        | split
        | exact calls0_call (by simp)
    have cont : ∀ (α : Fin 2 → St.F) (Ta : PTab St) (TGa : GTab St), Extends T1 Ta → Ta (.g (.mult dig)) = some α →
        TGa = (splitOut prot Ta).1 → (∀ y, Ta (.h y) = T1 (.h y)) →
        (∀ d φ, Ta (.g (.salt d φ)) = T (.g (.salt d φ))) →
        (mean (ro Point.law (Point.g (GIn.salt dig (keyPoly (firstLock P α)))) Ta) fun r_1 =>
          mean (lawWith (ro fun x => unif Out) (Hq (PK.of a k.t) (St.body M) w1 r_1.1) fun x => r_1.2 (Point.h x)) fun a_1 =>
            (ind ¬badStep (Move.notarize i v M) s T s1 (withH r_1.2 a_1.2)) *
              F (some vote, absR St a κ b (s1, withH r_1.2 a_1.2, False))) ≤
        mean (unif Core.Salt) fun a_2 =>
          mean (lawWith (ro fun x => unif Out) (Hq (PK.of a k.t) (St.body M) w1 a_2) (splitOut prot T1).2) fun a_3 =>
            F (some vote, ((((eraseK κ s1, extraOf St a κ b s T),
                update TGa (GIn.salt dig (keyPoly (firstLock P α))) (some a_2)),
              boundCore (coreOf St a κ b s T) n nn.y nn.g ⟨St.body M, w1, a_2, a_3.1.1, a_3.1.2⟩), a_3.2)) := by
      intro α Ta TGa hTa hTam hTGa hTah hTas
      have hsaltp : GIn.salt dig (keyPoly (firstLock P α)) ∉ prot := fun h => by
        obtain ⟨d', j, e, he⟩ := targetPending_pad h; cases he
      rcases hsz : Ta (.g (.salt dig (keyPoly (firstLock P α)))) with _ | x0
      · rw [ro_none Point.law hsz, mean_map]
        change mean (unif Core.Salt) _ ≤ mean (unif Core.Salt) _
        refine mean_mono _ fun x _ => ?_
        have hTbh : (fun y => (update Ta (.g (.salt dig (keyPoly (firstLock P α)))) (some x)) (Point.h y)) =
            (splitOut prot T1).2 := by
          funext y; simp [splitOut, hTah]
        simp only
        rw [hTbh]
        refine mean_mono _ fun u hu => ?_
        obtain ⟨hEu, hmu, hcu⟩ := Hq_support _ _ _ _ _ u hu
        set Tb := update Ta (.g (.salt dig (keyPoly (firstLock P α)))) (some x) with hTb
        have hE2 : Extends T (withH Tb u.2) := by
          intro z w hz
          cases z with
          | h y =>
            have h1' : (splitOut prot T1).2 y = some w := hE1 _ _ hz
            exact hEu y w h1'
          | g z' =>
            have hTz := hTa _ _ (hE1 _ _ hz)
            show Tb (.g z') = some w
            rw [hTb]
            by_cases e : z' = GIn.salt dig (keyPoly (firstLock P α))
            · subst e; rw [hsz] at hTz; cases hTz
            · have e' : (Point.g z' : Point St) ≠ .g (.salt dig (keyPoly (firstLock P α))) := fun h => e (by cases h; rfl)
              rw [update_of_ne e']; exact hTz
        by_cases hbs : badStep (.notarize i v M) s T s1 (withH Tb u.2)
        · simp [hbs]
        · simp only [hbs, not_false_eq_true, ind_pos, one_mul]
          refine le_of_eq (congrArg F ?_)
          have hα2 : withH Tb u.2 (.g (.mult dig)) = some α := by
            show Tb (.g (.mult dig)) = some α
            rw [hTb, update_of_ne (by simp)]; exact hTam
          have hx2 : withH Tb u.2 (.g (.salt dig (keyPoly (firstLock P α)))) = some x := by
            show Tb (Point.g (GIn.salt dig (keyPoly (firstLock P α)))) = some x
            rw [hTb, update_self]
          have hbv : bindingOf a s1 (withH Tb u.2) v = some (n, ⟨St.body M, w1, x, u.1.1, u.1.2⟩) := by
            rw [bindingOf_full_view hV a hc1 hi h1 hf.ge ht1 hent' hl1 hk1 hα2 hx2, hcu, hmu]; rfl
          have hg : gtabOf St κ s1 (withH Tb u.2) = update TGa (GIn.salt dig (keyPoly (firstLock P α))) (some x) := by
            funext z
            simp only [gtabOf]
            rw [show TargetPending St κ s1 (withH Tb u.2) z ↔ TargetPending St κ s T z from pending_full hG hE2 z]
            by_cases e : z = GIn.salt dig (keyPoly (firstLock P α))
            · subst e
              have : ¬ TargetPending St κ s T (GIn.salt dig (keyPoly (firstLock P α))) := hsaltp
              rw [if_neg this, update_self]; exact hx2
            · rw [update_of_ne e, hTGa]
              have e' : (Point.g z : Point St) ≠ .g (.salt dig (keyPoly (firstLock P α))) := fun h => e (by cases h; rfl)
              show (if TargetPending St κ s T z then none else Tb (.g z)) = _
              rw [hTb, update_of_ne e']
              rfl
          simp only [absR]
          rw [extraOf_full hV a b hG hv hi h0 hf hE2, hg,
            coreOf_full hV a b hG hv hi h0 hf hc1 htab hE2 hent' hbv hnn]
          rfl
      · rw [ro_some Point.law hsz, mean_pure]
        refine le_trans (le_of_eq ?_) zero_le
        rw [← mean_const (lawWith (ro fun _ : Bytes => unif Out) (Hq (PK.of a k.t) (St.body M) w1 x0) fun y => Ta (.h y)) 0]
        refine mean_congr _ fun u _ => ?_
        have hbs : badStep (.notarize i v M) s T s1 (withH Ta u.2) := by
          refine ⟨h0, dig, chk, h1, Or.inl ⟨hf, .salt dig (keyPoly (firstLock P α)), ?_, ?_⟩⟩
          · simp only [saltPoint, hl1]
            rw [show withH Ta u.2 (.g (.mult dig)) = some α from hTam]
          · rw [← hTas, hsz]; simp
        simp [hbs]
    have hTG1m : (splitOut prot T1).1 (.mult dig) = T1 (.g (.mult dig)) := by simp [splitOut, hmult]
    rcases hm : T1 (.g (.mult dig)) with _ | α0
    · have hm' : (splitOut prot T1).1 (.mult dig) = none := hTG1m.trans hm
      rw [ro_none Point.law hm, mean_map]
      simp only [gRead, hm', mean_map]
      refine mean_mono _ fun α _ => cont α _ _ ?_ (by simp) ?_ ?_ ?_
      · intro z w hz; by_cases e : z = .g (.mult dig)
        · subst e; rw [hm] at hz; cases hz
        · rw [update_of_ne e]; exact hz
      · funext z; by_cases e : z = .mult dig
        · subst e; simp [splitOut, hmult]
        · have e' : (Point.g z : Point St) ≠ .g (.mult dig) := fun h => e (by cases h; rfl)
          simp [splitOut, update_of_ne e, update_of_ne e']
      · intro y; simp
      · intro d φ; rw [update_of_ne (by simp)]; exact hsalt1 d φ
    · have hm' : (splitOut prot T1).1 (.mult dig) = some α0 := hTG1m.trans hm
      rw [ro_some Point.law hm, mean_pure]
      simp only [gRead, hm', mean_pure]
      exact cont α0 T1 _ (fun _ _ h => h) hm rfl (fun _ => rfl) hsalt1

/-- **The step of a notarize vote in a view of the target key.** -/
theorem obl_notarize_target (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (hv : v / St.L = κ) (j : J1 St) (hb : ¬ j.2.2) (hG : Good a κ b j.1 j.2.1)
    (F : (Move.notarize (St := St) i v M).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.notarize i v M) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.notarize i v M) (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hG
  refine obl_split a κ b _ (s, T, bad) hb (step St a (.notarize i v M) s)
    (fun r => extra a (.notarize i v M) r >>= fun _ => pure r)
    (fun r => postN a κ i v M (r.1, (eraseK κ r.2, extraOf St a κ b s T))) rfl
    (redStep_notarize_split a κ i v M s _) (step_notarize_calls0 a κ i v M s T) (fun y hy F => ?_) F
  obtain ⟨⟨rep, s1⟩, T1⟩ := y
  have hl := lawWith_leaves (step_notarize_leaves a i v M s) T _ hy
  have hE : Extends T T1 := ro_extends Point.law _ T _ hy
  simp only at hl ⊢
  rcases hl with ⟨hrep, hs1⟩ | ⟨hrep, dig, chk, hs1, h0, hi, hlk, tab, ent, htab, hent⟩
  · subst hrep; subst hs1
    simp only [extra, LawfulMonad.pure_bind, lawWith_pure, mean_pure]
    rw [postN_none, runC_pure, mean_pure]
    have hp := absParts_stable a κ b hG.settled hE
    rw [absR_tail a κ b ⟨hp.1, hp.2.1, hp.2.2⟩]
    exact mul_le_of_le_one_left' (ind_le_one _)
  · obtain ⟨vote, rfl⟩ := Option.isSome_iff_exists.1 hrep
    subst hs1
    have h1 : (addV1 i v (M, dig, chk) s).v1 i v = some (M, dig, chk) := by rw [v1_addV1, if_pos rfl]
    by_cases hf : (notarizers (addV1 i v (M, dig, chk) s) v dig).card = St.D
    · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hlk
      exact notarize_full_tail hV a κ b i v M hv s T hG vote dig chk T1 hy h0 hi hP htab hent hf F
    · rw [extra_notfull a i v M vote _ h1 hf, postN_notfull a κ i v M vote _ _ h1 hf]
      simp only [LawfulMonad.pure_bind, runC_pure, lawWith_pure, mean_pure]
      by_cases hbs : badStep (.notarize i v M) s T (addV1 i v (M, dig, chk) s) T1
      · simp [hbs]
      · have hnew : ∀ j M' c', j ∉ St.C → s.v1 j v = some (M', dig, c') → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L) :=
          fun j M' c' hj hjv => by
            by_contra hne
            refine hbs ⟨h0, dig, chk, h1, Or.inr ⟨j, M', c', hj, hjv, ?_⟩⟩
            by_contra hh; push Not at hh; exact hne ⟨hh.1, hh.2⟩
        have hc1 := consistent_addV1 (chk := chk) hG.consistent hi h0 hnew
        have hbd : ∀ w, w / St.L = κ → bindingOf a (addV1 i v (M, dig, chk) s) T1 w = bindingOf a s T w := fun w hw => by
          rw [bindingOf_addV1 hV a T1 hi h0 hc1 hf w]; exact ((hG.settled T1 hE).1 w hw)
        have hpd : ∀ i' w, w / St.L = κ → padOf (addV1 i v (M, dig, chk) s) T1 i' w = padOf s T i' w ∧
            padPoint (addV1 i v (M, dig, chk) s) T1 i' w = padPoint s T i' w := fun i' w hw => by
          rw [(padOf_addV1 i v _ s T1 i' w).1, (padOf_addV1 i v _ s T1 i' w).2]
          exact (hG.settled T1 hE).2 i' w hw
        have hp := parts_of_eqs a κ b (s := s) (s' := addV1 i v (M, dig, chk) s) rfl rfl (fun _ _ _ => rfl) hbd hpd
        rw [absR_tail a κ b hp]
        simp [hbs]
end Freshet.Views
