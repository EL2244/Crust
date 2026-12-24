import Freshet.Proof.Core.HopE
/-! # The end of the game that reads `H` at showing, against the end of the reduction's game

The game on `W` tests the output with the stock verifier on the adversary's view of `H`, and asks consent at binding; the
reduction's game tests it on `H` below and counts the sessions on its digest. With consent, and no clash in the view, the
two tests read the same answers, except when a point that the test meets for the first time has a first 64 bytes that are a
slot's digest: at most 4 `cap` / 2^512. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A point where the view of the game on `W` and `H` below may differ: written, or hidden. -/
def ZZ (w : W) (y : Bytes) : Prop := w.table y ≠ none ∨ w.Hides y

/-- A state during the end's test: the written values and slots of `w`, and one oracle away from `w`'s written and hidden
points. -/
def TR (w w1 : W) (T1 T1' : Tb) : Prop :=
  w1.table = w.table ∧ w1.slots = w.slots ∧ ∀ y, ¬ ZZ w y → view w1 T1 y = T1' y

/-- The shape of the state of the game that reads `H` at showing: written points are bound slots' salted points, a digest
input has the byte 1 after its first 64 bytes, a point is the private digest followed by 768 bytes, and slots lie below
`cap`. -/
def InvW (S : Signer) (w : W) : Prop :=
  (∀ x, w.table x ≠ none → ∃ k e msg salt, w.slots k = some e ∧ e.bound = some (msg, salt) ∧ e.salted = some x) ∧
  (∀ k e, w.slots k = some e → (∃ (h0 : Out) (d : Fin 64 → Fin 256), e.inp = take 64 h0 ++ ([1] ++ List.ofFn d)) ∧
    ∃ m : Bytes, e.pt = e.muD ++ m ∧ m.length = 768 ∧ e.muD.length = 64) ∧
  Bounded S w ∧ (∀ k, (w.slots k).isSome → w.t.isSome)

theorem view_upd_plain {w1 : W} {T1 : Tb} {x : Bytes} (ht : w1.table x = none) (hh : ¬ w1.Hides x) (v : Out)
    (y : Bytes) : view w1 (update T1 x (some v)) y = update (view w1 T1) x (some v) y := by
  by_cases e : y = x
  · subst e; simp [view, ht, hh]
  · simp only [update_of_ne e]; unfold view; simp only [update_of_ne e]

/-- **The test's call at a plain point, on both sides.** -/
theorem rc_look_call_plain {w w1 : W} {T1 T1' : Tb} (h : TR w w1 T1 T1') {x : Bytes} (hx : ¬ ZZ w x) :
    RC (fun r r' => r.1.1 = r'.1 ∧ TR w r.1.2 r.2 r'.2 ∧ (T1 x = none ∨ T1 x = some r.1.1) ∧ r.1.2 = w1 ∧
      r.2 = update T1 x (some r.1.1) ∧ r'.2 = update T1' x (some r.1.1)) (look w1 x) (call x) T1 T1' := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht : w1.table x = none := by rw [h1]; by_contra c; exact hx (.inl c)
  have hh : ¬ w1.Hides x := fun c => hx (.inr ((hides_of_slots h2 x).1 c))
  have hv : T1' x = T1 x := by rw [← h3 x hx]; simp [view, ht, hh]
  unfold look
  rw [ht]; simp only [if_neg hh]
  refine rc_map_left (rc_mono (rc_call_same hv) fun r r' e => ⟨e.1, ⟨h1, h2, fun y hy => ?_⟩, e.2.2.2, rfl, e.2.1,
    e.2.2.1⟩)
  obtain ⟨e1, e2, e3, -⟩ := e
  dsimp only
  rw [e2, e3, view_upd_plain ht hh]
  by_cases ey : y = x
  · subst ey; simp
  · simp only [update_of_ne ey]; exact h3 y hy

/-- A fresh answer at a plain point has its first 64 bytes in a set of at most `k` strings with chance at most `k` / 2^512. -/
theorem look_fresh_prefix {w1 : W} {T1 : Tb} {x : Bytes} (ht : w1.table x = none) (hh : ¬ w1.Hides x) (hT : T1 x = none)
    (Pre : Set Bytes) (k : ℕ) (hk : Pre.encard ≤ k) :
    mean (lawWith roH (look w1 x) T1) (fun r => ind (¬ take 64 r.1.1 ∉ Pre)) ≤ k / 2 ^ 512 := by
  unfold look
  rw [ht]; simp only [if_neg hh]
  rw [lawWith_map, lawWith_call, roH_none hT, PMF.map_comp, mean_map]
  simp only [Function.comp, not_not]
  have := mean_take_set 64 (by norm_num) Pre k hk
  simpa using this
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The test's call at a plain point, with the first 64 bytes of its answer outside `Pre`.** If the point is new the
answer is fresh and misses `Pre` except with chance `k` / 2^512; if not, `hpres` says that it misses. -/
theorem rce_look_call_pre {w w1 : W} {T1 T1' : Tb} (h : TR w w1 T1 T1') {x : Bytes} (hx : ¬ ZZ w x) (Pre : Set Bytes)
    (k : ℕ) (hk : Pre.encard ≤ k) (hpres : ∀ v, T1 x = some v → take 64 v ∉ Pre) :
    RCe (fun r r' => (r.1.1 = r'.1 ∧ TR w r.1.2 r.2 r'.2 ∧ (T1 x = none ∨ T1 x = some r.1.1) ∧ r.1.2 = w1 ∧
      r.2 = update T1 x (some r.1.1) ∧ r'.2 = update T1' x (some r.1.1)) ∧
      take 64 r.1.1 ∉ Pre) (k / 2 ^ 512) (look w1 x) (call x) T1 T1' := by
  have c := rc_look_call_plain h hx
  obtain ⟨h1, h2, h3⟩ := h
  have ht : w1.table x = none := by rw [h1]; by_contra c; exact hx (.inl c)
  have hh : ¬ w1.Hides x := fun c => hx (.inr ((hides_of_slots h2 x).1 c))
  by_cases hT0 : T1 x = none
  · exact Coupled.and_left_err c (look_fresh_prefix ht hh hT0 Pre k hk)
  · obtain ⟨v, hT⟩ := Option.ne_none_iff_exists'.1 hT0
    refine Coupled.mono (Coupled.and_left_err c (ε := 0) ?_) (fun r r' h => h) le_rfl bot_le
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun r => ?_)
    by_cases hr : r ∈ (lawWith roH (look w1 x) T1).support
    · have e : r.1.1 = v := by
        unfold look at hr; rw [ht] at hr; simp only [if_neg hh] at hr
        rw [lawWith_map, lawWith_call, roH_some hT, PMF.pure_map, PMF.mem_support_pure_iff] at hr
        rw [hr]
      dsimp only; rw [e, ind_neg (not_not.2 (hpres v hT))]; simp
    · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr]; simp

/-- The first 64 bytes that the end must avoid: private digests, and salted digests of bound slots. -/
def PreW (w : W) : Set Bytes :=
  {m | ∃ k e, w.slots k = some e ∧ m = e.muD} ∪
  {m | ∃ k e msg salt p, w.slots k = some e ∧ e.bound = some (msg, salt) ∧ e.salted = some p ∧ m = List.take 64 p}

theorem preW_encard {w : W} (hb : Bounded S w) : (PreW w).encard ≤ (2 * S.cap : ℕ) := by
  let f : ℕ → Bytes := fun k => ((w.slots k).map WSlot.muD).getD []
  let g : ℕ → Bytes := fun k => (((w.slots k).bind WSlot.salted).map (List.take 64)).getD []
  have h1 : {m | ∃ k e, w.slots k = some e ∧ m = e.muD} ⊆ ((Finset.range S.cap).image f : Set Bytes) := by
    rintro m ⟨k, e, hk, rfl⟩
    have := hb k (by simp [hk])
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨k, this, by simp [f, hk]⟩
  have h2 : {m | ∃ k e msg salt p, w.slots k = some e ∧ e.bound = some (msg, salt) ∧ e.salted = some p ∧
      m = List.take 64 p} ⊆ ((Finset.range S.cap).image g : Set Bytes) := by
    rintro m ⟨k, e, msg, salt, p, hk, -, hs, rfl⟩
    have := hb k (by simp [hk])
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨k, this, by simp [g, hk, hs]⟩
  calc (PreW w).encard ≤ (((Finset.range S.cap).image f ∪ (Finset.range S.cap).image g : Finset Bytes) : Set Bytes).encard := by
        refine Set.encard_le_encard ?_
        rw [Finset.coe_union]; exact Set.union_subset_union h1 h2
    _ = ((Finset.range S.cap).image f ∪ (Finset.range S.cap).image g).card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (2 * S.cap : ℕ) := by
        norm_cast
        calc _ ≤ ((Finset.range S.cap).image f).card + ((Finset.range S.cap).image g).card := Finset.card_union_le _ _
          _ ≤ S.cap + S.cap := by gcongr <;> exact Finset.card_image_le.trans (by simp)
          _ = 2 * S.cap := by ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem take64_prefix (h : Out) (M : Bytes) : List.take 64 (take 64 h ++ M) = take 64 h := by
  rw [List.take_append_of_le_length (by rw [length_take64])]; exact List.take_of_length_le (by rw [length_take64])

theorem formatted_inj {salt salt' : Salt} {msg msg' : Bytes} (h : formatted salt msg = formatted salt' msg') :
    salt = salt' ∧ msg = msg' := by
  unfold formatted at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨List.ofFn_injective h1, h2⟩

theorem oddsAt_le_of_rce {q q' : P Prop} {T T' : Tb} {ε₁ ε₂ ε : ℝ≥0∞}
    (c : RCe (fun r r' => ind r.1 ≤ ind r'.1) (ε₁ + ε₂) q q' T T') (he : ε₁ + ε₂ = ε) : oddsAt q T ≤ oddsAt q' T' + ε := by
  have := c (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' h => h
  rw [one_mul, he] at this; exact this

set_option maxHeartbeats 4000000 in
/-- **The end of the game that reads `H` at showing is at most the end of the reduction's game, plus 4 `cap` / 2^512.** -/
theorem end_le (a : Rho × Mat) {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb}
    (hr : RelE w T sim sk T') (hc : ¬ ClashB a w T) (hi : InvB a w T) (hw : InvW S w) (out : Bytes × Salt × Sig) :
    oddsAt (fin a out w) T ≤
      oddsAt (winsWith S call a (outOf (out, sim)) sk.t sk.sessions) T' + (4 * S.cap : ℝ≥0∞) / 2 ^ 512 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  have hout : outOf (out, sim) = (formatted out.2.1 out.1, [out.2.2]) := by simp [outOf, e4]
  rw [hout, e7]
  unfold fin winsWith
  rcases ht : w.t with _ | t
  · simp [oddsAt]
  by_cases hcon : consentW w out
  swap
  · refine le_trans (le_of_eq ?_) bot_le
    simp only [hcon, and_false]
    unfold oddsAt; rw [lawWith_map, mean_map]; simp
  simp only [hcon, and_true, accepts, verify, recompute, digest, points, List.mapM_cons, List.mapM_nil,
    LawfulMonad.bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp, serve_seq, serve_call, serve_pure]
  set pk := (PK.of a t).encode with hpk
  set M := formatted out.2.1 out.1 with hM
  have hpkOf : pkOf a w = pk := by unfold pkOf; rw [ht]
  have lpk : pk.length = 1952 := PK.length_encode _
  have ne_len : ∀ {x z : Bytes}, x.length ≠ z.length → x ≠ z := fun h c => h (by rw [c])
  -- points where the view and H below may differ have lengths 129 or 832
  have zz_len : ∀ y, ZZ w y → y.length = 129 ∨ y.length = 832 := fun y hy => by
    rcases hy with c | c
    · exact .inr (e13 y c)
    · exact e14 y c
  have plain_of_len : ∀ y, y.length ≠ 129 → y.length ≠ 832 → ¬ ZZ w y := fun y h1 h2 c => by
    rcases zz_len y c with l | l <;> [exact h1 l; exact h2 l]
  have view_plain' : ∀ y, ¬ ZZ w y → view w T y = T y := fun y hy => by
    have h1 : w.table y = none := by by_contra c; exact hy (.inl c)
    have h2 : ¬ w.Hides y := fun c => hy (.inr c)
    simp [view, h1, h2]
  have tr0 : TR w w T T' := ⟨rfl, rfl, fun y hy => by rw [view_plain' y hy, e11 y (fun c => hy (.inr c))]⟩
  have pk_plain : ¬ ZZ w pk := plain_of_len pk (by rw [lpk]; omega) (by rw [lpk]; omega)
  -- a value at a plain point, already in the view, whose first 64 bytes a salted digest shares, is the one at that
  -- binding's digest input
  have pre_of_view : ∀ x v, ¬ ZZ w x → T x = some v → take 64 v ∈ PreW w →
      ∃ k e msg salt p h0, w.slots k = some e ∧ e.bound = some (msg, salt) ∧ e.salted = some p ∧
        T pk = some h0 ∧ x = take 64 h0 ++ formatted salt msg := fun x v hx hv hmem => by
    have hvx : view w T x = some v := by rw [view_plain' x hx, hv]
    rcases hmem with ⟨k, e, hk, hm⟩ | ⟨k, e, msg, salt, p, hk, hb, hs, hm⟩
    · exact absurd ⟨x, v, hvx, .inl ⟨k, e, hk, hm⟩⟩ hc
    · obtain ⟨h0, hX, hv0, hvX, hpx⟩ := hi k e msg salt p hk hb hs
      rw [hpkOf, view_plain' pk pk_plain] at hv0
      by_cases ex : x = take 64 h0 ++ formatted salt msg
      · exact ⟨k, e, msg, salt, p, h0, hk, hb, hs, hv0, ex⟩
      · exfalso; exact hc ⟨x, v, hvx, .inr (.inl ⟨k, e, msg, salt, p, h0, hk, hb, hs, hm,
          by rw [hpkOf, view_plain' pk pk_plain]; exact hv0, ex⟩)⟩
  have hpresA : ∀ v, T pk = some v → take 64 v ∉ PreW w := fun v hv hmem => by
    obtain ⟨k, e, msg, salt, p, h0, hk, hb, hs, hv0, ex⟩ := pre_of_view pk v pk_plain hv hmem
    rw [hv] at hv0; cases hv0
    exact hc ⟨pk, v, by rw [view_plain' pk pk_plain, hv], .inr (.inr (by
      conv_rhs => rw [ex]
      rw [take64_prefix]))⟩
  refine oddsAt_le_of_rce (ε₁ := ((2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512) (ε₂ := ((2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512) ?_
    (by push_cast; rw [← ENNReal.add_div]; ring_nf)
  -- the key
  refine rce_bind (rce_look_call_pre tr0 pk_plain (PreW w) (2 * S.cap) (preW_encard hw.2.2.1) hpresA) fun r1 r1' h1 => ?_
  obtain ⟨⟨f1, tr1, hT1, hw1, t1, t1'⟩, hpre1⟩ := h1
  rw [← f1, hw1]
  set h := r1.1.1 with hh
  set X := take 64 h ++ M with hXe
  have hXtake : List.take 64 X = take 64 h := take64_prefix h M
  have X_plain : ¬ ZZ w X := by
    rintro (c | c)
    · obtain ⟨k, e, msg, salt, hk, hb, hs⟩ := hw.1 X c
      exact hpre1 (hXtake ▸ .inr ⟨k, e, msg, salt, X, hk, hb, hs, rfl⟩)
    · obtain ⟨k, e, hk, hx⟩ := c
      obtain ⟨⟨h0, d, hinp⟩, m, hpt, hm, hmu⟩ := hw.2.1 k e hk
      rcases hx with hx | hx
      · have e64 : X[64]? = e.inp[64]? := by rw [hx]
        rw [hinp, hXe, hM] at e64
        simp [List.getElem?_append_right, length_take64, formatted] at e64
      · have : List.take 64 X = e.muD := by rw [hx, hpt, List.take_append_of_le_length (by rw [hmu]),
          List.take_of_length_le (by rw [hmu])]
        exact hpre1 (hXtake ▸ this ▸ .inl ⟨k, e, hk, rfl⟩)
  have hpresB : ∀ v, r1.2 X = some v → take 64 v ∉ PreW w := fun v hv hmem => by
    rw [t1] at hv
    by_cases eX : X = pk
    · rw [eX, update_self] at hv; cases hv; exact hpre1 hmem
    · rw [update_of_ne eX] at hv
      obtain ⟨k, e, msg, salt, p, h0, hk, hb, hs, hv0, ex⟩ := pre_of_view X v X_plain hv hmem
      have h0h : h0 = h := by rcases hT1 with c | c <;> rw [c] at hv0 <;> [cases hv0; exact (Option.some.inj hv0).symm]
      rw [h0h, hXe] at ex
      have := formatted_inj (List.append_cancel_left ex)
      exact hcon k e hk (msg, salt) (by rw [hb]; rfl) ⟨this.2.symm, this.1.symm⟩
  rw [show ((2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 = ((2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + 0 by rw [add_zero]]
  have tr1' : TR w w r1.2 r1'.2 := hw1 ▸ tr1
  refine rce_bind (rce_look_call_pre tr1' X_plain (PreW w) (2 * S.cap) (preW_encard hw.2.2.1) hpresB) fun r2 r2' h2 => ?_
  obtain ⟨⟨f2, tr2, hT2, hw2, t2, t2'⟩, hpre2⟩ := h2
  rw [← f2, hw2]
  have tr2' : TR w w r2.2 r2'.2 := hw2 ▸ tr2
  set hX := r2.1.1 with hhX
  set ct := out.2.2.ct with hct
  by_cases lct : ct.length = 48
  swap
  · -- a check value of another length is never accepted
    refine rce_of_rc (rc_mono (rc_grow_left' (Pr' := fun b : Prop => ¬ b) _ _ _ _ ?_) fun r r' hr => ?_)
    · refine leaves_seq' _ fun cc => leaves_seq' _ fun v => ?_
      show ¬ ((_ ∧ ct = take 48 v.1) ∧ _)
      rintro ⟨⟨-, e⟩, -⟩
      exact lct (by rw [e, length_take48])
    · simp [ind_neg hr.1]
  have ct_plain : ¬ ZZ w ct := plain_of_len ct (by rw [lct]; omega) (by rw [lct]; omega)
  refine rce_mono (ε := 0 + 0) ?_ (fun _ _ h => h) (by simp)
  refine rce_bind (rce_of_rc (rc_look_call_plain tr2' ct_plain)) fun r3 r3' h3 => ?_
  obtain ⟨f3, tr3, hT3, hw3, t3, t3'⟩ := h3
  rw [← f3, hw3]
  have tr3' : TR w w r3.2 r3'.2 := hw3 ▸ tr3
  set cc := r3.1.1 with hcc
  have P_plain : ∀ W1, ¬ ZZ w (take 64 hX ++ w1Encode W1) := fun W1 => by
    have hPt : List.take 64 (take 64 hX ++ w1Encode W1) = take 64 hX := take64_prefix hX _
    have lP : (take 64 hX ++ w1Encode W1).length = 832 := length_pt hX W1
    rintro (c | c)
    · obtain ⟨k, e, msg, salt, hk, hb, hs⟩ := hw.1 _ c
      exact hpre2 (hPt ▸ .inr ⟨k, e, msg, salt, _, hk, hb, hs, rfl⟩)
    · obtain ⟨k, e, hk, hx⟩ := c
      obtain ⟨⟨h0, d, hinp⟩, m, hpt, hm, hmu⟩ := hw.2.1 k e hk
      rcases hx with hx | hx
      · have := congrArg List.length hx
        rw [lP, hinp] at this; simp [length_take64] at this
      · have : List.take 64 (take 64 hX ++ w1Encode W1) = e.muD := by
          rw [hx, hpt, List.take_append_of_le_length (by rw [hmu]), List.take_of_length_le (by rw [hmu])]
        exact hpre2 (hPt ▸ this ▸ .inl ⟨k, e, hk, rfl⟩)
  refine rce_mono (ε := 0 + 0) ?_ (fun _ _ h => h) (by simp)
  refine rce_bind (rce_of_rc (rc_look_call_plain tr3' (P_plain _))) fun r4 r4' h4 => ?_
  obtain ⟨f4, tr4, hT4, hw4, t4, t4'⟩ := h4
  rw [← f4]
  set v := r4.1.1 with hv
  -- the right side's tables hold the test's answers
  have lX : X.length ≠ 48 := by rw [hXe, List.length_append, length_take64]; simp [hM, formatted]; omega
  have lP : ∀ W1, (take 64 hX ++ w1Encode W1).length = 832 := fun W1 => length_pt hX W1
  have pk_ne_ct : pk ≠ ct := ne_len (by rw [lpk, lct]; omega)
  have X_ne_ct : X ≠ ct := ne_len (by rw [lct]; exact lX)
  have hh1 : r1'.2 pk = some h := by rw [t1', update_self]
  have hX2 : r2'.2 X = some hX := by rw [t2', update_self]
  have hh2 : r2'.2 pk = some h := by
    rw [t2']; by_cases c : pk = X
    · rw [c, update_self]; congr 1
      rcases hT2 with e | e
      · rw [t1, ← c, update_self] at e; cases e
      · rw [t1, ← c, update_self] at e; exact (Option.some.inj e).symm
    · rw [update_of_ne c]; exact hh1
  have hc3 : r3'.2 ct = some cc := by rw [t3', update_self]
  have hh3 : r3'.2 pk = some h := by rw [t3', update_of_ne pk_ne_ct]; exact hh2
  have hX3 : r3'.2 X = some hX := by rw [t3', update_of_ne X_ne_ct]; exact hX2
  have pk_ne_P : ∀ W1, pk ≠ take 64 hX ++ w1Encode W1 := fun W1 => ne_len (by rw [lpk, lP]; omega)
  have ct_ne_P : ∀ W1, ct ≠ take 64 hX ++ w1Encode W1 := fun W1 => ne_len (by rw [lct, lP]; omega)
  have hh4 : r4'.2 pk = some h := by rw [t4', update_of_ne (pk_ne_P _)]; exact hh3
  have hc4 : r4'.2 ct = some cc := by rw [t4', update_of_ne (ct_ne_P _)]; exact hc3
  have key : ∀ (Q : Bytes) (vv : Out), (r3.2 Q = none ∨ r3.2 Q = some vv) → update r3'.2 Q (some vv) X = some hX := by
    intro Q vv hQ
    have r3X : r3.2 X = some hX := by rw [t3, update_of_ne X_ne_ct, t2, update_self]
    by_cases c : X = Q
    · rw [← c, update_self]; congr 1
      rcases hQ with e | e <;> rw [← c, r3X] at e
      · cases e
      · exact (Option.some.inj e).symm
    · rw [update_of_ne c]; exact hX3
  have hX4 : r4'.2 X = some hX := by rw [t4']; exact key _ _ hT4
  refine rce_of_rc ?_
  refine rc_bind_right (rc_call_present_right hh4 ()) fun r5 r5' h5 => ?_
  obtain ⟨-, -, e5', t5'⟩ := h5
  rw [e5']
  refine rc_bind_right (rc_call_present_right (by rw [t5']; exact hX4) ()) fun r6 r6' h6 => ?_
  obtain ⟨-, -, -, t6'⟩ := h6
  refine rc_bind_right (rc_call_present_right (by rw [t6', t5']; exact hc4) ()) fun r7 r7' h7 => ?_
  obtain ⟨-, -, e7', t7'⟩ := h7
  rw [e7']
  refine rc_bind_right (rc_call_present_right (by rw [t7', t6', t5']; exact hh4) ()) fun r8 r8' h8 => ?_
  obtain ⟨-, -, e8', t8'⟩ := h8
  rw [e8']
  refine rc_bind_right (rc_call_present_right (by rw [t8', t7', t6', t5']; exact hX4) ()) fun r9 r9' h9 => ?_
  obtain ⟨-, -, e9', -⟩ := h9
  rw [e9']
  refine rc_pure ?_
  dsimp only
  have hcount : #({k ∈ range S.cap | ∃ e ∈ sk.sessions k, e.mu = take 64 hX}) = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ ⟨e, he, hmu⟩ => ?_)
    have := e9 k
    rcases hwk : w.slots k with _ | ek <;> rw [hwk, Option.mem_def.1 he] at this <;> simp only [SessRel] at this
    exact hpre2 (.inl ⟨k, ek, hwk, by rw [← hmu, this.1]⟩)
  rw [hcount]
  by_cases hL : (size (centred out.2.2.z) < 524288 - 196 ∧ ct = take 48 v) ∧ weight out.2.2.h ≤ 55
  · rw [ind_pos hL]
    refine le_of_eq (ind_pos ⟨fun b hb => ?_, List.nodup_singleton _, by simp⟩).symm
    rw [List.mem_singleton] at hb; rw [hb]; exact hL
  · rw [ind_neg hL]; exact bot_le
end Freshet.Core.Games
