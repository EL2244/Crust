import MoulinProg.KStepGE
/-! Key generation: the typed side of a step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {k : Key} {hd px a ks inp ix res : Vec} {s : Val → FP} {u : Val → Fq}
  {cs : List Common} {r : Nat} (hg : R.kind = .keygen)
include hg
theorem InvG.rest (h : InvG R i s u cs r px a) (hi : i ∈ R.D) : RestG s (R.zp cs) r a := by
  obtain ⟨-, -, -, -, -, hZ, hN, -⟩ := placesG hg
  have a1 := h.con hi; have a2 := h.bits hi; have a3 := h.one hi; have a4 := h.gam hi; have a5 := h.two hi; have a6 := h.tri hi
  rw [hZ] at a1 a4; rw [hN] at a2 a3 a5 a6
  exact ⟨a2, a3, a4, a5, a1, a6⟩
omit hg in
theorem InvG.held (h : InvG R i s u cs r px a) : HeldG 13 R s u cs r px a := ⟨h.pick, h.key, h.out⟩
theorem invG_of (h : i ∈ R.D → LogTo R cs s r a ∧ RestG s (R.zp cs) r a) (hH : HeldG 14 R s u cs r px a) : InvG R i s u cs r px a := by
  obtain ⟨-, -, -, -, -, hZ, hN, -⟩ := placesG hg
  exact ⟨fun x _ => (h x).1, fun x => hN ▸ (h x).2.bits, fun x => hN ▸ (h x).2.one, fun x => hZ ▸ (h x).2.gam,
    fun x y => hH.pick x (by omega), fun x => hN ▸ (h x).2.two, fun x => hZ ▸ (h x).2.con, hH.key, hH.out, fun x => hN ▸ (h x).2.tri⟩
theorem sendG (ok : R.Ok) {tr : List Reply} (h2 : 2 ≤ tr.length) (h : tr.length < 15) :
    R.send v key i tr = { sum := if i ∈ R.D then ⟨R.reveal v i (tr.map (·.com)) (R.shP v i tr), []⟩ else .nil } := by
  have k15 := (lensK hg ok).2
  unfold Par.send
  rw [if_neg (by rw [hg]; decide), if_neg (KB.unpacked (.inl hg)).1]
  unfold Par.sendKB
  simp only [k15, hg, reduceCtorEq, false_and, if_false]
  rw [if_neg (by omega), if_neg (by omega), if_pos h]
variable {tr : List Reply} {y : Got} {rc t : Nat} {c : Common} (ok : R.Ok) (hs : StepIn o R i rid v tr y rc c cs hd inp ix res t)
  (h1 : 1 ≤ tr.length) (hr : tr.length < 15)
include ok hs h1 hr
theorem sumG : c.sum.p.length = R.lens.getD (tr.length - 1) 0 ∧ (cs.getD tr.length .nil).sum = c.sum ∧
    (∀ j, j < R.lens.getD (tr.length - 1) 0 → R.zp cs (rel0 R tr.length + j) = c.sum.p.getD j 0) ∧ rd ix 0 = 8 ∧
    Has inp 8 (encP (if tr.length = 1 then c.sum.p.map LK.lowRoot else c.sum.p)) ∧ (tr.length = 1 → ∀ z ∈ c.sum.p, LK.NzSquare z) := by
  have k15 := (lensK hg ok).2
  have up := (KB.unpacked (R := R) (.inl hg)).1
  have e := kgetD_more hs.more
  have l := hs.loc.fits.1.1
  have h8 := hs.loc.cuts.2.2.2.2.1
  have w := hs.loc.sum.1
  have n := hs.loc.fits.2.1
  simp only [runPlan, Par.sumLen, hg, reduceCtorEq, if_false, if_neg up, if_pos (show 1 ≤ tr.length ∧ tr.length < R.k by omega), ne_eq,
    not_false_eq_true, up, and_true, decide_eq_true_eq] at l w n
  rw [← hs.sum] at l w n
  exact ⟨l, by rw [e], fun j hj => by rw [zp_at cs (.inl hg) h1 (by omega) hj, e], h8, h8 ▸ w, n⟩
theorem formG (w : Priv) : R.Form i tr.length ⟨c, w⟩ := by
  refine (form_iff (KB.unpacked (.inl hg)).1 h1 hs.loc.fits hs.sum hs.ents).2 ?_
  have f := hs.loc.fits.2.2.1
  have e := hs.word
  simp only [runPlan, wordPlan, hg, ne_eq, reduceCtorEq, not_false_eq_true, if_true] at f
  cases h : y.1.x.com.word <;> rw [h] at f e <;> simp only [wordForm, Prod.mk.injEq, reduceCtorEq, Nat.zero_ne_one, false_and] at f
  · rw [e]; exact fun x => by rw [hg] at x; cases x.1
  all_goals omega
theorem testG : R.test (tr.map (·.com)) c ↔ TestG (R.zp cs) tr.length := by
  obtain ⟨-, -, z, -, -, n⟩ := sumG hg ok hs h1 hr
  obtain ⟨k15, -, -, n1, n2, -⟩ := numG hg ok
  rw [n1 _ (by omega), n2 _ (by omega)] at z
  unfold Par.test
  rw [if_neg (by rw [hg]; decide), if_neg (KB.unpacked (.inl hg)).1]
  unfold Par.testKB TestG
  simp only [hg, k15, reduceCtorEq, forall_const, false_implies, true_and, List.length_map]
  have z2 : tr.length = 2 → ∀ j, j < 6500 → R.zp cs (22628 + j) = c.sum.p.getD j 0 := fun e j hj => by rw [e] at z; exact z j (by show j < 8064; omega)
  have f2 : tr.length = 2 → ((List.range 6500).filter fun e => R.zp cs (22628 + e) = 0) = (List.range 6500).filter fun e => c.sum.p.getD e 0 = 0 :=
    fun e => List.filter_congr fun x hx => by rw [z2 e x (List.mem_range.1 hx)]
  have z8 : tr.length = 8 → ∀ j, j < 92 → R.zp cs (38099 + j) = c.sum.p.getD j 0 := fun e j hj => by rw [e] at z; exact z j hj
  have f8 : tr.length = 8 → ((List.range 92).filter fun e => R.zp cs (38099 + e) = 1) = (List.range 92).filter fun e => c.sum.p.getD e 0 = 1 :=
    fun e => List.filter_congr fun x hx => by rw [z8 e x (List.mem_range.1 hx)]
  exact ⟨fun h => ⟨fun e => ⟨fun j hj => z2 e j hj ▸ (h.2.1 e).1 j hj, Nat.le_trans (h.2.1 e).2 (Nat.le_of_eq (congrArg List.length (f2 e).symm))⟩,
      fun e => ⟨fun j hj => z8 e j hj ▸ (h.2.2.1 e).1 j hj, Nat.le_trans (h.2.2.1 e).2 (Nat.le_of_eq (congrArg List.length (f8 e).symm))⟩⟩,
    fun h => ⟨n, fun e => ⟨fun j hj => z2 e j hj ▸ (h.1 e).1 j hj,
      Nat.le_trans (h.1 e).2 (Nat.le_of_eq (congrArg List.length (f2 e)))⟩, fun e => ⟨fun j hj => z8 e j hj ▸ (h.2 e).1 j hj,
      Nat.le_trans (h.2 e).2 (Nat.le_of_eq (congrArg List.length (f8 e)))⟩,
      by omega, by omega, by omega, by omega⟩⟩
theorem finishG {w : Priv} {px' a' : Vec} {e q : Nat} (hh : HdrK R i hd px' a') (O' : Only a a' [(8192, 68728), (625320, 1413128), (t, a.size)])
    (he : t ≤ e ∧ e ≤ t + 100000) (hq : q = 1 ∨ q = 2) (ht : q = 2 ↔ TestG (R.zp cs) tr.length)
    (hI : q = 2 → InvG R i (R.shP v i tr) (R.shQ v i tr) cs (tr.length + 1) px' a' ∧ (tr.length + 1 < 15 → Text a' t e (if i ∈ R.D then
      encP (addPad v.s.p (.show (tr.length + 1 + 2)) R.D i (tab (R.lens.getD (tr.length + 1 - 1) 0) fun j =>
        R.wt ptP i * relAt (R.shP v i tr) R cs (rel0 R (tr.length + 1) + j))) else []))) :
    StepOut o R i v key k tr ⟨c, w⟩ cs hd px a ks t q px' a' (wr res 1 e) := by
  obtain ⟨hA, -, -, hX, -, -, -, hC, -, -, -, -, -, -, -, hm⟩ := placesG hg
  obtain ⟨hw, -⟩ := sizeG hg hh
  have st := hs.start
  have k15 := (lensK hg ok).2
  have f := formG hg ok hs h1 hr w
  have sr := hs.res
  have e1 : rd (wr res 1 e) 1 = e := rd_wr_same (by omega)
  obtain ⟨p1, p2⟩ := shP_snoc R v i h1 ⟨c, w⟩
  have len : (tr ++ [(⟨c, w⟩ : Reply)]).length = tr.length + 1 := List.length_append
  simp only [StepOut, e1, hA, hX, hC, p1, p2, len, InvK]
  refine ⟨hh, O', size_wr.trans sr, he.1, by omega, by omega, ⟨by omega, fun h => absurd f h⟩,
    ⟨fun h => ⟨f, (testG hg ok hs h1 hr).2 (ht.1 h)⟩, fun h => ht.2 ((testG hg ok hs h1 hr).1 h.2)⟩, fun h => ⟨(hI h).1, fun ec hl => ?_⟩⟩
  have x := (hI h).2 (by omega)
  have lc : cs.length = tr.length + 1 := by rw [ec, List.length_map, len]
  rw [sendG hg ok (by omega) (by omega), p1, ← ec, reveal_eq cs _ (.inl hg) ok v i (by omega) (by omega), lc]
  refine ⟨rfl, ?_, by omega, by omega⟩
  simp only [if_true, List.flatten_nil, List.nil_append]
  refine (encM_two _ .nil).symm ▸ ?_
  split <;> simp_all [body, encQ, encP, E2E.Vec.nil]
omit hs h1 hr in
theorem rowsG {r : Nat} (h1 : 1 ≤ r) (h : r < 15) : pEnd R r ≤ 22847 ∧ rel0 R (r + 1) ≤ 42646 ∧ rel0 R (r + 1) = rel0 R r + R.lens.getD (r - 1) 0 ∧
    (r ≠ 1 → R.lens.getD (r - 1) 0 ≤ 8064) ∧
    (rel0 R (r + 1) ≤ 38191 ∨ (9 ≤ r ∧ rel0 R (r + 1) ≤ 42644) ∨ 14 ≤ r) := by
  obtain ⟨-, -, -, n1, n2, -⟩ := numG hg ok
  rw [n1 (r + 1) (by omega), n1 r (by omega), n2 _ (by omega)]
  simp only [pEnd]
  clear n1 n2
  revert h1; revert h; revert r
  decide
omit ok in
/-- The Reveal ends the step of a dealer. -/
theorem lastG (hO : Tied O o) (hk : Keys o R i rid v.s key hd ks) {d px' b b0 : Vec} (hd' : IsD R d) {w : Priv} (er : r = tr.length + 1) (h14 : r < 15)
    (hi : i ∈ R.D) (hb : HdrK R i hd px' b) (o0 : Only a b0 [(8192, 68728), (625320, 1413128), (t, a.size)])
    (F : FormedG R cs (R.shP v i tr) r (pEnd R r) (rel0 R r) (rel0 R (r + 1)) (maskK R r).1 (maskK R r).2.2 b0 b)
    (H : HeldG 14 R (R.shP v i tr) (R.shQ v i tr) cs r px' b0) (T : TestG (R.zp cs) tr.length) :
    j_reveal.Does O [r - 2, t] [b, hd, ks, d] fun e out => StepOut o R i v key k tr ⟨c, w⟩ cs hd px a ks t 2 px' (out 0) (wr res 1 e) := by
  obtain ⟨hw, -⟩ := sizeG hg hb
  obtain ⟨hA, -, -, hX, hY, hZ, -, -, -, c0, -⟩ := placesG hg
  have ok := hb.ok
  have k15 := (numG hg ok).1
  have h9 := hs.round
  have st := hs.start
  have x := reveal_spec O hO (.inl hg) hb hk hd' (cs := cs) (s := R.shP v i tr) (r := r) (t := t) hi (by omega) (by omega) (by omega) (by omega)
    (by rw [hA, c0]; exact F.keep.A) (by rw [hX]; exact F.keep.x) (by rw [hY]; exact F.keep.y) (by rw [hZ]; exact F.keep.z) (by rw [hZ]; exact F.lin)
  rw [hZ] at x
  refine x.mono fun e out ⟨o2, g2, t2, e2⟩ => ?_
  have z1 := o0.1
  have z2 := F.only.1
  obtain ⟨-, z3, z7, z4, z5⟩ := rowsG hg ok (r := r) (by omega) h14
  have z4 := z4 (by omega)
  have z6 := t2.2
  subst er
  refine finishG hg ok hs h1 hr (hb.only o2) ((o0.step F.only ?_).step o2 ?_) (by omega) (.inr rfl) ⟨fun _ => T, fun _ => rfl⟩ fun _ =>
    ⟨invG_of hg (fun _ => ⟨g2, F.rest.only o2 ?_⟩) ((H.only hg F.only (by decide)).only hg o2 ?_), fun _ => by rw [if_pos hi]; exact t2⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega
end Threshold.JPf
