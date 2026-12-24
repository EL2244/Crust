import Honest.FEcho
/-! The request, unseal and the first reply of an honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq}
  {P : Place → SP} {q : Req} {L : List (Sig.NP Int)} {th : Y}

theorem p1_req {Q : SP} {r cs} (h0 : Q.dead = false) (h1 : Q.rid = some r) (h2 : Q.cs = some cs) (h3 : Q.hd.kh = some k)
    {inp : Bytes} (h5 : inp.length % 2 = 0) {msg : Bytes} (h6 : msg ≠ []) (c : Prop) [Decidable c] :
    call o U Q (if c then .begin else .assist) inp msg = begin o U Q cs k (decide c) (inp.take 32) (codesOf (inp.drop 32)) msg := by
  by_cases hc : c
  · rw [if_pos hc, decide_eq_true hc]; unfold call
    simp only [h0, h1, h2, h3, Bool.false_eq_true, if_false, decide_true]
    exact if_pos ⟨h5, h6⟩
  · rw [if_neg hc, decide_eq_false hc]; unfold call
    simp only [h0, h1, h2, h3, Bool.false_eq_true, if_false, reduceCtorEq, decide_false]
    exact if_pos ⟨h5, h6⟩
theorem p1_step {Q : SP} {r cs φ t p} (h0 : Q.dead = false) (h1 : Q.rid = some r) (h2 : Q.cs = some cs) (h3 : Q.hd.kh = some k)
    (h5 : phaseAt Q p = some (φ, t)) (n : Nat) (b : Bytes) : call o U Q .phase (p :: n :: b) [] = steps o U Q r cs k φ t n b := by
  unfold call
  simp only [h0, h1, h2, h3, h5, Bool.false_eq_true, if_false, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    List.drop_succ_cons, List.drop_zero]
theorem p1_at {α : Type} {l : List α} {t : Nat} (h : l.length = t) (a : α) : (l ++ [a])[t]? = some a := by
  subst h; simp
theorem p1_set {α : Type} (l : List α) (a b : α) : (l ++ [a]).set l.length b = l ++ [b] := by simp
theorem p1_k (h : Ready o U hd k x d a rs wh P) : (U.par hd).k = 10 := by
  have k1 : (U.par hd).kind = .batch := h.ok.2.1
  unfold Par.k; rw [if_pos ⟨k1, (h.ok.1.1.K_ok k1).2⟩]
theorem p1_S (hq : Asked U hd q P) {i : Place} (hi : i ∈ q.X1) : i ∈ (U.par hd).S := hq.form.2.2.2.2.2.1 hi
theorem p1_oth {R : Par} {l j : Place} : j ∈ others R l ↔ j ∈ R.S ∧ j ≠ l := by
  unfold others; rw [List.mem_filter, decide_eq_true_iff]
theorem p1_mono {α : Type} {p r : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = true → r a = true) → (l.filter p).Sublist (l.filter r)
  | [], _ => List.Sublist.slnil
  | a :: l, h => by
    have ih := p1_mono (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases c : p a = true
    · rw [List.filter_cons_of_pos c, List.filter_cons_of_pos (h a List.mem_cons_self c)]; exact ih.cons₂ _
    · rw [List.filter_cons_of_neg c]
      by_cases c' : r a = true
      · rw [List.filter_cons_of_pos c']; exact ih.cons _
      · rw [List.filter_cons_of_neg c']; exact ih
theorem p1_wide {i : Place} {ms : Bytes} {X Z : List Place} (w : Wide U hd i ms X) (s : ∀ j ∈ (U.par hd).S, j ≠ i → j ∈ X → j ∈ Z) :
    Wide U hd i ms Z := by
  have sub : ((U.par hd).S.filter fun j => j = i ∨ j ∈ X).Sublist ((U.par hd).S.filter fun j => j = i ∨ j ∈ Z) :=
    p1_mono fun j hj c => by
      have c := of_decide_eq_true c
      by_cases e : j = i
      · exact decide_eq_true (.inl e)
      · exact decide_eq_true (.inr (s j hj e (c.resolve_left e)))
  exact ⟨Nat.le_trans w.1 sub.length_le, Nat.le_trans w.2 (sub.filter _).length_le⟩
theorem p1_out (h : Ready o U hd k x d a rs wh P) {l : Place} (hl : l ∈ (U.par hd).S) :
    let pl := plain ((text1 o U rs q (P l)).m, (text1 o U rs q (P l)).tags) []
    outOf (ans1 o U rs q (P l)) = ((others (U.par hd) l).map fun j => (j, derive o ((P l).pk j) (.vtag l j (th1 o rs q) none))).flatMap (·.2) ++
      ([] : List Bytes).flatten ++ xorB pl ((o.ro (.key (sk1 o U rs q (P l)) (.stream (th1 o rs q) l none))).take pl.length) := by
  obtain ⟨e1, e2, -⟩ := h.partySlot l hl
  intro pl
  unfold ans1; rw [e1, e2]; rfl
theorem p1_vt (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {m : Place → Bytes} (hm : ∀ i ∈ q.X1, m i = outOf (ans1 o U rs q (P i))) {i l : Place} (hi : i ∈ (U.par hd).S)
    (hl : l ∈ q.X1) (ne : l ≠ i) : vtIn (U.par hd) q m l i = derive o ((P i).pk l) (.vtag l i (th1 o rs q) none) := by
  have s := p1_S hq hl
  unfold vtIn
  rw [if_pos hl, hm l hl, p1_out h s, List.append_assoc, cut_tag (f := fun j => derive o ((P l).pk j) (.vtag l j (th1 o rs q) none))
    (fun j _ => length_take _ _) _ (p1_oth.2 ⟨hi, fun z => ne z.symm⟩), h.team.pk i hi l s ne]
theorem p1_psi (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) : (∀ Q, (psiV o q Q).Len (10, 0)) ∧
    FitVec (U.par hd).f (U.par hd).S (fun i => psiV o q (P i)) ⟨tab 10 fun e => (d.ex (8192 * phNo q.I + e) : FP), []⟩ := by
  have p : phNo q.I < 24 := Nat.lt_of_lt_of_le (phNo_lt h hq) (Nat.min_le_left ..)
  have lt : ∀ e, e < 10 → xb + 8192 * phNo q.I + e < pv := fun e he => by unfold xb pv; omega
  have f := fitVec_form o.E h.low h.key.2.2.2 (.psi q.I q.M) rfl
  have lw : ∀ z key : Sec, form o.E (lowOf z) key (.psi q.I q.M) = ⟨tab 10 fun e => z.p (xb + 8192 * phNo q.I + e), []⟩ := fun z key =>
    congrArg (Vec.mk · []) (PB.Alg.tab_congr fun e he => if_pos (lt e he))
  have v : (tab 10 fun e => a.p (xb + 8192 * phNo q.I + e)) = tab 10 fun e => (d.ex (8192 * phNo q.I + e) : FP) :=
    PB.Alg.tab_congr fun e he => by
      have ix : (U.par hd).inX (xb + 8192 * phNo q.I + e) = true := by
        unfold Par.inX nPh; refine decide_eq_true ⟨by omega, by omega, by omega⟩
      rw [h.draw.2 _ (lt e he)]
      show (if xb + 8192 * phNo q.I + e < 3840 then _ else if xb ≤ xb + 8192 * phNo q.I + e then
        (if (U.par hd).inX (xb + 8192 * phNo q.I + e) = true then (d.ex (xb + 8192 * phNo q.I + e - xb) : FP) else 0) else _) = _
      rw [if_neg (by unfold xb; omega), if_pos (by omega), if_pos ix, show xb + 8192 * phNo q.I + e - xb = 8192 * phNo q.I + e by omega]
  rw [lw a, v] at f
  exact ⟨fun Q => ⟨PB.Alg.tab_len _ _, rfl⟩, fitVec_congr f fun j _ => (lw _ _).symm⟩

theorem ph_begin (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {i : Place} (hi : i ∈ q.X1) :
    call o U (P i) (if i ∈ inMask q.ms 16 then .begin else .assist) (q.ms ++ q.I.flatMap (le 2)) q.M =
      (ans1 o U rs q (P i), stAt o U rs q (P i) (ph0 o k rs q), none) := by
  obtain ⟨e1, e2, e3, e4, -, e6, ⟨c, c', e7⟩, e8, -⟩ := h.partySlot i (p1_S hq hi)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 e4
  obtain ⟨w1, -, w3⟩ := hq.wide i hi
  have sm : ∀ c ∈ q.I, c < 2 ^ 16 := fun c hc => by
    obtain ⟨s1, s2, -, s4, s5, s6, -⟩ := hq.form.1
    have ne : q.I ≠ [] := fun z => by rw [z] at s2; simp at s2
    rw [← List.dropLast_concat_getLast ne, List.mem_append] at hc
    rcases hc with hc | hc
    · have := s6 c hc; omega
    · rw [List.mem_singleton] at hc
      have : q.I.getLastD 0 = q.I.getLast ne := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; rfl
      unfold phNo at s5; omega
  have ce := codesOf_enc sm
  rw [p1_req e3 hr e7 (by rw [e1]; exact h.ok.2.2) (by have := ce.2; rw [List.length_append, w1.1]; omega) (fun z => hq.head (by rw [z]; rfl)),
    List.take_left' w1.1, List.drop_left' w1.1, ce.1]
  unfold Spec.begin
  rw [if_neg (fun z => z ⟨fun y => hq.head (by rw [List.headD_eq_head?_getD, y]; rfl), by rw [e2]; exact decide_eq_true_iff, by rw [e1]; exact h.ok.2.1,
    by rw [e1, p1_k h, List.length_append, e8]; rfl, hq.form.1, w3, by rw [e1, e2]; exact w1⟩)]
  unfold ans1 stAt text1 sk1 ph0 th2 th1
  rw [← e6]; rfl
/-- unseal changes nothing and gives the sum after a mask. -/
theorem ph_unseal (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {m : Place → Bytes} (hm : ∀ i ∈ q.X1, m i = outOf (ans1 o U rs q (P i))) {i : Place} (hi : i ∈ q.X1) :
    let Q := stAt o U rs q (P i) (ph0 o k rs q); let r := call o U Q .phase (unsealIn (U.par hd) q m i) []
    r.2.1 = Q ∧ (outOf r.1).drop 16 = sk1 o U rs q (P i) := by
  intro Q r
  have s := p1_S hq hi
  obtain ⟨e1, e2, e3, e4, -, -, ⟨c, c', e7⟩, -⟩ := h.partySlot i s
  obtain ⟨y, hr⟩ := Option.isSome_iff_exists.1 e4
  have G : mates U Q.hd Q.i = others (U.par hd) i := by show mates U (P i).hd (P i).i = _; rw [e1, e2]; rfl
  have l48 : ∀ l ∈ others (U.par hd) i, (vtIn (U.par hd) q m l i).length = 64 := fun l hl => by
    by_cases z : l ∈ q.X1
    · rw [p1_vt h hq hm s z (p1_oth.1 hl).2]; exact length_take _ _
    · unfold vtIn; rw [if_neg z]; exact List.length_replicate ..
  have fl : ((others (U.par hd) i).flatMap fun l => vtIn (U.par hd) q m l i) =
      ((others (U.par hd) i).map fun l => (l, vtIn (U.par hd) q m l i)).flatMap (·.2) ++ [] := by
    rw [List.append_nil, List.flatMap_map]
  have e : r = opening o U Q (ph0 o k rs q) fun j =>
      cut ((others (U.par hd) i).flatMap fun l => vtIn (U.par hd) q m l i) (64 * (others (U.par hd) i).idxOf j) 64 := by
    refine (p1_step (Q := Q) (k := k) e3 hr e7 (by show (P i).hd.kh = _; rw [e1]; exact h.ok.2.2) (phaseAt_new h hq hi rfl rfl) 0 _).trans ?_
    unfold steps
    simp only [G]
    rw [if_pos trivial, if_pos (length_flat l48)]
  have w : Wide U Q.hd Q.i (ph0 o k rs q).ms ((mates U Q.hd Q.i).filter fun j =>
      cut ((others (U.par hd) i).flatMap fun l => vtIn (U.par hd) q m l i) (64 * (others (U.par hd) i).idxOf j) 64 =
        derive o (Q.pk j) (.vtag j Q.i (ph0 o k rs q).th1 none)) := by
    rw [G, show Q.hd = hd from e1, show Q.i = i from e2]
    refine p1_wide (hq.wide i hi).2.1 fun j hj ne hx => List.mem_filter.2 ⟨p1_oth.2 ⟨hj, ne⟩, decide_eq_true ?_⟩
    rw [fl, cut_tag l48 _ (p1_oth.2 ⟨hj, ne⟩), p1_vt h hq hm s hx ne]; rfl
  rw [e]; unfold opening
  dsimp only
  rw [if_neg (show ¬ (ph0 o k rs q).r ≠ 1 from fun z => z rfl), if_pos w]
  refine ⟨rfl, ?_⟩
  show (maskOf _ ++ (_ ++ [])).drop 16 = _
  rw [List.drop_left' (show (maskOf _).length = 16 from PB.Alg.tab_len _ _), List.append_nil]; rfl
/-- The seals of the messages 1 open. -/
theorem ph_open (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {m u : Place → Bytes} (hm : ∀ i ∈ q.X1, m i = outOf (ans1 o U rs q (P i)))
    (hu : ¬ q.Whole (U.par hd) → ∀ i ∈ q.X2, (u i).drop 16 = sk1 o U rs q (P i)) {i : Place} (hi2 : i ∈ q.X2) :
    sumAt (U.par hd) q m u i = sk1 o U rs q (P i) ∧ Octs 64 (sk1 o U rs q (P i)) ∧ opened1 o (U.par hd) rs q m u i = (text1 o U rs q (P i)).enc := by
  have hi : i ∈ q.X1 := hq.form.2.2.2.2.1 hi2
  have s := p1_S hq hi
  obtain ⟨e1, e2, -⟩ := h.partySlot i s
  have s1 : sumAt (U.par hd) q m u i = sk1 o U rs q (P i) := by
    unfold sumAt
    by_cases c : q.Whole (U.par hd)
    · rw [if_pos c]; unfold sk1 sumKey; rw [e1, e2]
      refine congrArg sumOf (List.map_congr_left fun l hl => ?_)
      obtain ⟨l1, l2⟩ := List.mem_filter.1 hl
      exact p1_vt h hq hm s (c l (p1_oth.1 l1).1 (of_decide_eq_true l2)) (p1_oth.1 l1).2
    · rw [if_neg c]; exact hu c i hi2
  refine ⟨s1, octs_sumOf fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact octs_take _ _, ?_⟩
  have e := (hm i hi).trans (p1_out (q := q) h s)
  generalize e0 : plain ((text1 o U rs q (P i)).m, (text1 o U rs q (P i)).tags) [] = pl at e
  have dr := drop_tags (G := others (U.par hd) i) (f := fun j => derive o ((P i).pk j) (.vtag i j (th1 o rs q) none)) (fun j _ => length_take _ _)
    (hh := []) (fun _ z => absurd z List.not_mem_nil) (xorB pl ((o.ro (.key (sk1 o U rs q (P i)) (.stream (th1 o rs q) i none))).take pl.length))
  rw [← e] at dr
  have xc := xor_cancel (a := pl) (s := (o.ro (.key (sk1 o U rs q (P i)) (.stream (th1 o rs q) i none))).take pl.length)
    (Nat.le_of_eq (length_take _ _).symm)
  show (xorB ((m i).drop (64 * (others (U.par hd) i).length + 64 * ([] : List Bytes).length))
    ((o.ro (.key (sumAt (U.par hd) q m u i) (.stream (th1 o rs q) i none))).take
      ((m i).drop (64 * (others (U.par hd) i).length + 64 * ([] : List Bytes).length)).length)).drop 64 = _
  rw [dr, xc.2, s1, xc.1, ← e0]
  unfold plain Text.enc
  rw [List.append_assoc, List.drop_left' (List.length_replicate ..)]; rfl
theorem ph_first (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {m u : Place → Bytes} (hm : ∀ i ∈ q.X1, m i = outOf (ans1 o U rs q (P i)))
    (hu : ¬ q.Whole (U.par hd) → ∀ i ∈ q.X2, (u i).drop 16 = sk1 o U rs q (P i)) :
    let R := U.par hd; let r := fun i => call o U (stAt o U rs q (P i) (ph0 o k rs q)) .phase (reply1 o R rs q m u i) []
    let ψ := tab 10 fun e => (d.ex (8192 * phNo q.I + e) : FP)
    through' R q.X2 10 (opened1 o R rs q m u) 0 = ψ ∧ match evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I) with
    | none => ∀ i ∈ q.X2, r i = (.msg {} [] [], stAt o U rs q (P i) (ph0 o k rs q), none)
    | some L => ∃ th, ∀ i ∈ q.X2, r i = (ans2 o U R rs q L th (P i), stAt o U rs q (P i) (ph2 o R k rs q L th (P i)), none) := by
  intro R r ψ
  obtain ⟨len, fit⟩ := p1_psi h hq
  have op := fun i hi => ph_open h hq hm hu (i := i) hi
  have hX : q.X2.Nodup ∧ q.X2 ⊆ R.S ∧ 2 * R.f < q.X2.length := ⟨hq.nodup.2.1, fun j hj => p1_S hq (hq.form.2.2.2.2.1 hj),
    Nat.lt_of_lt_of_le hq.many.1 (hq.nodup.2.2.length_le_of_subset hq.form.2.2.2.1)⟩
  have ec := fun (sum : Bytes) (hs : Octs 64 sum) => echo_counted h hX (len := 10) (key := 64) (b := opened1 o R rs q m u) (sum := sum)
    (e := fun i => psiV o q (P i)) (v := ψ) (th := th2 o rs q) (nm := .wListed) (by decide) (PB.Alg.tab_len _ _) (fun i _ => len (P i)) fit
    (fun j hj => ⟨[], by rw [List.append_nil]; exact (op j hj).2.2⟩) hs
  let C : Common := ⟨.nil, fun i => if i ∈ R.S then psiV o q (P i) else .nil, .none, []⟩
  have key : ∀ i ∈ q.X2, r i = match evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I) with
      | none => (.msg {} [] [], stAt o U rs q (P i) (ph0 o k rs q), none)
      | some L => (ans2 o U R rs q L (pubH o (.view (th2 o rs q) (bare C))) (P i),
          stAt o U rs q (P i) (ph2 o R k rs q L (pubH o (.view (th2 o rs q) (bare C))) (P i)), none) := fun i hi => by
    have s := hX.2.1 hi
    obtain ⟨e1, e2, e3, e4, -, -, ⟨c, c', e7⟩, e8, e9, -⟩ := h.partySlot i s
    obtain ⟨z, hr⟩ := Option.isSome_iff_exists.1 e4
    obtain ⟨-, vv, ey⟩ := ec (sumAt R q m u i) (by rw [(op i hi).1]; exact (op i hi).2.1)
    generalize hQ : stAt o U rs q (P i) (ph0 o k rs q) = Q
    have q1 : Q.hd = hd := hQ ▸ e1
    have q2 : Q.i = i := hQ ▸ e2
    obtain ⟨y, y2, y3, y4⟩ := ey i hi Q q1 q2 (hQ ▸ rfl)
    have cp : r i = online o U Q (rs.cs ++ [c, c']) k (P i).phases.length (ph0 o k rs q) y (sumAt R q m u i)
        ((echoReply R q.X2 10 (opened1 o R rs q m u) (sumAt R q m u i) i).headD 255) := by
      show call o U (stAt o U rs q (P i) (ph0 o k rs q)) .phase _ [] = _
      refine (p1_step (Q := stAt o U rs q (P i) (ph0 o k rs q)) (k := k) e3 hr e7 (by show (P i).hd.kh = _; rw [e1]; exact h.ok.2.2)
        (phaseAt_new h hq (hq.form.2.2.2.2.1 hi) rfl rfl) 1 _).trans ?_
      rw [hQ]; unfold steps
      have pp : phasePlan U Q (ph0 o k rs q) = echoPlan U Q (10, 0) 64 0 := if_pos rfl
      dsimp only
      rw [if_neg (by decide), if_neg (by decide), if_neg (fun z => z.elim (fun z => z rfl) fun z => absurd z.1 (by decide)), pp,
        show ∀ b : Bytes, b.drop (1 - 1) = b from fun _ => rfl, y2]
    have sm : sumAt R q m u i = Q.psk.getD (P i).phases.length [] := by
      rw [← hQ]; show _ = ((P i).psk ++ [_]).getD _ []
      rw [List.getD_eq_getElem?_getD, p1_at (h.codes i s).2.2, (op i hi).1]; rfl
    have ce := fun ψ => cs_ext R e8 [c, c'] o.E (o.E.xa k.ρ) wh (evalH o.H (muProg k q.M)) ψ q.I
    have hR : U.par Q.hd = R := congrArg U.par q1
    have hw : Q.wh = wh := hQ ▸ e9
    have ct : Counted (U.par Q.hd) Q.i (form o.E Q.out Q.share.sec (.psi (ph0 o k rs q).I (ph0 o k rs q).M)) 10 y.x.com
        (checks o Q (ph0 o k rs q).th .wListed (U.par Q.hd).S y.x.com.ents y.tags) := by
      rw [hR, q2, y3, show form o.E Q.out Q.share.sec (.psi (ph0 o k rs q).I (ph0 o k rs q).M) = psiV o q (P i) from hQ ▸ rfl]; exact y4
    have pk : picksOf o.E (o.E.xa k.ρ) (U.par Q.hd) (rs.cs ++ [c, c']) Q.wh (ph0 o k rs q).μ (valV (U.par Q.hd).S y.x.com.ents (10, 0)).p
        (ph0 o k rs q).I = picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I := by
      rw [hR, hw, y3, ← (ce ψ).2.1]; exact congrArg (picksOf o.E (o.E.xa k.ρ) R (rs.cs ++ [c, c']) wh (evalH o.H (muProg k q.M)) · q.I) vv
    have tu : (U.par Q.hd).kits (rs.cs ++ [c, c']) (ph0 o k rs q).I = R.kits rs.cs q.I := by rw [hR]; exact (ce []).1
    refine cp.trans ?_
    unfold Spec.online
    refine (if_pos (show (ph0 o k rs q).r = 1 from rfl)).trans ((if_neg fun z => z ⟨sm, ct⟩).trans ?_)
    rw [pk, tu, y3]
    cases evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I) with
    | none => rfl
    | some L =>
      subst hQ
      have hs : ∀ φ, (stAt o U rs q (P i) (ph0 o k rs q)).phases.set (P i).phases.length φ = (P i).phases ++ [φ] := fun φ => p1_set _ _ φ
      simp only [hs]
      rfl
  refine ⟨(ec _ (octs_sumOf (l := []) fun _ z => absurd z List.not_mem_nil)).1, ?_⟩
  revert key
  cases evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I) with
  | none => exact id
  | some L => exact fun key => ⟨_, key⟩
end
end Threshold.Moulin.Hon
