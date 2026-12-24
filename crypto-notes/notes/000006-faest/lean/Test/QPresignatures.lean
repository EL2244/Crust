import Test.Witnesses
/-! The hypotheses of the quantum figures with presignatures, met at the numbers of presignatures that the figures name. -/
namespace Faest.Witnesses.Presignatures
open Prog hiding pure bind
open Ctx hiding join
open Quantum Quantum.Sign Quantum.Sanity QuantumSign
variable {C : Ctx} {S S' : Sig} {m d : Nat} {α β σ : Type}

/-! ## A test whose qubit no query touches outputs `false` -/

/-- The states that the reflection returns to qubit `false`. -/
def Intact (ψ : QState (d + d)) : Prop := ∀ v, 4 / 5 * ψ (join false v) = 3 / 5 * ψ (join true v)

noncomputable abbrev accepts (H : Fn m) (p : QProg (RO m) m d Bool) (ψ : QState d) : Rat := p.runK H ψ fun a χ => b2r a * qnorm χ

theorem intact_init : Intact (applyGate reflect (qinit (d + d))) := fun v => by
  have : qinit (d + d) (join true v) = 0 := ite_eq_right (by have := v.isLt; simp [Quantum.join]; omega)
  simp only [reflect_join, this, Bool.false_eq_true, ite_false, ite_true]; grind

theorem sumFin_ratio {a b : Rat} : ∀ {n} {f g : Fin n → Rat}, (∀ i, a * f i = b * g i) → a * sumFin n f = b * sumFin n g
  | 0, _, _, _ => by simp only [sumFin]; grind
  | n + 1, f, g, h => by
    have := sumFin_ratio (f := fun i => f i.castSucc) (g := fun i => g i.castSucc) fun _ => h _
    have := h (Fin.last n)
    simp only [sumFin]; grind

variable {ψ : QState (d + d)}

theorem Intact.gate (h : Intact ψ) (U) : Intact (applyGate (onRest U) ψ) := fun v => by
  rw [onRest_join, onRest_join]
  exact sumFin_ratio fun u => by have := h u; grind

theorem Intact.cut (h : Intact ψ) (b : Fin d → Bool) (r) : Intact (cut (fun w => b (rest w)) r ψ) := fun v => by
  simp only [Faest.cut, rest_join]; split
  · exact h v
  · grind

theorem Intact.put (h : Intact ψ) (f : Fin d → Fin d) : Intact fun w => ψ (join (qubit w) (f (rest w))) := fun v => by
  simp only [qubit_join, rest_join]; exact h _

theorem Intact.reads (h : Intact ψ) (H : Fn m) : accepts H (.gate reflect reflect_short (.measure qubit .pure)) ψ = 0 := by
  have : Faest.cut qubit true (applyGate reflect ψ) = fun _ => 0 := funext fun w => by
    simp only [Faest.cut]; split
    · next e => rw [← join_rest w, e, reflect_join, ite_eq_left rfl, h]; grind
    · rfl
  simp [QProg.runK_gate, QProg.runK_measure, this, qnorm_zero, b2r, Rat.add_zero]

theorem free {P : Query → Bool} {x : Fin d → Query} {p put hk} {k : QProg S m d α} (h : (QProg.qquery x put hk k).AtMost p P 0) :
    (∀ w, P (x w) = false) ∧ k.AtMost p P 0 := by
  obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
  exact ⟨fun w => Bool.eq_false_iff.2 fun e => absurd (a (List.any_eq_true.2 ⟨w, List.mem_finRange w, e⟩)) (by decide),
    b.mono (by split <;> omega)⟩

theorem unasked {P : S.Q → Bool} {P' q} {k : S.R q → QProg S m d α} (h : (QProg.query q k).AtMost P P' 0) :
    P q = false ∧ ∀ r, (k r).AtMost P P' 0 := by
  obtain ⟨a, b⟩ := QProg.atMost_query.1 h
  exact ⟨Bool.eq_false_iff.2 fun e => absurd (a e) (by decide), fun r => (b r).mono (by split <;> omega)⟩

theorem probe_zero (H : Fn m) {B} {p : QProg (RO m) m d Bool} (h : p.AtMost B B 0) {ψ} (i : Intact ψ) :
    accepts H (probe B p) ψ = 0 := by
  induction p generalizing ψ with
  | pure a => cases a; · simp [probe, b2r]
              · exact i.reads H
  | unif n k ih => simp only [probe, QProg.runK_unif, fun j => ih j (h j) i, avg_const]
  | query q k ih => simp only [probe, (unasked h).1]; exact ih _ ((unasked h).2 _) i
  | gate U _ k ih => exact ih h (i.gate U)
  | measure b k ih => simp only [probe, QProg.runK_measure, fun r => ih r (h r) (i.cut b r), Rat.add_zero]
  | qquery x put _ k ih =>
    simp only [probe, QProg.runK_qquery, route, (free h).1]
    exact ih (free h).2 (i.put fun v => put (H (x v)) v)

/-- Inputs of `H₂³` that are long enough to begin with `chall₂`. -/
def long (q : Query) : Bool := q.tag = .H23 && 256 < q.inp.length

theorem block_long (hP : ParamsOK C.P) {ch2 a q} (h : long q = false) : block C ch2 a q = false :=
  Bool.eq_false_iff.2 fun e => by
    simp only [block, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at e
    have := e.2.length_le
    have := hP.lam_ge
    simp only [List.length_append, toBits_length] at *
    simp [long, e.1] at h
    omega

theorem divert_short (hP : ParamsOK C.P) {q} (h : long q = false) (od cs c) : Tight.divert C od cs c q = Tight.prefixed false false q := by
  have : ∀ b, cs.any (·.has b q) = false := fun b => by
    simp only [Tight.Card.has, block_long hP h]; simp
  simp only [Tight.divert, this, Bool.false_eq_true, ite_false]

theorem watch_zero (hP : ParamsOK C.P) (H : Fn C.P.M) {p : QProg C.PreSig C.P.M d α} (h : p.AtMost (hits long) long 0) (od pk cs s)
    {ψ} (i : Intact ψ) : accepts H (Tight.watch C od pk cs p s) ψ = 0 := by
  induction p generalizing ψ s with
  | pure a => exact i.reads H
  | unif n k ih => simp only [Tight.watch, QProg.runK_unif, fun j => ih j (h j) s i, avg_const]
  | gate U _ k ih => exact ih h s (i.gate U)
  | measure b k ih => simp only [Tight.watch, QProg.runK_measure, fun r => ih r (h r) s (i.cut b r), Rat.add_zero]
  | qquery x put _ k ih =>
    simp only [Tight.watch, QProg.runK_qquery, divert_short hP ((free h).1 _)]
    exact ih (free h).2 s (i.put fun v => put ((s.prog.lookup (x v)).getD (H (Tight.prefixed false false (x v)))) v)
  | query q k ih =>
    obtain ⟨a, b⟩ := unasked h
    cases q with
    | ro q =>
      simp only [Tight.watch, QProg.runK_query, divert_short hP a, ite_self, ite_true]
      exact ih _ (b _) s i
    | _ => simp only [Tight.watch, runK_ofProg_bind, fun r s => ih r (b r) s i, Prog.ev_const]

/-- No query of the forger is long enough to lie in a block. -/
def Short (A : C.QPreForger) : Prop := ∀ pk, (A.run pk).AtMost (hits long) long 0

theorem runOn_zero (hP : ParamsOK C.P) {A : C.QPreForger} (h : Short A) (H od pk cs) :
    accepts H (Tight.runOn C od A pk cs) (qinit _) = 0 := by
  unfold Tight.runOn; split
  · simp [b2r]
  · exact watch_zero hP H (h pk) od pk cs _ intact_init

theorem back {g : (q : S.Q) → Prog S' (S.R q)} {g' : (q : S'.Q) → Prog S (S'.R q)} (e : ∀ q, (g q).lift g' = ask q)
    (p : QProg S m d α) : (p.lift g).lift g' = p := by
  induction p with
  | query q k ih => simp only [QProg.lift, QProg.lift_bind, QProg.lift_ofProg, e, ih]; rfl
  | _ => simp only [QProg.lift, *]

/-- A test that makes its presignatures and then runs such a forger has no advantage, with either output. -/
theorem test_zero (hP : ParamsOK C.P) {A : C.Key → PK C.P → QProg C.PreSig C.P.M d (Bits × Bits)}
    (h : ∀ k, Short (C := C) ⟨d, A k⟩) (hU : ∀ k pk, (A k pk).Unitary) (qp fresh level dc od) :
    let B : QProg C.TreeSig C.P.M (d + d) Bool := (QProg.ofProg C.keyGen).bind fun kp =>
      (QProg.ofProg (vec (Tight.card C fresh level dc kp.1 kp.2) qp)).bind fun cs =>
        (Tight.runOn C od ⟨d, A kp.1⟩ kp.2 cs.toList).lift (treeRO C)
    C.advQTree 0 B = 0 ∧ C.advQTree 0 (B.bind fun b => .pure (!b)) = 0 := by
  intro B
  have z g (e : ∀ q, (treeRO C q).lift (S' := C.O) g = ask (S := C.O) q) : probQROM (B.lift g) = 0 :=
    (prob_eq_classical (q := .pure false) fun H => by
      simp only [B, QProg.lift_bind, QProg.lift_ofProg, QProg.run, runK_ofProg_bind, back (S := C.O) (g := treeRO C) (g' := g) e, runOn_zero hP (h _), Prog.ev_const]
      rfl).trans rfl
  have U : B.Unitary := Tight.Total.bind (Tight.Total.ofProg _) fun kp => Tight.Total.bind (Tight.Total.ofProg _) fun cs =>
    Tight.Total.lift (by
      unfold Tight.runOn; split
      · trivial
      · exact ⟨Tight.Total.reflect_eq, Tight.Total.watching (hU _ _) ..⟩) _
  have r := z C.treeReal fun _ => lift_ask ..
  have i := z C.treeIdeal fun _ => lift_ask ..
  have r' := Tight.Total.opposite U C.treeReal
  have i' := Tight.Total.opposite U C.treeIdeal
  simp only [advQTree, r, i] at *
  constructor <;> grind

/-- Only the term for a clash is left of `TreeHides`. It does not depend on the forger. -/
theorem hides (hP : ParamsOK C.P) {A : C.QPreForger} (g : GivesUp A) (h : Short A) (hU : ∀ pk, (A.run pk).Unitary) (strong qp K) {a : Rat}
    (c : C.advQTree 0 (Tight.clashAdv C qp) ≤ a) : Tight.TreeHides C strong A qp K a := by
  have z {x : Rat} (e : x = 0) : x ≤ a := Rat.le_trans (by simp only [advQTree]; grind) c
  have t : Mostly (· = false) (treeAdv C strong A qp) :=
    after fun kp => after fun ts => lifted (S := C.O) (play_fails g _ _ _) _
  refine ⟨?_, c, fun f l _ B hB => ?_⟩
  · exact z (zero_of (never (lifted t _)) Rat.le_refl (probQROM_nonneg _))
  · have e := test_zero hP (A := fun _ => A.run) (fun _ => h) (fun _ => hU) qp f l
    simp only [Tight.tests, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact z (e false false).1
    · exact z (e true true).1
    · exact z (e true false).2

theorem hides_signing (hP : ParamsOK C.P) {A : C.QPreForger} (strong) (h : ∀ k, Short (withSigner C strong A k))
    (hU : ∀ pk, (A.run pk).Unitary) (qp K) {a : Rat} (c : C.advQTree 0 (Tight.clashAdv C qp) ≤ a) :
    Tight.TreeHidesSigning C strong A qp K a := by
  have z {x : Rat} (e : x = 0) : x ≤ a := Rat.le_trans (by simp only [advQTree]; grind) c
  refine ⟨c, fun f l _ B hB => ?_⟩
  have e := test_zero hP (A := fun k => (withSigner C strong A k).run) h
    (fun _ pk => Tight.Total.bind (Tight.Total.simulate (hU pk) ..) fun _ => trivial) qp f l
  simp only [Tight.signTests, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact z (e false false).1
  · exact z (e true true).1
  · exact z (e true false).2

/-! ## The test for one session accepts only if `chall₂` repeats -/

theorem halt_avoids {B : Query → Bool} (hB : ∀ q, long q = false → B q = false) {pk} {ss : List (Session C)} {j}
    (hf : ∀ i x, i ≠ j → ss[i]? = some x → ∀ mu, (x.fin mu).AtMost B 0)
    {p : QProg C.PreSig C.P.M d α} (h : p.AtMost (hits long) long 0) (s : Live C) :
    ((haltAt C j p s.count).simulate (oracles C pk ss) (fun s q => s.prog.lookup q) s).AtMost B B 0 := by
  induction p generalizing s with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i) s
  | gate U _ k ih => exact ih h s
  | measure b k ih => exact fun r => ih r (h r) s
  | qquery x put _ k ih =>
    have : QProg.touches B x = false := List.any_eq_false.2 fun w _ => by simp [hB _ ((free h).1 w)]
    exact QProg.atMost_qquery.2 ⟨by simp [this], by simpa only [this, Bool.false_eq_true, ite_false] using ih (free h).2 s⟩
  | query q k ih =>
    obtain ⟨a, b⟩ := unasked h
    rw [haltAt]; split
    · trivial
    next n =>
    cases q with
    | sign _ _ => exact ih _ (b _) s
    | pre => exact ih _ (b _) { s with count := s.count + 1 }
    | ro x =>
      refine Count.bind_on (n := 0) (n' := 0) (P := fun r => r.2 = s) (Prog.AtMost.map ?_ _)
        (all_bind.2 (all_of_forall (fun _ => rfl) _)) fun r e => by rw [e]; exact ih r.1 (b _) s
      simpa only [hB x a, Bool.false_eq_true, ite_false] using Count.askOver_count (C := C) B (s.prog.lookup ·) x
    | fin i msg =>
      simp only [QProg.simulate, oracles]
      split
      · exact ih _ (b _) s
      · next x hx =>
        obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hx
        have ne : i ≠ j := fun e => n (by simp [Quantum.finishes, ← e, h1.1])
        refine Count.bind_on (n := 0) (n' := 0) (P := fun r => r.2.count = s.count)
          (Ctx.AtMost.bind0 (Prog.AtMost.map ?_ _) fun mu => (hf i x ne h2 mu).map _)
          (all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _))
          fun r e => by rw [show (if PreQ.isPre (C := C) (.fin i msg) = true then s.count + 1 else s.count) = r.2.count from e.symm]; exact ih r.1 (b _) r.2
        simpa only [hB ⟨.H20, C.z0 pk msg⟩ rfl, Bool.false_eq_true, ite_false] using atMost_ask (S := C.O) (p := B) ⟨.H20, C.z0 pk msg⟩

theorem testOn_le (hP : ParamsOK C.P) {A : C.QPreForger} (h : Short A) (H w j pk) (ps : List C.Presig) (x) :
    accepts H (testOn C w A j pk ps x) (qinit _) ≤ ind (∃ p ∈ ps, p.pub.ch2 = x.1.ch2) := by
  unfold testOn; split
  · next e =>
    obtain ⟨p, hp, e⟩ := List.any_eq_true.1 e
    rw [ind_true ⟨p, List.mem_of_mem_eraseIdx hp, (of_decide_eq_true e).1⟩]
    simpa [b2r] using qnorm_init_le _
  · next e =>
    refine Rat.le_trans ?_ (ind_nonneg _)
    refine Std.le_of_eq (probe_zero H ((halt_avoids (fun _ => block_long hP) (fun i y ne hy mu => ?_) (h pk) {}).map _) intact_init)
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ hy)
    rw [List.getElem?_set_ne ne.symm] at hp
    unfold session Ctx.finish Ctx.challenge; generalize 2 ^ 32 = n
    cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ((grind_avoids _ _ _ _ _ fun c _ _ => Bool.eq_false_iff.2 fun b => e ?_).map _).map _
      exact List.any_eq_true.2 ⟨p, List.mem_eraseIdx_iff_getElem?.2 ⟨i, ne, hp⟩, decide_eq_true (block_inj (block_pt ..) b)⟩
    · exact (sample_noQ _ n).map _

open Quantum.Sim Tight.Early

/-- The public part of a presignature with fixed coins, for any data `D` at the leaves. -/
def pubOf (k : C.Key) (pk : PK C.P) (ivpre : BitVec 128) (D : BitVec 128 → BitVec (3 * C.P.lam) → C.LeafData) (H : Fn C.P.M) : C.Pub :=
  let iv := ivV H ivpre (lblV H pk)
  let x := D iv (C.uhV H iv)
  (keyedD H k pk (lblV H pk) ivpre iv x.1 [] (C.signerPre x.2.1 x.2.2)).pub

theorem pub_ch2 (k : C.Key) (pk i D H) : (pubOf k pk i D H).ch2 = (H (z2Of H pk (pubOf k pk i D H))).setWidth _ := by
  simp only [pubOf, keyedD, finD, z2Of, z1Of, ch2V, ch1V]

theorem pub_meet {L} (hL : Covers L (C.z1Len + C.z2Len)) (k : C.Key) (pk i i' D D') (H0) :
    Es L (fun H => ind ((pubOf k pk i' D' H).ch2 = (pubOf k pk i D H).ch2)) H0 ≤
      ind (i' = i) * Es L (fun H => ind (z1Of H pk (pubOf k pk i D' H) = z1Of H pk (pubOf k pk i D H))) H0 +
        2 * (1 / 2 ^ (3 * C.P.lam + 64)) := by
  have b1 i D : Blind L .H21 fun H => z1Of H pk (pubOf k pk i D H) := fun H => ⟨z1Of_mem (hL.mono (by omega)) .., rfl, fun G => by
    simp only [pubOf, keyedD, finD, z1Of, lbl_mix, iv_mix, uh_mix, com_mix, pairs_mix]⟩
  have b2 i D : Blind L .H22 fun H => z2Of H pk (pubOf k pk i D H) := fun H =>
    ⟨hL _ (by simp only [z2Of, z2_length]; omega), rfl, fun G => by
      simp only [pubOf, keyedD, finD, z1Of, z2Of, ch1V, lblV, ivV, uhV, comV, pairsV, mix_mk, reduceCtorEq, ite_false]⟩
  have h1 := collide (b1 i' D') (b1 i D) (n := 8 * C.P.lam + 64) (Nat.le_refl _) H0
  have h2 := collide (b2 i' D') (b2 i D) (n := 3 * C.P.lam + 64) (by unfold Params.M; omega) H0
  have ar : ∀ {b c e f g u v : Rat}, b ≤ c + u → e ≤ f + v → c ≤ e → f ≤ g → v ≤ u → b ≤ g + 2 * u := by
    clear h1 h2 b1 b2; grind
  rw [Es_congr fun H => by rw [pub_ch2, pub_ch2 k pk i]]
  refine ar h2 h1 (Es_mono fun H => ind_mono fun h => (z2_inj (Query.mk.inj h).2).1) ?_ (inv_pow_le (by omega))
  by_cases e : i' = i
  · rw [ind_true e, Rat.one_mul, e]; exact Rat.le_refl
  · rw [ind_false e, Rat.zero_mul]
    exact Es_le fun H => Std.le_of_eq (ind_false fun h => e (by simpa only [pubOf, keyedD, finD] using (z1_inj (Query.mk.inj h).2).2.2.2.2))

/-- The commitments come in `τ` lists of the lengths of the groups. -/
def Shaped (D : BitVec 128 → BitVec (3 * C.P.lam) → C.LeafData) : Prop :=
  ∀ iv uh, ∃ g : Nat → Nat → C.Com, (D iv uh).1 = (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map (g i)

/-- With the same `iv_pre`, the first commitments must agree too. -/
theorem pub_meet_leaf (hP : ParamsOK C.P) {L} (hL : Covers L (C.z1Len + C.z2Len + C.P.N 0 * C.P.ncom + C.P.tau * (2 * C.P.lam)))
    (k : C.Key) (pk i) {D D'} (hD : Shaped D) (hD' : Shaped D') (H0) :
    let coms (D : BitVec 128 → BitVec (3 * C.P.lam) → C.LeafData) H := (D (ivV H i (lblV H pk)) (C.uhV H (ivV H i (lblV H pk)))).1
    Es L (fun H => ind (z1Of H pk (pubOf k pk i D' H) = z1Of H pk (pubOf k pk i D H))) H0 ≤
      Es L (fun H => ind (((coms D' H).headD []).headD 0 = ((coms D H).headD []).headD 0)) H0 + 2 * (1 / 2 ^ (2 * C.P.lam)) := by
  intro coms
  let outer D H : Query := ⟨.H1, bitsL ((coms D H).map fun l => (H ⟨.H1, bitsL l⟩).setWidth (2 * C.P.lam))⟩
  let inner D H : Query := ⟨.H1, bitsL ((coms D H).headD [])⟩
  have cm {T : Query → Bool} (hT : ∀ q, T q = true → q.tag = .H1) (D G H) : coms D (Leaf.mixT T G H) = coms D H := by
    have e : ∀ t i, t ≠ Tag.H1 → Leaf.mixT T G H ⟨t, i⟩ = H ⟨t, i⟩ := fun t i h => ite_eq_right fun k => h (hT _ k)
    simp only [coms, ivV, lblV, uhV, e _ _ (show Tag.H4 ≠ .H1 by decide), e _ _ (show Tag.H0 ≠ .H1 by decide),
      e _ _ (show Tag.Hlbl ≠ .H1 by decide)]
  have cons {D} (h : Shaped D) (H) : ∃ x l l', coms D H = (x :: l) :: l' ∧ (x :: l).length = C.P.N 0 := by
    obtain ⟨t, ht⟩ : ∃ t, C.P.tau = t + 1 := ⟨C.P.tau - 1, by have := hP.tau_ge; omega⟩
    obtain ⟨n, hn⟩ : ∃ n, C.P.N 0 = n + 1 := ⟨C.P.N 0 - 1, by have := Nat.two_pow_pos (C.P.d 0); unfold Params.N; omega⟩
    obtain ⟨g, e⟩ := h (ivV H i (lblV H pk)) (C.uhV H (ivV H i (lblV H pk)))
    rw [show List.range C.P.tau = List.range (t + 1) by rw [ht], List.range_succ_eq_map, List.map_cons,
      show List.range (C.P.N 0) = List.range (n + 1) by rw [hn], List.range_succ_eq_map, List.map_cons] at e
    exact ⟨_, _, _, e, by simp [hn]⟩
  have bo {D} (h : Shaped D) (H G) : outer D (Leaf.mixT (fun q => q.tag = .H1 && q.inp.length = C.P.tau * (2 * C.P.lam)) G H) = outer D H := by
    simp only [outer]
    rw [cm fun q h => by simp at h; exact h.1]
    refine congrArg (fun l => (⟨.H1, bitsL l⟩ : Query)) (List.map_congr_left fun l hl => ?_)
    obtain ⟨g, e⟩ := h (ivV H i (lblV H pk)) (C.uhV H (ivV H i (lblV H pk)))
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ((show coms D H = _ from e) ▸ hl)
    have := hP.com_ne i (List.mem_range.1 hi)
    rw [Leaf.mixT, ite_eq_right]
    simp only [bitsL_length, List.length_map, List.length_range, decide_true, Bool.true_and, decide_eq_true_eq]
    rwa [Nat.mul_comm, Nat.mul_comm C.P.tau]
  have len (H) : (outer D' H).inp.length = C.P.tau * (2 * C.P.lam) := by
    obtain ⟨g, e⟩ := hD' (ivV H i (lblV H pk)) (C.uhV H (ivV H i (lblV H pk)))
    simp [outer, coms, e]
  have h4 := Leaf.collideT (L := L) (Z := outer D') (Z' := outer D) (fun H => ⟨hL _ (by rw [len]; omega), by simp [len]; rfl, bo hD' H⟩)
    (bo hD) (n := 2 * C.P.lam) (by unfold Params.M; omega) H0
  have bi (D H G) : inner D (Leaf.mixT (·.tag = .H1) G H) = inner D H := by
    simp only [inner]; rw [cm fun q h => by simpa using h]
  have h5 := Leaf.collideT (L := L) (Z := inner D') (Z' := inner D) (fun H => ⟨hL _ (by
      obtain ⟨_, _, _, a, e⟩ := cons hD' H
      simp only [inner, bitsL_length, a, List.headD_cons, e]; omega), rfl, bi D' H⟩) (bi D) (n := 2 * C.P.lam) (by unfold Params.M; omega) H0
  have ar : ∀ {c d e f g h w : Rat}, d ≤ e + w → f ≤ g + w → c ≤ d → e ≤ f → g ≤ h → c ≤ h + 2 * w := by
    clear h4 h5 bi len bo cons cm; grind
  refine ar h4 h5 (Es_mono fun H => ind_mono fun e => ?_) (Es_mono fun H => ind_mono fun e => ?_) (Es_mono fun H => ind_mono fun e => ?_)
  · simpa only [pubOf, keyedD, finD, comV] using (z1_inj (Query.mk.inj e).2).2.1
  all_goals
    obtain ⟨_, _, _, a, -⟩ := cons hD' H
    obtain ⟨_, _, _, b, -⟩ := cons hD H
    have e := (Query.mk.inj e).2
    simp only [inner, a, b, List.map_cons, List.headD_cons, bitsL_cons] at e ⊢
    exact (toBits_append_inj e).1

/-- The data at the leaves of the tree with root `r`. -/
def grown (r : C.Key) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) : C.LeafData :=
  ((C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)), C.streams iv (C.leaves uh iv (C.fullKeys iv r)), C.prg r iv (2 ^ 31 - 1) _)

/-- A fresh tree with the same `iv_pre` gives the same input of `H₂¹` with probability at most `ε`. -/
def Rare (C : Ctx) (ε : Rat) : Prop := ∀ L, Covers L (C.z1Len + C.z2Len + C.P.N 0 * C.P.ncom + C.P.tau * (2 * C.P.lam)) →
  ∀ (k : C.Key) pk i D, Shaped D → ∀ H0,
    avg (fun r => Es L (fun H => ind (z1Of H pk (pubOf k pk i (grown r) H) = z1Of H pk (pubOf k pk i D H))) H0) ≤ ε

theorem rare_one : Rare C 1 := fun _ _ _ _ _ _ _ _ => avg_le fun _ => Es_le fun _ => ind_le_one _

theorem hit_le [Enum α] (f : α → β) (y) {t : Rat} (ht : 0 < t) :
    avg (fun r => ind (f r = y)) ≤ t + t⁻¹ * avg fun r => avg fun r' => ind (f r = f r') := by
  have sq : avg (fun r => ind (f r = y)) * avg (fun r => ind (f r = y)) ≤ avg fun r => avg fun r' => ind (f r = f r') := by
    rw [← avg_mul_right]
    refine avg_mono fun r => ?_
    rw [← avg_mul_left]
    exact avg_mono fun r' => by rw [← ind_and]; exact ind_mono fun e => e.1.trans e.2.symm
  have p0 : 0 ≤ avg fun r => ind (f r = y) := avg_nonneg fun _ => ind_nonneg _
  generalize avg (fun r => ind (f r = y)) = p at *
  generalize (avg fun r => avg fun r' => ind (f r = f r')) = c at *
  have i := Rat.le_of_lt (Rat.inv_pos.2 ht)
  have c0 := Rat.mul_nonneg i (Rat.le_trans (Rat.mul_nonneg p0 p0) sq)
  by_cases h : p ≤ t
  · generalize t⁻¹ * c = u at *; grind
  · have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.1 h)) p0) sq) i
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel t (Rat.ne_of_gt ht), Rat.one_mul] at b
    generalize t⁻¹ * c = u at *; grind

theorem rare_leaf (hP : ParamsOK C.P) {t : Rat} (ht : 0 < t) : Rare C (t + leafClash C / t + 2 * (1 / 2 ^ (2 * C.P.lam))) := by
  intro L hL k pk i D hD H0
  have sh (r) : Shaped (grown (C := C) r) := fun iv uh => ⟨_, leaves_coms_eq ..⟩
  refine Rat.le_trans (avg_mono fun r => pub_meet_leaf hP hL k pk i hD (sh r) H0) ?_
  rw [avg_add, avg_const, ← Es_avg]
  refine Rat.add_le_add_right.2 ?_
  have first (r H) : ((grown r (ivV H i (lblV H pk)) (C.uhV H (ivV H i (lblV H pk)))).1.headD []).headD 0 =
      firstLeaf C (ivV H i (lblV H pk)) (C.uhV H (ivV H i (lblV H pk))) r := by
    obtain ⟨_, -, -, _, e⟩ := Leaf.coms_cons pk hP H (r, i)
    exact (congrArg (fun l => (List.headD l []).headD 0) (Leaf.coms_eq pk H k (r, i))).trans (by rw [e]; rfl)
  have em : C.P.em = true → ∀ iv uh r, firstLeaf C iv uh r = firstLeaf C iv 0 r := fun e iv uh r => by
    simp only [firstLeaf, leafCommit, e, ite_true]
  simp only [first]
  rw [Leaf.clash_eq, ← Leaf.leaf_avg pk (hL.mono (by unfold z1Len; omega)) hP.lam_ge i
    (fun iv uh => avg fun r => avg fun r' => ind (firstLeaf C iv uh r = firstLeaf C iv uh r')) (fun e iv uh => by simp only [em e iv uh]) H0,
    Rat.div_def, Rat.mul_comm, ← Es_mul_left]
  refine Rat.le_trans (Es_mono fun H => hit_le _ _ ht) ?_
  rw [Es_add, Es_const]; exact Rat.le_refl

theorem Es_coins {p : Prog (RO m) α} (h : p.AtMost (fun _ => true) 0) {L H0 c} {f : α → Fn m → Rat} (hf : ∀ a, Es L (f a) H0 ≤ c) :
    Es L (fun H => p.ev H (f · H)) H0 ≤ c := by
  induction p with
  | pure a => exact hf a
  | unif n k ih => exact Rat.le_trans (Std.le_of_eq (Es_avg ..)) (avg_le fun i => ih i (h i))
  | query q k ih => exact absurd (Prog.atMost_query.1 h).1 (by simp)

theorem fresh_meet {ε} (hε : Rare C ε) {L} (hL : Covers L (C.z1Len + C.z2Len + C.P.N 0 * C.P.ncom + C.P.tau * (2 * C.P.lam)))
    (k pk i) {D} (hD : Shaped D) (n : Nat) (H0) :
    Es L (fun H => (vec (C.freshPresig k pk) n).ev H fun ps => ind (∃ p ∈ ps.toList, p.pub.ch2 = (pubOf k pk i D H).ch2)) H0 ≤
      n * (ε / 2 ^ 128 + 2 * (1 / 2 ^ (3 * C.P.lam + 64))) := by
  refine Rat.le_trans (Es_mono fun H => Prog.ev_mono _ _ fun ps => ind_exists_le _ _) ?_
  rw [Es_congr fun H => (ev_vec_draws H _ n fun l => lsum l fun a : C.Presig => ind (a.pub.ch2 = (pubOf k pk i D H).ch2)).trans (draws_lsum ..)]
  simp only [Es_mul_left, ev_fresh, Es_avg]
  refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
  refine Rat.le_trans (avg_mono fun x => pub_meet (hL.mono (by omega)) k pk i x.2 D (grown x.1) H0) ?_
  rw [avg_add, avg_const, avg_prod]
  simp only [avg_mul_right, avg_mul_left, avg_ind_eq, card_bitVec, Rat.natCast_pow]
  refine Rat.add_le_add_right.2 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (hε L hL k pk i D hD H0) (by decide +kernel)) ?_)
  rw [Rat.div_def ε, Rat.mul_comm, Rat.div_def, Rat.one_mul]; exact Rat.le_refl

/-- The test for one session gains only the chance that `iv_pre` and the tree repeat, or that a hash collides. -/
theorem prp_le (hP : ParamsOK C.P) {ε} (hε : Rare C ε) {A : C.Key → PK C.P → QProg C.PreSig C.P.M d (Bits × Bits)}
    (h : ∀ k, Short (C := C) ⟨d, A k⟩) (qp w j J) {η : Rat} (hη : 0 ≤ η) :
    C.advQPRP (d := d + d) η ((QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (C.markedPresig J kp.1 kp.2)).bind fun x =>
      (test C w ⟨d, A kp.1⟩ qp j kp.1 kp.2 x).lift (S := C.O) C.prpRO) ≤ qp * (ε / 2 ^ 128 + 2 * (1 / 2 ^ (3 * C.P.lam + 64))) := by
  generalize hB : QProg.bind _ _ = B
  have r : C.qPrpReal B ≤ qp * (ε / 2 ^ 128 + 2 * (1 / 2 ^ (3 * C.P.lam + 64))) := by
    rw [qPrpReal, probQROM_bits]
    refine avg_le fun κ => ?_
    obtain ⟨L, -, hL, a, -⟩ := exists_list (B.lift (C.qPrpRealOracle κ)) (B.lift (C.qPrpRealOracle κ)) 
      (C.z1Len + C.z2Len + C.P.N 0 * C.P.ncom + C.P.tau * (2 * C.P.lam))
    rw [probQROM_eq a]; clear a; subst hB
    have e : ∀ q, (C.prpRO q).lift (S' := C.O) (C.qPrpRealOracle κ) = ask (S := C.O) q := fun _ => lift_ask ..
    simp only [E0, QProg.lift_bind, QProg.lift_ofProg, QProg.run, runK_ofProg_bind,
      back (S := C.O) (g := C.prpRO) (g' := C.qPrpRealOracle κ) e, test]
    refine Es_coins (p := C.keyGen) (fun _ _ _ => trivial) fun kp => ?_
    refine Rat.le_trans (Es_mono fun H => Prog.ev_mono _ _ fun x => Prog.ev_mono _ _ fun ps => testOn_le hP (h _) ..) ?_
    have m : ∀ (l : List (Nat × Nat)) iv, mapList (fun tj => (ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2))).lift (C.qPrpRealOracle κ)) l =
        .pure (l.map fun tj => C.E κ (ivAdd iv tj.1 tj.2)) := fun l iv => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [mapList, ih]; rfl
    have e' {α} (p : Prog C.O α) : (p.lift (S := C.O) C.prpRO).lift (S' := C.O) (C.qPrpRealOracle κ) = p := by
      rw [lift_lift (S := C.O), funext e]; exact lift_id p
    simp only [markedPresig, bind_eq, lift_bind, lift_bits, e', lift_mapList, m, Prog.ev_bind, Prog.ev_bits, ev_label, sev_hash,
      sev_uhash, Prog.ev_pure, Es_avg]
    refine avg_le fun i => avg_le fun r => Es_coins (atMost_vec0 (a := C.randomKeyOut) (fun _ _ _ => trivial) _) fun f => ?_
    simp only [presigFrom, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure, sev_hash, sev_hashComs, ev_pairs]
    exact fresh_meet hε hL kp.1 kp.2 i (D := fun iv uh =>
      let p := C.P.marked.getD J 0
      let blocks := (prgSet (C.P.mainTweak p) (4 * C.P.lam) ++ prgSet (C.P.sideTweak p) C.P.lhat).map fun tj => C.E κ (ivAdd iv tj.1 tj.2)
      C.leafData <| C.outAt iv uh r (C.P.marked.take (J + 1)) fun q =>
        if q = p then C.keyOut uh p (Ctx.join _ 0 blocks) (Ctx.join _ (nblk (4 * C.P.lam)) blocks) else f.getD q (0, 0, 0))
      (fun _ _ => ⟨_, rfl⟩) qp _
  have := Rat.mul_nonneg (show 0 ≤ 1 + η by grind) (show 0 ≤ C.qPrpIdeal B from probQROM_nonneg _)
  have := Rat.le_trans (probQROM_nonneg _) r
  simp only [advQPRP]; grind

/-! ## Forgers that hash short inputs in superposition, finish every presignature and give up -/

theorem hashes_short {P : S.Q → Bool} {k : QProg S m (2 + 2) α} (hk : k.AtMost P long 0) (q) : (hashes k q).AtMost P long 0 := by
  induction q with
  | zero => exact hk
  | succ q ih => simpa [hashes, QProg.AtMost, long] using ih

theorem under_free {P : S.Q → Bool} {Q : S'.Q → Bool} {P'} {p : QProg S m d α} (h : p.AtMost P P' 0) {g : Prog.Handler S S' σ}
    (hg : ∀ q s, P q = false → (g q s).AtMost Q 0) (s) : (p.simulate g (fun _ _ => none) s).AtMost Q P' 0 := by
  induction p generalizing s with
  | pure a => trivial
  | unif n k ih | measure b k ih => exact fun i => ih i (h i) s
  | gate U _ k ih => exact ih h s
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
    exact QProg.atMost_qquery.2 ⟨a, (ih (free h).2 s).mono (Nat.zero_le _)⟩
  | query q k ih =>
    exact Count.bind_on (n := 0) (n' := 0) (hg q s (unasked h).1) (all_of_forall (P := fun _ => True) (fun _ => trivial) _)
      fun r _ => ih _ ((unasked h).2 _) _

theorem lift_free {P : S.Q → Bool} {Q : S'.Q → Bool} {P'} {p : QProg S m d α} (h : p.AtMost P P' 0) {g : (q : S.Q) → Prog S' (S.R q)}
    (hg : ∀ q, P q = false → (g q).AtMost Q 0) : (p.lift g).AtMost Q P' 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih | measure b k ih => exact fun i => ih i (h i)
  | gate U _ k ih => exact ih h
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
    exact QProg.atMost_qquery.2 ⟨a, (ih (free h).2).mono (Nat.zero_le _)⟩
  | query q k ih =>
    exact Count.bind_on (n := 0) (n' := 0) (hg q (unasked h).1) (all_of_forall (P := fun _ => True) (fun _ => trivial) _)
      fun r _ => ih _ ((unasked h).2 _)

/-- No long query and no ordinary signature. -/
def Unsigned (A : C.QPreForger) : Prop := ∀ pk, (A.run pk).AtMost (fun q => hits long q || PreQ.isSign q) long 0

theorem asked {P : S.Q → Bool} {q} (h : P q = false) : (ask q).AtMost P 0 := by simpa [h] using atMost_ask (p := P) q

theorem eager_unsigned (q qp) : Unsigned (eager C q 0 qp) := fun _ => hashes_short (finishes_free rfl (fun _ _ => rfl) (k := signs C 0) trivial _ _) _
theorem eager_short (q qp) : Short (eager C q 0 qp) := fun _ => hashes_short (finishes_free rfl (fun _ _ => rfl) (k := signs C 0) trivial _ _) _

theorem Unsigned.randomised {A : C.QPreForger} (h : Unsigned A) : Unsigned (randomised C A) := fun pk =>
  lift_free (h pk) fun q e => by cases q <;> first | exact asked e | simp [PreQ.isSign] at e

theorem Unsigned.remembered {A : C.QPreForger} (h : Unsigned A) : Unsigned (remembered C A) := fun pk =>
  (under_free (h pk) (fun q s e => by cases q <;> first | exact (asked e).map _ | simp [PreQ.isSign] at e) _).map _

theorem Unsigned.short {A : C.QPreForger} (h : Unsigned A) (strong k) : Short (withSigner C strong A k) := fun pk =>
  (under_free (h pk) (fun q s e => by
    cases q <;> first | exact (asked (Bool.or_eq_false_iff.1 e).1).map _ | simp [PreQ.isSign] at e) _).map _

theorem hashes_under (k : QProg S m (2 + 2) α) (g : Prog.Handler S S' σ) (s q) :
    (hashes k q).simulate g (fun _ _ => none) s = hashes (k.simulate g (fun _ _ => none) s) q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [hashes, QProg.simulate, ih, Option.getD_none]

theorem hashes_bind (k : QProg S m (2 + 2) α) (f : α → QProg S m (2 + 2) β) (q) : (hashes k q).bind f = hashes (k.bind f) q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [hashes, QProg.bind, ih]

theorem hashes_most {P : S.Q → Bool} {P'} {a : α} {q n} (h : q ≤ n ∨ ∀ x, P' x = false) :
    (hashes (.pure a : QProg S m _ α) q).AtMost P P' n := by
  induction q generalizing n with
  | zero => trivial
  | succ q ih =>
    simp only [hashes, QProg.AtMost]
    split
    · next t =>
      obtain ⟨w, -, t⟩ := List.any_eq_true.1 t
      have := h.resolve_right fun n => by simp [n] at t
      exact ⟨by omega, ih (.inl (by omega))⟩
    · exact ih (h.imp (by omega) id)

theorem hashes_mostly {P} {k : QProg S m (2 + 2) α} (h : Mostly P k) (q) : Mostly P (hashes k q) := by
  induction q with
  | zero => exact h
  | succ q ih => exact ih

theorem rejected (g : C.grindOk (-1) = false) (pk msg) :
    All (· = false) (C.verifyBits' pk msg { Signature.read C.P [] with ch3 := -1 }.toBits) := by
  simp only [verifyBits', Signature.parse_toBits, Ctx.verify', bind_eq, pure_eq, g, Bool.not_false, ite_true]
  exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _)) _)

/-- The forger against the protocol makes `h` hash queries and calls no signer. -/
def outsider (G : Group) (h : Nat) : Static.QuantumForger G :=
  ⟨2 + 2, fun _ _ => hashes (.pure ([], [{ Signature.read G.C.P [] with ch3 := -1 }.toBits])) h⟩

section
variable {G : Group} (E : Static.Setup G) (g : G.C.grindOk (-1) = false) (h : Nat)

theorem outsider_reduces (pk) : (Static.quantumReduction E (outsider G h)).run pk =
    (QProg.ofProg (G.deal 0)).bind fun _ => (eager G.C h 0 0).run pk := by
  simp only [Static.quantumReduction, outsider, QProg.against, hashes_under, hashes_bind]; rfl

theorem outsider_bounded (a b c e f) : Static.QuantumBounded (outsider G h) ⟨fun _ => h, a, b, c, e, f⟩ := fun _ _ =>
  ⟨fun _ => hashes_most (.inl (Nat.le_refl _)), hashes_most (.inr fun _ => rfl), hashes_most (.inr fun _ => rfl),
    hashes_most (.inr fun _ => rfl), hashes_most (.inr fun _ => rfl), hashes_most (.inr fun _ => rfl)⟩

theorem outsider_unitary (pk l) : ((outsider G h).run pk l).Unitary := by
  simp only [outsider]
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨Tight.Total.reflect_eq, ih⟩

theorem outsider_short : Short (Static.quantumReduction E (outsider G h)) := fun pk => by
  rw [outsider_reduces]
  exact Count.bind_on (n := 0) (n' := 0) (Thr.Count.deal0 G 0) (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => eager_short h 0 pk

include g
theorem outsider_gives_up : GivesUp (Static.quantumReduction E (outsider G h)) := fun pk => by
  rw [outsider_reduces]
  exact after fun _ => of_always ((eager_idle g h 0 0).1 pk)

theorem outsider_prf (F strong) : Static.qAdvPrf probQROM F (Static.quantumExperiment E strong (outsider G h)) ≤ 1 / 32 := by
  have : Mostly (· = false) (Static.quantumExperiment E strong (outsider G h)) := by
    have v := rejected g
    simp only [Static.quantumExperiment, Static.quantumPlay, outsider, QProg.against, hashes_under, hashes_bind, QProg.bind_assoc]
    generalize Signature.toBits _ = σ at v ⊢
    refine after fun _ => after fun _ => after fun _ => hashes_mostly ?_ h
    simp only [QProg.simulate, QProg.pure_bind, mapList, bind_eq, pure_eq, pure_bind']
    exact of_always (Lift.always_ofProg (All.bind (P := (· = [false]))
      (all_lift (S := G.C.O) (All.bind (v _ _) fun a e => by rw [e]; rfl) _) fun a e => by simp [e]))
  have r : probQROM (Static.qWithPrf F (Static.quantumExperiment E strong (outsider G h))) = 0 := never (fst this _ _ _)
  have := probQROM_nonneg (Static.qWithRandom (Static.quantumExperiment E strong (outsider G h)))
  simp only [Static.qAdvPrf, r]; grind
end

/-! ## The figures -/

theorem below {x a : Rat} (e : x = 0) (h : 0 ≤ a) : x ≤ a := e ▸ h

theorem plus {x a b : Rat} (e : x ≤ a) (h : 0 ≤ b) : x ≤ b + a := by grind

theorem generic_of (hP : ParamsOK C.P) {A : C.QPreForger} (g : GivesUp A) (h : Short A) (hU : ∀ pk, (A.run pk).Unitary) (strong q qp) :
    (C.advQTree 0 (Tight.clashAdv C qp) ≤ 1 / 2 ^ 45 → Tight.Generic C strong A q qp) ∧
    (C.advQTree 0 (Tight.clashAdv C qp) ≤ C.qidealTreeZero q (2 ^ 86) → Tight.GenericIdeal C strong A q qp) :=
  have z (p : Rat) : 0 ≤ (64 * p ^ 2 + 8 * 2 ^ 86) / 2 ^ C.P.lam :=
    step_div_nn (Rat.add_nonneg (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) (by decide +kernel)) (step_two_pow_pos _)
  ⟨fun c => ⟨below (no_advantage hP g qp).1 (z _), hides hP g h hU strong qp 64 (plus c (z q))⟩,
    fun c => ⟨below (no_advantage hP g qp).1 (generic_nonneg ..), hides hP g h hU strong qp 64 c⟩⟩

theorem eager_gives_up (g : C.grindOk (-1) = false) (q qp) : GivesUp (eager C q 0 qp) := fun pk => of_always ((eager_idle g q 0 qp).1 pk)

theorem sign_met (hP : ParamsOK C.P) (g : C.grindOk (-1) = false) (strong q N) {a : Rat} (c : C.advQTree 0 (Tight.clashAdv C N) ≤ a) :
    Tight.TreeHidesSigning C strong (remembered C (randomised C (eager C q 0 N))) N 64 a ∧
      Tight.TreeHidesSigning C strong (remembered C (eager C q 0 N)) N 64 a :=
  have U := (eager_idle g q 0 N).2
  have rem {A : C.QPreForger} (h : ∀ pk, (A.run pk).Unitary) pk : ((remembered C A).run pk).Unitary :=
    Tight.Total.bind (Tight.Total.simulate (h pk) ..) fun _ => trivial
  ⟨hides_signing hP strong ((eager_unsigned q N).randomised.remembered.short strong) (rem fun pk => Tight.Total.lift (U pk) _) N 64 c,
    hides_signing hP strong ((eager_unsigned q N).remembered.short strong) (rem U) N 64 c⟩

/-- The three values that `QPreNumbers` and `Static.QNumbers` assume. -/
def Single (C : Ctx) (strong : Bool) (A : C.QPreForger) (qp : Nat) (p p' : Rat) : Prop :=
  keyTerms C strong A qp ≤ Sign.generic C qp p' ∧
  (∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (treeAdv C strong A qp) l) J) ≤ Sign.generic C qp p) ∧
  ∀ w j J, C.advQPRP (1 / 2 ^ 14) (Quantum.prpAdv C A qp w j J) ≤ Sign.generic C qp p

theorem single_met (hP : ParamsOK C.P) {A : C.QPreForger} (g : GivesUp A) (h : Short A) (strong) (qp : Nat) (p p' : Rat)
    (e : qp * (1 / 2 ^ 128 + 2 * (1 / 2 ^ (3 * C.P.lam + 64))) ≤ Sign.generic C qp p) : Single C strong A qp p p' :=
  have n := no_advantage (strong := strong) hP g qp
  ⟨below n.1 (generic_nonneg ..), fun l J => below (n.2.2 l J) (generic_nonneg ..), fun w j J =>
    Rat.le_trans (prp_le hP rare_one (A := fun _ => A.run) (fun _ => h) qp w j J (by decide +kernel)) e⟩

section
variable (s : ParamSet) (strong : Bool)

/-- A parameter set with its tables. -/
abbrev ctx : Ctx := faest s (ParamSet.regenTables s) false

theorem fails : (ctx s).grindOk (-1) = false := grind_fails s

/-- `Tight.Numbers` and `Tight.NumbersIdeal` at `2^64` presignatures, each given its value for a clash under AES. -/
theorem tight_numbers_apply (q) (hq : (s.params.lam, q) ∈ [(128, 2 ^ 50), (192, 2 ^ 81), (256, 2 ^ 112)]) :
    let C := ctx s
    let A := eager C q 0 (2 ^ 64)
    let clash := C.advQTree 0 (Tight.clashAdv C (2 ^ 64))
    (clash ≤ 1 / 2 ^ 45 → Tight.Generic C strong A q (2 ^ 64) ∧ probQROM (C.qPreGame strong A) ≤ 1 / 2) ∧
    (clash ≤ C.qidealTreeZero q (2 ^ 86) → Tight.GenericIdeal C strong A q (2 ^ 64) ∧ probQROM (C.qPreGame strong A) ≤ 1 / 2) := by
  have hW := regenTablesInjectiveIrreducible s false
  have hT := regenTables_ok s false
  have U := (eager_idle (fails s) q 0 (2 ^ 64)).2
  have g := generic_of s.paramsOK (eager_gives_up (fails s) q _) (eager_short q (2 ^ 64)) U strong q (2 ^ 64)
  have b := (eager_bounded (C := ctx s) q 0 (2 ^ 64)).1
  exact ⟨fun c => ⟨g.1 c, Tight.numbers s _ false strong hT hW.1 _ q _ b (Nat.le_refl _) hW.2 U hq (g.1 c)⟩,
    fun c => ⟨g.2 c, Tight.numbersIdeal s _ false strong hT hW.1 _ q _ b (Nat.le_refl _) hW.2 U hq (g.2 c)⟩⟩

/-- With ordinary signatures alone no test asks for a tree. -/
theorem sign_met' {q qs qp} (h : qs = 0 ∨ qp = 0) (hn : qp + qs ≤ 2 ^ 64) {a : Rat} (c : (ctx s).advQTree 0 (Tight.clashAdv _ qp) ≤ a) :
    Tight.TreeHidesSigning (ctx s) strong (remembered _ (randomised _ (eager _ q qs qp))) qp 64 a ∧
      Tight.TreeHidesSigning (ctx s) strong (remembered _ (eager _ q qs qp)) qp 64 a := by
  rcases h with rfl | rfl
  · exact sign_met s.paramsOK (fails s) strong q qp c
  · have r := Tight.signResources s _ false strong (regenTables_ok s false) (regenTablesInjectiveIrreducible s false).1 _ q qs 0
      (eager_bounded q qs 0).1 hn
    have z : 0 ≤ a := Rat.le_trans (by simp only [advQTree]; grind) c
    exact ⟨⟨c, fun f l _ B hB => below (tree_zero (r _ (.head _) f l B hB).1 Rat.le_refl) z⟩,
      c, fun f l _ B hB => below (tree_zero (r _ (.tail _ (.head _)) f l B hB).1 Rat.le_refl) z⟩

/-- The hypotheses `tree` and `TreeHidesSigning` of `Tight.SignNumbers` or `Tight.SignNumbersIdeal`, and the conclusions. -/
def Signs (tree : (ctx s).QPreForger → Nat → Bool → Nat → Nat → Prop) (a : Rat) (q qs qp N : Nat) : Prop :=
  let C := ctx s
  let A := eager C q qs qp
  let R := remembered C (randomised C A)
  let R' := remembered C A
  tree (withoutSign C qp R) (qp + qs) false N q ∧ Tight.TreeHidesSigning C strong R qp 64 a ∧
  tree (withoutSign C qp (watched C R')) (qp + qs) true N q ∧ Tight.TreeHidesSigning C strong R' qp 64 a ∧
  ((s.params.lam, N, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 112)] →
    probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
  ((s.params.lam, N, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 25), (192, 2 ^ 64, 2 ^ 53), (256, 2 ^ 64, 2 ^ 74)] →
    probQROM (C.qPreGame strong A) ≤ 1 / 2)

section
variable {q qs qp N m : Nat} (h : qs = 0 ∨ qp = 0) (hn : qp + qs ≤ N) (hN : N ≤ 2 ^ 64) (hs : qs ≤ 2 ^ m)
  (hl : leafClash (ctx s) ≤ 2 ^ 5 / 2 ^ s.params.lam)
include h hn hN hs hl

/-- `Tight.SignNumbers` with presignatures alone or ordinary signatures alone, given the values for `ε_leaf` and for a clash. -/
theorem tight_sign_apply (hm : (s.params.lam, m) ∈ [(128, 28), (192, 56), (256, 64)])
    (c : (ctx s).advQTree 0 (Tight.clashAdv _ qp) ≤ 1 / 2 ^ 45) :
    Signs s strong (GenericTree _ strong) (Sign.generic (ctx s) N (q + 2 ^ 22 * 2 ^ m) + 1 / 2 ^ 45) q qs qp N := by
  have hW := regenTablesInjectiveIrreducible s false
  have g := met (C := ctx s) s.paramsOK (fails s) hl strong q qs qp N q
  have u := Tight.signNumbers s _ false strong (regenTables_ok s false) hW.1 _ q qs qp (eager_bounded q _ _).1 (Nat.le_trans hn hN) hW.2
    (eager_idle (fails s) _ _ _).2 N m hn hs hm
  have t := sign_met' s strong (q := q) h (Nat.le_trans hn hN) (plus c (generic_nonneg (C := ctx s) N (q + 2 ^ 22 * 2 ^ m)))
  exact ⟨g.1, t.1, g.2.2.1, t.2, fun hq => u.1 hq (eager_bounded _ _ _).2.1 g.1 t.1, fun hq => u.2 hq g.2.2.1 t.2⟩

/-- The same for `Tight.SignNumbersIdeal`. -/
theorem tight_sign_ideal_apply (hm : (s.params.lam, m) ∈ [(128, 27), (192, 56), (256, 64)])
    (c : (ctx s).advQTree 0 (Tight.clashAdv _ qp) ≤ (ctx s).qidealTreeZero (q + 2 ^ 22 * 2 ^ m) (2 ^ 22 * N)) :
    Signs s strong (GenericTreeIdeal _ strong) ((ctx s).qidealTreeZero (q + 2 ^ 22 * 2 ^ m) (2 ^ 22 * N)) q qs qp N := by
  have hW := regenTablesInjectiveIrreducible s false
  have g := met (C := ctx s) s.paramsOK (fails s) hl strong q qs qp N q
  have u := Tight.signNumbersIdeal s _ false strong (regenTables_ok s false) hW.1 _ q qs qp (eager_bounded q _ _).1 (Nat.le_trans hn hN) hW.2
    (eager_idle (fails s) _ _ _).2 N m hn hs hm
  have w := (Tight.idealWeaker s (ParamSet.regenTables s) false).2.1
  have a := w _ _ _ _ _ _ g.1
  have b := w _ _ _ _ _ _ g.2.2.1
  have t := sign_met' s strong (q := q) h (Nat.le_trans hn hN) c
  exact ⟨a, t.1, b, t.2, fun hq => u.1 hq (eager_bounded _ _ _).2.1 a t.1, fun hq => u.2 hq b t.2⟩
end

/-- Without presignatures nothing clashes. -/
theorem clash_zero : (ctx s).advQTree 0 (Tight.clashAdv _ 0) ≤ 0 :=
  (hides_zero s _ false false (regenTables_ok s false) (regenTablesInjectiveIrreducible s false).1 (A := guess _) (q := 0)
    (fun _ => ⟨fun _ => trivial, trivial, trivial⟩) 0).2.1

/-- `QSignNumbersIdeal` at `N` ordinary signatures, given the value of `ε_leaf`. -/
theorem sign_ideal_apply (q N) (hN : N ≤ 2 ^ 64) (hl : leafClash (ctx s) ≤ 2 ^ 5 / 2 ^ s.params.lam) :
    let C := ctx s
    let A := eager C q N 0
    GenericTreeIdeal C strong (withoutSign C 0 (remembered C (randomised C A))) N false N q ∧
    GenericTreeIdeal C strong (withoutSign C 0 (watched C (remembered C A))) N true N q ∧
    ((C.P.lam, N, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 113)] →
      probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
    ((C.P.lam, N, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 26), (192, 2 ^ 64, 2 ^ 54), (256, 2 ^ 64, 2 ^ 75)] →
      probQROM (C.qPreGame strong A) ≤ 1 / 2) := by
  have g := met (C := ctx s) s.paramsOK (fails s) hl strong q N 0 N q
  rw [Nat.zero_add] at g
  have u := qSignNumbersIdeal s _ false strong (regenTables_ok s false) (regenTablesInjectiveIrreducible s false).1 _ q N 0
    (eager_bounded q _ _).1 (by omega) rfl N (Nat.le_refl _)
  have w := (Tight.idealWeaker s (ParamSet.regenTables s) false).2.1
  have a := w _ _ _ _ _ _ g.1
  have b := w _ _ _ _ _ _ g.2.2.1
  exact ⟨a, b, fun hq => u.1 hq (eager_bounded _ _ _).2.1 a, fun hq => u.2 hq b⟩

theorem repeat_le {qp q : Nat} (hq : (qp, q) ∈ [(2 ^ 20, 2 ^ (s.params.lam / 2 - 20)), (2 ^ 32, 2 ^ (s.params.lam / 2 - 26))]) :
    (qp : Rat) * (1 / 2 ^ 128 + 2 * (1 / 2 ^ (3 * s.params.lam + 64))) ≤ (64 * (q : Rat) ^ 2 + 8 * (2 ^ 22 * qp)) / 2 ^ s.params.lam := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s <;> decide +kernel

/-- `QPreNumbers`, with no hypothesis left. -/
theorem pre_numbers_apply {qp q} (hq : (qp, q) ∈ [(2 ^ 20, 2 ^ (s.params.lam / 2 - 20)), (2 ^ 32, 2 ^ (s.params.lam / 2 - 26))]) :
    Single (ctx s) strong (eager _ q 0 qp) qp q (32 * q) ∧ probQROM ((ctx s).qPreGame strong (eager _ q 0 qp)) ≤ 1 / 2 := by
  have hW := regenTablesInjectiveIrreducible s false
  have m := single_met (C := ctx s) s.paramsOK (eager_gives_up (fails s) q qp) (eager_short q qp) strong qp q (32 * q) (repeat_le s hq)
  exact ⟨m, qPreNumbers s _ false strong (regenTables_ok s false) hW.1 _ q qp (eager_bounded q 0 _).1
    (by clear m; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq; omega) hq m.1 m.2.1 m.2.2⟩

/-- The second part of `QSignNumbersPRP` at `2^e` presignatures and no ordinary signature, given the value of `ε_leaf`. -/
theorem sign_prp_apply (e q) (hq : (s.params.lam, e, q) ∈ [(128, 20, 2 ^ 28), (128, 32, 2 ^ 24), (192, 20, 2 ^ 49), (192, 32, 2 ^ 45),
      (192, 64, 2 ^ 27), (256, 20, 2 ^ 70), (256, 32, 2 ^ 66), (256, 64, 2 ^ 55)])
    (hl : leafClash (ctx s) ≤ 2 ^ 5 / 2 ^ s.params.lam) :
    let C := ctx s
    let R := remembered C (eager C q 0 (2 ^ e))
    GenericPRP C strong (withoutSign C (2 ^ e) (watched C R)) (2 ^ e + 0) true (2 ^ e) q ∧
    (∀ w j J, C.advQPRP (1 / 2 ^ 14) (Sign.prpAdv C strong R (2 ^ e) w j J) ≤ Sign.generic C (2 ^ e) q) ∧
    probQROM (C.qPreGame strong (eager C q 0 (2 ^ e))) ≤ 1 / 2 := by
  have hW := regenTablesInjectiveIrreducible s false
  have m := met (C := ctx s) s.paramsOK (fails s) hl strong q 0 (2 ^ e) (2 ^ e) q
  have he : e ≤ 64 := by clear m; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq; omega
  have u := (qSignNumbersPRP s _ false strong (regenTables_ok s false) hW.1 _ q 0 (2 ^ e) (eager_bounded q _ _).1
    (Nat.pow_le_pow_right (by decide) he) e (Nat.le_refl _)).2 hq m.2.2.2
  suffices p : ∀ w j J, (ctx s).advQPRP (1 / 2 ^ 14) (Sign.prpAdv _ strong (remembered _ (eager (ctx s) q 0 (2 ^ e))) (2 ^ e) w j J) ≤
      Sign.generic (ctx s) (2 ^ e) q from ⟨m.2.2.2, p, u fun w j _ J => p w j J⟩
  intro w j J
  clear u
  have t : (0 : Rat) < 1 / 2 ^ (s.params.lam / 2) := inv_pow_pos _
  refine Rat.le_trans (prp_le (C := ctx s) s.paramsOK (rare_leaf s.paramsOK t)
    (A := fun k => (withSigner _ strong (remembered _ (eager (ctx s) q 0 (2 ^ e))) k).run)
    ((eager_unsigned q _).remembered.short strong) _ w j J (by decide +kernel)) ?_
  clear m hW
  have mono : ∀ {n a b c x y z : Rat}, 0 ≤ n → 0 < a → x ≤ y → n * ((a + y / a + b) / 2 ^ 128 + c) ≤ z →
      n * ((a + x / a + b) / 2 ^ 128 + c) ≤ z := fun hn ha h k => Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.2 ha))
    simp only [Rat.div_def]; clear k hq hl; grind) hn) k
  refine mono Rat.natCast_nonneg t hl ?_
  show _ * ((_ + _ + 2 * (1 / 2 ^ (2 * s.params.lam))) / _ + 2 * (1 / 2 ^ (3 * s.params.lam + 64))) ≤ _ / 2 ^ s.params.lam
  generalize s.params.lam = l at hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide +kernel

/-- Two of three, with party 0 corrupt. -/
abbrev trio (r : Bool) : Group := ⟨ctx s, 3, 2, 1, r⟩
def setup (r : Bool) : Static.Setup (trio s r) := ⟨[(0 : Fin 3)], fun _ => [], fun _ => [], fun _ => .sketch _⟩

theorem three_lt : 3 < 2 ^ s.params.lam := by cases s <;> decide

/-- `Tight.ThresholdNumbers` and `Tight.ThresholdNumbersIdeal`, each given its value for a clash under AES. -/
theorem threshold_numbers_apply (r F h n)
    (hq : (s.params.lam, h, n) ∈ [(128, 2 ^ 50, 2 ^ 50), (192, 2 ^ 81, 2 ^ 64), (256, 2 ^ 112, 2 ^ 64)]) :
    let C := ctx s
    let A := outsider (trio s r) h
    let B := Static.quantumReduction (setup s r) A
    let clash := C.advQTree 0 (Tight.clashAdv C n)
    Static.qAdvPrf probQROM F (Static.quantumExperiment (setup s r) strong A) ≤ 1 / 32 ∧
    (clash ≤ 1 / 2 ^ 45 → Tight.Generic C strong B h n ∧ probQROM (Static.quantumGame (setup s r) F strong A) ≤ 1 / 2) ∧
    (clash ≤ C.qidealTreeZero h (2 ^ 86) → Tight.GenericIdeal C strong B h n ∧ probQROM (Static.quantumGame (setup s r) F strong A) ≤ 1 / 2) := by
  have hW := regenTablesInjectiveIrreducible s false
  have hT := regenTables_ok s false
  have U := outsider_unitary (G := trio s r) h
  have g := generic_of (C := ctx s) (A := Static.quantumReduction (setup s r) (outsider (trio s r) h)) s.paramsOK
    (outsider_gives_up (setup s r) (fails s) h) (outsider_short (setup s r) h) (Tight.Total.static (setup s r) U) strong h n
  have p := outsider_prf (setup s r) (fails s) h F strong
  have k (sid) : ((setup s r).code sid).Safe := (Static.codesAreSafe s _ false 3 2 1 r).2
  have t := Tight.thresholdNumbers s _ false 3 2 1 r (three_lt s) (setup s r) (Nat.lt_succ_self 1) k _ _
    (outsider_bounded h 0 n n n n) F strong h n hT hW.1 hW.2 U rfl hq p
  have t' := Tight.thresholdNumbersIdeal s _ false 3 2 1 r (three_lt s) (setup s r) (Nat.lt_succ_self 1) k _ _
    (outsider_bounded h 0 n n n n) F strong h n hT hW.1 hW.2 U rfl hq p
  dsimp only
  exact ⟨p, fun c => ⟨g.1 c, t (g.1 c)⟩, fun c => ⟨g.2 c, t' (g.2 c)⟩⟩

/-- `Static.QNumbers`, with no hypothesis left. -/
theorem static_numbers_apply (r F) {qp p : Nat}
    (hq : (qp, p) ∈ [(2 ^ 20, 2 ^ (s.params.lam / 2 - 20)), (2 ^ 32, 2 ^ (s.params.lam / 2 - 26))]) :
    let h : Nat := 2 ^ (s.params.lam / 2 - 17)
    let A := outsider (trio s r) h
    Single (ctx s) strong (Static.quantumReduction (setup s r) A) qp p (32 * h) ∧
      probQROM (Static.quantumGame (setup s r) F strong A) ≤ 1 / 2 := by
  have hW := regenTablesInjectiveIrreducible s false
  have m := single_met (C := ctx s) (A := Static.quantumReduction (setup s r) (outsider (trio s r) (2 ^ (s.params.lam / 2 - 17))))
    s.paramsOK (outsider_gives_up (setup s r) (fails s) _) (outsider_short (setup s r) _) strong qp p (32 * (2 ^ (s.params.lam / 2 - 17) : Nat)) (repeat_le s hq)
  exact ⟨m, Static.qNumbers s _ false 3 2 1 r (three_lt s) (setup s r) (Nat.lt_succ_self 1)
    (fun _ => (Static.codesAreSafe s _ false 3 2 1 r).2) _ _ (outsider_bounded _ 0 _ qp _ _) F strong qp p (regenTables_ok s false)
    hW.1 rfl hq (outsider_prf (setup s r) (fails s) _ F strong) m.1 m.2.1 m.2.2⟩
end

end Faest.Witnesses.Presignatures
