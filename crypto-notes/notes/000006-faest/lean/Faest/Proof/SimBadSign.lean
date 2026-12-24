import Faest.Proof.SimBadStep
/-! A simulated signing query raises the potential by at most `eps .sg`. -/
namespace Faest
open Prog
namespace SimBad
variable {C : Ctx}

def q3of (ch2 : C.Ch2) (t : Ctx.Transcript C) (a3 : List C.Ans) : Cache C.P.M :=
  a3.zipIdx.map fun (a, ctr) => ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)

/-- What a fresh signing query does to the state, whatever signature it returns. -/
structure Fin (mu : C.Mu) (a1 a2 : C.Ans) (a3 : List C.Ans) (t : Ctx.Transcript C) (st st' : Ctx.St C) : Prop where
  prog : st'.prog = (⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩, a1) ::
    (⟨.H22, C.z2 (a1.setWidth _) t.ut t.vt t.d⟩, a2) :: q3of (a2.setWidth _) t a3 ++ st.prog
  recs : ∃ rho σ, st'.recs = ⟨mu, rho, σ, masksOf t, a1.setWidth _, a2.setWidth _⟩ :: st.recs
  log : st'.log = st.log
  bad : st'.bad = (st.bad || (st.defined.contains ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
    || st.defined.contains ⟨.H22, C.z2 (a1.setWidth _) t.ut t.vt t.d⟩
    || st.defined.any (fun q => q.tag = .H23 && (toBits (a2.setWidth (3 * C.P.lam + 64))).isPrefixOf q.inp)
    || st.recs.any (fun r => (masksOf t).clash C r.masks)))

def finF (rho : C.Key) (mu : C.Mu) (a1 a2 : C.Ans) (a3 : List C.Ans) (x : Ctx.Transcript C × Ctx.St C) :
    Option (Signature C.P) × Ctx.St C :=
  let t := x.1
  let st := x.2
  let ch3 : C.Key := (a3.getLastD 0).setWidth _
  let σ : Option (Signature C.P) := if C.admissible ch3 then some
      { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
        nodes := Vector.ofFn fun i => t.nodes.getD i 0
        ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) } else none
  (σ, { st with
    prog := (⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩, a1) ::
      (⟨.H22, C.z2 (a1.setWidth _) t.ut t.vt t.d⟩, a2) :: q3of (a2.setWidth _) t a3 ++ st.prog
    recs := ⟨mu, rho, σ, masksOf t, a1.setWidth _, a2.setWidth _⟩ :: st.recs
    bad := st.bad || (st.defined.contains ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
      || st.defined.contains ⟨.H22, C.z2 (a1.setWidth _) t.ut t.vt t.d⟩
      || st.defined.any (fun q => q.tag = .H23 && (toBits (a2.setWidth (3 * C.P.lam + 64))).isPrefixOf q.inp)
      || st.recs.any (fun r => (masksOf t).clash C r.masks)) })

abbrev body (C : Ctx) (pk : PK C.P) := fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (C.simBody pk mu δ ch1 ch2)

theorem simSign_eq (pk msg rho) (st : Ctx.St C) : ∃ (δ : List C.Ans → C.Chal)
    (F : C.Mu → C.Ans → C.Ans → List C.Ans → Ctx.Transcript C × Ctx.St C → Option (Signature C.P) × Ctx.St C),
    (∀ mu a1 a2 a3 r, Fin mu a1 a2 a3 r.1 r.2 (F mu a1 a2 a3 r).2) ∧
    C.simSign (ask (S := C.O)) pk (body C pk) msg rho st =
      (C.run (ask (S := C.O)) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st).bind fun r =>
        match r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho with
        | some x => .pure (x.sig, { r.2 with signed := msg :: r.2.signed })
        | none => (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 =>
          (C.sampleUntil (2 ^ 32)).bind fun a3 =>
            (body C pk r.1 (δ a3) (a1.setWidth _) (a2.setWidth _) { r.2 with signed := msg :: r.2.signed }).bind
              fun x => .pure (F r.1 a1 a2 a3 x) := by
  refine ⟨fun a3 => if C.admissible ((a3.getLastD 0).setWidth _) then
    ((a3.getLastD 0).setWidth C.P.lam).setWidth _ else 0, finF rho,
    fun mu a1 a2 a3 r => ⟨rfl, ⟨_, _, rfl⟩, rfl, rfl⟩, ?_⟩
  unfold Ctx.simSign
  generalize 2 ^ 32 = n
  simp only [bind_eq, pure_eq]
  congr 1

theorem all_sampleUntil (n : Nat) (c : Cache C.P.M) :
    All (fun r => r.2 = c) (run (C.sampleUntil (S := C.O) n) c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro i
    change All _ (run (ite _ _ _) c)
    split
    · rfl
    · exact all_run_bind.2 (ih.mono fun r hr => hr)

theorem all_bits {n : Nat} {c : Cache C.P.M} {P : BitVec n × Cache C.P.M → Prop} (h : ∀ a, P (a, c)) :
    All P (run (bits (S := C.O) n) c) := fun _ => h _

theorem mem_q3 {ch2 : C.Ch2} {t a3 e} (h : e ∈ q3of ch2 t a3) : e.1.tag = .H23 ∧ ofBits _ e.1.inp = ch2 := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, Ctx.ofBits_z3 _ _ _⟩

theorem Fin.ok {mu a1 a2 a3 t} {st st' : Ctx.St C} (h : Fin mu a1 a2 a3 t st st') (ok : ProgOK st) :
    ProgOK st' := by
  obtain ⟨hp, ⟨rho, σ, hr⟩, -, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [hp, List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · rfl
    · rfl
    · simp [loud, (mem_q3 he).1]
    · exact ok.loud e he
  · have : (q3of (a2.setWidth _) t a3).countP (fun e => e.1.tag = .H21) = 0 :=
      List.countP_eq_zero.2 fun e he => by simp [(mem_q3 he).1]
    have := ok.p1
    simp only [hp, hr, count, List.cons_append, List.countP_cons, List.countP_append, List.length_cons] at *
    simp; omega
  all_goals
    intro e he ht
    simp only [hp, List.cons_append, List.mem_cons, List.mem_append] at he
    rw [hr]
    rcases he with rfl | rfl | he | he
  · cases ht
  · exact ⟨_, List.mem_cons_self, Ctx.ofBits_z2 _ _ _ _⟩
  · rw [(mem_q3 he).1] at ht; cases ht
  · obtain ⟨r, h1, h2⟩ := ok.p2 e he ht; exact ⟨r, List.mem_cons_of_mem _ h1, h2⟩
  · cases ht
  · cases ht
  · exact ⟨_, List.mem_cons_self, (mem_q3 he).2⟩
  · obtain ⟨r, h1, h2⟩ := ok.p3 e he ht; exact ⟨r, List.mem_cons_of_mem _ h1, h2⟩

theorem quiet_h20 (inp n) : Quiet (C.hash .H20 inp n) := zero_hash rfl _

theorem same_signed (st : Ctx.St C) (l) : StSame st { st with signed := l } := ⟨rfl, rfl, rfl, rfl⟩

theorem sign_inv {N n} {st : Ctx.St C} {c} (pk msg rho) (h : Inv N st c n) (hn : 1 ≤ n .sg) :
    All (fun r => Inv N r.1.2 r.2 (decBudget (S := C.AdvSig) (cls C) (.sign msg rho) n))
      (run (C.simSign (ask (S := C.O)) pk (body C pk) msg rho st) c) := by
  obtain ⟨δ, F, hF, he⟩ := simSign_eq pk msg rho st
  rw [he, all_run_bind]
  refine (all_quiet (quiet_h20 _ _) h.ok.loud c).mono fun r ⟨hs, hc⟩ => ?_
  have h2 := h.same (hs.trans (same_signed _ (msg :: r.1.2.signed))) hc
  split
  · obtain ⟨ok, a, b1, b2, b3, d1, d2⟩ := h2
    refine ⟨ok, ?_, b1, b2, b3, d1, d2⟩
    simp only [decBudget, cls, Ctx.isSign] at *; grind
  · refine all_run_bind.2 (all_bits fun a1 => all_run_bind.2 (all_bits fun a2 => all_run_bind.2 ?_))
    refine (all_sampleUntil _ _).mono fun x hx => all_run_bind.2 ?_
    rw [hx]
    refine (all_quiet (quiet_simBody _ _ _ _ _) h2.ok.loud _).mono fun y ⟨hs', hc'⟩ => ?_
    obtain ⟨ok, a, b1, b2, b3, d1, d2⟩ := h2.same hs' hc'
    have hf := hF r.1.1 a1 a2 x.1 y.1
    obtain ⟨_, _, hr⟩ := hf.recs
    refine ⟨hf.ok ok, ?_, hf.log ▸ b1, hf.log ▸ b2, hf.log ▸ b3, d1, d2⟩
    change (F _ _ _ _ _).2.recs.length + _ ≤ _
    simp only [hr, decBudget, cls, Ctx.isSign, List.length_cons] at *; grind

def L1 (st : Ctx.St C) : List Query :=
  st.log.filter (·.tag = .H21) ++ (st.prog.filter (·.1.tag = .H21)).map (·.1)
def L2 (st : Ctx.St C) (c : Cache C.P.M) : List C.Ch1 :=
  (c.filter (·.1.tag = .H21)).map (·.2.setWidth _) ++ (st.log.filter (·.tag = .H22)).map (ofBits _ ·.inp)
    ++ st.recs.map (·.ch1)
def L3 (st : Ctx.St C) (c : Cache C.P.M) : List C.Ch2 :=
  (c.filter (·.1.tag = .H22)).map (·.2.setWidth _) ++ (st.log.filter (·.tag = .H23)).map (ofBits _ ·.inp)
    ++ st.recs.map (·.ch2)

theorem Fin.B_cases {mu a1 a2 a3 t} {st st1 st' : Ctx.St C} {c c'} (h : Fin mu a1 a2 a3 t st1 st')
    (ok : ProgOK st) (hs : StSame st st1) (hc : CSame c c') (hB : B st' c') :
    B st c ∨ (a1.setWidth _ ∈ L2 st c ∨ a2.setWidth _ ∈ L3 st c) ∨ HitC (L1 st) t.c ∨
      ∃ m ∈ st.recs.map (·.masks), (masksOf t).clash C m = true := by
  have hd : ∀ q, loud q = true → q ∈ st1.defined → q ∈ st.log ∨ ∃ a, (q, a) ∈ st.prog := by
    intro q hq hm
    simp only [Ctx.St.defined, List.mem_append, List.mem_map, hs.prog] at hm
    rcases hm with hm | ⟨e, he, rfl⟩
    · exact .inl ((mem_same hs.log hq).1 hm)
    · exact .inr ⟨e.2, he⟩
  rcases hB with hB | ⟨e, he, r, hr, hB⟩
  · rw [h.bad] at hB
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hB
    rcases hB with hB | ((hB | hB) | ⟨q, hq, ht, hB⟩) | ⟨r, hr, hB⟩
    · exact .inl (.inl (hs.bad ▸ hB))
    · refine .inr (.inr (.inl ⟨⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩, ?_, mu, t.com, t.cmult, t.ivpre, rfl⟩))
      rcases hd _ rfl hB with h1 | ⟨a, h1⟩
      · exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, rfl⟩, rfl⟩)
    · refine .inr (.inl (.inl ?_))
      rcases hd _ rfl hB with h1 | ⟨a, h1⟩
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, rfl⟩, Ctx.ofBits_z2 _ _ _ _⟩))
      · obtain ⟨r, h2, h3⟩ := ok.p2 _ h1 rfl
        exact List.mem_append_right _ (List.mem_map.2 ⟨r, h2, h3.symm.trans (Ctx.ofBits_z2 _ _ _ _)⟩)
    · refine .inr (.inl (.inr ?_))
      have hB := ((toBits_isPrefixOf_iff _ _).1 hB).2
      rcases hd _ (by simp [loud, ht]) hq with h1 | ⟨a, h1⟩
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, by simp [ht]⟩, hB⟩))
      · obtain ⟨r, h2, h3⟩ := ok.p3 _ h1 ht
        exact List.mem_append_right _ (List.mem_map.2 ⟨r, h2, h3.symm.trans hB⟩)
    · exact .inr (.inr (.inr ⟨_, List.mem_map.2 ⟨r, hs.recs ▸ hr, rfl⟩, hB⟩))
  · obtain ⟨rho, σ, hrec⟩ := h.recs
    have he' : e ∈ c := (mem_same hc (by rcases hB with h | h <;> simp [loud, h.1])).1 he
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · refine .inr (.inl (hB.imp (fun h => ?_) fun h => ?_))
      all_goals exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he', by simp [h.1]⟩, h.2⟩))
    · exact .inl (.inr ⟨e, he', r, hs.recs ▸ hr, hB⟩)

theorem add_le_add' {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind

theorem wp_phi_const {α} (p : Prog C.O α) (st : Ctx.St C) (c) :
    wp p c (fun r => avgFun (enc4 C) r.2 fun H => ind (Fat H ∨ B st c)) = Phi st c :=
  wp_avgFun_const enc4_inj p c _

/-- The fresh branch. -/
theorem fresh_phi (hP : Ctx.ParamsOK C.P) {N n} {st : Ctx.St C} {c} (h : Inv N st c n) (pk mu)
    (δ : List C.Ans → C.Chal)
    (F : C.Ans → C.Ans → List C.Ans → Ctx.Transcript C × Ctx.St C → Option (Signature C.P) × Ctx.St C)
    (hF : ∀ a1 a2 a3 r, Fin mu a1 a2 a3 r.1 r.2 (F a1 a2 a3 r).2) :
    wp ((bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 => (C.sampleUntil (2 ^ 32)).bind fun a3 =>
        (body C pk mu (δ a3) (a1.setWidth _) (a2.setWidth _) st).bind fun x => .pure (F a1 a2 a3 x)) c
      (fun r => Phi r.1.2 r.2) ≤ Phi st c + eps C N .sg := by
  have hl : st.recs.length ≤ N .sg := Nat.le_trans (Nat.le_add_right _ _) h.recs
  let e1 : Rat := (N .r1 + N .sg : Nat) * (1 / 2 ^ C.P.ell)
  let e4 : Rat := N .sg * (C.P.lam / 2 ^ 128 * (C.P.nmult / 2 ^ C.P.lam))
  have inner : ∀ a1 a2 a3, wp ((body C pk mu (δ a3) (a1.setWidth _) (a2.setWidth _) st).bind
      fun x => .pure (F a1 a2 a3 x)) c (fun r => Phi r.1.2 r.2) ≤
      (Phi st c + e1 + e4) + (ind (a1.setWidth _ ∈ L2 st c) + ind (a2.setWidth _ ∈ L3 st c)) := by
    intro a1 a2 a3
    rw [wp_bind]
    simp only [wp_pure]
    refine Rat.le_trans (wp_quiet_le (quiet_simBody _ _ _ _ _) h.ok.loud c
      (g := fun r => (avgFun (enc4 C) r.2 (fun H => ind (Fat H ∨ B st c)) + ind (HitC (L1 st) r.1.c)
        + avgFun (enc4 C) r.2 (fun H => ind (¬Fat H ∧ ∃ m ∈ st.recs.map (·.masks), (masksOf r.1).clash C m = true)))
        + (ind (a1.setWidth _ ∈ L2 st c) + ind (a2.setWidth _ ∈ L3 st c))) fun t st1 c' hs hc => ?_) ?_
    · unfold Phi
      dsimp only
      rw [← avgFun_const (enc := enc4 C) (c := c') (ind (HitC _ _)),
        ← avgFun_const (enc := enc4 C) (c := c') (ind _ + ind _), ← avgFun_add, ← avgFun_add, ← avgFun_add]
      refine avgFun_mono fun H _ => ?_
      refine Rat.le_trans (ind_mono (q := (((Fat H ∨ B st c) ∨ HitC (L1 st) t.c) ∨
        (¬Fat H ∧ ∃ m ∈ st.recs.map (·.masks), (masksOf t).clash C m = true)) ∨
        (a1.setWidth _ ∈ L2 st c ∨ a2.setWidth _ ∈ L3 st c)) fun hH => ?_) ?_
      · by_cases hf : Fat H
        · exact .inl (.inl (.inl (.inl hf)))
        · rcases (hF a1 a2 a3 (t, st1)).B_cases h.ok hs hc (hH.resolve_left hf) with h1 | h1 | h1 | h1
          · exact .inl (.inl (.inl (.inr h1)))
          · exact .inr h1
          · exact .inl (.inl (.inr h1))
          · exact .inl (.inr ⟨hf, h1⟩)
      · refine Rat.le_trans (ind_or_le _ _) (add_le_add' (Rat.le_trans (ind_or_le _ _)
          (add_le_add' (ind_or_le _ _) Rat.le_refl)) (ind_or_le _ _))
    · rw [wp_add, wp_add, wp_add, wp_const, wp_phi_const]
      refine add_le_add' (add_le_add' (add_le_add' Rat.le_refl ?_) ?_) Rat.le_refl
      · refine Rat.le_trans (body_c hP _ _ _ _ _ _ _)
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 ?_) (od_nonneg _))
        have := h.l1; have := h.ok.p1
        simp only [L1, lc, count, List.countP_eq_length_filter, List.length_append, List.length_map] at *
        omega
      · refine Rat.le_trans (body_clash hP _ _ _ _ _ _ _)
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by simpa))
            (Rat.mul_nonneg (nd_nonneg _ _) (nd_nonneg _ _)))
  rw [wp_bind, wp_bits]
  refine Rat.le_trans (avg_mono (g := fun a1 => avg fun a2 : C.Ans => (Phi st c + e1 + e4) +
    (ind (a1.setWidth _ ∈ L2 st c) + ind (a2.setWidth _ ∈ L3 st c))) fun a1 => ?_) ?_
  · rw [wp_bind, wp_bits]
    refine avg_mono fun a2 => ?_
    rw [wp_bind, ← wp_const (C.sampleUntil (S := C.O) (2 ^ 32)) c (_ + _)]
    exact wp_mono_on (all_sampleUntil _ _) fun r hr => by rw [hr]; exact inner a1 a2 r.1
  · simp only [avg_add, avg_const]
    have h2 := Rat.le_trans (avg_ind_setWidth_mem ch1_le (L2 st c)) (nd_le (b := N .r1 + N .r2 + N .sg) (by
      have := h.l2; have := h.c1
      simp only [L2, lc, count, List.countP_eq_length_filter, List.length_append, List.length_map] at *
      omega) _)
    have h3 := Rat.le_trans (avg_ind_setWidth_mem ch2_le (L3 st c)) (nd_le (b := N .r2 + N .r3 + N .sg) (by
      have := h.l3; have := h.c2
      simp only [L3, lc, count, List.countP_eq_length_filter, List.length_append, List.length_map] at *
      omega) _)
    refine Rat.le_trans (add_le_add' Rat.le_refl (add_le_add' h2 h3)) ?_
    simp only [eps, e1, e4]; grind

theorem sign_phi (hP : Ctx.ParamsOK C.P) {N n} {st : Ctx.St C} {c} (pk msg rho) (h : Inv N st c n) :
    wp (C.simSign (ask (S := C.O)) pk (body C pk) msg rho st) c (fun r => Phi r.1.2 r.2) ≤
      Phi st c + eps C N .sg := by
  obtain ⟨δ, F, hF, he⟩ := simSign_eq pk msg rho st
  rw [he, wp_bind]
  refine Rat.le_trans (wp_quiet_le (quiet_h20 _ _) h.ok.loud c
    (g := fun r => avgFun (enc4 C) r.2 (fun H => ind (Fat H ∨ B st c)) + eps C N .sg) fun mu st1 c' hs hc => ?_) ?_
  · have hs2 := hs.trans (same_signed _ (msg :: st1.signed))
    have hle : Phi { st1 with signed := msg :: st1.signed } c' ≤
        avgFun (enc4 C) c' (fun H => ind (Fat H ∨ B st c)) :=
      avgFun_mono fun H _ => ind_mono (Or.imp_right (B_same hs2 hc))
    dsimp only
    split
    · have := eps_nonneg (C := C) N .sg
      simp only [wp_pure]; grind
    · exact Rat.le_trans (fresh_phi hP (h.same hs2 hc) pk mu δ (F mu) (hF mu)) (add_le_add' hle Rat.le_refl)
  · rw [wp_add, wp_const, wp_phi_const]; exact Rat.le_refl

end SimBad
end Faest
