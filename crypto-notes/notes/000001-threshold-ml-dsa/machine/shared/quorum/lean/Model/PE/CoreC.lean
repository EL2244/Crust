import Model.PE.CoreB
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

/-- The expressions whose weighted values a dealer puts into the Sum that it forms on the common parts cs. -/
noncomputable def forms (R : Par) (cs : List Common) : List ((Val → FP) → FP) :=
  if cs.length = 0 then []
  else if cs.length < R.k then ((R.rounds cs).getD (cs.length - 1) []).map fun e => (mapR (R.plc cs) e.rel).eval
  else if cs.length = R.k + 1 then R.pts1.flatMap fun e => tab 12 fun k s =>
    XP.coord (R.layout.term1 (R.log (cs.take R.k)) (R.coinAt cs R.k) e s) k
  else if cs.length = R.k + 3 then R.pts2.flatMap fun e => tab 12 fun k s =>
    XP.coord (R.layout.term2 (R.log (cs.take R.k)) (R.coinAt cs R.k) (R.coinAt cs (R.k + 2)) e s) k
  else []
noncomputable def dl {p : Nat} [FermatPrime p] (R : Par) (In : Val → Prop) (a a' : Val → Zp p) (v : Val) (x : Zp p) : Zp p :=
  if In v then (a' v - a v) * ell placePt R.cOld x else 0
noncomputable def showU (R : Par) (cs : List Common) (sh : Id → Val → FP) (δ : Val → FP → FP) (n : Nat) (i : Id) : FP :=
  match (forms R cs)[n]? with
  | some T => R.wt ptP i * (T (sh i) - T fun v => sh i v + δ v (ptP i))
  | none => 0
noncomputable def showD (R : Par) (c0 : List Common) (sh : Id → Val → FP) (δ : Val → FP → FP) : Amt FP
  | .inl _, _, _, _ => 0
  | .inr x, a, b, n => if x.val < 32 ∧ n < 2 ^ 22 then padAmt R.D (R.hon R.D) (showU R (c0.take (x.val - 2)) sh δ n) a b else 0
noncomputable def amt (R : Par) (t : RunSt) (c0 : List Common) (a' : Val → FP) (b' : Val → Fq) (ω : Om) : Strm :=
  ⟨fun l a b n => dealD R (dl R (InP R) (secP R ω t) a') l a b n + showD R c0 (shAtP R ω t) (dl R (InP R) (secP R ω t) a') l a b n,
   dealD R (dl R (InQ R) (secQ R ω t) b')⟩
noncomputable def core (R : Par) (t : RunSt) (c0 : List Common) (a' : Val → FP) (b' : Val → Fq) (ω : Om) : Om :=
  tr (amt R t c0 a' b' ω) ω

def Mid (l : Lab) : Prop := l ≠ .round ∧ l ≠ .late
theorem IsDeal.mid {l : Lab} (x : IsDeal l) : Mid l := by obtain ⟨y, rfl⟩ := x; exact ⟨nofun, nofun⟩
theorem mix_congr {F : Type} [Field F] {C link : Id → Bool} {alt : Id → Alt} {i : Id} {t t' : Ix → F} {kn : Amt F} {l : Lab}
    (e : ∀ x : Ix, x.2.1 = l → t x = t' x) : mix C link alt i t kn l = mix C link alt i t' kn l := by
  funext a b n; unfold mix rdS
  by_cases c : n < 2 ^ 22
  · simp only [dif_pos c, e (_, l, a, b, ⟨n, c⟩) rfl]
  · simp only [dif_neg c]
theorem share_congr {F : Type} [Field F] (R : Par) (pt : Id → F) {st st' : Amt F} (e : ∀ l, IsDeal l → st l = st' l)
    (kept : Bool) (del : Id → List F) (j : Id) (n : Nat) : R.share pt st kept del j n = R.share pt st' kept del j n := by
  unfold Par.share Par.dpoly; rw [e (.point kept) ⟨_, rfl⟩, e (.deal kept) ⟨_, rfl⟩]

variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}
theorem shAtP_congr {ω ω' : Om} (e : ∀ x : Ix, IsDeal x.2.1 → ω.1 x = ω'.1 x) : shAtP R ω t = shAtP R ω' t := by
  funext j v
  have : ∀ l, IsDeal l → (R.viewAt ω t j).s.p l = (R.viewAt ω' t j).s.p l := fun l hl => mix_congr fun x hx => e x (hx ▸ hl)
  cases v <;> exact share_congr R ptP this _ _ _ _
theorem cOld_ne {p : Nat} [FermatPrime p] (hp : 256 < p) : ell (placePt : Id → Zp p) R.cOld 0 = 1 :=
  ell_zero fun c _ => placePt_ne hp c
include h hk in
theorem dl_adm {p : Nat} [FermatPrime p] (In : Val → Prop) (a a' : Val → Zp p) : Adm R (dl R In a a') := fun kept n => by
  unfold dl
  by_cases c : In (valOf kept n)
  · simp only [c, if_true, deg_eq hk]
    refine ⟨((ell_isPoly _ _).smul _).mono (by have := h.S_cor; omega), fun x hx hc => ?_⟩
    have : x ∈ R.S := by rw [recv_eq hk] at hx; split at hx; exact hx; exact D_sub h hx
    rw [ell_pt _ (mem_cOld h this hc)]; grind
  · simp only [c, if_false]; exact ⟨IsPoly.zero _, fun _ _ _ => trivial⟩
theorem showD_quiet (sh : Id → Val → FP) (δ : Val → FP → FP) : Quiet R.C (showD R c0 sh δ) := fun l a b n x => by
  cases l with
  | inl _ => rfl
  | inr y =>
    simp only [showD]; split
    · exact padAmt_zero _ _ _ fun z => by
        have := (mem_hon.1 z.1).2; have := (mem_hon.1 z.2).2
        rcases x with x | x | x <;> first | omega | simp_all
    · rfl
include h hk in
theorem view_coreJ (a' : Val → FP) (b' : Val → Fq) {ω ω' : Om} (N : Near ω' (core R t c0 a' b' ω)) (j : Id) (J : Join) :
    Sh Mid j (amt R t c0 a' b' ω).p (view R.C ω j J).s.p (view R.C ω' j J).s.p ∧
    Sh Mid j (amt R t c0 a' b' ω).q (view R.C ω j J).s.q (view R.C ω' j J).s.q := by
  obtain ⟨x, y, -⟩ := view_tr (C := R.C) (d := amt R t c0 a' b' ω)
    ((dealD_quiet h (dl_adm h hk _ _ _)).add (showD_quiet _ _)) (dealD_quiet h (dl_adm h hk _ _ _)) ω j J
  refine ⟨fun l hl a b n => Eq.trans ?_ (x l trivial a b n), fun l hl a b n => Eq.trans ?_ (y l trivial a b n)⟩
  · exact congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.1) (hz ▸ hl.2)).1) a) b) n
  · exact congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.1) (hz ▸ hl.2)).2) a) b) n
include h hk in
theorem view_core (a' : Val → FP) (b' : Val → Fq) {ω ω' : Om} (N : Near ω' (core R t c0 a' b' ω)) (j : Id) :
    Sh Mid j (amt R t c0 a' b' ω).p (R.viewAt ω t j).s.p (R.viewAt ω' t j).s.p ∧
    Sh Mid j (amt R t c0 a' b' ω).q (R.viewAt ω t j).s.q (R.viewAt ω' t j).s.q := view_coreJ h hk a' b' N j _
include h hk in
theorem view_dealJ (a' : Val → FP) (b' : Val → Fq) {ω ω' : Om} (N : Near ω' (core R t c0 a' b' ω)) (j : Id) (J : Join) :
    Sh IsDeal j (dealD R (dl R (InP R) (secP R ω t) a')) (view R.C ω j J).s.p (view R.C ω' j J).s.p ∧
    Sh IsDeal j (dealD R (dl R (InQ R) (secQ R ω t) b')) (view R.C ω j J).s.q (view R.C ω' j J).s.q := by
  obtain ⟨x, y⟩ := view_coreJ h hk a' b' N j J
  refine ⟨fun l hl a b n => ?_, fun l hl => y l hl.mid⟩
  rw [x l hl.mid]; obtain ⟨z, rfl⟩ := hl
  simp only [amt, showD]; split <;> grind
include h hk in
theorem view_deal (a' : Val → FP) (b' : Val → Fq) {ω ω' : Om} (N : Near ω' (core R t c0 a' b' ω)) (j : Id) :
    Sh IsDeal j (dealD R (dl R (InP R) (secP R ω t) a')) (R.viewAt ω t j).s.p (R.viewAt ω' t j).s.p ∧
    Sh IsDeal j (dealD R (dl R (InQ R) (secQ R ω t) b')) (R.viewAt ω t j).s.q (R.viewAt ω' t j).s.q := view_dealJ h hk a' b' N j _
theorem core_far (a' : Val → FP) (b' : Val → Fq) (ω : Om) : Far (core R t c0 a' b' ω) ω := by
  refine ⟨fun x hx => ?_, rfl⟩
  rcases hx with hx | hx <;> simp only [core, tr, trF, amt, hx, Lab.round, Lab.late, dealD_pad, showD] <;>
    rw [if_neg (fun y => absurd y.1 (by decide))] <;> exact ⟨by grind, by grind⟩
theorem core_inj (a' : Val → FP) (b' : Val → Fq) (ω₁ ω₂ : Om) (e : secP R ω₁ t = secP R ω₂ t) (e' : secQ R ω₁ t = secQ R ω₂ t)
    (N : Near (core R t c0 a' b' ω₁) (core R t c0 a' b' ω₂)) : Near ω₁ ω₂ := by
  have d : shAtP R ω₁ t = shAtP R ω₂ t := shAtP_congr fun x hx => by
    have := (N x hx.mid.1 hx.mid.2).1
    obtain ⟨z, hz⟩ := hx
    simp only [core, tr, trF, amt, e, hz, showD] at this; grind
  intro x h1 h2
  have := N x h1 h2
  simp only [core, tr, trF, amt, e, e', d] at this
  exact ⟨by grind, by grind⟩
include h in
theorem div_small {n : Nat} (hn : n < 2 ^ 22 + 32) : n / R.wd < 2 ^ 22 :=
  Nat.lt_of_le_of_lt (Nat.div_le_div_left (wd_ge h) (by omega)) (by omega)
include h hk in
theorem core_sh (a' : Val → FP) (b' : Val → Fq) (ω ω' : Om) (N : Near ω' (core R t c0 a' b' ω)) :
    (∀ v, InP R v → ∀ j ∈ rcvH R v, shAtP R ω' t j v = shAtP R ω t j v + (a' v - secP R ω t v) * ell ptP R.cOld (ptP j)) ∧
    ∀ v, InQ R v → ∀ j ∈ rcvH R v, shAtQ R ω' t j v = shAtQ R ω t j v + (b' v - secQ R ω t v) * ell ptQ R.cOld (ptQ j) := by
  obtain ⟨-, -, s1, s2, s3, -⟩ := size_facts h
  refine ⟨fun v hv j hj => ?_, fun v hv j hj => ?_⟩
  · have x := (view_deal h hk a' b' N j).1
    cases v with
    | inl n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).1 (dl_adm h hk _ _ _) x false _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < R.c1 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
    | inr n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).1 (dl_adm h hk _ _ _) x true _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < R.nP + 12 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
  · have x := (view_deal h hk a' b' N j).2
    cases v with
    | inl n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).2 (dl_adm h hk _ _ _) x false _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < 32 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
    | inr n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).2 (dl_adm h hk _ _ _) x true _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < R.nq + 32 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
include h in
theorem rcvH_facts {p : Nat} [FermatPrime p] (hp : 256 < p) (v : Val) :
    Distinct (placePt : Id → Zp p) (rcvH R v) ∧ R.f + 1 ≤ (rcvH R v).length ∧ R.hon R.D ⊆ rcvH R v := by
  have a := hon_len h (D_nodup h) (D_sub h); have b := hon_len h (S_nodup h) fun _ x => x
  have c := D_len h; have d := h.S_len
  cases v with
  | inl n => exact ⟨(distinct_sub h hp (D_nodup h) (D_sub h)).filter _, by show _ ≤ (R.hon R.D).length; omega, fun _ x => x⟩
  | inr n => exact ⟨(distinct_sub h hp (S_nodup h) fun _ x => x).filter _, by show _ ≤ (R.hon R.S).length; omega,
      fun _ x => mem_hon.2 ⟨D_sub h (mem_hon.1 x).1, (mem_hon.1 x).2⟩⟩
include h in
theorem fit_of_cons {p : Nat} [FermatPrime p] (hp : 256 < p) (v : Val) {s : Id → Zp p} (x : Cons placePt R.f (rcvH R v) s) :
    Fit placePt R.f (rcvH R v) s (interp placePt (rcvH R v) s 0) := by
  obtain ⟨y, e⟩ := x.fit
  exact Fit.eq_interp (rcvH_facts h hp v).1 (rcvH_facts h hp v).2.1 e ▸ e
include h in
theorem Good.fitP {ω : Om} (g : Good R ω t c0) {v : Val} (hv : InP R v) :
    Fit ptP R.f (rcvH R v) (fun j => shAtP R ω t j v) (secP R ω t v) := by
  rw [secP, if_pos hv]; exact fit_of_cons h (lt_P_q (Nat.le_refl 256)).1 v (g.consP v hv)
include h in
theorem Good.fitQ {ω : Om} (g : Good R ω t c0) {v : Val} (hv : InQ R v) :
    Fit ptQ R.f (rcvH R v) (fun j => shAtQ R ω t j v) (secQ R ω t v) := by
  rw [secQ, if_pos hv]; exact fit_of_cons h (lt_P_q (Nat.le_refl 256)).2 v (g.consQ v hv)
include h in
theorem fit_ell {p : Nat} [FermatPrime p] (hp : 256 < p) (G : List Id) (c : Zp p) :
    Fit placePt R.f G (fun j => c * ell placePt R.cOld (placePt j)) c :=
  ⟨fun x => c * ell placePt R.cOld x, ((ell_isPoly _ _).smul _).mono (by have := h.S_cor; omega), fun _ _ => rfl,
    by simp only [cOld_ne hp]; grind⟩
include h hk in
theorem core_good (a' : Val → FP) (b' : Val → Fq) (ω ω' : Om) (g : Good R ω t c0)
    (T : Target R c0 (secP R ω t) (secQ R ω t) a' b') (N : Near ω' (core R t c0 a' b' ω)) :
    Good R ω' t c0 ∧ secP R ω' t = a' ∧ secQ R ω' t = b' := by
  obtain ⟨x, y⟩ := core_sh h hk a' b' ω ω' N
  have hP := (lt_P_q (Nat.le_refl 256)).1; have hQ := (lt_P_q (Nat.le_refl 256)).2
  have fP : ∀ v, InP R v → Fit ptP R.f (rcvH R v) (fun j => shAtP R ω' t j v) (a' v) := fun v hv => by
    have := ((g.fitP h hv).add (fit_ell h hP (rcvH R v) (a' v - secP R ω t v))).congr (x v hv)
    rwa [show secP R ω t v + (a' v - secP R ω t v) = a' v by grind] at this
  have fQ : ∀ v, InQ R v → Fit ptQ R.f (rcvH R v) (fun j => shAtQ R ω' t j v) (b' v) := fun v hv => by
    have := ((g.fitQ h hv).add (fit_ell h hQ (rcvH R v) (b' v - secQ R ω t v))).congr (y v hv)
    rwa [show secQ R ω t v + (b' v - secQ R ω t v) = b' v by grind] at this
  have eP : secP R ω' t = a' := funext fun v => by
    unfold secP; split
    · exact (Fit.eq_interp (rcvH_facts h hP v).1 (rcvH_facts h hP v).2.1 (fP v ‹_›)).symm
    · exact (T.zeroP v ‹_›).symm
  have eQ : secQ R ω' t = b' := funext fun v => by
    unfold secQ; split
    · exact (Fit.eq_interp (rcvH_facts h hQ v).1 (rcvH_facts h hQ v).2.1 (fQ v ‹_›)).symm
    · exact (T.zeroQ v ‹_›).symm
  exact ⟨⟨fun v hv => (fP v hv).cons, fun v hv => (fQ v hv).cons, eP ▸ T.rel⟩, eP, eQ⟩

end E2E.PE
