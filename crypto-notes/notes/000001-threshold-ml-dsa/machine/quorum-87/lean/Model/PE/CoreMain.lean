import Model.PE.OutK
import Model.PE.CoreE
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.M2 Par.k

variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}

def OutW {F : Type} [Field F] (n : Nat) (w : Aff Val F) : Prop := ∀ v, w.Reads v → ∃ m, v = .inr m ∧ m < n
theorem outW_zero {F : Type} [Field F] (n : Nat) : ∃ w : Aff Val F, OutW n w ∧ ∀ s, (0 : F) = w.eval s :=
  ⟨⟨0, []⟩, fun _ ⟨_, x, _⟩ => (nomatch x), fun s => by simp only [Aff.eval, lsum_nil]; grind⟩
theorem outW_var {F : Type} [Field F] {n m : Nat} (hm : m < n) : ∃ w : Aff Val F, OutW n w ∧ ∀ s, s (.inr m) = w.eval s :=
  ⟨⟨0, [(1, .inr m)]⟩, fun _ ⟨_, x, e⟩ => ⟨m, by rw [← e, List.mem_singleton.1 x], hm⟩,
    fun s => by simp only [Aff.eval, lsum_cons, lsum_nil]; grind⟩
theorem outW_wire (g : Prg R c0) {w : A FP} {k : Pg.Kind} (u : Av (Used R) w) (o : Only k w)
    (e : ∀ n, ∃ m, R.plc c0 (.msk k n) = .inr m) :
    ∃ w' : Aff Val FP, OutW (R.nP + 12) w' ∧ ∀ s : Val → FP, (w.eval fun x => s (R.plc c0 x)) = w'.eval s :=
  ⟨mapA (R.plc c0) w, fun v hv => by
    obtain ⟨p, a, rfl⟩ := mapA_reads hv
    obtain ⟨n, rfl⟩ := o p a
    obtain ⟨m, e⟩ := e n
    have := g.low (u _ a)
    rw [e] at this ⊢
    exact ⟨m, rfl, Nat.lt_add_right 12 this⟩, fun s => (mapA_eval _ _ _).symm⟩
include h hk in
theorem out_forms (S : Struct R t c0) :
    (∀ n, ∃ w : Aff Val FP, OutW (R.nP + 12) w ∧ ∀ s u, (outOn R c0 s u).p n = w.eval s) ∧
    ∀ n, ∃ w : Aff Val Fq, OutW (R.nq + 32) w ∧ ∀ s u, (outOn R c0 s u).q n = w.eval u := by
  have g := prg h S
  have lift : ∀ {F : Type} [Field F] {m : Nat} {α β : Type} {f : α → β → F} {f' : (Val → F) → F} {pr : α → β → Val → F},
      (∃ w : Aff Val F, OutW m w ∧ ∀ s, f' s = w.eval s) → (∀ s u, f s u = f' (pr s u)) →
      ∃ w : Aff Val F, OutW m w ∧ ∀ s u, f s u = w.eval (pr s u) := fun ⟨w, a, b⟩ e => ⟨w, a, fun s u => (e s u).trans (b _)⟩
  have b := kind_kg hk
  have eP : R.nP = 4265 := rfl
  have eQ : R.nq = 3926 := rfl
  have pO : ∀ n, ∃ m, R.plc c0 (.msk .O n) = .inr m := fun n => ⟨_, rfl⟩
  have eo : ∀ s u, outOn R c0 s u = R.outK c0 s u := fun s u => by unfold outOn; rw [b]
  have ep : ∀ s u, (outOn R c0 s u).p = _ := fun s u => (congrArg Sec.p (eo s u)).trans (outK_p R c0 s u)
  simp only [ep]; simp only [eo]
  refine ⟨fun n => out_with_tag (G := fun o => ∃ w : Aff Val FP, OutW (R.nP + 12) w ∧ ∀ s (_ : Val → Fq), outKp o (R.plc c0) s n = w.eval s)
    (good_keygen realC) (keygen_tag realC) (R.zp c0) fun o av tg => ?_, fun n => ?_⟩
  · by_cases c1 : n < 3840
    · exact lift (pr := fun s _ => s) (outW_wire g (av.1 n c1) (tg.1 n c1) pO) fun s u => if_pos c1
    by_cases c2 : n < 3968
    · exact lift (pr := fun s _ => s) (outW_wire g (w := gam realC _ (n - 3840)) (av_gam realC av.2.1 _) (tg.2.1 _) pO)
        fun s u => (if_neg c1).trans (if_pos c2)
    by_cases c3 : n < 5504
    · exact lift (pr := fun s _ => s) (outW_zero _) fun s u => (if_neg c1).trans ((if_neg c2).trans (if_pos c3))
    by_cases c4 : n < 5506
    · exact lift (pr := fun s _ => s) (outW_wire g (av.2.2 (n - 5504)) (tg.2.2 _) pO)
        fun s u => (if_neg c1).trans ((if_neg c2).trans ((if_neg c3).trans (if_pos c4)))
    by_cases c5 : n < 5518
    · exact lift (pr := fun s _ => s) (outW_var (m := 86 + (n - 5506)) (by omega))
        fun s u => (if_neg c1).trans ((if_neg c2).trans ((if_neg c3).trans ((if_neg c4).trans (if_pos c5))))
    by_cases c6 : n < 5604
    · exact lift (pr := fun s _ => s) (outW_var (m := n - 5518) (by omega))
        fun s u => (if_neg c1).trans ((if_neg c2).trans ((if_neg c3).trans ((if_neg c4).trans ((if_neg c5).trans (if_pos c6)))))
    · exact lift (pr := fun s _ => s) (outW_zero _)
        fun s u => (if_neg c1).trans ((if_neg c2).trans ((if_neg c3).trans ((if_neg c4).trans ((if_neg c5).trans (if_neg c6)))))
  · by_cases c : n < 3926
    · exact lift (pr := fun _ u => u) (outW_var (m := n) (by omega)) fun s u => if_pos c
    · exact lift (pr := fun _ u => u) (outW_zero _) fun s u => if_neg c
theorem sec_ext {a b : Sec} (e : a.p = b.p) (e' : a.q = b.q) : a = b := by cases a; cases b; cases e; cases e'; rfl
theorem core_outAt (ω : Om) (j : Id) : R.outAt ω t c0 j = outOn R c0 (shAtP R ω t j) (shAtQ R ω t j) := outAt_plain R ω t c0 j
include h hk in
theorem out_fit (S : Struct R t c0) (ω : Om) (g : Good R ω t c0) :
    FitS R.f (R.hon R.S) (R.outAt ω t c0) (outOn R c0 (secP R ω t) (secQ R ω t)) ∧
    secOf (R.hon R.S) (R.outAt ω t c0) = outOn R c0 (secP R ω t) (secQ R ω t) := by
  obtain ⟨x, y⟩ := out_forms h hk S
  have F : FitS R.f (R.hon R.S) (R.outAt ω t c0) (outOn R c0 (secP R ω t) (secQ R ω t)) := by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨w, a, b⟩ := x n
      simp only [core_outAt, b]
      exact w.fit (sh := fun v j => shAtP R ω t j v) fun v hv => by obtain ⟨m, rfl, hm⟩ := a v hv; exact g.fitP h (v := .inr m) hm
    · obtain ⟨w, a, b⟩ := y n
      simp only [core_outAt, b]
      exact w.fit (sh := fun v j => shAtQ R ω t j v) fun v hv => by obtain ⟨m, rfl, hm⟩ := a v hv; exact g.fitQ h (v := .inr m) hm
  have p := rcvH_facts h (lt_P_q (Nat.le_refl 256)).1 (.inr 0); have q := rcvH_facts h (lt_P_q (Nat.le_refl 256)).2 (.inr 0)
  exact ⟨F, sec_ext (funext fun n => (Fit.eq_interp p.1 p.2.1 (F.1 n)).symm) (funext fun n => (Fit.eq_interp q.1 q.2.1 (F.2 n)).symm)⟩
include h hk in
theorem out_move (S : Struct R t c0) (a' : Val → FP) (b' : Val → Fq) (ω ω' : Om) (N : Near ω' (core R t c0 a' b' ω)) :
    ∀ i ∈ R.hon R.S, R.outAt ω t c0 i =
      (R.outAt ω' t c0 i).add (((outOn R c0 (secP R ω t) (secQ R ω t)).sub (outOn R c0 a' b')).at R.cOld i) := by
  intro i hi
  obtain ⟨x, y⟩ := out_forms h hk S
  obtain ⟨u, v⟩ := core_sh h hk a' b' ω ω' N
  refine sec_ext (funext fun n => ?_) (funext fun n => ?_)
  · obtain ⟨w, a, b⟩ := x n
    simp only [core_outAt, Sec.add, Sec.sub, Sec.at, b]
    rw [aff_move w (s' := shAtP R ω' t i) fun z hz => by obtain ⟨m, rfl, hm⟩ := a z hz; exact u (.inr m) hm i hi]; grind
  · obtain ⟨w, a, b⟩ := y n
    simp only [core_outAt, Sec.add, Sec.sub, Sec.at, b]
    rw [aff_move w (s' := shAtQ R ω' t i) fun z hz => by obtain ⟨m, rfl, hm⟩ := a z hz; exact v (.inr m) hm i hi]; grind

theorem coreSpec {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) : StCore R := fun t c0 S => ⟨{
  fillP := fillP R c0
  fillQ := fillQ R c0
  fillP_low := fillP_low
  fillQ_low := fillQ_low
  fill_target := fill_target h S
  target_unique := fun _ _ _ _ g _ T T' l l' => target_unique h S g.rel T T'
    (fun _ c => (if_neg c).trans (if_neg c).symm) (fun _ c => (if_neg c).trans (if_neg c).symm) l l'
  core := core R t c0
  core_far := core_far
  core_inj := core_inj
  core_sh := core_sh h hk
  core_good := core_good h hk
  core_send := fun a' b' ω ω' g T N => core_send h hk S a' b' ω ω' g T N
  core_peek := core_peek h hk
  out_fit := out_fit h hk S
  out_move := out_move h hk S
  used_low := fun _ => (prg h S).low
  liftV_plc := fun s a _ => (prg h S).liftV s a
  trueOn_congr := fun _ _ => (prg h S).trueOn }⟩

end E2E.PE
