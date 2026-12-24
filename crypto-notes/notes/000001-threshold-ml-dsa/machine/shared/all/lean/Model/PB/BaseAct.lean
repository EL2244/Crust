import Model.PB.EngKey
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Skel.Dist

attribute [local irreducible] Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step Par.stepKB
  Par.stepR Par.fresh Par.xkn Par.ykn Par.outAt batchDraw draws

structure Trans (R : Par) (t : RunSt) (x : RunIn) (t' : RunSt) (pc : Option (List Common)) : Prop where
  ok : EngOk R t'
  join : (t'.join = t.join ∧ ∀ i J, x = .join i J → ¬ (i ∈ R.places ∧ R.C i = false ∧ t.join i = none)) ∨
    ∃ i J, x = .join i J ∧ i ∈ R.places ∧ R.C i = false ∧ t.join i = none ∧ t'.join = E2E.upd t.join i (some J)
  tr : ∀ j, t'.tr j = t.tr j ∨ ∃ y, x = .reply j y ∧ (t.tr j).length < R.stop j ∧ t'.tr j = t.tr j ++ [y]
  pass : ∀ cs, pc = some cs → ∃ i y, x = .reply i y ∧ (t.join i).isSome ∧ t'.tr = E2E.upd t.tr i (t.tr i ++ [y]) ∧
    (t.tr i).length + 1 = R.stop i ∧ R.keeps i ∧ cs = (t.tr i ++ [y]).map (·.com)
  nopass : pc = none → ∀ j, R.keeps j → (t'.tr j).length = R.stop j → t'.tr j = t.tr j

variable {R : Par} {ω : Om} {t : RunSt} {x : RunIn}

theorem trans_step (ok : EngOk R t) (pc) (h : (pc = none ∧ ¬ IsPass (R.step ω t x).1) ∨
    ∃ o cs f, pc = some cs ∧ (R.step ω t x).1 = .pass o cs f) : Trans R t x (R.step ω t x).2 pc := by
  refine ⟨step_ok ok, step_join_cases R ω t x, fun j => ?_, fun cs e => ?_, fun e j hk hl => ?_⟩
  · rcases step_tr (ω := ω) (x := x) ok j with c | ⟨y, c1, _, c3, c4⟩
    · exact .inl c
    · exact .inr ⟨y, c1, c3, c4⟩
  · rcases h with ⟨c, _⟩ | ⟨o, cs', f, c1, c2⟩
    · rw [c] at e; cases e
    · rw [c1] at e; cases e
      obtain ⟨i, y, J, d1, d2, _, d4, d5, d6, d7, _⟩ := step_pass c2
      exact ⟨i, y, d1, by rw [d2]; rfl, d4, d5, d6, d7⟩
  · rcases h with ⟨_, c⟩ | ⟨o, cs', f, c1, _⟩
    · exact step_nopass ok c hk hl
    · rw [c1] at e; cases e
theorem trans_nextR (ok : EngOk R t) (pc) (h : (pc = none ∧ ¬ IsPass (rawR R ω t x).1) ∨
    ∃ o cs f, pc = some cs ∧ (rawR R ω t x).1 = .pass o cs f) : Trans R t x (nextR R ω t x) pc := by
  have c := trans_step (ω := ω) (x := x) ((engOk_rekey (zkey R t)).2 ok) pc h
  refine ⟨nextR_ok ok, nextR_join_cases R ω t x, c.tr, fun cs e => ?_, c.nopass⟩
  obtain ⟨i, y, d1, d2, d3⟩ := c.pass cs e
  exact ⟨i, y, d1, by rw [rekey_isSome] at d2; exact d2, d3⟩

structure Kept (s s' : SSt) (n : Nat) (r : Par × Om × RunSt × Option Fix) : Prop where
  runs : s'.runs = s.runs.set n r
  kinds : s'.v.kinds = s.v.kinds
  key : s'.v.key = s.v.key
  disk : s'.v.disk = s.v.disk
  nk : s'.nk = s.nk
  nb : s'.nb = s.nb
  lin : s'.lin = s.lin
  disks : s'.disks = s.disks
  own : s'.own = s.own
theorem keep_kept (s : SSt) (n i R ω y) : Kept s (keep s n i R ω y).2 n (R, ω, y.2) := by
  unfold keep; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem keep_pass (s : SSt) (n i R ω) {y : RunOut × RunSt × Option Fix} {o cs f} (e : y.1 = .pass o cs f) :
    (keep s n i R ω y).1 = .out (.pass Vec.nil.sec cs f) ∧ (keep s n i R ω y).2.v.out = upd2 s.v.out n i o := by
  unfold keep; rw [e]; exact ⟨rfl, rfl⟩
theorem keep_nopass (s : SSt) (n i R ω) {y : RunOut × RunSt × Option Fix} (e : ¬ IsPass y.1) :
    (keep s n i R ω y).1 = .out y.1 ∧ (keep s n i R ω y).2.v.out = s.v.out := by
  unfold keep
  split
  · rename_i o cs f z; exact absurd ⟨_, _, _, z⟩ e
  · exact ⟨rfl, rfl⟩

def Ghost (j : Nat) (g g' : G2) (n : Nat) (R : Par) (first : Prop) : Prop :=
  (¬ first ∧ g'.s.nk = g.s.nk ∧ g'.s.nb = g.s.nb ∧ g'.s.lin = g.s.lin ∧ g'.w = g.w ∧ g'.d = g.d ∧ g'.xk = g.xk ∧ g'.lt = g.lt) ∨
  (first ∧ R.kind = .keygen ∧ g'.s.nk = g.s.nk + 1 ∧ g'.s.nb = g.s.nb ∧ g'.d = g.d ∧ (g'.xk = g.xk ∧ g'.lt = g.lt) ∧
    ((g.s.nk = j ∧ g'.s.lin = n :: g.s.lin) ∨ (g.s.nk ≠ j ∧ g'.s.lin = g.s.lin ∧ g'.w = g.w))) ∨
  (first ∧ R.kind = .batch ∧ g'.s.nk = g.s.nk ∧ g'.s.nb ≤ g.s.nb + 1 ∧ g'.s.lin = g.s.lin ∧ g'.w = g.w ∧
    ∀ m, m ≠ n → g'.d m = g.d m ∧ g'.xk m = g.xk m ∧ g'.lt m = g.lt m)
structure ActRes (j : Nat) (g : G2) (n : Nat) (x : RunIn) (a : VA) (g' : G2) (R : Par) (ω : Om) (t : RunSt) (fx : Option Fix)
    (t' : RunSt) (fx' : Option Fix) (pc : Option (List Common)) : Prop where
  trans : Trans R t x t' pc
  runs : g'.s.runs = g.s.runs.set n (R, ω, t', fx')
  kinds : g'.s.v.kinds = g.s.v.kinds
  key : g'.s.v.key = g.s.v.key
  disk : g'.s.v.disk = g.s.v.disk
  disks : g'.s.disks = g.s.disks
  own : g'.s.own = g.s.own
  nopass : pc = none → (∃ o, a = .out o ∧ ¬ IsPass o) ∧ g'.s.v.out = g.s.v.out ∧ fx' = fx
  pass : ∀ cs, pc = some cs → (∃ o f, a = .out (.pass Vec.nil.sec cs f) ∧ g'.s.v.out = upd2 g.s.v.out n (Par.actor x) o) ∧
    ((R.kind = .reshare ∧ fx' = fx) ∨ (R.kind ≠ .reshare ∧ (fx' = fx ∨ fx = none) ∧ ∃ z, fx' = some z ∧ cs.take (R.k + 6) = z.cs))
  ghost : Ghost j g g' n R (pc.isSome ∧ R.kind ≠ .reshare ∧ fx = none)

theorem fin_res {j : Nat} {g : G2} {s0 w0 d0 xk0 lt0} {n : Nat} {fx law} {r : VA × G2}
    (h : ((R.stepKB ω t law fx x).map fun y => ((keep s0 n (Par.actor x) R ω y).1,
      (⟨(keep s0 n (Par.actor x) R ω y).2, w0, d0, xk0, lt0⟩ : G2))).Supp r) (ok : EngOk R t) (hk : R.kind ≠ .reshare)
    (e : s0.runs = g.s.runs ∧ s0.v = g.s.v ∧ s0.disks = g.s.disks ∧ s0.own = g.s.own)
    (gh : Ghost j g ⟨s0, w0, d0, xk0, lt0⟩ n R (IsPass (R.step ω t x).1 ∧ fx = none)) :
    ∃ t' fx' pc, ActRes j g n x r.1 r.2 R ω t fx t' fx' pc := by
  obtain ⟨y, hy, rfl⟩ := supp_map h
  obtain ⟨e1, c⟩ := stepKB_supp hy
  have K := keep_kept s0 n (Par.actor x) R ω y
  have G : ∀ P : Prop, (P ↔ (IsPass (R.step ω t x).1 ∧ fx = none)) →
      Ghost j g ⟨(keep s0 n (Par.actor x) R ω y).2, w0, d0, xk0, lt0⟩ n R P := fun P hP => by
    unfold Ghost at gh ⊢
    simp only [K.nk, K.nb, K.lin, hP]; exact gh
  rcases c with ⟨c1, c2, c3⟩ | ⟨o, cs, f, z, c1, c2, c3, c4, c5⟩
  · have N := keep_nopass s0 n (Par.actor x) R ω (y := y) (c2 ▸ c1)
    exact ⟨y.2.1, y.2.2, none, e1 ▸ trans_step ok _ (.inl ⟨rfl, c1⟩), e.1 ▸ K.runs, e.2.1 ▸ K.kinds, e.2.1 ▸ K.key, e.2.1 ▸ K.disk,
      e.2.2.1 ▸ K.disks, e.2.2.2 ▸ K.own, fun _ => ⟨⟨_, N.1, c2 ▸ c1⟩, e.2.1 ▸ N.2, c3⟩, fun _ z => (by cases z),
      G _ ⟨fun z => (by cases z.1), fun z => absurd z.1 c1⟩⟩
  · have N := keep_pass s0 n (Par.actor x) R ω (y := y) (c4.trans (by unfold Par.moved; rfl))
    refine ⟨y.2.1, y.2.2, some cs, e1 ▸ trans_step ok _ (.inr ⟨o, cs, f, rfl, c1⟩), e.1 ▸ K.runs, e.2.1 ▸ K.kinds, e.2.1 ▸ K.key,
      e.2.1 ▸ K.disk, e.2.2.1 ▸ K.disks, e.2.2.2 ▸ K.own, fun z => (by cases z), fun cs' z' => ?_,
      G _ ⟨fun z => ⟨⟨_, _, _, c1⟩, z.2.2⟩, fun z => ⟨rfl, hk, z.2⟩⟩⟩
    cases z'
    refine ⟨⟨_, _, N.1, e.2.1 ▸ N.2⟩, .inr ⟨hk, ?_, z, c2, c3⟩⟩
    rcases c5 with c5 | c5
    · exact .inl (c2.trans c5.symm)
    · exact .inr c5.1

theorem act2_res {E : Env} {k : FKey} {j : Nat} {g : G2} {n : Nat} {fx} (hr : g.s.runs[n]? = some (R, ω, t, fx)) (ok : EngOk R t)
    {r : VA × G2} (h : (act2 E k j g n x).Supp r) : ∃ t' fx' pc, ActRes j g n x r.1 r.2 R ω t fx t' fx' pc := by
  unfold act2 at h
  simp only [hr] at h
  split at h
  · rename_i hk
    obtain ⟨y, hy, rfl⟩ := supp_map h
    obtain ⟨e1, c⟩ := stepR_supp hy
    have K := keep_kept g.s n (Par.actor x) R ω (y.1, y.2, fx)
    have G : ∀ P : Prop, ¬ P → Ghost j g { g with s := (keep g.s n (Par.actor x) R ω (y.1, y.2, fx)).2 } n R P :=
      fun P hP => .inl ⟨hP, K.nk, K.nb, K.lin, rfl, rfl, rfl, rfl⟩
    rcases c with ⟨c1, c2⟩ | ⟨o, cs, f, c1, c2, _⟩
    · have N := keep_nopass g.s n (Par.actor x) R ω (y := (y.1, y.2, fx)) (c2 ▸ c1)
      exact ⟨y.2, fx, none, e1 ▸ trans_nextR ok _ (.inl ⟨rfl, c1⟩), K.runs, K.kinds, K.key, K.disk, K.disks, K.own,
        fun _ => ⟨⟨_, N.1, c2 ▸ c1⟩, N.2, rfl⟩, fun _ z => (by cases z), G _ fun z => z.2.1 hk⟩
    · have N := keep_pass g.s n (Par.actor x) R ω (y := (y.1, y.2, fx)) c2
      exact ⟨y.2, fx, some cs, e1 ▸ trans_nextR ok _ (.inr ⟨o, cs, f, rfl, c1⟩), K.runs, K.kinds, K.key, K.disk, K.disks, K.own,
        fun z => (by cases z), fun cs' z => (by cases z; exact ⟨⟨_, _, N.1, N.2⟩, .inl ⟨hk, rfl⟩⟩), G _ fun z => z.2.1 hk⟩
  · rename_i hk
    split at h
    · rename_i o cs f e
      have P : IsPass (R.step ω t x).1 ∧ (none : Option Fix) = none := ⟨⟨_, _, _, e⟩, rfl⟩
      split at h
      · rename_i kg
        split at h
        · rename_i ej
          obtain ⟨w, _, h⟩ := supp_bind h
          exact fin_res h ok hk ⟨rfl, rfl, rfl, rfl⟩ (.inr (.inl ⟨P, kg, rfl, rfl, rfl, ⟨rfl, rfl⟩, .inl ⟨ej, rfl⟩⟩))
        · rename_i ej
          exact fin_res h ok hk ⟨rfl, rfl, rfl, rfl⟩ (.inr (.inl ⟨P, kg, rfl, rfl, rfl, ⟨rfl, rfl⟩, .inr ⟨ej, rfl, rfl⟩⟩))
      · rename_i kg
        have kb : R.kind = .batch := by cases e : R.kind <;> simp_all
        split at h
        · obtain ⟨d, _, h⟩ := supp_bind h
          obtain ⟨lt, _, h⟩ := supp_bind h
          exact fin_res h ok hk ⟨rfl, rfl, rfl, rfl⟩ (.inr (.inr ⟨P, kb, rfl, Nat.le_refl _, rfl, rfl,
            fun m hm => ⟨upd_ne _ _ hm, upd_ne _ _ hm, upd_ne _ _ hm⟩⟩))
        · exact fin_res h ok hk ⟨rfl, rfl, rfl, rfl⟩ (.inr (.inr ⟨P, kb, rfl, Nat.le_add_right _ _, rfl, rfl,
            fun m _ => ⟨rfl, rfl, rfl⟩⟩))
    · rename_i np
      exact fin_res h ok hk ⟨rfl, rfl, rfl, rfl⟩ (.inl ⟨fun ⟨⟨o, cs, f, e⟩, z⟩ => np o cs f e z, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
theorem act2_run {E : Env} {k : FKey} {j : Nat} {g : G2} {n : Nat} {r} (h : (act2 E k j g n x).Supp r) :
    ∃ R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) := by
  cases e : g.s.runs[n]? with
  | none => unfold act2 at h; simp only [e] at h; exact (supp_zero h).elim
  | some r => exact ⟨_, _, _, _, rfl⟩

end E2E.PB
