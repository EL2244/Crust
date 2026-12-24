import Model.PB.TrTrue
import Model.PB.EngKey
import Model.PB.HistF
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h h' : VH} {g g1 g' : G2}

def SecOk (E : Env) (k : FKey) (g : G2) (n : Nat) (R : Par) (a : Sec) : Prop :=
  (R.kind = .keygen → (∀ m, m < 4480 → a.p m = 0) ∧ a.p 4480 = 1 ∧ a.p 4481 = 1 ∧ (∀ m, m < 12 → a.p (4482 + m) = (k.sd m : FP)) ∧
    a.q = g.s.vq) ∧
  (R.kind = .batch → a = visB R.K (g.s.yk n) (g.d n).sh ∧ g.s.ws n = wsOf E k (g.bat R n) ∧ ∀ b s, ((g.d n).nonceKit b).r s < 16291530649)
noncomputable abbrev famP (R : Par) (ω : Om) (t : RunSt) (x : Fix) (i : Id) : Sec :=
  (famKB R ω t x i).add (R.priv (R.viewAt (fun _ => 0, ω.2) t i) i)
def KB (E : Env) (k : FKey) (h : VH) (g : G2) (n : Nat) (R : Par) (ω : Om) (t : RunSt) (x : Fix) : Prop :=
  (∀ i cs, h.Passed n i cs → g.s.v.out n i = famP R ω t x i) ∧ x.lt = (fun _ => 0) ∧
    ∃ a, FitS R.f (R.hon R.S) (famKB R ω t x) a ∧ SecOk E k g n R a
/-- What the game keeps of run m beside the vault is the same. -/
def Same (g g' : G2) (m : Nat) : Prop :=
  g.s.yk m = g'.s.yk m ∧ g.d m = g'.d m ∧ g.s.ws m = g'.s.ws m ∧ g.xk m = g'.xk m ∧ g.lt m = g'.lt m
theorem SecOk.same {m R a} (c : SecOk E k g1 m R a) (s : Same g' g1 m) (v : g'.s.vq = g1.s.vq) : SecOk E k g' m R a := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := s
  unfold SecOk G2.bat; rw [o1, o2, o3, o4, o5, v]; exact c
def RS (h : VH) (g : G2) (n : Nat) (R : Par) (ω : Om) (t : RunSt) : Prop := ∀ i cs, h.Passed n i cs →
  g.s.v.out n i = famR R ω t i ∧ (∀ m, (R.kappa t).p m = 0) ∧
  FitS R.f' (R.hon R.N) (fun j => (stored .reshare (famR R ω t j) (cs.getD 2 .nil).sum).sec) (R.kappa t)

theorem vis_set (hV : Vis E k h g1) {n : Nat} {R ω t fx t' fx'} (r : g1.s.runs[n]? = some (R, ω, t, fx))
    (hr : g'.s.runs = g1.s.runs.set n (R, ω, t', fx')) (lin : ∀ m ∈ g'.s.lin, m ≠ n → m ∈ g1.s.lin)
    (ka : g'.s.lin ≠ [] → g'.s.sd = k.sd) (up : ∀ m ∈ g1.s.lin, m ∈ g'.s.lin) (vq : g1.s.lin ≠ [] → g'.s.vq = g1.s.vq)
    (sf : ∀ n i w v, h.Formed n i w v → h'.Formed n i w v)
    (oth : ∀ m, m ≠ n → g'.s.v.out m = g1.s.v.out m ∧ Same g' g1 m)
    (ps : ∀ m i cs, m ≠ n → h'.Passed m i cs → h.Passed m i cs)
    (st : ∀ m ∈ g'.s.lin, ∀ i p k' d, h'.Stored m i p k' d → m ∈ g1.s.lin ∧ h.Stored m i p k' d)
    (kb : n ∈ g'.s.lin → ∀ x, fx' = some x → KB E k h' g' n R ω t' x)
    (rs : n ∈ g'.s.lin → R.kind = .reshare → RS h' g' n R ω t') : Vis E k h' g' := by
  have hn := (List.getElem?_eq_some_iff.1 r).1
  refine ⟨ka, fun m hm R1 ω1 t1 x r1 => ?_, fun m hm R1 ω1 t1 fx1 r1 c => ?_,
    fun m hm i p k' d s =>
      let ⟨a, b⟩ := hV.key m (st m hm i p k' d s).1 i p k' d (st m hm i p k' d s).2
      ⟨keyAt_mono a up (vq (List.ne_nil_of_mem (st m hm i p k' d s).1)) sf, b⟩⟩
  · by_cases e : m = n
    · subst e; rw [hr, List.getElem?_set_self hn] at r1; cases r1; exact kb hm x rfl
    · rw [hr, List.getElem?_set_ne (Ne.symm e)] at r1
      obtain ⟨a, b, c, d, f⟩ := hV.kb m (lin m hm e) R1 ω1 t1 x r1
      obtain ⟨o1, o2⟩ := oth m e
      rw [o1]
      exact ⟨fun i cs p => a i cs (ps m i cs e p), b, c, d, SecOk.same (E := E) f o2 (vq (List.ne_nil_of_mem (lin m hm e)))⟩
  · by_cases e : m = n
    · subst e; rw [hr, List.getElem?_set_self hn] at r1; cases r1; exact rs hm c
    · rw [hr, List.getElem?_set_ne (Ne.symm e)] at r1
      rw [(oth m e).1]
      exact fun i cs p => hV.rs m (lin m hm e) R1 ω1 t1 fx1 r1 c i cs (ps m i cs e p)

theorem keep_np (s : SSt) (n i R ω) {y : RunOut × RunSt × Option Fix} (c : ¬ IsPass y.1) :
    keep s n i R ω y = (.out y.1, { s with runs := s.runs.set n (R, ω, y.2) }) := by
  obtain ⟨o, y⟩ := y
  cases o <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ c
theorem keep_pass (s : SSt) (n i R ω) {y : RunOut × RunSt × Option Fix} {o cs f} (c : y.1 = .pass o cs f) :
    keep s n i R ω y = (.out (.pass Vec.nil.sec cs f),
      { s with runs := s.runs.set n (R, ω, y.2), v := { s.v with out := upd2 s.v.out n i o } }) := by
  obtain ⟨o', y⟩ := y
  cases c; rfl
theorem passed_np {q : VQ} {o : RunOut} (c : ¬ IsPass o) {m i cs} (p : VH.Passed ((q, .out o) :: h) m i cs) : h.Passed m i cs := by
  rcases passed_cons.1 p with ⟨_, _, _, _, e⟩ | p
  · cases e; exact absurd ⟨_, _, _, rfl⟩ c
  · exact p
theorem upd2_run {β : Type} (o : Nat → Id → β) (n i b) {m} (e : m ≠ n) : upd2 o n i b m = o m :=
  funext fun _ => upd2_ne o b fun c => e c.1

structure Acts (g g1 : G2) (q : VQ) (n : Nat) (x : RunIn) : Prop where
  runs : g1.s.runs = g.s.runs
  rep : ∀ i y, x = .reply i y → q = .reply n i y ∧ g1 = g
  ns : ∀ m i p k d, q ≠ .store m i p k d

theorem Acts.stored {q n x} (A : Acts g g1 q n x) {a m i p k' d} (s : VH.Stored ((q, a) :: h) m i p k' d) :
    h.Stored m i p k' d := (stored_cons.1 s).resolve_left (A.ns _ _ _ _ _)

theorem vis_kb (hB : Base E cap k j h g) (hV : Vis E k h g1) {q} {n : Nat} {x R ω t fx} (A : Acts g g1 q n x)
    (r : g1.s.runs[n]? = some (R, ω, t, fx)) (nr : R.kind ≠ .reshare) (g0 : G2) {law y} (sy : (R.stepKB ω t law fx x).Supp y)
    (e1 : g0.s.runs = g1.s.runs) (e2 : g0.s.v = g1.s.v) (lin : ∀ m ∈ g0.s.lin, m ≠ n → m ∈ g1.s.lin)
    (ka : g0.s.lin ≠ [] → g0.s.sd = k.sd) (up : ∀ m ∈ g1.s.lin, m ∈ g0.s.lin) (vq : g1.s.lin ≠ [] → g0.s.vq = g1.s.vq)
    (oth : ∀ m, m ≠ n → Same g0 g1 m)
    (old : fx.isSome → n ∈ g0.s.lin → n ∈ g1.s.lin ∧ Same g0 g1 n)
    (new : fx = none → n ∈ g0.s.lin → ∀ o cs f, (R.step ω t x).1 = .pass o cs f → ∀ d,
      (law (cs.take (R.k + 6)) (secOf (R.hon R.S) (R.outAt ω (R.step ω t x).2 (cs.take (R.k + 6))))).Supp d → SecOk E k g0 n R d.1 ∧ d.2.2 = fun _ => 0) :
    Vis E k ((q, (keep g0.s n (Par.actor x) R ω y).1) :: h) { g0 with s := (keep g0.s n (Par.actor x) R ω y).2 } := by
  have rg := A.runs ▸ r
  have ok := hB.eng n R ω t fx rg
  have fixp := (hB.fix n R ω t fx rg).2.1 nr
  have st : ∀ a, ∀ m ∈ g0.s.lin, ∀ i p k' d, VH.Stored ((q, a) :: h) m i p k' d → m ∈ g1.s.lin ∧ h.Stored m i p k' d :=
    fun a m hm i p k' d s => ⟨by
      by_cases e : m = n
      · subst e
        obtain ⟨_, cs, _, ps, _⟩ := stored_facts hB.legal (A.stored s)
        exact (old (fixp.2 ⟨i, cs, ps⟩) hm).1
      · exact lin m hm e, A.stored s⟩
  have hS : ∀ {i cs}, h.Passed n i cs → i ∈ R.hon R.S := fun p => by have := passed_hon hB rg p; rwa [if_neg nr] at this
  have keepKB : ∀ z, fx = some z → n ∈ g0.s.lin → (∀ i cs, h.Passed n i cs → g1.s.v.out n i = famP R ω (R.step ω t x).2 z i) ∧
      z.lt = (fun _ => 0) ∧ ∃ a, FitS R.f (R.hon R.S) (famKB R ω (R.step ω t x).2 z) a ∧ SecOk E k g0 n R a := by
    rintro z rfl hn
    obtain ⟨o1, o2⟩ := old rfl hn
    obtain ⟨i0, cs0, p0⟩ := fixp.1 rfl
    have stab : ∀ i ∈ R.hon R.S, famKB R ω (R.step ω t x).2 z i = famKB R ω t z i := fun i hi => by
      unfold famKB; rw [outAt_step ok (passed_all hB rg p0 i (hon_S_places hi)) (passed_full hB rg p0 i (hon_S_places hi))]
    obtain ⟨b1, b0, a, b2, b3⟩ := hV.kb n o1 R ω t z r
    refine ⟨fun i cs p => ?_, b0, a, FitS.congr b2 stab, SecOk.same (E := E) b3 o2 (vq (List.ne_nil_of_mem o1))⟩
    unfold famP
    rw [stab i (hS p), b1 i cs p, viewAt_join (t := t) (step_join_eq (passed_all hB rg p0 i (hon_S_places (hS p))).1)]
  obtain ⟨y1, sy⟩ := stepKB_supp sy
  rcases sy with ⟨c, y2, y3⟩ | ⟨o, cs, f, z, c, y2, y3, y4, sy⟩
  · rw [keep_np _ _ _ _ _ (y2 ▸ c)]
    refine vis_set hV (t' := y.2.1) (fx' := y.2.2) r (by rw [← e1]) lin ka up vq (fun _ _ _ _ f => List.mem_cons_of_mem _ f) (fun m e => ⟨by rw [← e2], oth m e⟩)
      (fun m i cs _ p => passed_np (y2 ▸ c) p) (st _) (fun hn z e => ?_) fun _ c => absurd c nr
    obtain ⟨b1, b2⟩ := keepKB z (y3 ▸ e) hn
    rw [y1]
    exact ⟨fun i cs p => by rw [← b1 i cs (passed_np (y2 ▸ c) p), ← e2], b2⟩
  · obtain ⟨i, y0, J, rfl, -⟩ := step_pass c
    obtain ⟨rfl, -⟩ := A.rep i y0 rfl
    rw [keep_pass _ _ _ _ _ y4]
    refine vis_set hV (t' := y.2.1) (fx' := y.2.2) r (by rw [← e1]) lin ka up vq (fun _ _ _ _ f => List.mem_cons_of_mem _ f)
      (fun m e => ⟨by rw [← e2]; exact upd2_run _ _ _ _ e, oth m e⟩)
      (fun m i' cs' e p => (passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl) (st _)
      (fun hn z' e => ?_) fun _ c => absurd c nr
    rw [y2] at e; cases e
    rw [y1]
    have out : z.lt = (fun _ => 0) → (∀ i' cs', h.Passed n i' cs' → g1.s.v.out n i' = famP R ω (R.step ω t (.reply i y0)).2 z i') →
        ∀ i' cs', VH.Passed ((VQ.reply n i y0, VA.out (.pass Vec.nil.sec cs
          (if i = R.i0 then ⟨f.p.zipIdx.map fun y => y.1 + z.lead y.2, f.q⟩ else f))) :: h) n i' cs' →
        upd2 g0.s.v.out n i ((famKB R ω (R.step ω t (.reply i y0)).2 z i).add
          (R.priv (R.viewAt (z.lt, ω.2) (R.step ω t (.reply i y0)).2 i) i)) n i' = famP R ω (R.step ω t (.reply i y0)).2 z i' := by
      intro lt b i' cs' p
      by_cases e : i' = i
      · rw [e, upd2_self, lt]
      · rw [upd2_ne _ _ fun c => e c.2, e2]
        exact b i' cs' ((passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl)
    rcases sy with e | ⟨e, ft, d, sd, mv, -, lt⟩
    · obtain ⟨b1, b2⟩ := keepKB z e hn
      exact ⟨out b2.1 b1, b2⟩
    · have nw := new e hn o cs f c d (by rw [y3]; exact sd)
      refine ⟨out (lt.trans nw.2) fun i' cs' p => ?_, lt.trans nw.2, d.1, ?_, nw.1⟩
      · have := fixp.2 ⟨i', cs', p⟩; rw [e] at this; cases this
      · have := FitS.add ft (fitS_at (ok_of_run hB rg).S_cor (R.hon R.S) z.mv)
        rw [mv, show ∀ a : Sec, a.add (d.1.sub a) = d.1 from fun a => Sec.ext'
          (fun m => by show a.p m + (d.1.p m - a.p m) = _; grind) fun m => by show a.q m + (d.1.q m - a.q m) = _; grind,
          ← mv] at this
        exact this

end E2E.PB.Tr
