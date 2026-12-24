import Model.PB.Eng
import Model.PB.Supp
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Skel.Dist

attribute [local irreducible] Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step

variable {R : Par} {ω : Om} {t t' : RunSt} {x : RunIn}

theorem rekey_join (t : RunSt) (g : Id → Vec) (j : Id) : (Par.rekey t g).join j = (t.join j).map fun J => { J with key := g j } := rfl
theorem rekey_isSome (t : RunSt) (g : Id → Vec) (j : Id) : ((Par.rekey t g).join j).isSome = (t.join j).isSome := by
  rw [rekey_join]; cases t.join j <;> rfl
theorem rekey_none {g : Id → Vec} {j : Id} : (Par.rekey t g).join j = none ↔ t.join j = none := by
  rw [rekey_join]; cases t.join j <;> simp
@[simp] theorem rekey_tr (t : RunSt) (g : Id → Vec) : (Par.rekey t g).tr = t.tr := rfl
@[simp] theorem rekey_tags (t : RunSt) (g : Id → Vec) : (Par.rekey t g).tags = t.tags := rfl
theorem engOk_rekey (g : Id → Vec) : EngOk R (Par.rekey t g) ↔ EngOk R t := by
  constructor <;> intro ok
  · exact ⟨fun i h => ok.fresh i (rekey_none.2 h), fun i h => ok.joined i (by rw [rekey_isSome]; exact h),
      fun g hg => by have := ok.tags g hg; rw [rekey_isSome] at this; exact this, ok.len,
      fun i s h j hj => by have := ok.all i s h j hj; rw [rekey_isSome] at this; exact this,
      fun i s J e => ok.link i s { J with key := g i } (by rw [rekey_join, e]; rfl), ok.held⟩
  · exact ⟨fun i h => ok.fresh i (rekey_none.1 h), fun i h => ok.joined i (by rw [rekey_isSome] at h; exact h),
      fun g hg => by rw [rekey_isSome]; exact ok.tags g hg, ok.len, fun i s h j hj => by rw [rekey_isSome]; exact ok.all i s h j hj,
      fun i s J e => by
        rw [rekey_join] at e
        cases c : t.join i with
        | none => rw [c] at e; cases e
        | some J0 => rw [c] at e; cases e; exact ok.link i s J0 c,
      ok.held⟩
theorem viewAt_rekey (g : Id → Vec) (j : Id) : R.viewAt ω (Par.rekey t g) j = R.viewAt ω t j := by
  unfold Par.viewAt; rw [rekey_join]; cases t.join j <;> rfl
theorem viewAt_join {j} (e : t'.join j = t.join j) : R.viewAt ω t' j = R.viewAt ω t j := by unfold Par.viewAt; rw [e]
theorem viewAt_some {j J} (e : t.join j = some J) : R.viewAt ω t j = view R.C ω j J := by unfold Par.viewAt; rw [e]; rfl
theorem shP_head (v : View) (i : Id) {tr tr' : List Reply} (e : tr.headD .nil = tr'.headD .nil) :
    R.shP v i tr = R.shP v i tr' ∧ R.shQ v i tr = R.shQ v i tr' := by
  constructor <;> funext n <;> cases n <;> simp only [Par.shP, Par.shQ, e]
theorem outAt_congr (cs : List Common) {j} (e1 : R.viewAt ω t' j = R.viewAt ω t j)
    (e2 : (t'.tr j).headD .nil = (t.tr j).headD .nil) (e3 : R.kind = .batch → (t'.tr j).getD 4 .nil = (t.tr j).getD 4 .nil) :
    R.outAt ω t' cs j = R.outAt ω t cs j := by
  unfold Par.outAt
  by_cases p : R.kind = .batch
  · have a : R.onW (R.viewAt ω t j) j (t'.tr j) = R.onW (R.viewAt ω t j) j (t.tr j) := by
      funext n; simp only [Par.onW, e2, e3 p]
    have b : R.onQ (R.viewAt ω t j) j (t'.tr j) = R.onQ (R.viewAt ω t j) j (t.tr j) := by
      funext n; simp only [Par.onQ, e2]
    simp only [e1, (shP_head _ j e2).1, (shP_head _ j e2).2, a, b]
  · cases c : R.kind
    all_goals first | exact absurd c p | simp only [e1, (shP_head _ j e2).1, (shP_head _ j e2).2]
theorem outAt_rekey (g : Id → Vec) : R.outAt ω (Par.rekey t g) = R.outAt ω t := by
  funext cs j; exact outAt_congr cs (viewAt_rekey g j) rfl fun _ => rfl
theorem viewAt_step {j} (h : (t.join j).isSome) : R.viewAt ω (R.step ω t x).2 j = R.viewAt ω t j := viewAt_join (step_join_eq h)
theorem outAt_step (ok : EngOk R t) {j} (h : (t.join j).isSome ∧ t.tr j ≠ []) (hp : R.kind = .batch → 5 ≤ (t.tr j).length)
    (cs : List Common) : R.outAt ω (R.step ω t x).2 cs j = R.outAt ω t cs j :=
  outAt_congr cs (viewAt_step h.1) (step_head ok h.2) fun p => step_getD ok (hp p)
theorem outAt_reshare (hk : R.kind = .reshare) (cs cs' : List Common) : R.outAt ω t cs = R.outAt ω t cs' := by
  funext j; unfold Par.outAt; simp only [hk]
theorem out_eq_outAt {i J} (e : t.join i = some J) (hk : R.kind ≠ .batch) :
    R.out (view R.C ω i J) i (t.tr i) = R.outAt ω t ((t.tr i).map (·.com)) i := by
  unfold Par.out Par.outAt; rw [viewAt_some e]; cases c : R.kind <;> first | rfl | exact absurd c hk

theorem stepKB_supp {law fx y} (h : (R.stepKB ω t law fx x).Supp y) : y.2.1 = (R.step ω t x).2 ∧
    ((¬ IsPass (R.step ω t x).1 ∧ y.1 = (R.step ω t x).1 ∧ y.2.2 = fx) ∨ ∃ o cs f z, (R.step ω t x).1 = .pass o cs f ∧
      y.2.2 = some z ∧ cs.take (R.k + 6) = z.cs ∧ y.1 = R.moved ω (R.step ω t x).2 z (Par.actor x) cs f ∧ (fx = some z ∨
        (fx = none ∧ FitS R.f (R.hon R.S) (R.outAt ω (R.step ω t x).2 z.cs) (secOf (R.hon R.S) (R.outAt ω (R.step ω t x).2 z.cs)) ∧
          ∃ d, (law z.cs (secOf (R.hon R.S) (R.outAt ω (R.step ω t x).2 z.cs))).Supp d ∧
            z.mv = d.1.sub (secOf (R.hon R.S) (R.outAt ω (R.step ω t x).2 z.cs)) ∧ z.lead = d.2.1 ∧ z.lt = d.2.2))) := by
  unfold Par.stepKB at h
  simp only [] at h
  split at h
  · rename_i o cs f e
    split at h
    · rename_i c
      obtain ⟨d, hd, rfl⟩ := supp_map h
      exact ⟨rfl, .inr ⟨o, cs, f, _, e, rfl, rfl, rfl, .inr ⟨rfl, c, d, hd, rfl, rfl, rfl⟩⟩⟩
    · exact (supp_zero h).elim
  · rename_i o cs f z e
    split at h
    · rename_i c
      rw [supp_pure h]
      exact ⟨rfl, .inr ⟨o, cs, f, z, e, rfl, c, rfl, .inl rfl⟩⟩
    · exact (supp_zero h).elim
  · rename_i fx _ _ n1 n2
    rw [supp_pure h]
    refine ⟨rfl, .inl ⟨?_, rfl, rfl⟩⟩
    rintro ⟨o, cs, f, e⟩
    cases fx with
    | none => exact n1 o cs f e rfl
    | some z => exact n2 o cs f z e rfl
noncomputable def zkey (R : Par) (t : RunSt) (j : Id) : Vec := ((Par.keyAt t j).sub ((R.kappa t).at R.cOld j)).vec
noncomputable def rawR (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : RunOut × RunSt := R.step ω (Par.rekey t (zkey R t)) x
noncomputable def nextR (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : RunSt :=
  Par.rekey (rawR R ω t x).2 fun j => (((t.join j).orElse fun _ => (rawR R ω t x).2.join j).map Join.key).getD Vec.nil
theorem stepR_supp {y} (h : (R.stepR ω t x).Supp y) : y.2 = nextR R ω t x ∧
    ((¬ IsPass (rawR R ω t x).1 ∧ y.1 = (rawR R ω t x).1) ∨ ∃ o cs f, (rawR R ω t x).1 = .pass o cs f ∧
      y.1 = .pass (o.add ((R.kappa t).at R.cNew (Par.actor x))) cs f ∧
      (FitS R.f (R.hon R.S) (fun j => (zkey R t j).sec) .zero → FitS R.f' (R.hon R.N)
        (fun j => (stored .reshare (R.outAt ω (rawR R ω t x).2 cs j) (cs.getD 2 .nil).sum).sec) .zero)) := by
  unfold Par.stepR at h
  simp only [] at h
  split at h
  · rename_i o cs f e
    split at h
    · rename_i c
      rw [supp_pure h]
      exact ⟨rfl, .inr ⟨o, cs, f, e, rfl, c⟩⟩
    · exact (supp_zero h).elim
  · rename_i n1
    rw [supp_pure h]
    exact ⟨rfl, .inl ⟨fun ⟨o, cs, f, e⟩ => n1 o cs f e, rfl⟩⟩
theorem nextR_ok (ok : EngOk R t) : EngOk R (nextR R ω t x) := (engOk_rekey _).2 (step_ok ((engOk_rekey _).2 ok))
theorem nextR_join_some {j J} (h : t.join j = some J) : (nextR R ω t x).join j = some J := by
  unfold nextR rawR
  rw [rekey_join, step_join_some (J := { J with key := zkey R t j }) (by rw [rekey_join, h]; rfl), h]; rfl
theorem nextR_join_none {j} (h : t.join j = none) : (nextR R ω t x).join j = (rawR R ω t x).2.join j := by
  unfold nextR
  rw [rekey_join, h]; cases (rawR R ω t x).2.join j <;> rfl
theorem nextR_join_cases (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : ((nextR R ω t x).join = t.join ∧
      ∀ i J, x = .join i J → ¬ (i ∈ R.places ∧ R.C i = false ∧ t.join i = none)) ∨
    ∃ i J, x = .join i J ∧ i ∈ R.places ∧ R.C i = false ∧ t.join i = none ∧ (nextR R ω t x).join = E2E.upd t.join i (some J) := by
  rcases step_join_cases R ω (Par.rekey t (zkey R t)) x with c | ⟨i, J, c1, c2, c3, c4, c5⟩
  · refine .inl ⟨funext fun j => ?_, fun i J e z => c.2 i J e ⟨z.1, z.2.1, rekey_none.2 z.2.2⟩⟩
    cases e : t.join j with
    | some J => exact nextR_join_some e
    | none => rw [nextR_join_none e, rawR, c.1, rekey_none.2 e]
  · refine .inr ⟨i, J, c1, c2, c3, rekey_none.1 c4, funext fun j => ?_⟩
    cases e : t.join j with
    | some J' => rw [nextR_join_some e, upd_ne _ _ (fun z => by rw [z, rekey_none.1 c4] at e; cases e), e]
    | none =>
      rw [nextR_join_none e, rawR, c5]
      by_cases z : j = i
      · subst z; simp
      · rw [upd_ne _ _ z, upd_ne _ _ z, rekey_none.2 e, e]
theorem outAt_nextR (hk : R.kind = .reshare) (ok : EngOk R t) {j} (h : (t.join j).isSome ∧ t.tr j ≠ []) (cs : List Common) :
    R.outAt ω (nextR R ω t x) cs j = R.outAt ω t cs j := by
  unfold nextR rawR
  rw [outAt_rekey, outAt_step ((engOk_rekey _).2 ok) ⟨by rw [rekey_isSome]; exact h.1, h.2⟩ fun p => (by rw [hk] at p; cases p), outAt_rekey]
theorem kappa_congr (e : ∀ j ∈ R.hon R.S, t'.join j = t.join j) : R.kappa t' = R.kappa t := by
  unfold Par.kappa secOf
  congr 3 <;> funext n <;> unfold interp <;> apply MM.lsum_congr <;> intro j hj <;> simp only [Par.keyAt, e j hj]
theorem kappa_nextR (h : ∀ j ∈ R.hon R.S, (t.join j).isSome) : R.kappa (nextR R ω t x) = R.kappa t :=
  kappa_congr fun j hj => by
    obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 (h j hj); rw [nextR_join_some e, e]

end E2E.PB
