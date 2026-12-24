import SeedEngine.Proof.PlainBuilt
import SeedEngine.Proof.PlainRun
import SeedEngine.Statement.Ideal

/-! # Streams that differ in the masks of loose places alone -/
noncomputable section
namespace MoulinCores.Run.Star
open Common Finset Function Classical SeedEngine SeedEngine.Setting Setting.Program Proof.Plain
variable {G : Setting} [G.Chosen] {P : G.Program} {L : G.Layout}

variable (P L) in
/-- The streams have the same sources, and the same masks of inputs and kept places. -/
structure Off (t t' : G.Sets → G.Stream) : Prop where
  src : ∀ U, L.src (t U) = L.src (t' U)
  mask : ∀ U p, Keeps P p → P.mask p (t U) = P.mask p (t' U)

section Hands
variable (W : P.Wired L) {h h' : G.Hand} (o : Off P L h.t h'.t) (hv : h.vals = h'.vals) (hc : h.car = h'.car) (hl : h.las = h'.las)
include o hv hc in
theorem kin : Kin L h h' := ⟨o.src, hv, hc⟩
include o hv hc hl in
theorem until_eq {view A} {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Built L view A (fun _ => False) w) (e) : P.wire w none h e = P.wire w none h' e :=
  built_exact (kin o hv hc) hl rfl (fun p _ k => ⟨masked_congr fun U => o.mask U p k, rfl⟩) (fun _ f => f.elim) hw
include W o hv hc hl
theorem form_eq {p S φ} (hp : P.role p = .kept S φ ∨ (∃ how, P.role p = .opened S φ how) ∨ ∃ v, P.role p = .loose S φ v) (e) :
    P.form φ 1 none h e = P.form φ 1 none h' e := by
  have w := W.places p
  unfold WiredAt at w
  refine form_exact ?_
  rcases hp with hp | ⟨how, hp⟩ | ⟨v, hp⟩ <;> rw [hp] at w
  · exact all_mono w fun _ b => until_eq o hv hc hl b _
  · cases how <;> exact all_mono w fun _ b => until_eq o hv hc hl b _
  · exact all_mono w.1 fun _ b => until_eq o hv hc hl b _
theorem truth_eq {p} (hm : P.Loose p → ∀ U, P.mask p (h.t U) = P.mask p (h'.t U)) (x e) : P.truth h x e p = P.truth h' x e p := by
  have w := W.places p
  have m : P.masked p none h = P.masked p none h' := by
    by_cases m : P.Masked p
    · exact masked_congr fun U => (Classical.em (P.Loose p)).elim (hm · U) fun l => o.mask U p ⟨m, l⟩
    · rw [masked_other P none h m, masked_other P none h' m]
  unfold WiredAt at w
  unfold truth
  rw [m]
  split
  · next e' => rw [e'] at w; rw [code_own (kin o hv hc) w]
  · next e' => rw [form_eq W o hv hc hl (.inl e')]
  · next e' => rw [form_eq W o hv hc hl (.inr (.inl ⟨_, e'⟩))]
  · next e' => rw [form_eq W o hv hc hl (.inr (.inr ⟨_, e'⟩))]
  · rfl
theorem run_eq' (x named r) : P.run h x named r = P.run h' x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    rw [run_succ, run_succ, ih]
    split_ifs with _ f
    · exact truth_eq W o hv hc hl (fun ⟨_, _, _, e⟩ => by unfold Formed at f; rw [e] at f; exact f.elim) _ _
    all_goals rfl
theorem summed_eq (e p) : P.summed h e p = P.summed h' e p := by
  have w := W.places p
  unfold WiredAt at w
  unfold summed
  split
  · next e' =>
    rw [e'] at w
    rw [linear_exact fun y hy => ?_]
    have := w.2 y hy
    split_ifs at this <;> exact until_eq o hv hc hl this _
  · rfl
theorem privately_eq (j x e y p) : P.privately j (P.own j h x) e y p = P.privately j (P.own j h' x) e y p := by
  have w := W.places p
  unfold WiredAt at w
  unfold privately
  split
  · next e' => rw [e'] at w; rw [code_own (kin o hv hc) (w.1 j)]
  · rfl
theorem holds_eq (e c) : P.Holds h e c ↔ P.Holds h' e c := forall₃_congr fun j φ hφ => by
  rw [form_exact (all_mono (W.claims c j φ hφ) fun _ b => until_eq o hv hc hl b _)]
theorem gap_eq (e) : P.gap h e = P.gap h' e := funext fun ι => by
  unfold Program.gap num
  rw [until_eq o hv hc hl (W.sides ι)]
  congr 1
  refine sum_congr rfl fun j hj => sum_congr rfl fun l hl' => ?_
  simp only [fun i => until_eq o hv hc hl (W.bits j hj l hl' i)]
theorem out_eq (hm : ∀ p, P.Loose p → ∀ U, P.mask p (h.t U) = P.mask p (h'.t U)) {s n u} (hu : P.out s n = some u) (e) :
    P.wire u.wire none h e = P.wire u.wire none h' e :=
  built_exact (kin o hv hc) hl rfl (fun p _ k => ⟨masked_congr fun U => o.mask U p k, rfl⟩) (fun p _ l => masked_congr (hm p l)) (W.outputs s n u hu).1
end Hands

/-! ## Records -/
variable {B : G.Record} (W : B.req.prog.Wired L) {t t' : G.Sets → G.Stream} (o : Off B.req.prog L t t')
include W o
theorem record_run (x) : B.run t x = B.run t' x := run_eq' W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl _ _ _
theorem record_truth {p} (hm : B.req.prog.Loose p → ∀ U, B.req.prog.mask p (t U) = B.req.prog.mask p (t' U)) (x y) :
    B.req.prog.truth (B.hand t) y (B.run t x) p = B.req.prog.truth (B.hand t') y (B.run t' x) p := by
  rw [record_run W o]; exact truth_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl hm _ _
theorem record_enter (x i r e y offset u) : B.enter t x i r e y offset u = B.enter t' x i r e y offset u := by
  have a : B.req.prog.privately i (B.req.prog.own i (B.hand t) x) e y = B.req.prog.privately i (B.req.prog.own i (B.hand t') x) e y :=
    funext (privately_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl i x e y)
  have d (a) : B.shownTerms t x i r a offset u = B.shownTerms t' x i r a offset u := funext fun p => by
    simp only [Record.shownTerms, record_run W o, summed_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl]
  unfold Record.enter
  simp only [a, d]
  have i₁ (p j v) (e' : B.req.prog.role p = .input j v) : B.req.prog.truth (B.hand t) (fun _ => x) e p = B.req.prog.truth (B.hand t') (fun _ => x) e p :=
    truth_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl (fun ⟨_, _, _, z⟩ => by rw [e'] at z; cases z) _ _
  have i₂ (p j v) (e' : B.req.prog.role p = .note j v) : v (B.req.prog.own i (B.hand t) x) = v (B.req.prog.own i (B.hand t') x) := by
    have w := W.places p
    unfold WiredAt at w
    rw [e'] at w; exact code_own (kin (h := B.hand t) (h' := B.hand t') o rfl rfl) w _ _
  refine Prod.ext (funext fun p => ?_) ?_
  · rcases e' : B.req.prog.role p with _ | _ | _ | _ | _ | _ | _ <;> simp only [e'] <;> first | rfl | rw [i₁ _ _ _ e'] | rw [i₂ _ _ _ e']
  · dsimp only
    congr 1
    funext p
    rcases e' : B.req.prog.role p with _ | _ | _ | _ | _ | _ | _ <;> simp only [e'] <;> first | rfl | rw [i₁ _ _ _ e'] | rw [i₂ _ _ _ e']
theorem record_allows (x e) : B.Allows t x e ↔ B.Allows t' x e := by
  unfold Record.Allows
  simp only [record_run W o, holds_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl, gap_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl]
variable (hm : ∀ p, B.req.prog.Loose p → ∀ U, B.req.prog.mask p (t U) = B.req.prog.mask p (t' U))
include hm
theorem record_outputs (x rid) : B.outputs t x rid = B.outputs t' x rid := funext₂ fun s n => by
  unfold Record.outputs
  rcases hu : B.req.prog.out s n with _ | u
  · rfl
  · simp only [Option.map_some, record_run W o, out_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl hm hu]
theorem record_result (x rid i g got y) : B.result t x rid i g got y = B.result t' x rid i g got y := by
  unfold Record.result
  simp only [record_run W o]
  congr 1
  funext s n
  rcases hu : B.req.prog.out s n with _ | u
  · rfl
  · simp only [Option.map_some, out_eq W (h := B.hand t) (h' := B.hand t') o rfl rfl rfl hm hu]

end MoulinCores.Run.Star
