import MoulinUnaided.Proof.Box.GateAlg
import MoulinUnaided.Proof.Box.GateGrow
import MoulinUnaided.Proof.Box.GateMakeRun
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {N : Named G} {h : Party G} {o : KeygenOut G (Sh G)}

def lineKeys : (Ln → Moulin.F) ≃ (Fin 4 → Moulin.F) × (Fin 7 → Moulin.F) × Moulin.F × (Fin 256 × Fin 2 → Moulin.F) where
  toFun α := (fun i => α (.inl i), fun i => α (.inr (.inl i)), α (.inr (.inr (.inl ()))), fun i => α (.inr (.inr (.inr i))))
  invFun x := Sum.elim x.1 (Sum.elim x.2.1 (Sum.elim (fun _ => x.2.2.1) x.2.2.2))
  left_inv _ := funext fun | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => rfl
  right_inv _ := rfl
abbrev Idle := (Fin 982 → Moulin.F) × Moulin.F × (Tn → Keys × Moulin.F)
def freeMake (z : Conversion Fp) (wb : Fin 21 → ℤ) (g : Omega → Weights) :
    Signs × Omega × Proof.Quotient × OwnM × (Fin 3 → Fp) × Rest ≃ (FreeM × (Fin 127 → Mv Fq)) × Idle where
  toFun x := let y := x.2.2.2.2.2; let α := lineKeys y.2.2.1
    (((x.1, x.2.2.1, x.2.2.2.2.1, y.1, (maskB z wb x.2.2.2.1.1, rowed 4 3 Fp x.2.1, α.2.1, α.1), α.2.2),
      freeQ (g x.2.1) (y.2.1, x.2.2.2.1.2)), y.2.2.2)
  invFun x := let a := x.1.1.2.2.2.2; let ω := (rowed 4 3 Fp).symm a.1.2.1; let ψ := (freeQ (g ω)).symm x.1.2
    (x.1.1.1, ω, x.1.1.2.1, ((maskB z wb).symm a.1.1, ψ.2), x.1.1.2.2.1, x.1.1.2.2.2.1, ψ.1,
      lineKeys.symm (a.1.2.2.2, a.1.2.2.1, a.2), x.2)
  left_inv x := by simp only [Equiv.symm_apply_apply, Prod.mk.eta]
  right_inv x := by simp only [Equiv.apply_symm_apply, Prod.mk.eta]

theorem grows_make (f : D.Facts O) (n : Noises G) (e wm ω wb qm x tk y) :
    Grows O D n (bothMake O D N h o e wm ω wb qm x).2 (setRest (setTk n D.1.s.made tk) D.1.s.runs.length y)
      (.keygen D.1.s.made N.ρ N.rid) where
  runs := rfl
  member _ hr := update_of_ne hr _ _
  waves := rfl
  held _ hr := update_of_ne hr _ _
  started := started_lt f
  known r u hu := by
    have h1 : u.of < D.2.length := (f.runs r u hu).lt
    have h2 : u.of ≠ D.1.s.made := (h1.trans_eq f.counts.1).ne
    have e : (bothMake O D N h o e wm ω wb qm x).2.holder u.of = D.holder u.of :=
      (holder_ne (m' := D.1) h2 _).trans (holder_append h1 _)
    exact known_ext (by rw [e]) (by rw [e]) (fun _ => by rw [e]) ((setRest_tk _ _).trans (setTk_ne _ h2 _))
      (update_of_ne (lt_of_run hu).ne _ _) rfl
  rest _ hr := (setRest_ne _ hr _).trans (setTk_rest _ _)
theorem known_make (f : D.Facts O) (hlt : D.1.s.made < G.runs) (n : Noises G) (e wm ω wb qm x tk y) :
    let r := D.1.s.runs.length; let D' := (bothMake O D N h o e wm ω wb qm x).2; let row := (G.cls N.ρ).row
    let b := Proof.bits row (keyOf e)
    D'.known O (setRest (setTk n D.1.s.made tk) r y) r (.keygen D.1.s.made N.ρ N.rid) = ⟨row, keyOf e, qm, tk,
      ⟨0, ω, (o.move.map (stand (G.on N.ρ) h)).told (shows O (keyOf e) N.rid wm ω wb) x.1, elem ![bitVals b 0, bitVals b 1, 0],
        opened (O (.a (rhoOf ω))) (keyOf e) qm⟩, O (.a (rhoOf ω)), O (.tie N.rid ω), D'.try D.1.s.made r, D'.1.notes r⟩ := by
  intro r D' row b
  have h1 : D'.holder D.1.s.made = _ := holder_set (by simp [← f.counts.1]) _
  have h2 : D'.1.told r = _ := update_self _ _ _
  have h3 : (nth (setRest (setTk n D.1.s.made tk) r y) D.1.s.made).1 = tk := (setRest_tk _ _).trans (setTk_tk _ hlt _)
  unfold Duo.known Noise.tk Run.of
  dsimp only
  rw [h1, h2, h3]
  rfl
theorem made_lead (hM : Meets) (row : Proof.Row) (s : Pair) (qm tk b Tz A τ note) (n : Noise) (run : Run G) (z : Conversion Fp) (t : Image Fp)
    {v : Moved} (u : Fin 21 → Fp) {wb : Fin 21 → ℤ} (hX : v.Xi = weigh v.g s.1 + wb) :
    (Known.mk row s qm tk ⟨0, v.ω, z.told v u, b, Tz⟩ A v.g τ note).member n run
      ⟨[], .made (z.aim v 0 u) (t.aim A (Proof.bits row s) (opened A s qm))⟩ =
    ⟨[], .made (z.plus (modP s).1 (maskB z wb u) (rowed 4 3 Fp v.ω) (lineKeys n.α).2.1 (lineKeys n.α).1)
      (t.plus row s qm (lineKeys n.α).2.2.1 (lineKeys n.α).2.2.2)⟩ := by
  have h1 := move_aim (.mk row s qm tk ⟨0, v.ω, z.told v u, b, Tz⟩ A v.g τ note) n z u rfl rfl rfl hX
  have h2 := tee_aim (.mk row s qm tk ⟨0, v.ω, z.told v u, b, Tz⟩ A v.g τ note) n hM t
  rw [Known.base] at h1
  dsimp only at h1
  rw [first_zero, sub_zero] at h1
  exact congrArg (PartyRun.mk []) (congrArg₂ Stage.made h1 h2)
theorem make_point (hM : Meets) (f : D.Facts O) (hc : D.1.s.canKeygen N = some (h, o)) (n : Noises G) (wm wb e ω qm)
    (x : OwnM) (tk) (y : Rest) : let α := lineKeys y.2.2.1; let b := bothMake O D N h o e wm ω wb qm x
    realMake (D.plus O n) N o
      (drawnMake N h o (e, qm, tk, y.1, (maskB (o.move.map (stand (G.on N.ρ) h)) wb x.1, rowed 4 3 Fp ω, α.2.1, α.1), α.2.2))
      (loosed N h wm wb (freeQ (O (.tie N.rid ω)) (y.2.1, x.2))) =
      (b.1, b.2.plus O (setRest (setTk n D.1.s.made tk) D.1.s.runs.length y)) := by
  intro α b
  obtain ⟨h1, -, h2, -⟩ := canMake_some hc
  have hh := mem_sdiff.1 (lead_mem h1)
  have hr : D.1.s.runs.length < G.runs := by have := f.counts; unfold Setup.runs; omega
  have hK := known_make (N := N) (h := h) (o := o) f (by unfold Setup.runs; omega) n e wm ω wb qm x tk y
  have hy := setRest_rest (setTk n D.1.s.made tk) hr y
  refine Prod.ext (congrArg some (funext fun j => if_congr Iff.rfl (congrArg (fun v => some (First.mk 0 (fun _ => none) v)) ?_) rfl))
    ((grows_make f n e wm ω wb qm x tk y).plus (fun _ hr => update_of_ne hr _ _) (fun _ hr => update_of_ne hr _ _)
      (fun j => ?_) fun j => ?_)
  · simp only [drawnMake, loosed]
    split_ifs with hj
    · subst hj
      rw [update_self, ← sub_zero (modP _).1]
      exact sent_plus _ _ 0 x.1 wb _ _ _ rfl
    · rw [update_of_ne hj]
  · refine (congrFun (update_self _ _ _) j).trans ?_
    have e1 : b.2.1.s.place D.1.s.runs.length j = _ := congrFun (update_self _ _ _) j
    rw [e1, show lead (Run.keygen D.1.s.made N.ρ N.rid).parties = some h from h1, hK, member_rest _ (v := (0, y)) hy]
    by_cases hj : j = h
    · subst hj
      simp only [drawnMake, if_true, if_neg hh.2, if_pos hh.1]
      exact (made_lead hM _ _ _ _ _ _ _ _ _ (0, y) _ _ _ (v := shows O (keyOf e) N.rid wm ω wb) x.1 rfl).symm
    · simp only [drawnMake, if_neg hj, Option.some.injEq, if_neg (Ne.symm hj)]
  · refine (congrFun (update_self _ _ _) j).trans ?_
    have e1 : b.2.1.s.held D.1.s.runs.length j = _ := congrFun (update_self _ _ _) j
    rw [e1, hK, Known.held_congr _ (v := (0, y)) (congrArg (·.1) hy) (congrArg (·.2.1) hy)]
    exact Prod.ext ((congrArg (_ + curve Fp N.ρ · y.1 j) (sub_eq_add_neg _ _)).trans (held_key _ _ _ _ _ j))
      (held_loose N hh.1 (v := shows O (keyOf e) N.rid wm ω wb) rfl rfl y.2.1 x.2 j)
theorem order_make {α β γ δ ε ζ η : Type} (p : PMF α) (p' : PMF β) (p'' : PMF γ) (q' : PMF δ) (r : PMF ε) (s : PMF ζ) (t : PMF η)
    (g : α → β → γ → δ → ε → ζ → η → ℝ≥0∞) :
    (avg p fun a => avg p' fun b => avg p'' fun c => avg q' fun d => avg r fun e => avg s fun x => avg t fun y => g a b c d e x y) =
      avg t fun y => avg p' fun b => avg q' fun d => avg p fun a => avg p'' fun c => avg r fun e => avg s fun x =>
        g a b c d e x y := by
  simp only [mean_comm _ q']
  simp only [mean_comm _ p']
  simp only [mean_comm _ t]
theorem order_free {α β γ δ : Type} (p : PMF α) (p' : PMF β) (p'' : PMF γ) (q' : PMF δ) (g : α → β → γ → δ → ℝ≥0∞) :
    (avg p fun a => avg p' fun b => avg p'' fun c => avg q' fun d => g a b c d) =
      avg p' fun b => avg p'' fun c => avg p fun a => avg q' fun d => g a b c d := by
  simp only [mean_comm _ p'']
  simp only [mean_comm _ p']
end MoulinUnaided.Box.Gate

namespace MoulinUnaided.Box
open MoulinUnaided.Box.Gate Shared.Games Common
theorem couplesMake (hM : KeygenGives) (hL : WideGives) (hT : Meets) : CouplesMake := fun G O D hG f N F _ => by
  refine le_add_right (le_of_eq ?_)
  cases hc : D.1.s.canKeygen N with
  | none => rw [both_make_none hc]; exact congrArg _ (funext fun n => answer_make_none (s := D.plus O n) hc F)
  | some x =>
    obtain ⟨h, o⟩ := x
    have h2 := (canMake_some hc).2.2.1
    have hr : D.1.s.runs.length < G.runs := by have := f.counts; unfold Setup.runs; omega
    have hm : D.1.s.made < G.runs := by unfold Setup.runs; omega
    refine Eq.trans ?_ (congrArg (avg _) (funext fun r => (redraw_rest hr _).trans (redraw_tk hm _))).symm
    rw [both_make f hc, order_make]
    refine congrArg _ (funext fun n => ?_)
    rw [answer_make (s := D.plus O n) hM hL hG hc, order_free]
    refine congrArg _ (funext fun wm => congrArg _ (funext fun wb => ?_))
    simp only [mean_join]
    exact mean_via (freeMake (o.move.map (stand (G.on N.ρ) h)) wb fun ω => O (.tie N.rid ω))
      fun x => congrArg F (make_point hT f hc n wm wb _ _ _ _ _ _)
end MoulinUnaided.Box
