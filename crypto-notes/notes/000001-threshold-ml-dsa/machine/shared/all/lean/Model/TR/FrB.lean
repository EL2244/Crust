import Model.TR.FrA
import Model.PG.E
import Model.PE.Hist
import Model.PE.OnW
import Model.PF.Prod
namespace E2E.TR.Fr
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
attribute [local irreducible] unifT

theorem swap2 {α β : Type} [FinT α] [FinT β] (σ : α × β → α × β) (inv : ∀ x, σ (σ x) = x) (F : α → β → Rat) :
    (unifT α).E (fun a => (unifT β).E fun b => F a b) =
      (unifT α).E fun a => (unifT β).E fun b => F (σ (a, b)).1 (σ (a, b)).2 := by
  rw [← PE.unifT_prod (fun x : α × β => F x.1 x.2), ← PE.unifT_prod (fun x : α × β => F (σ x).1 (σ x).2)]
  exact (PF.unifT_inj σ (fun a b h => by rw [← inv a, h, inv]) fun x => F x.1 x.2).symm
theorem resample {α β : Type} [FinT α] [FinT β] [Nonempty β] (σ : α × β → α × β) (inv : ∀ x, σ (σ x) = x) (F : α → Rat) :
    (unifT α).E F = (unifT α).E fun a => (unifT β).E fun b => F (σ (a, b)).1 := by
  rw [← swap2 σ inv fun a _ => F a]
  exact E_congr _ fun a => (PF.E_one PF.unifT_mass _).symm

instance : Nonempty Om := ⟨zeroOm⟩
instance : Nonempty Big := ⟨(fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)⟩
theorem mass_om : (unifT Om).mass = 1 := PF.unifT_mass
theorem mass_big : (unifT Big).mass = 1 := PF.unifT_mass

theorem merge_inv (p : Pin) (a c : Om) : p.merge (p.merge a c) (p.merge c a) = a := by
  obtain ⟨a1, a2, a3⟩ := a
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [Pin.merge] <;> split <;> rfl
theorem merge_resample (p : Pin) (F : Om → Rat) : (unifT Om).E F = (unifT Om).E fun a => (unifT Om).E fun c => F (p.merge a c) :=
  resample (fun x => (p.merge x.1 x.2, p.merge x.2 x.1)) (fun x => Prod.ext (merge_inv p x.1 x.2) (merge_inv p x.2 x.1)) F
theorem merge_none (a c : Om) : Pin.none.merge a c = c := rfl
theorem merge_sub {p q : Pin} (hs : ∀ y, p.s y = true → q.s y = true) (hb : ∀ j, p.b j = true → q.b j = true) (ω c d : Om) :
    p.merge ω (q.merge c d) = q.merge (p.merge ω c) d := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [Pin.merge]
  · by_cases h : p.s (x.1, x.2.1, x.2.2.1, x.2.2.2.1) = true
    · simp only [h, hs _ h, if_true]
    · simp only [h, if_false, Bool.false_eq_true]
  · by_cases h : p.s (x.1, x.2.1, x.2.2.1, x.2.2.2.1) = true
    · simp only [h, hs _ h, if_true]
    · simp only [h, if_false, Bool.false_eq_true]
  · by_cases h : p.b x.1 = true
    · simp only [h, hb _ h, if_true]
    · simp only [h, if_false, Bool.false_eq_true]
theorem need_s (p : Pin) (R : Par) (t : RunSt) (x : RunIn) (y) (h : p.s y = true) : (p.need R t x).s y = true := by
  cases x <;> simp [Pin.need, h]
theorem need_b (p : Pin) (R : Par) (t : RunSt) (x : RunIn) (j) (h : p.b j = true) : (p.need R t x).b j = true := by
  cases x <;> simp [Pin.need, h]

theorem mix_congr {F : Type} [Field F] (C lk : Id → Bool) (alt : Id → Alt) (i : Id) (t t' : Ix → F) (kn : Lab → Id → Id → Nat → F)
    (h : ∀ y, Reads i (fun j => if lk j then .inl () else .inr (i, alt j)) y →
      ∀ n, t (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = t' (y.1, y.2.1, y.2.2.1, y.2.2.2, n)) :
    mix C lk alt i t kn = mix C lk alt i t' kn := by
  funext l a b n
  by_cases h1 : a ≠ i ∧ b ≠ i
  · simp only [mix, if_pos h1]
  · have key : rdS t (if lk (if a = i then b else a) then .inl () else .inr (i, alt (if a = i then b else a))) l a b n =
        rdS t' (if lk (if a = i then b else a) then .inl () else .inr (i, alt (if a = i then b else a))) l a b n := by
      unfold rdS
      by_cases hn : n < 2 ^ 22
      · rw [dif_pos hn, dif_pos hn]
        refine h (_, l, a, b) ⟨?_, rfl⟩ _
        by_cases e : a = i
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction fun e' => h1 ⟨e, e'⟩)
      · rw [dif_neg hn, dif_neg hn]
    simp only [mix, if_neg h1, key]
theorem view_s {q : Pin} (C : Id → Bool) (a d : Om) (i : Id) (J : Join) (h : ∀ y, Reads i (keysOf i J) y → q.s y = true) :
    (view C (q.merge a d) i J).s = (view C a i J).s := by
  unfold view
  simp only
  rw [mix_congr C J.link _ i (q.merge a d).1 a.1 _ fun y hy n => by simp only [Pin.merge, h y hy, if_true],
    mix_congr C J.link _ i (q.merge a d).2.1 a.2.1 _ fun y hy n => by simp only [Pin.merge, h y hy, if_true]]
theorem view_eq {q : Pin} (C : Id → Bool) (a d : Om) (i : Id) (J : Join) (h : ∀ y, Reads i (keysOf i J) y → q.s y = true)
    (hb : q.b i = true) : view C (q.merge a d) i J = view C a i J := by
  have e := view_s (q := q) C a d i J h
  have e' : (view C (q.merge a d) i J).blk = (view C a i J).blk := by
    funext c n k; simp only [view, Pin.merge, hb, if_true]
  cases hv : view C (q.merge a d) i J; cases hw : view C a i J
  rw [hv, hw] at e e'; simp only at e e'; rw [e, e']
theorem send_blk (R : Par) {u v : View} (h : u.s = v.s) (key : Vec) (i : Id) (tr : List Reply)
    (hb : ¬ (R.kind = .batch ∧ tr ≠ [])) : R.send u key i tr = R.send v key i tr := by
  obtain ⟨s, b⟩ := u; obtain ⟨s', b'⟩ := v; simp only at h; subst h
  have e1 : R.shP ⟨s, b⟩ = R.shP ⟨s, b'⟩ := rfl
  have e2 : R.shQ ⟨s, b⟩ = R.shQ ⟨s, b'⟩ := rfl
  have e3 : R.dealMsg ⟨s, b⟩ = R.dealMsg ⟨s, b'⟩ := rfl
  have e4 : R.reveal ⟨s, b⟩ = R.reveal ⟨s, b'⟩ := rfl
  by_cases k : R.kind = .batch
  · have : tr = [] := Classical.byContradiction fun e => hb ⟨k, e⟩
    subst this
    simp only [Par.send, Par.sendKB, Par.sendR, Par.sendP, Par.pDeal, Par.strms, List.length_nil, if_true, e1, e2, e3]
  · have p : ¬ R.pk := fun q => k q.1
    simp only [Par.send, Par.sendKB, Par.sendR, k, p, false_and, if_false, e1, e2, e3, e4]
theorem out_blk (R : Par) {u v : View} (h : u.s = v.s) (i : Id) (tr : List Reply) : R.out u i tr = R.out v i tr := by
  have w : R.onW u i tr = R.onW v i tr := PE.onW_same (by rw [h]) rfl rfl
  obtain ⟨s, b⟩ := u; obtain ⟨s', b'⟩ := v; simp only at h; subst h
  have e1 : R.shP ⟨s, b⟩ = R.shP ⟨s, b'⟩ := rfl
  have e2 : R.shQ ⟨s, b⟩ = R.shQ ⟨s, b'⟩ := rfl
  have e3 : R.onQ ⟨s, b⟩ = R.onQ ⟨s, b'⟩ := rfl
  have e4 : R.priv ⟨s, b⟩ = R.priv ⟨s, b'⟩ := rfl
  unfold Par.out
  rw [w, e1, e2, e3, e4]
theorem stop_kg {R : Par} (h : R.kind = .keygen) (i : Id) : R.stop i = 22 := by
  have p : ¬ R.pk := fun q => by have := q.1; rw [h] at this; cases this
  simp only [Par.stop, Par.k, Par.lens, h, p, false_and, if_false, List.length_map]; rfl
theorem emit_blk (R : Par) {a a' : Om} (s : RunSt) (J : Join) (i : Id) (tr : List Reply)
    (h : (view R.C a i J).s = (view R.C a' i J).s) (h1 : ¬ (R.kind = .batch ∧ tr ≠ []))
    (h2 : ¬ (R.kind = .keygen ∧ tr.length = 22)) : R.emit a s J i tr = R.emit a' s J i tr := by
  unfold Par.emit
  simp only [send_blk R h J.key i tr h1, out_blk R h i tr]
  split
  · rename_i c
    have : R.kind ≠ .keygen := fun e => h2 ⟨e, by rw [c.1, stop_kg e]⟩
    simp only [Par.conv, if_neg this]
  · rfl
theorem step_local (R : Par) (p : Pin) (t : RunSt) (x : RunIn) (a d : Om) :
    R.step ((p.need R t x).merge a d) t x = R.step a t x := by
  cases x with
  | join i J =>
    have hs : ∀ y, Reads i (keysOf i J) y → (p.need R t (.join i J)).s y = true := fun y hy => by simp [Pin.need, hy]
    simp only [Par.step]
    split
    · exact emit_blk R _ J i [] (view_s R.C a d i J hs) (by simp) (by simp)
    · rfl
  | reply i x =>
    simp only [Par.step]
    cases hJ : t.join i with
    | none => rfl
    | some J =>
      have hs : ∀ y, Reads i (keysOf i J) y → (p.need R t (.reply i x)).s y = true := fun y hy => by simp [Pin.need, hJ, hy]
      have key : R.Own ((p.need R t (.reply i x)).merge a d) J i (t.tr i) x = R.Own a J i (t.tr i) x ∧
          R.emit ((p.need R t (.reply i x)).merge a d) t J i (t.tr i ++ [x]) = R.emit a t J i (t.tr i ++ [x]) := by
        by_cases c : R.kind = .batch ∨ 21 ≤ (t.tr i).length
        · have e := view_eq (q := p.need R t (.reply i x)) R.C a d i J hs (by simp [Pin.need, c])
          exact ⟨by unfold Par.Own; rw [e], by unfold Par.emit; rw [e]⟩
        · have e := view_s (q := p.need R t (.reply i x)) R.C a d i J hs
          refine ⟨?_, emit_blk R t J i _ e (fun h => c (.inl h.1)) fun h => c (.inr ?_)⟩
          · unfold Par.Own; rw [send_blk R e J.key i _ fun h => c (.inl h.1)]
          · have := h.2; simp at this; omega
      dsimp only
      rw [key.1, key.2]
  | fin i =>
    simp only [Par.step]
    cases hJ : t.join i with
    | none => rfl
    | some J =>
      have hs : ∀ y, Reads i (keysOf i J) y → (p.need R t (.fin i)).s y = true := fun y hy => by simp [Pin.need, hJ, hy]
      dsimp only
      rw [view_eq (q := p.need R t (.fin i)) R.C a d i J hs (by simp [Pin.need])]
  | peek i J =>
    have hs : ∀ y, Reads i (keysOf i J) y → (p.need R t (.peek i J)).s y = true := fun y hy => by simp [Pin.need, hy]
    simp only [Par.step]
    rw [send_blk R (view_s R.C a d i J hs) .nil i [] (by simp)]

noncomputable def cmpL : LSt → Dist (Option (Par × Om × RunSt))
  | none => .pure none
  | some (R, ω, p, t) => (unifT Om).map fun c => some (R, p.merge ω c, t)
abbrev ESt := Option (Par × Om × RunSt)
noncomputable def stepL : LSt → EngQ → Dist (RunOut × LSt) := engL.step
noncomputable def stepE : ESt → EngQ → Dist (RunOut × ESt) := eng.step
theorem kstep (s : LSt) (q : EngQ) (G : RunOut × ESt → Rat) :
    (stepL s q).E (fun r => (cmpL r.2).E fun s' => G (r.1, s')) = (cmpL s).E fun s' => (stepE s' q).E G := by
  match s, q with
  | none, .init R =>
    have e1 : stepL none (.init R) = if R.Ok then .pure (.quiet, some (R, zeroOm, .none, .init)) else .zero := rfl
    have e2 : stepE none (.init R) = if R.Ok then (unifT Om).map fun ω => (.quiet, some (R, ω, .init)) else .zero := rfl
    simp only [cmpL, E_pure, e1, e2]
    split
    · simp only [E_pure, E_map, merge_none]
    · simp only [E_zero_dist]
  | none, .act x =>
    have e1 : stepL none (.act x) = .zero := rfl
    have e2 : stepE none (.act x) = .zero := rfl
    simp only [cmpL, E_pure, e1, e2, E_zero_dist]
  | some (R, ω, p, t), .init R' =>
    have e1 : stepL (some (R, ω, p, t)) (.init R') = .zero := rfl
    have e2 : ∀ ω, stepE (some (R, ω, t)) (.init R') = .zero := fun _ => rfl
    simp only [cmpL, E_map, e1, e2, E_zero_dist, E_zero]
  | some (R, ω, p, t), .act x =>
    have e1 : stepL (some (R, ω, p, t)) (.act x) = (unifT Om).map fun c =>
      ((R.step (p.merge ω c) t x).1, some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2)) := rfl
    have e2 : ∀ ω, stepE (some (R, ω, t)) (.act x) = .pure ((R.step ω t x).1, some (R, ω, (R.step ω t x).2)) := fun _ => rfl
    simp only [cmpL, E_map, e1, e2, E_pure]
    rw [merge_resample (p.need R t x) fun c => G ((R.step (p.merge ω c) t x).1, some (R, p.merge ω c, (R.step (p.merge ω c) t x).2))]
    refine E_congr _ fun c => E_congr _ fun d => ?_
    rw [merge_sub (need_s p R t x) (need_b p R t x), step_local]
theorem cmp_mass (s : LSt) : (cmpL s).mass = 1 := by
  match s with
  | none => simp [cmpL, mass]
  | some (R, ω, p, t) => exact (PF.mass_map _ _).trans mass_om
theorem cmp_init (G : ESt → Rat) : (Dist.pure (none : LSt)).E (fun s => (cmpL s).E G) = (Dist.pure none).E G := by simp [cmpL]
theorem ksim : KSim engL eng cmpL := ⟨cmp_mass, cmp_init, kstep⟩

theorem engL_close : SysClose 0 engL eng := fun _ T => Close.of_eqv (ksim.out T)
theorem lazy_le (U : Setup) (cap : Caps) {α : Type} (A : Adv α) (fin : Env → α → World → Prog VQ VA Bool) :
    play U cap false A fin engL ≤ play U cap false A fin eng := by
  have := PG.play_close Rat.le_refl engL_close U cap false A fin
  rwa [Rat.mul_zero, Rat.add_zero] at this

end E2E.TR.Fr
