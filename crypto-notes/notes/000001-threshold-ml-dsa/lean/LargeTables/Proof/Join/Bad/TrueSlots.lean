import LargeTables.Proof.Join.Bad.TruePoly

/-! # The slots of the outputs of both batches, and of the four lists -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
open MoulinTables (gram)
open MoulinCores (sideSquares)
variable {s : F.Home} {f : F.setting.Func} {T : Tb F}

theorem used_all (ok : F.Ok) (ρ : Rg) : (F.shape ρ .laned).used = univ ∧ (F.shape ρ .plain).used = univ := ⟨(ok.shapes ρ .laned).1, (ok.shapes ρ .plain).1⟩
/-- The first batch, set to the key. -/
structure FirstFacts (C' : Finset p.Party) (X : F.Rules) (key : KeyOnly.Key) (f : F.setting.Func) (g : F.Dg) : Prop where
  made : ∃ w y, f.made g = some ((F.firstBatch.program (X .first)).outs C' w y)
  equal : ∀ e a, slotsAt f g .long (.equal e) a = ((coefficient key.2 e + 4 : ℤ) : F.long.P)
  gram : slotsAt f g .long (.gram 0) F.base = ((gram key.2 0 : ℤ) : F.long.P)
  squares : slotsAt f g .long .squares F.base = ((sideSquares (MoulinTables.gram key.2) : ℤ) : F.long.P)
  seed : ∀ t, slotsAt f g .bit (.seed t) F.base = F.bits.whole.repr (F.toK.symm (F.seed.symm key.1.1)) t
  masks : ∃ w : F.setting.Vals, (∀ i, F.long.out (slotsAt f g .long .masks F.base) (F.lane (F.maskLane i) .long) = (maskOf w (F.maskAt i) : ℕ)) ∧
    ∀ b a, slotsAt f g .bit (.maskBit b) a = F.bits.inn (w.2 .long (.mask b) a)
theorem first_facts (ok : Setup F X C C') (h : Reach C C' X (star C' false key) (shownKey key) (s, f)) {g} (a : Passed f .first g) : FirstFacts C' X key f g := by
  obtain ⟨B, t, x, ht, hp, ex, piece, shift, y, hs, hpc, c⟩ := h.came a
  obtain rfl : F.firstBatch = t := Option.some.inj ht
  rw [if_pos ⟨x, ex⟩] at c
  obtain ⟨f₀, e₀, e⟩ := c
  simp only [star, setKey, update_self] at e
  rw [refill_outs ok.sets.2 e₀] at e
  have sane : B.prog.Sane := hp ▸ sane_sketch ok.frame (o := .first) rfl _
  have hw := begins_start sane C' (givenOf f B.prog) (fun j => (B.priv j).getD 0) hpc hs
  simp only [valuesOf] at e
  generalize B.prog.start C' (givenOf f B.prog) (fun j => (B.priv j).getD 0) piece shift = w at hw e
  rw [hp] at hw e
  have base {ρ} (k : Shaped) (hk : k = .lanes ∨ k = .one ∨ k = .whole) : F.base ∈ (F.shape ρ k).used := by
    rw [(ok.frame.shapes ρ k).1]; rcases hk with rfl | rfl | rfl <;> exact mem_singleton_self _
  refine ⟨⟨_, _, e⟩, fun i a => ?_, ?_, ?_, fun t => ?_, w, fun i => ?_, fun b a => ?_⟩
  · exact slotsAt_outs ok e (ρ := .long) (x := .equal i) ⟨_, rfl, rfl⟩ ((used_all ok.frame .long).2.ge (mem_univ a))
  · exact slotsAt_outs ok e (ρ := .long) (x := .gram 0) ⟨_, rfl, rfl⟩ (base .one (by simp))
  · exact slotsAt_outs ok e (ρ := .long) (x := .squares) ⟨_, rfl, rfl⟩ (base .one (by simp))
  · exact slotsAt_outs ok e (ρ := .bit) (x := .seed t) ⟨_, rfl, rfl⟩ (base .whole (by simp))
  · rw [slotsAt_outs ok e (ρ := .long) (x := .masks) ⟨_, rfl, rfl⟩ (base .lanes (by simp))]
    have := congrFun (first_masks ok.frame hw) F.base
    rw [Pi.single_eq_same] at this
    refine (congrArg (F.long.out · _) this).trans ?_
    have ex : ∃ i', True ∧ pos (F := F) .long (F.base, F.maskLane i') = (F.base, F.lane (F.maskLane i) .long) := ⟨i, trivial, rfl⟩
    have : ex.choose = i := F.maskLane.injective (F.downL.lane.symm.injective (congrArg Prod.snd ex.choose_spec.2))
    simp only [mixed, Ring.out_inn, named, dif_pos ex, this, Option.getD_some]
  · rw [slotsAt_outs ok e (ρ := .bit) (x := .maskBit b) ⟨_, rfl, rfl⟩ ((used_all ok.frame .bit).1.ge (mem_univ a))]
    exact congrFun (first_maskBit ok.frame hw b) a
/-- The second batch starts on the slots of the first. -/
theorem second_facts (ok : Setup F X C C') (h : Reach C C' X (star C' false key) (shownKey key) (s, f)) {g o g₂} (a : Passed f .first g) (b : Passed f (.second g o) g₂) :
    ∃ w y, ((F.secondBatch g o).program (X (.second g o))).Begins w ∧
      f.made g₂ = some (((F.secondBatch g o).program (X (.second g o))).outs C' (((F.secondBatch g o).program (X (.second g o))).last w) y) ∧
      (∀ t l, w.1 .res (.r t l) = slotsAt f g .res (.r t l)) ∧ ∀ k, w.1 .bit (.maskBit k) = slotsAt f g .bit (.maskBit k) := by
  obtain ⟨w₁, y₁, c₁⟩ := (first_facts ok h a).made
  obtain ⟨B, t, x, ht, hp, ex, piece, shift, y, hs, hpc, c⟩ := h.came b
  obtain rfl : F.secondBatch g o = t := Option.some.inj ht
  rw [if_neg fun ⟨x', e⟩ => by cases ex.symm.trans e] at c
  have sane : B.prog.Sane := hp ▸ sane_sketch ok.frame (o := .second g o) rfl _
  have hw := begins_start sane C' (givenOf f B.prog) (fun j => (B.priv j).getD 0) hpc hs
  have carried (ρ) (z : F.Wires ρ) (ro : B.prog.role ρ z = .carried ρ g z (F.same ρ)) (sh : B.prog.shape ρ z = F.shape ρ .laned)
      (out : (F.firstBatch.program (X .first)).output ρ z) (sl : (F.firstBatch.program (X .first)).shape ρ z = F.shape ρ .laned) :
      (B.prog.start C' (givenOf f B.prog) (fun j => (B.priv j).getD 0) piece shift).1 ρ z = slotsAt f g ρ z := by
    have gv : givenOf f B.prog ρ z = fun j => point (f.outs j g) ρ z := by
      funext j
      simp [givenOf, Program.given, ro, sh, point, outs_eq c₁, Program.outs, out, sl, Frame.same]
    funext u
    simp only [Program.start, ro, sh, gv]
    exact Ring.Shape.values_on _ _ _ ((used_all ok.frame ρ).1.ge (mem_univ u))
  refine ⟨_, y, hp ▸ hw, by rw [← hp]; exact c, fun t l => carried .res _ (by rw [hp]; rfl) (by rw [hp]; rfl) ⟨_, rfl, rfl⟩ rfl,
    fun k => carried .bit _ (by rw [hp]; rfl) (by rw [hp]; rfl) ⟨_, rfl, rfl⟩ rfl⟩

/-! ## The lists -/
/-- The entries of list 4 at any point. -/
def fourthAt (o : F.setting.Outs) (A : Mat) (z : Fq) : F.Entries :=
  let t : Vec 6 Fq := A.app (fun i => F.toQ (point o .res (.copy (.inl i)))) + fun i => F.toQ (point o .res (.copy (.inr i)))
  { t i := if F.κz ∣ i.val then ∑ ς, ∑ l : Fin (6 * 256) with l.val = i.val + ς.val,
      (∏ u ∈ univ.erase (F.zslot ς), (z - F.slotsQ.a u) * Ring.inverse (F.slotsQ.a (F.zslot ς) - F.slotsQ.a u)) * t l else 0 }
theorem has_line {ρ : Rg} {d : ℕ} (x : F.setting.Line ρ) {y : p.Party → F.Wires ρ → (F.kind ρ).P} {m : F.σ → F.Wires ρ → (F.kind ρ).P}
    (h : ∀ z, (F.kind ρ).toRing.Has (.id _) univ d (y · z) (m · z)) : (F.kind ρ).toRing.Has (.id _) univ d (fun j => x.at (y j)) fun a => x.at (m a) :=
  (Ring.Has.list_sum x.terms (y := fun t j => t.1 * y j t.2) (m := fun t a => t.1 * m a t.2) fun t _ => (h t.2).const_mul t.1).add (.const _ _ _ x.const)
theorem app_apply (A : Mat) (v : Vec 5 Fq) (l) : A.app v l = ∑ i, A.app (Pi.single i 1) l * v i := by
  conv_lhs => rw [← univ_sum_single v, app_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Vec 5 Fq) by rw [← Pi.single_smul, smul_eq_mul, mul_one], app_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem has_basis (ok : F.Ok) (u : F.σ) : F.res.toRing.Has (qmap F) univ (Fintype.card F.σ - 1) (fun j => F.slotsQ.basis u (F.ptsQ.x j))
    fun a => F.slotsQ.basis u (F.slotsQ.a a) := by
  refine ⟨∏ t ∈ univ.erase u, (Polynomial.X - Polynomial.C (F.slotsQ.a t)) * Polynomial.C (Ring.inverse (F.slotsQ.a u - F.slotsQ.a t)), ?_, fun j _ => ?_, fun a => ?_⟩
  · refine (Polynomial.natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp))
    exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
  · simp [Polynomial.eval_prod, Slots.basis, ok.residues.2.2.1]
  · simp [Polynomial.eval_prod, Slots.basis, ok.residues.2.2.2]

section Lists
variable (ok : Setup F X C C') {g₁ g₂ : F.Dg} {w₁ y₁} (h₁ : f.made g₁ = some ((F.firstBatch.program (X .first)).outs C' w₁ y₁))
  {P₂ : F.setting.Program} {w₂ y₂} (h₂ : f.made g₂ = some (P₂.outs C' w₂ y₂))
include ok h₁ in
theorem has_first : HasE univ (fun j => firstList (f.outs j g₁)) fun a => firstList (slotOuts f g₁ a) :=
  ⟨fun t => (has_packed ok h₁ .long _).add (has_packed ok h₁ .long _),
    ((has_single ok h₁ (ρ := .long) (x := .masks) (ok.frame.shapes .long .lanes).1).add
      ((has_single ok h₁ (ρ := .long) (x := .gram 0) (ok.frame.shapes .long .one).1).const_mul _)).add
      ((has_single ok h₁ (ρ := .long) (x := .squares) (ok.frame.shapes .long .one).1).const_mul _),
    .zero _ _ _, fun _ => .zero _ _ _, fun _ => .zero _ _ _, fun _ => .zero _ _ _, fun _ => .zero _ _ _⟩
include ok h₁ h₂ in
theorem has_second (c : Frame.Weights) : HasE univ (fun j => secondList (f.outs j g₁) (f.outs j g₂) c) fun a => secondList (slotOuts f g₁ a) (slotOuts f g₂ a) c :=
  ⟨fun _ => .zero _ _ _, .zero _ _ _, has_line (ρ := .bit) _ fun z => has_packed ok h₂ .bit z,
    fun k => (Ring.Has.sum univ fun e _ => (has_packed ok h₁ .long (.equal e)).const_mul _).add (has_packed ok h₁ .long _),
    fun k => (Ring.Has.sum univ fun e _ => ((has_res ok h₂ (.copy e)).add (.const _ _ _ 4)).const_mul _).add (has_res ok h₁ _),
    fun _ => .zero _ _ _, fun _ => .zero _ _ _⟩
include ok h₁ in
theorem has_third : HasE univ (fun j => thirdList (f.outs j g₁)) fun a => thirdList (slotOuts f g₁ a) :=
  ⟨fun _ => .zero _ _ _, .zero _ _ _, .zero _ _ _, fun _ => .zero _ _ _, fun _ => .zero _ _ _,
    fun t => has_single ok h₁ (ρ := .bit) (ok.frame.shapes .bit .whole).1, fun _ => .zero _ _ _⟩
include ok h₂ in
theorem has_fourth (A : Mat) : HasE univ (fun j => fourthList (f.outs j g₂) A j) fun a => fourthAt (slotOuts f g₂ a) A (F.slotsQ.a a) := by
  refine ⟨fun _ => .zero _ _ _, .zero _ _ _, .zero _ _ _, fun _ => .zero _ _ _, fun _ => .zero _ _ _, fun _ => .zero _ _ _, fun i => ?_⟩
  refine Ring.Has.ite _ (Ring.Has.sum univ fun ς _ => Ring.Has.sum _ fun l _ => ?_) (.zero _ _ _)
  have t := (Ring.Has.sum univ fun i _ => (has_res ok h₂ (.copy (.inl i))).const_mul (A.app (Pi.single i 1) l)).add (has_res ok h₂ (.copy (.inr l)))
  have := slots_pos F
  refine (((has_basis ok.frame (F.zslot ς)).mul t).mono (by omega)).congr (fun j _ => ?_) fun a => ?_
  · rw [Pi.add_apply, app_apply A _ l]
  · rw [Pi.add_apply, app_apply A _ l]; rfl
end Lists

end LargeTables.Run.Over.Bad
