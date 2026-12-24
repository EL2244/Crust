import LargeTables.Proof.Join.Mid.Key

/-! # Items are drawn late: the filling, and calls other than a pass -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {α : Type}

variable (F) in
abbrev Cells := Fin (Fintype.card F.Dg) → Items F
variable (F) in
def cells : PMF (Cells F) := each _ fun _ => itemsLaw F
def ix (g : F.Dg) : Fin (Fintype.card F.Dg) := Fintype.equivFin F.Dg g
/-- The size of the batch of items with this digest. -/
def sizeIn (P : F.Order → F.Dg → Prop) (g : F.Dg) : Option ℕ := if h : ∃ m o, P o g ∧ size? o = some m then some h.choose else none
variable (C') in
def madeI (s : Pair) (c : Cells F) (d : F.Dg → Option (Items F)) (P : F.Order → F.Dg → Prop) (made : F.Dg → Option (p.Party → F.setting.Outs)) (g : F.Dg) :
    Option (p.Party → F.setting.Outs) :=
  (sizeIn P g).elim (made g) fun m => (made g).map fun _ => refill C' { made } g (itemSlots s { made } g m ((d g).getD (c (ix g))))
variable (C') in
def fillI (s : Pair) (c : Cells F) (u : F.setting.Func × (F.Dg → Option (Items F))) : F.setting.Func := { u.1 with made := madeI C' s c u.2 (Passed u.1) u.1.made }
theorem madeI_none {s c d P made} {g : F.Dg} : madeI C' s c d P made g = none ↔ made g = none := by
  simp only [madeI]; cases sizeIn P g <;> simp
theorem outs_fst (s c d P) (f : F.setting.Func) (j g ρ x) :
    (({ f with made := madeI C' s c d P f.made } : F.setting.Func).outs j g ρ x).map (·.1) = (f.outs j g ρ x).map (·.1) := by
  simp only [Func.outs, madeI]
  cases sizeIn P g with
  | none => rfl
  | some m =>
    cases h : f.made g with
    | none => simp
    | some o => simp [refill, Func.outs, h, Function.comp_def]
theorem sizeIn_of {Mo k₀} {s : F.Home × F.setting.Func} (h : Reach C C' X Mo k₀ s) {o g} (a : Passed s.2 o g) : sizeIn (Passed s.2) g = size? o := by
  simp only [sizeIn]
  split
  · next e => obtain ⟨o', b, e'⟩ := e.choose_spec; rw [Passed.order h.1 a b, e']
  · next e => cases e' : size? o with
    | none => rfl
    | some m => exact absurd ⟨m, o, a, e'⟩ e

theorem engineM_other (key : KeyOnly.Key) {z} (hz : ∀ i n, z ≠ .inl (.result i n)) (u) :
    engineM C C' X key z u = (fun r => (r.1, r.2, u.2)) <$> copyBy C C' X (setKey C' key) z u.1 := by
  rcases z with z | z
  · cases z <;> first | rfl | exact absurd rfl (hz _ _)
  · rfl
theorem items_mild (key : KeyOnly.Key) {z} (hz : Mild z) (hz' : ∀ i n, z ≠ .inl (.result i n)) (u) :
    Fills (cells F) (fillI C' key.2) (copyBy C C' X (setKey C' key) z) (engineM C C' X key z) u :=
  fills_of_eq fun c => by
    rw [engineM_other key hz', copy_mild hz, copy_mild hz, fillI, mild_made hz hz' _ _ (outs_fst _ _ _ _ _), Functor.map_map]
    exact same_map_leaves (mild_lands hz u.1) fun r h => by simp only [fillI, h.1, h.2]
theorem fillI_update (s : Pair) (c : Cells F) (f d) (g : F.Dg) (a) (hd : d g = none) :
    fillI C' s (update c (ix g) a) (f, d) = fillI C' s c (f, update d g (some a)) := by
  simp only [fillI]
  congr 1; funext g'
  by_cases e : g' = g
  · subst e; simp only [madeI, hd, update_self, Option.getD_none, Option.getD_some]
  · have : ix g' ≠ ix g := fun h => e ((Fintype.equivFin F.Dg).injective h)
    simp only [madeI, update_of_ne e, update_of_ne this]
theorem same_samples {Q β : Type} {R : Q → Type} {ι : Type} {l : PMF ι} {l' : PMF β} {f : ι → α} {f' : β → α} (h : l.map f = l'.map f') :
    (sample l >>= fun c => pure (f c) : Prog Q R α).Same (sample l' >>= fun c => pure (f' c)) := by
  refine (Prog.Same.sample_map l f pure).symm.trans ?_
  rw [h]; exact Prog.Same.sample_map l' f' pure
theorem items_result (ok : Setup F X C C') {dealer} {key : KeyOnly.Key} {H : F.Home} {u : F.setting.Func × (F.Dg → Option (Items F))}
    (h : Reach C C' X (star C' dealer key) (shownKey key) (H, u.1)) (i n) :
    Fills (cells F) (fillI C' key.2) (copyBy C C' X (setKey C' key) (.inl (.result i n))) (engineM C C' X key (.inl (.result i n))) u := by
  obtain ⟨f, d⟩ := u
  have left (c) : copyBy C C' X (setKey C' key) (.inl (.result i n)) (fillI C' key.2 c (f, d)) =
    pure ((f.passed i n).map fun g => (g, (fillI C' key.2 c (f, d)).outs i g), fillI C' key.2 c (f, d)) := rfl
  cases hp : f.passed i n with
  | none => exact fills_of_eq fun c => .of_eq (by simp only [left, engineM, engineL, user, hp]; rfl)
  | some g =>
    obtain ⟨rid, B, j₁, j₂, j₃⟩ := h.1.passed i n g hp
    obtain ⟨⟨x, ex, -⟩, -⟩ := h.1.record rid B j₂
    have a : Passed f x.1 g := ⟨rid, B, x.2, j₂, ex, j₃⟩
    have sz := sizeIn_of h a
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h.made_of ok (rewrites_setKey key) a)
    dsimp only at sz ho
    cases hs : size? x.1 with
    | none =>
      refine fills_of_eq fun c => .of_eq ?_
      have : (fillI C' key.2 c (f, d)).outs i g = f.outs i g := by simp only [fillI, Func.outs, madeI, sz, hs, Option.elim]
      simp only [left, engineM, engineL, user, hp, order_at j₁ j₂ ex, Option.bind_some, hs, Option.map_some, this]; rfl
    | some m =>
      have out (c) : (fillI C' key.2 c (f, d)).outs i g = refill C' f g (itemSlots key.2 f g m ((d g).getD (c (ix g)))) i := by
        simp only [fillI, Func.outs, madeI, sz, hs, Option.elim, ho, Option.map_some, Option.getD_some]; rfl
      simp only [Fills, left, engineM, hp, order_at j₁ j₂ ex, Option.bind_some, hs, Option.map_some, out, bind_map_left]
      cases hd : d g with
      | some a =>
        refine .trans (.of_eq ?_) (Prog.Same.sample_pure a _).symm
        rw [← hd, update_eq_self, hd]; rfl
      | none =>
        intro σ k t
        refine ext_mean fun φ => ?_
        simp only [Option.elim, Option.getD_none, lawWith_sample_seq, lawWith_pure, mean_bind, mean_pure]
        rw [cells, mean_each_update _ (ix g)]
        simp only [update_self, fillI_update _ _ _ _ _ _ hd]

end LargeTables.Run.Over
