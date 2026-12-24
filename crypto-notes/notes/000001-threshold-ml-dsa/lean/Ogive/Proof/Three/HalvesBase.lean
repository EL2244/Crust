import Ogive.Proof.Three.CoreLe
import Ogive.Proof.Three.BareOnce
/-! # Paths on lazy special cells, and steps between games that differ in Release alone -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
end Ogive.Three.Proof.BareStep
namespace Ogive.Three.Proof.HalvesStep
open Classical Function Common Common.Hop Three.Front
open CoreTie BareStep
open scoped ENNReal
section
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {sp U : Z → Prop} {g : (z : Z) → V z}

/-- The table g' holds the values of T, and those of g off the special cells. -/
def Over (sp : Z → Prop) (g : (z : Z) → V z) (T : Tab V) (g' : (z : Z) → V z) : Prop := Agrees T g' ∧ ∀ z, ¬ sp z → g' z = g z
theorem Over.back {T T' : Tab V} {g'} (h : Over sp g T' g') (e : Ext T T') : Over sp g T g' := ⟨e.agrees h.1, h.2⟩
/-- T holds special cells alone. -/
def Pure' (sp : Z → Prop) (T : Tab V) : Prop := ∀ z, (T z).isSome → sp z
def fillOf (g : (z : Z) → V z) (T : Tab V) : (z : Z) → V z := fun z => (T z).getD (g z)
theorem over_fill {T : Tab V} (h : Pure' sp T) : Over sp g T (fillOf g T) :=
  ⟨fun z v e => by simp [fillOf, e], fun z n => by
    have : T z = none := Option.not_isSome_iff_eq_none.1 fun s => n (h z s)
    simp [fillOf, this]⟩
theorem via_off {z : Z} (k : V z → Prog Z V α) (n : ¬ sp z) : (Prog.ask z k).via (fixOff sp g) = (k (g z)).via (fixOff sp g) := by
  simp only [Prog.via, fixOff, if_neg n]; rfl
theorem via_on {z : Z} (k : V z → Prog Z V α) (n : sp z) : (Prog.ask z k).via (fixOff sp g) = .ask z fun v => (k v).via (fixOff sp g) := by
  simp only [Prog.via, fixOff, if_pos n]; rfl
/-- The table T' extends T, by special cells that meet U. -/
def Grown (sp U : Z → Prop) (T T' : Tab V) : Prop := Ext T T' ∧ ∀ z, (T' z).isSome → (T z).isSome ∨ sp z ∧ U z
theorem Grown.refl (T : Tab V) : Grown sp U T T := ⟨Ext.refl T, fun _ h => .inl h⟩
theorem Grown.trans {T T' T'' : Tab V} (h : Grown sp U T T') (h' : Grown sp U T' T'') : Grown sp U T T'' :=
  ⟨h.1.trans h'.1, fun z s => (h'.2 z s).elim (h.2 z) .inr⟩
theorem Grown.mono {U' : Z → Prop} {T T' : Tab V} (h : Grown sp U T T') (m : ∀ z, sp z → U z → U' z) : Grown sp U' T T' :=
  ⟨h.1, fun z s => (h.2 z s).imp id fun a => ⟨a.1, m z a.1 a.2⟩⟩
theorem Grown.pure {T T' : Tab V} (h : Grown sp U T T') (p : Pure' sp T) : Pure' sp T' := fun z s => (h.2 z s).elim (p z) (·.1)
/-- A path of code with no draw: the table grows on the cells that the code calls, and the result is the value on each table over it. -/
theorem path {p : Prog Z V α} (h : Only U p) {T : Tab V} {r} (hr : r ∈ (lazyT ν (p.via (fixOff sp g)) T).support) :
    Grown sp U T r.2 ∧ ∀ g', Over sp g r.2 g' → Hop.eval g' p = r.1 := by
  induction p generalizing T with
  | ret a => rw [show (Prog.ret a : Prog Z V α).via _ = .ret a from rfl, lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨.refl _, fun _ _ => rfl⟩
  | draw q k ih => exact h.elim
  | ask z k ih =>
    by_cases s : sp z
    · rw [via_on k s] at hr
      have go (v) (T₁ : Tab V) (e : T₁ z = some v) (gr : Grown sp U T T₁) (hv : r ∈ (lazyT ν ((k v).via (fixOff sp g)) T₁).support) :
          Grown sp U T r.2 ∧ ∀ g', Over sp g r.2 g' → Hop.eval g' (.ask z k) = r.1 := by
        obtain ⟨a, b⟩ := ih v (h.2 v) hv
        exact ⟨gr.trans a, fun g' o => by rw [eval_ask, o.1 z v (a.1 z v e)]; exact b g' o⟩
      cases e : T z with
      | some v => rw [lazyT_ask_some _ e] at hr; exact go v T e (.refl _) hr
      | none =>
        rw [lazyT_ask_none _ e, PMF.mem_support_bind_iff] at hr
        obtain ⟨v, -, hv⟩ := hr
        refine go v _ (update_self ..) ⟨ext_update e v, fun y hy => ?_⟩ hv
        by_cases c : y = z
        · subst c; exact .inr ⟨s, h.1⟩
        · rw [update_of_ne c] at hy; exact .inl hy
    · rw [via_off k s] at hr
      obtain ⟨a, b⟩ := ih _ (h.2 _) hr
      exact ⟨a, fun g' o => by rw [eval_ask, o.2 z s]; exact b g' o⟩
/-- The special cells that T has not read. -/
def Unread (sp : Z → Prop) (T : Tab V) (z : Z) : Prop := sp z ∧ T z = none
/-- Code that reads each new cell once has the law with new draws, along its paths. -/
theorem le_anew {p : Prog Z V α} {S : Set Z} {T : Tab V} (t : Pure' sp T) (o : Only U p) (h : Once (Unread sp T) (fillOf g T) p S fun _ => True) :
    Le (lazyT ν (p.via (fixOff sp g)) T) (anew ν (Unread sp T) (fillOf g T) p) fun r a =>
      r.1 = a ∧ Grown sp U T r.2 ∧ ∀ g', Over sp g r.2 g' → Hop.eval g' p = r.1 := fun F G e => by
  refine (avg_le_avg (F' := fun r => G r.1) fun r hr => e r r.1 ⟨rfl, path o hr⟩).trans ((lazy_once h (fun z => ⟨fun u => ⟨u.1, fun _ => u.2⟩, fun u => ?_⟩) _ G).1
    fun _ _ _ _ => le_rfl)
  split_ifs with s
  · cases c : T z with
    | none => exact absurd ⟨s, c⟩ u
    | some v => simp [fillOf, c]
  · exact ((over_fill t).2 z s).symm
/-- Code with no draw, whatever it reads. -/
theorem le_path {p : Prog Z V α} {T : Tab V} (o : Only U p) {b : β} {R : α × Tab V → β → Prop}
    (h : ∀ r, Grown sp U T r.2 → (∀ g', Over sp g r.2 g' → Hop.eval g' p = r.1) → R r b) : Le (lazyT ν (p.via (fixOff sp g)) T) (.pure b) R := fun F G e => by
  rw [avg_pure]
  exact (avg_le_avg fun r hr => e r b (h r (path o hr).1 (path o hr).2)).trans (avg_const ..).le
theorem once_call (z : Z) : Once sp g (call z : Prog Z V (V z)) {z} fun _ => True := by
  simp only [call, Once]; split_ifs; simp
theorem once_off {p : Prog Z V α} (h : Only (¬ sp ·) p) : Once sp g p ∅ fun _ => True := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => simp only [Once, if_neg h.1]; exact ih _ (h.2 _)
theorem anew_off {p : Prog Z V α} (h : Only (¬ sp ·) p) : anew ν sp g p = .pure (Hop.eval g p) := (anew_none (once_off h)).trans (fixed_eval g h.noDraw)
end
variable {Γ : Setting}
def isRelease : Op Γ → Prop | .release .. => True | _ => False
/-- **A step between two games that differ in Release alone.** The left one reads special cells lazily, and the right one reads none. -/
theorem hop_release (mix : Mixes) [∀ Γ (z : Cell Γ), Countable z.Ans] {v v' : Way} (ev : v.even = v'.even) (mode : v.mode ≠ .plain)
    (sp : ∀ {Γ}, Cell Γ → Prop) (Inv : ∀ {Γ}, Table Γ → All Γ → Tab (Cell.Ans (Γ := Γ)) → Prop)
    (dead : ∀ Γ (x : Op Γ) (s : All Γ), ¬ s.2.2.2.1.Fine → host v x s = pure (junk x, s))
    (start : ∀ Γ (g : Table Γ) a x, Inv g (a, x, .start, .start, fun _ => none) fun _ => none)
    (last : ∀ Γ o (s : All Γ), final v o s = final v' o s ∧ Within (¬ sp ·) (final v o s))
    (step : ∀ Γ (g : Table Γ) (x : Op Γ) s T, s.2.2.2.1.Fine → Inv g s T → Within (¬ sp ·) (host v' x s) ∧
      Le (lazyT (Cell.law v.even) ((host v x s).via (fixOff sp g)) T) (fixed g (host v' x s)) fun y y' =>
        ¬ y.1.2.2.2.2.1.Fine ∨ y.1 = y' ∧ Inv g y.1.2 y.2) : Hop v v' := by
  intro Γ B
  rw [vaultGame, vaultGame, chance_on, chance_on, ← ev]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (mix _ _ _ sp _ _ fun g => ?_)
  simp only [via_play]
  refine (bind_true _ _).trans_le ((avg_le_avg fun a _ => (bind_true _ _).trans_le ((avg_le_avg fun x _ => ?_).trans_eq (bind_true _ _).symm)).trans_eq
    (bind_true _ _).symm)
  refine (lazy_run _ (fun x s => (host v x s).via (fixOff sp g)) (fun o s => (final v o s).via (fixOff sp g)) (B a) (a, x, .start, .start, fun _ => none) _).trans_le
    (le_of_le_of_eq ?_ (lazy_run _ (fun x s => (host v' x s).via (fixOff sp g)) (fun o s => (final v' o s).via (fixOff sp g)) (B a)
      (a, x, .start, .start, fun _ => none) _).symm)
  refine (val_le_dead (fun s => ¬ s.1.2.2.2.1.Fine) (fun s t => s.1 = t.1 ∧ s.1.2.2.2.1.Fine ∧ Inv g s.1 s.2) ?_ ?_ ?_ ?_ (B a)).2 _ _
    ⟨rfl, ⟨id, id⟩, start Γ g a x⟩
  · intro y s d r hr
    rw [dead Γ y s.1 d] at hr
    simp only [Common.via_pure, lazyT_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr; exact d
  · intro o s d
    have : final v o s.1 = pure false := by
      rw [final, verdict]
      by_cases c : s.1.2.2.2.1.odd
      · rw [if_pos c, decide_eq_false mode]; rfl
      · rw [if_neg c, if_pos (by_contra fun n => d ⟨c, n⟩)]; rfl
    simp [this, lazy_pure]
  · rintro y ⟨s, T⟩ ⟨_, T'⟩ ⟨rfl, f, i⟩
    obtain ⟨w, le⟩ := step Γ g y s T f i
    simp only [lazyT_off w, PMF.map_comp]
    refine Le.map (le.mono fun r r' e => ?_)
    by_cases c : r.1.2.2.2.2.1.Fine
    · obtain ⟨rfl, i'⟩ := e.resolve_left (not_not.2 c); exact .inr ⟨rfl, rfl, c, i'⟩
    · exact .inl c
  · rintro o ⟨s, T⟩ ⟨_, T'⟩ ⟨rfl, -, -⟩
    obtain ⟨e, w⟩ := last Γ o s
    simp only [← e, lazy_eq_map, lazyT_off w, PMF.map_comp]; rfl
end Ogive.Three.Proof.HalvesStep
