import Adaptive.GuessStep
import Adaptive.GuessReach
/-! The game with adaptive corruption is covered by a sum of static games. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Dist Skel.Prog Classical Orc LazyTools
open E2E (Y upd)
variable {Q σ C τ F : Type} {G : Face Q σ C τ} {m : Machine Q σ} {O : Q → Y} {V W : Num → Com} {t : τ} {fin : End Q σ τ F}
  {R : World σ → τ → τ → Prop} {I : (Num → Com) → World σ → Prop} {ρ : Sets → Option Sets}

theorem E_supp {α β : Type} {T : Prog Q Y α} {f : α → β} {g : β → Rat} (h : ∀ a, (under O T).Supp a → g (f a) ≤ 0) : (under O (T.map f)).E g ≤ 0 := by
  rw [under_map]; exact E_le_const _ Rat.le_refl h
/-- Honest parties get fewer, and the invariant stays. -/
theorem late_zero (T : Tame m O I) (L : Laws G m V R) (s : State σ τ) (i : I s.1 s.2.1) (c : Adaptive C) (g : _ → Rat)
    (h : ∀ a s', I s'.1 s'.2.1 → fixed s'.1 = fixed s.1 → (∀ p, Honest s'.1 p → Honest s.1 p) → g (a, s') ≤ 0) :
    (under O (adaptive G.cmd (vouch G.cmd (G.st m)) s c)).E g ≤ 0 := by
  have idle := fun a => h a s i rfl fun _ => id
  cases c with
  | corrupt p =>
    rw [adaptive, under_ret]; split
    · exact h _ _ (T.shed _ _ _ (T.corruption _ _ _ i)) rfl fun x a => (stands.1 a).1
    · exact idle _
  | base c =>
    rw [adaptive]; split
    · next ok =>
      rw [vouch]; split
      case isFalse => rw [under_map, under_ret]; exact idle _
      rw [Face.st]
      cases z : G.inner s.2.1 s.2.2 c with
      | none => dsimp only; rw [under_map, under_ret]; exact h _ _ i rfl fun _ => id
      | some q =>
        obtain ⟨q', e1, e2⟩ := L.who _ _ _ _ z
        rw [e1, Option.bind_some, (e2 _).1] at ok
        dsimp only
        rw [map_map']
        exact E_supp fun x hx => h _ _ (T.step _ _ q i ok x hx) rfl fun _ => id
    · rw [under_ret]; exact idle _
noncomputable abbrev high (G : Face Q σ C τ) (m : Machine Q σ) (fin : End Q σ τ F) (ρ : Sets → Option Sets) (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F)
    (s : State σ τ) : Prog Q Y Bool := (A.via (adaptive G.cmd (vouch G.cmd (G.st m))) s).bind fun r => ends fin ρ r.1 r.2
theorem lost (T : Tame m O I) (L : Laws G m V R) {D : State σ τ → Prop}
    (stay : ∀ s s', D s → fixed s'.1 = fixed s.1 → (∀ p, Honest s'.1 p → Honest s.1 p) → D s')
    (no : ∀ s, D s → (ρ fun d => (s.1 d).bad) = none)
    (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) : ∀ s, I s.1 s.2.1 → D s → (under O (high G m fin ρ A s)).E ind ≤ 0 := by
  induction A with
  | ret o => intro s i d; simp only [high, via, Prog.bind, ends, T.flag _ _ i, no s d, Bool.false_eq_true, if_false, under_ret]; decide
  | coin d k ih => intro s i a; simp only [high, via, Prog.bind, under_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b s i a
  | ask c k ih =>
    intro s i d
    rw [high, via, bind_bind, under_bind]
    exact late_zero T L s i c _ fun a s' i' a0 a1 => ih a s' i' (stay s s' d a0 a1)
/-- The plays that are judged at the parties of V. -/
noncomputable def only (V : Num → Com) (ρ : Sets → Option Sets) (α : Sets) : Option Sets :=
  (ρ α).filter fun β => (∀ d, α d ⊆ β d) ∧ ∀ p, Honest (fixed V β) p ↔ Honest V p
theorem dead_lost (T : Tame m O I) (L : Laws G m V R) (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) :
    ∀ s, I s.1 s.2.1 → Dead V s → (under O (high G m fin (only V ρ) A s)).E ind ≤ 0 :=
  lost T L (fun _ _ d e a => ⟨e.trans d.1, fun z => d.2 fun p x => a p (z p x)⟩) (fun s d => Option.filter_eq_none_iff.2 fun β _ e => by
    obtain ⟨b, c⟩ := of_decide_eq_true e
    rw [← d.1] at c
    exact d.2 fun p x => ⟨((c p).2 x).1, fun y => ((c p).2 x).2 (b _ y)⟩) A
theorem sim (T : Tame m O I) (L : Laws G m V R) (hV : ∀ d, (V d).bad.length ≤ (V d).f) (hC : Covered O V R fin) (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) : ∀ s z s', Rel m V R I s z s' →
    (under O (high G m fin (only V ρ) A s)).E ind ≤ ((A.via (hold G m V) z).run (low G m O V) s').E fun r => (under O (fin V r.1.1 r.2)).E ind := by
  have nn : ∀ U : Prog Q Y Bool, 0 ≤ (under O U).E ind := fun U => E_nonneg _ ind_nonneg
  induction A with
  | ret o =>
    intro s z s' h
    simp only [high, via, Prog.bind, ends, T.flag _ _ h.inv, Bool.false_eq_true, if_false, run, E_pure]
    split
    · next β e =>
      have c := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2
      rw [h.ins.like]
      obtain ⟨κ, k, -⟩ := h.eqs.2.2
      exact (show s' = (out V (thin V κ s.2.1), s'.2) from Prod.ext k rfl) ▸ hC _ _ _ _ o κ ⟨fun _ => rfl, fun p => (c p).2⟩ (fun p => (c p).1) h.time
    · rw [under_ret]; exact nn _
  | coin d k ih => intro s z s' h; simp only [high, via, Prog.bind, under_coin, run, E_bind]; exact E_mono _ fun b => ih b s z s' h
  | ask c k ih =>
    intro s z s' h
    rw [high, via, via, bind_bind, under_bind, E_run_bind]
    exact step_le T L hV h c _ _ (fun a s z s' h => ih a s z s' h) (fun a s => dead_lost T L (k a) s) fun _ => E_nonneg _ fun _ => nn _
/-- **No loss for one family.** -/
theorem one {β : Sets} (hβ : ∀ d, (β d).length ≤ (W d).f) (hT : ∀ O, ∃ I, Tame m O I ∧ I W (start σ)) (L : Laws G m (fixed W β) R) (h0 : R (start σ) t t)
    (hC : ∀ O, Covered O (fixed W β) R fin) (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) :
    play G.cmd (G.st m) t fin W (only (fixed W β) ρ) A ≤ static G m (fixed W β) t fin (held G m t W β A) :=
  lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => by
    obtain ⟨I, T, i⟩ := hT O
    by_cases ins : ∀ p, Honest (fixed W β) p → Honest W p
    · rw [under_bind O (Prog.via ..) (fun r => fin (fixed W β) r.1 r.2), under_via, held, E_run_map]
      refine sim T L hβ (hC O) A _ _ _ ⟨i, ⟨fun _ => rfl, ins⟩, ⟨rfl, rfl, fun _ => none, ?_, nofun, nofun, fun _ _ => .inl rfl⟩,
        ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => .rfl⟩, h0⟩
      simp only [out, thin, start, ite_self, List.filter_nil]
    · exact Rat.le_trans (dead_lost T L A _ i ⟨rfl, ins⟩) (E_nonneg _ ind_nonneg)
theorem many {R : (Num → Com) → World σ → τ → τ → Prop} (hT : ∀ O, ∃ I, Tame m O I ∧ I W (start σ)) (hL : ∀ V, Laws G m V (R V))
    (h0 : ∀ V, R V (start σ) t t) (hC : ∀ O V, Covered O V (R V) fin) (hW : ∀ d, (W d).Fit) {P : Pick} (hP : P.Ok W)
    {A : Prog (Adaptive C) (Ans ⊕ Loot σ) F} (hA : A.Budget (outside P.D) 0) :
    play G.cmd (G.st m) t fin W P.read A ≤ lsum P.L fun β => static G m (fixed W β) t fin (held G m t W β A) := by
  have z : play G.cmd (G.st m) t fin W (fun _ => none) A ≤ 0 :=
    Rat.le_trans (lazy_le_of_under E2E.PF.univ_ne _ (.ret false) [] ind ind fun O _ => by
      obtain ⟨I, T, i⟩ := hT O
      rw [under_ret]
      exact lost (D := fun _ => True) T (hL W) (fun _ _ _ _ _ => trivial) (fun _ _ => rfl) A _ i trivial) (le_of_eq' (E_pure ..))
  refine Rat.le_trans ?_ (lsum_le fun β b => one (ρ := P.read) (hP.1 β b) hT (hL _) (h0 _) (hC · _) A)
  refine Rat.le_trans (b := play G.cmd (G.st m) t fin W (fun _ => none) A +
    lsum P.L fun β => play G.cmd (G.st m) t fin W (only (fixed W β) P.read) A) ?_ (by grind)
  simp only [play, Pr, E_run_bind]
  rw [← E_lsum, ← E_add]
  refine (reached (W := W) _ _ A _ hA ⟨rfl, fun d => ⟨(hW d).2.2.2.2.1, fun _ => id, fun _ => rfl⟩⟩).E_mono _ _ fun r k => ?_
  have nn : ∀ ρ, 0 ≤ ((ends fin ρ r.1.1 r.1.2).run (lazy (MM.univ Y)) r.2).E fun x => ind x.1 := fun P => E_nonneg _ fun _ => ind_nonneg _
  have sn := lsum_nonneg (u := P.L) fun β _ => nn (only (fixed W β) P.read)
  cases e : P.read fun d => (r.1.2.1 d).bad with
  | some β =>
    obtain ⟨b0, β', b1, b2⟩ := hP.2 _ k.2 β e
    have := le_lsum_of_mem (fun β _ => nn (only (fixed W β) P.read)) b1
    have := nn fun _ => none
    rw [show ends fin P.read r.1.1 r.1.2 = ends fin (only (fixed W β') P.read) r.1.1 r.1.2 by
      rw [ends, ends, only, e, Option.filter_some, if_pos (decide_eq_true ⟨b0, b2⟩)]]
    grind
  | none =>
    rw [show ends fin P.read r.1.1 r.1.2 = ends fin (fun _ => none) r.1.1 r.1.2 by rw [ends, ends, e]]
    grind
end Threshold.Moulin.Guess
