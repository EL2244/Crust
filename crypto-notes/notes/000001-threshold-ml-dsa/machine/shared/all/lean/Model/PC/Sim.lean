import Model.PC.Flat
import Model.PG.A1
import Model.PG.E
namespace E2E.PC
open Skel Skel.Dist Skel.Prog Classical MM E2E.PB
open E2E.PA (Safe)

theorem safe_and {α : Type} {E : Env} {cap : Caps} {T : Prog VQ VA α} {h : VH} {P P' : α → VH → Prop}
    (a : Safe E cap T h P) (b : Along T h P') : Safe E cap T h fun x h' => P x h' ∧ P' x h' := by
  induction T generalizing h with
  | ret x => exact ⟨a, b⟩
  | ask q k ih => exact ⟨a.1, fun y hy => ih y (a.2 y hy) (b y hy)⟩
  | coin d k ih => exact fun y hy => ih y (a y hy) (b y hy)

theorem E_le_one {α : Type} (d : Dist α) {f : α → Rat} (h : ∀ x, f x ≤ 1) : d.E f ≤ 1 := E_le_const d zero_le_one' fun x _ => h x

theorem run_sim1 {σ σ' Q A α : Type} {st : Step σ Q A} {st' : Step σ' Q A} (Rel : σ → σ' → Prop)
    (hstep : ∀ s s' q, Rel s s' → ∀ (f : A × σ → Rat) (f' : A × σ' → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, f r ≤ 1) → (∀ r, 0 ≤ f' r) → (st s q).E f ≤ (st' s' q).E f')
    (T : Prog Q A α) (s : σ) (s' : σ') (h : Rel s s') (g : α × σ → Rat) (g' : α × σ' → Rat)
    (hg : ∀ x t t', Rel t t' → g (x, t) ≤ g' (x, t')) (g1 : ∀ r, g r ≤ 1) (hg' : ∀ r, 0 ≤ g' r) :
    (T.run st s).E g ≤ (T.run st' s').E g' := by
  induction T generalizing s s' with
  | ret x => simp only [run, E_pure]; exact hg x s s' h
  | ask q k ih =>
    simp only [run, E_bind]
    exact hstep s s' q h _ _ (fun a t t' ht => ih a t t' ht) (fun r => E_le_one _ g1) (fun r => E_nonneg _ hg')
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ (fun b => ih b s s' h)

abbrev TS := (VH × VSt) × LS
noncomputable def trS (E : Env) (cap : Caps) : Step TS VQ VA := wrap (vaultH E) (lowR cap.run)
theorem E_trS (E : Env) (cap : Caps) (t : TS) (q : VQ) (G : VA × TS → Rat) : (trS E cap t q).E G =
    ((vault E t.1.2 q).run (lowR cap.run) t.2).E fun r => G (r.1.1, (((q, r.1.1) :: t.1.1, r.1.2), r.2)) := by
  simp only [trS, wrap, vaultH, E_map, E_run_map]

section
variable (E : Env) (cap : Caps) (I : VH × G2 → Prop)
def XI (x : XS) : Prop := (∀ n r d a, x.frz n = some (r, d, a) → secAt x.g n = some a) ∧
  ∀ n i v, x.h.Formed n i .seed v → x.frz n ≠ none
def RelX (t : TS) (x : XS) : Prop :=
  PG.VI t.1.1 (t.1.2, t.2) ∧ Rel2 (t.1.1, (t.1.2, t.2)) ((x.h, x.g), x.τ) ∧ I (x.h, x.g) ∧ XI x
variable {E cap I}
variable (hK : Keeps (gv E cap) I)
  (hB : ∀ s, I s → Base E cap k0 (cap.kg + 1) s.1 s.2 ∧ s.2.s.lin = [] ∧ s.2.s.disks = [] ∧ Truth E s.1 s.2)
  (hS : ∀ s q τ r, I s → ((gv E cap s q).run lz τ).Supp r → ∀ n a, secAt s.2 n = some a → secAt r.1.2.2 n = some a)
include hK hB hS

theorem step_x {t : TS} {x : XS} (hR : RelX I t x) {q : VQ} (hl : Legal E t.1.1 cap q) (hs : ∀ n, Seed q n → x.frz n ≠ none)
    (f : VA × TS → Rat) (f' : XA × XS → Rat) (f1 : ∀ r, f r ≤ 1) (f0 : ∀ r, 0 ≤ f' r)
    (hf : ∀ a t' x', SaneStep t.1.1 q a → t'.1.1 = (q, a) :: t.1.1 → RelX I t' x' → x'.tab = x.tab → x'.frz = x.frz →
      f (a, t') ≤ f' (.v a, x')) : (trS E cap t q).E f ≤ (xstep E cap x (.v q)).E f' := by
  obtain ⟨⟨h, v⟩, ls⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := hR
  have eh : h = x.h := h2.h
  let ok := fun (a : VA) (u : VH × (VSt × LS)) => SaneStep h q a ∧ u.1 = (q, a) :: h ∧ PG.VI u.1 u.2
  let ok' := fun (u : (VH × G2) × Tb) => I u.1 ∧ XI { x with h := u.1.1, g := u.1.2, τ := u.2 }
  have l1 : (trS E cap ((h, v), ls) q).E f = (gS E cap (h, (v, ls)) q).E fun r =>
      if ok r.1 r.2 then f (r.1, ((r.2.1, r.2.2.1), r.2.2.2)) else 0 := by
    rw [E_trS, ← guard_eqv E cap _ q, gR_eq, if_pos hl, E_map, E_map]
    refine E_congr_supp fun r hr => ?_
    have := PG.VI.step E cap h1 hl hr
    exact (if_pos ⟨this.1, rfl, this.2⟩).symm
  have r1 : (xstep E cap x (.v q)).E f' = ex (gv E cap (x.h, x.g) q) x.τ fun r τ' =>
      if ok' (r.2, τ') then f' (.v r.1, { x with h := r.2.1, g := r.2.2, τ := τ' }) else 1 := by
    simp only [xstep]
    rw [if_neg fun ⟨n, a, b⟩ => hs n a b, E_map]
    refine E_congr_supp fun r hr => (if_pos ⟨hK _ _ _ _ h3 hr, fun n r' d a e => hS _ _ _ _ h3 hr n a (h4.1 n r' d a e),
      fun n i w e => ?_⟩).symm
    obtain ⟨_, y, _, rfl⟩ := supp_guarded hr
    rcases List.mem_cons.1 e with c | c
    · exact hs n ⟨i, (Prod.mk.inj c).1.symm⟩
    · exact h4.2 n i w c
  rw [l1, r1]
  have b := hB _ h3
  refine flat_step2 E cap _ ((x.h, x.g), x.τ) q h2 b.1.nk b.2.1 b.2.2.1 _
    (fun r => if ok' r.2 then f' (.v r.1, { x with h := r.2.1.1, g := r.2.1.2, τ := r.2.2 }) else 1) (fun a u u' hu => ?_) fun r => ?_
  · dsimp only
    by_cases c : ok a u
    · by_cases c' : ok' u'
      · rw [if_pos c, if_pos c']
        exact hf a _ _ c.1 c.2.1 ⟨c.2.2, hu, c'.1, c'.2⟩ rfl rfl
      · rw [if_pos c, if_neg c']; exact f1 _
    · rw [if_neg c]; split
      · exact f0 _
      · exact zero_le_one'
  · split
    · exact f0 _
    · exact zero_le_one'

theorem prog_x {α : Type} (C : Prog VQ VA α) {N : Nat → Prop} {P : α → VH → Prop} (t : TS) (x : XS) (hR : RelX I t x)
    (hC : Safe E cap C t.1.1 P) (hN : Seeds N C) (hs : ∀ n, N n → x.frz n ≠ none)
    (F : α × TS → Rat) (F' : α × XS → Rat) (F1 : ∀ r, F r ≤ 1) (F0 : ∀ r, 0 ≤ F' r)
    (hF : ∀ a t' x', P a t'.1.1 → RelX I t' x' → x'.tab = x.tab → x'.frz = x.frz → F (a, t') ≤ F' (a, x')) :
    (C.run (trS E cap) t).E F ≤ ((liftX C).run (xstep E cap) x).E F' := by
  induction C generalizing t x with
  | ret a => simp only [liftX, run, E_pure]; exact hF a t x hC hR rfl rfl
  | coin d k ih =>
    simp only [liftX, run, E_bind]
    exact E_mono_supp fun b hb => ih b t x hR (hC b hb) (hN b) hs hF
  | ask q k ih =>
    simp only [liftX, run, E_bind]
    refine step_x hK hB hS hR hC.1 (fun n c => hs n (hN.1 n c)) _ _ (fun r => E_le_one _ F1) (fun r => E_nonneg _ F0)
      fun a t' x' sa e r e1 e2 => ih a t' x' r (e ▸ hC.2 a sa) (hN.2 a) (e2 ▸ hs) fun a' u u' p r' c1 c2 =>
        hF a' u u' p r' (c1.trans e1) (c2.trans e2)
end

end E2E.PC
