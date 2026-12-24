import Common.Hops.Proof.LawSim
import MoulinUnaided.Proof.Box.KeyRealTwin
import MoulinUnaided.Proof.Signer.G.KeyRealAlg
open Common.Hop Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.KeyReal
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

section
variable {Q α σ τ N A Y : Type} {R : Q → Type}
theorem mixed (μ : PMF N) {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (κ : τ → N → σ) (Inv : τ → Prop)
    (Φ : τ → ℝ≥0∞) (last : ∀ a t, Inv t → avg μ (fun n => fin a (κ t n)) ≤ Φ t)
    (step : ∀ x t (F : R x × σ → ℝ≥0∞), Inv t → (∀ a t', Inv t' → avg μ (fun n => F (a, κ t' n)) ≤ Φ t') →
      avg μ (fun n => avg (h x (κ t n)) F) ≤ Φ t) (p : Prog Q R α) :
    ∀ t, Inv t → avg μ (fun n => Hop.val h fin p (κ t n)) ≤ Φ t := by
  induction p with
  | ret a => intro t i; simp only [val_ret]; exact last a t i
  | draw q k ih => intro t i; simp only [val_draw]; rw [mean_comm]; exact mean_le _ fun b _ => ih b t i
  | ask x k ih => intro t i; simp only [val_ask]; exact step x t _ i fun a t' i' => ih a t' i'
theorem swap_le {μ : PMF N} {p : PMF A} {ν : PMF Y} {K : N → A → Y → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ y, avg μ (fun n => avg p fun a => K n a y) ≤ c) : avg μ (fun n => avg p fun a => avg ν (K n a)) ≤ c := by
  simp only [mean_comm p ν]
  rw [mean_comm]
  exact mean_le _ fun y _ => h y
def byRows : Omega ≃ (Fin 4 → Fin 3 → Fp) where
  toFun ω i a := ω (finProdFinEquiv (i, a))
  invFun v l := v (Fin.divNat (m := 4) (n := 3) l) (Fin.modNat (m := 4) l)
  left_inv ω := funext fun l => congrArg ω (finProdFinEquiv (m := 4) (n := 3).apply_symm_apply l)
  right_inv v := funext₂ fun i a => congrArg (fun p => v p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, a))
theorem redraw_le {μ : PMF N} [Fintype Y] [Nonempty Y] (L : Lens Y (Fin 4 → Fin 3 → Fp)) {K : N → Y → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ y, avg μ (fun n => avg (unif Omega) fun ω => K n (L.put y (byRows ω))) ≤ c) :
    avg μ (fun n => avg (unif Y) (K n)) ≤ c := by
  have e (n) : avg (unif Y) (K n) = avg (unif Y) fun y => avg (unif Omega) fun ω => K n (L.put y (byRows ω)) :=
    (L.redraw _).trans (congrArg _ (funext fun y => (mean_unif_equiv byRows fun v => K n (L.put y v)).symm))
  simp only [e]
  rw [mean_comm]
  exact mean_le _ fun y _ => h y
variable [Zero A] {m r r' : ℕ}
def setAt (n : Fin m → A) (r : ℕ) (v : A) : Fin m → A := fun i => if i.val = r then v else n i
theorem nth_setAt (n : Fin m → A) (v : A) (hr : r < m) : nth (setAt n r v) r = v := by simp [nth, setAt, hr]
theorem nth_setAt_ne (n : Fin m → A) (v : A) (h : r' ≠ r) : nth (setAt n r v) r' = nth n r' := by simp [nth, setAt, h]
def lensAt (hr : r < m) : Lens (Fin m → A) A where
  get n := nth n r
  put n v := setAt n r v
  get_put n v := nth_setAt n v hr
  put_get n := funext fun i => by
    unfold setAt; split_ifs with e
    · subst e; simp [nth]
    · rfl
  put_put n a b := funext fun i => by unfold setAt; split_ifs <;> rfl
end

variable {G : Setup} {O : Table} {r : ℕ} {h : Party G} {u : Run G}
structure Fam (G : Setup) where
  (s : State G) (f : ℕ → Party G → Omega → Conversion Fp → Conversion Fp) (gh : ℕ → Omega → Option Ghost) (fooled : Prop) (S : Finset ℕ)
abbrev Draws (G : Setup) := Fin G.runs → Omega
def Fam.casts (t : Fam G) (n : Draws G) : Casts G := fun r j => t.f r j (nth n r)
def Fam.at (t : Fam G) (n : Draws G) : State G × Log := (t.s.recast (t.casts n), ⟨fun r => t.gh r (nth n r), t.fooled⟩)
structure Fam.Inv (t : Fam G) : Prop where
  counted : t.s.Counted
  waits : ∀ r j, t.s.Leads r j → (t.s.place r j).stage.Waits → r ∈ t.S ∧ ∃ b mb, ∀ ω, t.gh r ω = some (b, mb, ω)
  other : ∀ r j, ¬ t.s.Leads r j → t.f r j = fun _ => id
def Fam.pot (t : Fam G) : ℝ≥0∞ :=
  (if t.fooled then 1 else 0) + (#t.S + (G.R - t.s.made) + (G.Rh - t.s.reshares) : ℕ) * (3 / 2 ^ 148)
def After {ρ : Type} (F : ρ × State G × Log → ℝ≥0∞) : Prop :=
  ∀ a (t : Fam G), t.Inv → avg (unif (Draws G)) (fun n => F (a, t.at n)) ≤ t.pot
variable {t : Fam G}
theorem named_recast (s : State G) (g) (x : Call G) : (s.recast g).named x = s.named x := by cases x <;> rfl
theorem plain_step {x : Call G} {F} (i : t.Inv) (ih : After F) (named : t.s.named x = none)
    (same : ∀ n, fixed O (answer x (t.s.recast (t.casts n))) =
      (fixed O (answer x t.s)).map fun o => (o.1, o.2.recast (t.casts n)))
    (calm : Sure O (answer x t.s) fun o => t.s.Calm o.2) (quiet : ∀ n, ¬ (t.at n).1.Fooling O (t.at n).2.ghost x) :
    avg (unif (Draws G)) (fun n => avg (logged O x (t.at n)) F) ≤ t.pot := by
  have e (n) : avg (logged O x (t.at n)) F = avg (fixed O (answer x t.s)) fun o => F (o.1, Fam.at { t with s := o.2 } n) := by
    rw [logged, mean_map, show (t.at n).1 = t.s.recast (t.casts n) from rfl, same, mean_map]
    refine congrArg _ (funext fun o => congrArg (fun l => F (o.1, o.2.recast (t.casts n), l)) ?_)
    rw [Log.after, named_recast, named]
    exact congrArg (Log.mk _) (or_iff_left (quiet n)).eq
  simp only [e]
  rw [mean_comm]
  refine mean_le _ fun o ho => (ih _ _ ?_).trans_eq ?_
  · have c := calm o ho
    exact ⟨c.counted i.counted, fun r j l w => let ⟨a, b⟩ := c.waits r j l w; i.waits r j a b,
      fun r j n => i.other r j fun l => n (c.leads r j l)⟩
  · simp only [Fam.pot, (calm o ho).made, (calm o ho).hands]
theorem Fam.Inv.lt (i : t.Inv) (hu : t.s.runs[r]? = some u) : r < G.runs := by
  have := i.counted; have := (List.getElem?_eq_some_iff.1 hu).1
  unfold State.Counted Setup.runs at *; omega

theorem put_congr {s : State G} {g g' : Casts G} (e : ∀ r' j, ¬ (r' = r ∧ j = h) → g r' j = g' r' j) (a : PartyRun G) :
    (s.recast g).put r h a = (s.recast g').put r h a := by
  refine congrArg (fun m => { s with place := m }) (funext₂ fun r' j => ?_)
  by_cases hr : r' = r
  · subst hr
    by_cases hj : j = h
    · subst hj; simp only [update_self]
    · simp only [update_self, update_of_ne hj, State.recast, e r' j fun x => hj x.2]
  · simp only [update_of_ne hr, State.recast, e r' j fun x => hr x.1]
def Fam.read (t : Fam G) (r : ℕ) (h : Party G) (ω : Omega) (a : PartyRun G) (E : Prop) : Fam G :=
  ⟨t.s.put r h a, update t.f r fun _ _ => id, update t.gh r fun _ => t.gh r ω, t.fooled ∨ E, t.S.erase r⟩
theorem read_set (ω a E n v) : (t.read r h ω a E).at (setAt n r v) = (t.read r h ω a E).at n := by
  have e {β : Type} (f : ℕ → Omega → β) (hf : ∀ ω ω', f r ω = f r ω') (r') : f r' (nth (setAt n r v) r') = f r' (nth n r') := by
    by_cases x : r' = r
    · subst x; exact hf ..
    · rw [nth_setAt_ne n v x]
  refine congrArg₂ (fun g l => (State.recast _ g, Log.mk l _)) (funext₂ fun r' j => ?_) (funext fun r' => ?_)
  · exact e (fun r ω => (t.read _ h _ a E).f r j ω) (fun _ _ => by simp only [Fam.read, update_self]) r'
  · exact e _ (fun _ _ => by simp only [Fam.read, update_self]) r'
theorem read_inv (i : t.Inv) (l : t.s.Leads r h) (ω) {a : PartyRun G} (w : ¬ a.stage.Waits) (E) : (t.read r h ω a E).Inv where
  counted := i.counted
  waits r' j l' w' := by
    have x := put_waits w w'
    have ne : r' ≠ r := fun e => x.1 ⟨e, State.Leads.unique (s := t.s) l' (e ▸ l)⟩
    have y := i.waits r' j l' x.2
    exact ⟨mem_erase.2 ⟨ne, y.1⟩, by simpa only [Fam.read, update_of_ne ne] using y.2⟩
  other r' j n := by
    by_cases e : r' = r
    · subst e; simp only [Fam.read, update_self]
    · simp only [Fam.read, update_of_ne e]; exact i.other r' j n
theorem first_step {F} {d dw a} (ok : G.Ok) (good : Good O) (i : t.Inv) (ih : After F) (hu : t.s.runs[r]? = some u)
    (hl : lead u.parties = some h) (w : (t.s.place r h).stage.Waits) (msg : Omega → Msg) (mem : Omega → PartyRun G)
    (hm : ∀ ω, ¬ (mem ω).stage.Waits) (d1 : Vec 5 Fp) (step : ∀ n, (t.at n).1.step r h u (.sums d dw a) =
      pure (some (msg (nth n r), (t.at n).1.put r h (mem (nth n r)))))
    (fool : ∀ n gh, (t.at n).1.Fooling O gh (.net r h (.sums d dw a)) ↔ ∃ γ ∈ gh r, Fools O u.home u.sid (t.s.held r) γ d1 a) :
    avg (unif (Draws G)) (fun n => avg (logged O (.net r h (.sums d dw a)) (t.at n)) F) ≤ t.pot := by
  obtain ⟨hS, b, mb, hg⟩ := i.waits r h ⟨u, hu, hl⟩ w
  let E (ω : Omega) := Fools O u.home u.sid (t.s.held r) (b, mb, ω) d1 a
  have e (n) : avg (logged O (.net r h (.sums d dw a)) (t.at n)) F =
      F (some (msg (nth n r)), (t.read r h (nth n r) (mem (nth n r)) (E (nth n r))).at n) := by
    have hu' : (t.at n).1.runs[r]? = some u := hu
    simp only [logged, answer, State.inRun, hu', Option.elim, step, fixed_tried, fixed_pure, PMF.pure_map, Option.map_some,
      mean_pure]
    refine congrArg (fun z => F (_, z)) (Prod.ext ?_ ?_)
    · refine (put_congr (fun r' j x => ?_) _).trans (put_recast (hm _))
      by_cases y : r' = r
      · subst y
        simp only [Fam.casts, Fam.read, update_self]
        rw [i.other r' j fun l => x ⟨rfl, l.unique ⟨u, hu, hl⟩⟩]
      · simp only [Fam.casts, Fam.read, update_of_ne y]
    · refine congrArg₂ Log.mk (funext fun r' => ?_) (congrArg (t.fooled ∨ ·) (propext ?_))
      · by_cases y : r' = r
        · subst y; simp only [Fam.read, update_self]; rfl
        · simp only [Fam.read, update_of_ne y]; rfl
      · rw [fool]; simp only [Fam.at, hg, Option.mem_def, Option.some.injEq, exists_eq_left', E]
  simp only [e]
  refine ((lensAt (i.lt hu)).fresh (fun n ω => F (some (msg ω), (t.read r h ω (mem ω) (E ω)).at n))
    fun n v => funext fun ω => congrArg (fun z => F (_, z)) (read_set ..)).trans_le ?_
  rw [mean_comm]
  have step (ω) : (t.read r h ω (mem ω) (E ω)).pot ≤ (if E ω then 1 else 0) + ((if t.fooled then 1 else 0) +
      (#(t.S.erase r) + (G.R - t.s.made) + (G.Rh - t.s.reshares) : ℕ) * (3 / 2 ^ 148)) := by
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    by_cases x : t.fooled <;> by_cases y : E ω <;> simp [Fam.read, x, y]
  refine (mean_mono _ fun ω _ => (ih _ _ (read_inv i ⟨u, hu, hl⟩ ω (hm ω) _)).trans (step ω)).trans ?_
  rw [mean_add, mean_const, Fam.pot, ← card_erase_add_one hS, add_right_comm _ 1, add_right_comm _ 1, Nat.cast_add_one,
    add_mul, one_mul]
  exact (add_le_add (fools_rare ok good ..) le_rfl).trans_eq ((add_comm _ _).trans (add_assoc _ _ _))
end MoulinUnaided.Box.KeyReal
