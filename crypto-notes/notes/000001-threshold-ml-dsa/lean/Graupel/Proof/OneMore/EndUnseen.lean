import Graupel.Proof.LastMessage.EndQuiet
import Graupel.Proof.OneMore.EndTwin
open Common.Hop Graupel.LastMessage.End
/-! # Graupel: a forgery at a written point is about as likely as one at an unwritten point -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (G : (z : Inner) → z.Ans) (k : Plain) (τ : Name)

/-! ## An attempt whose lock did not answer -/
theorem other_keeps {x s} (hx : ¬ ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1 b ∧ y.m = some m)
    (h : ∀ z, s.2.own z ≠ some τ) : ∀ r ∈ (watched C E G k x s).support, ∀ z, r.2.2.own z ≠ some τ := fun r hr z => by
  obtain ⟨-, -, ⟨-, -, c, -⟩ | ⟨y, m, w, q, b, rfl, e, -, ready, -, -, c⟩⟩ := watched_moves C E G k x s r hr
  · exact c ▸ h z
  · rw [c]; simp only [Ghost.opened, Owners.put]; split_ifs
    exacts [fun u => hx ⟨y, b, m, rfl, Option.some.inj u, ready, e⟩, h z]
variable {E k τ} in
theorem owned_cell {s : Full E} (h : ∀ z, s.2.own z ≠ some τ) {y p z} (u : (s.2.opened τ y p).own z = some τ) : ∃ j, y j = z :=
  by_contra fun n => h z ((if_neg n).symm.trans u)
theorem early_le (good : SetAt.Good k.pk.A) (p : Prog (Call Inner (Fin 8)) InReply Output) : ∀ s, (∀ z, s.2.own z ≠ some τ) →
    val (watched C E G k) (hit E G k false τ true) p s ≤ End.odds * val (watched C E G k) (hit E G k false τ false) p s := by
  induction p with
  | ret o => intro s h; rw [val_ret, hit, event_zero fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s h
  | ask x f ih =>
    intro s h
    rw [val_ask, val_ask]
    by_cases hx : ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1 b ∧ y.m = some m
    swap
    · rw [← avg_mul]
      exact avg_le_avg fun r hr => ih r.1 r.2 (other_keeps C E G k τ hx h r hr)
    obtain ⟨y, b, m, rfl, rfl, ready, e⟩ := hx
    have blank {c q o} : Blank y.τ false (erase s.1.2.1 c, s.1.2.2.put c o).1 (s.2.opened y.τ c q) := fun z u _ =>
      if_pos (owned_cell h u)
    have old (mu q) : (s.1.1.opened y mu q).stage y.τ ≠ .new := (update_self ..).trans_ne (staged_ne _)
    rw [avg_opened C E G k good.2 s ready e, avg_opened C E G k good.2 s ready e]
    dsimp only
    refine weigh ?_ ((avg_le_avg fun o _ => (avg_le_avg fun r _ => (hit_blank C E G k y.τ false _ _ (old _ _) blank).le).trans
        (avg_const ..).le).trans (avg_const ..).le)
    rw [← avg_mul]
    refine le_of_le_of_eq ?_ (avg_swap (seen G (vis s.1.2)) _)
    refine avg_le_avg fun o _ => avg_le_avg fun u _ => after_le E k good.1 y b _ _ fun w q q' l => ?_
    simp only [next, l]
    refine twin_le C E G k y.τ good.2 false _ _ _ ⟨rfl, rfl, rfl, fun τ' n => ?_, old _ _, old _ _, fun v => ?_, ?_, rfl, rfl, nofun, blank⟩
    · have n := n.resolve_right nofun
      exact (update_of_ne n ..).trans (update_of_ne n ..).symm
    · replace v := (update_self ..).symm.trans v
      refine (update_self ..).trans ?_
      rcases q with _ | q
      · cases q'; exacts [rfl, nomatch l]
      · cases v
    · rw [vis_first _ _ (cells_inj good.2 ..), vis_erase]

/-! ## An attempt whose lock answered -/
variable {E} in
structure Tame (s : Full E) : Prop where
  cells : Solving E (s.1.1, vis s.1.2)
  locked : ∀ τ ∈ s.2.locked, s.1.1.stage τ ≠ .new
theorem wrote_vis {s s' : Covers} {y} (h : Wrote true s s' y) (z) (u : vis s' z ≠ none) : vis s z ≠ none ∨ ∃ j, y j = z :=
  or_iff_not_imp_right.2 fun n => by rwa [vis, (h.1 z n).1, (h.1 z n).2] at u
theorem tame_step (x s) (h : Tame s) : ∀ r ∈ (watched C E G k x s).support, Tame r.2 ∧ s.1.1.mus ⊆ r.2.1.1.mus := by
  intro r hr
  obtain ⟨⟨old, -, l, got⟩, -, move⟩ := watched_moves C E G k x s r hr
  have lock (τ) (m : τ ∈ r.2.2.locked) : r.2.1.1.stage τ ≠ .new := old τ ((List.mem_append.1 (l ▸ m)).elim
    (fun m => let ⟨_, _, _, e⟩ := got τ (Option.mem_toList.1 m); e.trans_ne nofun) (h.locked τ))
  obtain ⟨a, b, -⟩ | ⟨y, m, w, q, b, rfl, e, -, -, a, c, -⟩ := move
  · refine ⟨⟨fun z u => ?_, lock⟩, a ▸ List.Subset.refl _⟩
    show ∃ mu ∈ r.2.1.1.mus, _
    rw [a]; exact h.cells z (b ▸ u)
  · exact ⟨⟨solving_put h.cells (length_muOf ..) (congrArg (·.mus) a) (wrote_vis c), lock⟩, a ▸ List.subset_cons_self ..⟩
/-- Sixteen uniform values hold no good challenge with chance most or less. -/
def Lucky : Prop := avg values (fun u => if firstGood (ballsOf (truth G) u) = none then 1 else 0) ≤ .ofReal most
theorem odds_of {x y : ℝ≥0∞} (one : x ≤ 1) (h : x ≤ .ofReal most * y + .ofReal most * x) : x ≤ End.odds * y := by
  have a := most_pos; have a' := most_lt
  have top : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top one
  have split : x = .ofReal (1 - most) * x + .ofReal most * x := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) a.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have less : .ofReal (1 - most) * x ≤ .ofReal most * y :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top top)).1 (split.symm.trans_le h)
  have pos : 0 < 1 - most := by linarith
  calc x = .ofReal (1 - most)⁻¹ * (.ofReal (1 - most) * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ .ofReal (1 - most)⁻¹ * (.ofReal most * y) := mul_le_mul_right less _
    _ ≤ End.odds * y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), End.odds]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [mul_comm, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left a.le (one_le_pow₀ one_le_phi)) pos.le
/-- X is the mean over attempts of a win at a written point, which needs that all 16 values were written, and Y is that of
a win at an unwritten point. -/
theorem fall_le {v : Bytes → Out} {X Y : (Fin 16 → Out) → (Fin 16 → Out) → ℝ≥0∞}
    (luck : avg values (fun u => if firstGood (ballsOf v u) = none then 1 else 0) ≤ .ofReal most) (one : ∀ o u, X o u ≤ 1)
    (zero : ∀ o u, firstGood (ballsOf v o) = none ∨ firstGood (ballsOf v u) ≠ none → X o u = 0)
    (pair : ∀ o u u', firstGood (ballsOf v o) ≠ none → firstGood (ballsOf v u) ≠ none → firstGood (ballsOf v u') = none → X (swap v o u) u' ≤ Y o u) :
    avg values (fun o => avg values (X o)) ≤ End.odds * avg values fun o => avg values (Y o) := by
  let H (f : Fin 16 → Out) : ℝ≥0∞ := avg values (X f)
  have H1 (f) : H f ≤ 1 := Hyb.avg_le_one _ (one f)
  have small (f) (y : ℝ≥0∞) (h : ∀ u', firstGood (ballsOf v u') = none → X f u' ≤ y) : H f ≤ .ofReal most * y := by
    refine le_trans (avg_le_avg (F' := fun u' => y * if firstGood (ballsOf v u') = none then 1 else 0) fun u' _ => ?_) ?_
    · split_ifs with n
      · rw [mul_one]; exact h u' n
      · rw [zero f u' (.inr n)]; exact zero_le
    · rw [avg_mul, mul_comm]; exact mul_le_mul_left luck _
  refine odds_of (Hyb.avg_le_one _ H1) ?_
  refine (avg_swap v H).symm.trans_le ?_
  rw [← avg_mul, ← avg_mul, ← avg_add]
  refine avg_le_avg fun o _ => ?_
  by_cases n : firstGood (ballsOf v o) = none
  · simp only [swap_else (.inl n)]
    rw [avg_const, show H o = 0 from (congrArg _ (funext fun u => zero o u (.inl n))).trans (avg_const ..)]
    exact zero_le
  refine le_trans (avg_le_avg (F' := fun u => .ofReal most * Y o u + H o * if firstGood (ballsOf v u) = none then 1 else 0) fun u _ => ?_) ?_
  · split_ifs with n'
    · rw [swap_else (.inr n'), mul_one]; exact le_add_self
    · exact le_add_right (small _ _ fun u' => pair o u u' n n')
  · rw [avg_add, avg_mul, avg_mul, mul_comm (H o)]
    exact add_le_add_right (mul_le_mul_left luck _) _
theorem val_le_one {late d} (p : Prog (Call Inner (Fin 8)) InReply Output) (s) : val (watched C E G k) (hit E G k late τ d) p s ≤ 1 :=
  Hyb.avg_le_one _ fun _ => by
    unfold hit event; generalize Won _ _ _ _ _ = P; split_ifs; exacts [le_rfl, zero_le]
theorem after_held {A T o c out} : ∀ r ∈ (after A T o c out).support, r.2.map (·.2.1.pick) = firstGood c := by
  unfold after
  cases firstGood c <;> simp only [Option.elim, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  · rintro _ ⟨_, -, rfl⟩; rfl
  · rintro _ ⟨_, -, _, -, rfl⟩; rfl
theorem late_le (good : SetAt.Good k.pk.A) (luck : Lucky G) (p : Prog (Call Inner (Fin 8)) InReply Output) :
    ∀ s, Tame s → (∀ z, s.2.own z ≠ some τ) →
    val (watched C E G k) (hit E G k true τ true) p s ≤ End.odds * val (watched C E G k) (hit E G k true τ false) p s := by
  induction p with
  | ret o => intro s _ h; rw [val_ret, hit, event_zero fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s t h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s t h
  | ask x f ih =>
    intro s tame h
    rw [val_ask, val_ask]
    by_cases hx : ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1 b ∧ y.m = some m
    swap
    · rw [← avg_mul]
      exact avg_le_avg fun r hr => ih r.1 r.2 (tame_step C E G k x s tame r hr).1 (other_keeps C E G k τ hx h r hr)
    obtain ⟨y, b, m, rfl, rfl, ready, e⟩ := hx
    have old (mu q) : (s.1.1.opened y mu q).stage y.τ ≠ .new := (update_self ..).trans_ne (staged_ne _)
    have balls (u) : ballsOf (seen G (vis s.1.2)) u = ballsOf (truth G) u := funext fun j =>
      congrArg sampleInBall (off G tame.cells (by rw [length_take48]; decide))
    have inj (mu w) := cells_inj good.2 y mu w
    rw [avg_opened C E G k good.2 s ready e, avg_opened C E G k good.2 s ready e]
    dsimp only
    generalize muOf (seen G (vis s.1.2)) k.pk m = mu
    generalize hv : seen G (vis s.1.2) = v at balls
    have one {o u j j' w q} (a : firstGood (ballsOf v o) = some j) (a' : firstGood (ballsOf v u) = some j')
        (l : Option.map (·.2.1.pick) q = some j') : Blank y.τ true (first v s.1.2.1 (y.cells k.pk.A mu w) o u)
        (s.2.opened y.τ (y.cells k.pk.A mu w) (Option.map (fun h : Held => y.cells k.pk.A mu w h.2.1.pick) q)) := fun z c d => by
      obtain ⟨i, rfl⟩ := owned_cell h c
      obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 l
      rw [first_both a a', update_of_ne fun n => d rfl ((update_self ..).trans (congrArg some n.symm)), erase_at]
    rw [mul_add, ← mul_assoc, mul_comm End.odds, mul_assoc]
    refine add_le_add (mul_le_mul_right (fall_le (v := v) (by simp only [balls]; exact luck) (fun o u => Hyb.avg_le_one _ fun _ => val_le_one ..)
      (fun o u c => ?_) fun o u u' a a' n => ?_) _) ((mul_le_mul_right ((avg_le_avg fun o _ => (avg_le_avg fun r _ =>
        (hit_blank C E G k y.τ true _ _ (old _ _) fun z u _ => if_pos (owned_cell h u)).le).trans (avg_const ..).le).trans
        (avg_const ..).le) _).trans ((mul_zero _).trans_le zero_le))
    · refine le_antisymm ((avg_le_avg fun r hr => le_of_eq ?_).trans (avg_const ..).le) zero_le
      have held := after_held r hr
      rcases a : firstGood (ballsOf v o) with _ | j
      · rw [swap_else (.inl a), a, Option.map_eq_none_iff] at held
        have shut : (s.1.1.opened y mu r.2).stage y.τ = .over := (update_self ..).trans (by rw [held]; rfl)
        exact hit_never C E G k y.τ _ _ _ shut fun l => tame.locked _ l ready.2.1
      · obtain ⟨j', a'⟩ := Option.ne_none_iff_exists'.1 (c.resolve_left (a.trans_ne nofun))
        rw [(swap_both a a').1, (swap_both a a').2] at held
        exact hit_blank C E G k y.τ true _ _ (old _ _) (one a a' held)
    · obtain ⟨j, a⟩ := Option.ne_none_iff_exists'.1 a
      obtain ⟨j', a'⟩ := Option.ne_none_iff_exists'.1 a'
      rw [swap_else (o := swap v o u) (.inr n)]
      refine avg_le_avg fun r hr => ?_
      have held := after_held r hr
      rw [(swap_both a a').1, (swap_both a a').2] at held
      simp only [next]
      refine twin_le C E G k y.τ good.2 true _ _ _ ⟨rfl, rfl, rfl, fun _ _ => rfl, old _ _, old _ _, id, ?_, rfl, rfl, fun _ => rfl,
        one a a' held⟩
      rw [vis_first _ _ (inj ..), vis_first _ _ (inj ..), swap_else (o := swap v o u) (.inr n)]
end Graupel.Proof.Sign.Once
