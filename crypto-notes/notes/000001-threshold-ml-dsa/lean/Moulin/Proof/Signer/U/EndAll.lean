import Common.Hops.Proof.Tools
import Moulin.Proof.Signer.U.EndMark
open Common Common.Hop Shared.Gauss
noncomputable section
namespace Moulin.Proof.Firm
namespace End
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf checkSis pure_le length_muOf)
open Common (length_take48)
open scoped ENNReal
variable (C : Caps) (nu : Key)

def guarded {Q : Type} (H : Bytes → Prog Q (fun _ => Out) Out) (o : Claim) (s : State × Marks) : Prog Q (fun _ => Out) Bool :=
  s.1.named.elim (pure false) fun n => (fun x => decide (∃ y ∈ x, (s.1.set y.1 = none ∨ s.2 y.1 ≠ none) ∧ y.1.take 32 ≠ List.ofFn nu)) <$>
    o.1.elim (pure none) (spots (look H s.1.set) (s.1.pk n.2))
theorem via_guarded {Q Q' : Type} (r : Q → Prog Q' (fun _ => Out) Out) (H : Bytes → Prog Q (fun _ => Out) Out) (o s) :
    (guarded nu H o s).via r = guarded nu (fun y => (H y).via r) o s := by
  unfold guarded
  cases s.1.named
  · rfl
  · cases o.1
    · rfl
    · simp only [Option.elim_some, Hop.via_map, via_spots, via_look]
theorem noDraw_look {Q : Type} {H : Bytes → Prog Q (fun _ => Out) Out} (h : ∀ y, NoDraw (H y)) (set y) : NoDraw (look H set y) := by
  unfold look; cases set y; exacts [h y, trivial]
theorem avg_swap {α β : Type} (p : PMF α) (p' : PMF β) (φ : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' (φ a)) = avg p' fun b => avg p (φ · b) := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm (p _)]; exact ENNReal.tsum_comm
theorem avg_one {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) (h : ∀ x y, E x → E y → x = y) {n : ℕ} (c : Fintype.card α = 2 ^ n) :
    avg (unif α) (fun x => if E x then 1 else 0) ≤ .ofReal (1 / 2 ^ n) := by
  refine (avg_some E (Finset.univ.filter E) fun _ h => by simpa using h).trans (ENNReal.ofReal_le_ofReal ?_)
  have a : (Finset.univ.filter E).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy =>
    h x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  rw [c, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
theorem card_key (i : Fintype Key) : @Fintype.card _ i = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  exact (pow_mul 2 8 32).symm
theorem prefix_rare (b : Bytes) :
    avg (unif Key) (fun nu => @ite _ (b = List.ofFn nu) (propDecidable _) 1 0) ≤ .ofReal (1 / 2 ^ 256) :=
  avg_one (fun nu : Key => b = List.ofFn nu) (fun _ _ u v => List.ofFn_injective (u.symm.trans v)) (card_key _)
theorem guess_last (g) (o s) : fixed g (sampled left o s) true ≤
    avg (unif Key) (fun nu => fixed g (guarded nu left o s) true) + .ofReal (1 / 2 ^ 256) := by
  unfold sampled guarded
  cases s.1.named with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  | some n =>
    have nd := noDraw_spots (noDraw_look (H := left) (fun _ => noDraw_call _) s.1.set) (s.1.pk n.2) o.1
    simp only [Option.elim_some, fixed_map, fixed_eval g nd, PMF.pure_map]
    generalize Hop.eval g (o.1.elim (pure none) (spots (look left s.1.set) (s.1.pk n.2))) = x
    by_cases h : ∃ y ∈ x, s.1.set y.1 = none ∨ s.2 y.1 ≠ none
    swap; · exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simpa using h)) zero_le
    obtain ⟨y, hy, h⟩ := h
    refine (PMF.coe_le_one _ _).trans (le_trans ?_ (add_le_add le_rfl (prefix_rare (y.1.take 32))))
    rw [← Core.avg_add]
    refine (avg_const (unif Key) 1).ge.trans (avg_le_avg fun nu _ => ?_)
    by_cases e : y.1.take 32 = List.ofFn nu
    · rw [if_pos e]; exact le_add_self
    · rw [if_neg e, decide_eq_true ⟨y, hy, h, e⟩, PMF.pure_apply_self, add_zero]

def solverHost (x : Proof.Chain.Ask) (s : Key × State × Marks) : Common.P (x.Reply × Key × State × Marks) :=
  (fun y => (y.1, s.1, y.2)) <$> looping C (hashAt s.1) (freshAt s.1) x s.2
def solverLast (o : Claim) (s : Key × State × Marks) : Common.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := match s.2.1.named, o.1 with
  | some n, some f => (fun x => ((s.2.2 (x.1 ++ w1Encode x.2.1)).elim x.1 (standIn s.1), x.2.1, f.2.1.z)) <$>
      recompute (look (hashAt s.1) s.2.1.set) (s.2.1.pk n.2) f.1 f.2.1
  | _, _ => pure ([], 0, 0)
theorem solver_run (B : Inner) (i : Mat × Vec 6 Fq) : (toSis C).run B i = sample (unif Key) >>= fun nu =>
    (B i.1).serve (solverHost C) (nu, .start i.1 i.2, fun _ => none) >>= fun r => solverLast r.1 r.2 := by
  have e (p : Common.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : aside (toSis C).ν (upper p) = p := by
    rw [show (toSis C).ν = fun _ => pure () from funext fun e => e.elim]; exact Core.aside_upper p
  rw [← e (sample _ >>= _)]
  refine congrArg (aside (toSis C).ν) (congrArg (Prog.draw _) (funext fun nu => ?_))
  change (B i.1).serve (toSis C).host (nu, .start i.1 i.2, fun _ => none) >>= (fun r => (toSis C).last r.1 r.2) =
    upper ((B i.1).serve (solverHost C) (nu, .start i.1 i.2, fun _ => none) >>= fun r => solverLast r.1 r.2)
  unfold upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
variable (G : Bytes → Out)
theorem solve_last {A t} (o) {s : State × Marks} (h : Marked G nu A t s) : fixed G (guarded nu (hashAt nu) o s) true ≤
    fixed G ((fun b : Prop => decide b) <$> (solverLast o (nu, s) >>= checkSis A t)) true := by
  have nl := noDraw_look (H := hashAt nu) (fun _ => noDraw_call _) s.1.set
  unfold guarded solverLast
  dsimp only
  cases s.1.named with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  | some n =>
    cases o.1 with
    | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) zero_le
    | some f =>
      refine (congrArg (· true) (fixed_eval G (noDraw_map _ (noDraw_spots nl _ (some f))))).trans_le (le_of_le_of_eq (pure_le ?_)
        (congrArg (· true) (fixed_eval G (noDraw_map _ (noDraw_bind (noDraw_map _ (noDraw_recompute nl ..)) fun _ =>
          Core.noDraw_check A t _)))).symm)
      simp only [eval_map, eval_bind, eval_pure, eval_recompute, checkSis, eval_call, decide_eq_true_eq, Option.elim_some]
      rintro ⟨y, hy, free, pre⟩
      obtain ⟨z, ct, p⟩ := point_some G (spots_some G hy).1
      generalize hm : muOf _ _ _ = mu at p
      have len : mu.length = 64 := (congrArg List.length hm).symm.trans (length_muOf _ _ _)
      have called {x} (e : s.1.set x = none) (l : x.length = 48 ∨ x.length = 832 ∧ x.take 32 ≠ List.ofFn nu) :
          Hop.eval G (look (hashAt nu) s.1.set x) = G x := by rw [look, e]; exact congrArg G (if_pos l)
      have l48 : f.2.1.ct.length = 48 := (congrArg List.length ct).trans (length_take48 _)
      have short := called (by_contra fun c => by have := (h.2.2 _).1 c; omega) (.inl l48)
      rw [← p]
      generalize hw : highOf _ _ _ = w at p ⊢
      have key : ((s.2 y.1).elim mu (standIn nu)).length = 64 ∧
          G ((s.2 y.1).elim mu (standIn nu) ++ w1Encode w) = Hop.eval G (look (hashAt nu) s.1.set y.1) := by
        cases e : s.2 y.1 with
        | none =>
          refine ⟨len, (congrArg G p.symm).trans (called (free.resolve_right fun c => c e) (.inr ⟨?_, pre⟩)).symm⟩
          rw [p, List.length_append, len, length_w1Encode]
        | some a =>
          obtain ⟨mu', w', l, u, v⟩ := (h.2.2 _).2 a e
          refine ⟨length_standIn .., ?_⟩
          rw [look, v, (List.append_inj (p.symm.trans u) (len.trans l.symm)).2]; rfl
      refine ⟨key.1, z.le.trans (by norm_num), ?_⟩
      rw [key.2, ← ct, ← short, ← hw, ← h.2.1, ← h.1]
      exact solves' s.1.A s.1.T f.2.1.z f.2.1.h _
def rounded {Q : Type} (H : Bytes → Prog Q (fun _ => Out) Out) (F : Side → Prog Q (fun _ => Out) Out)
    (last : Claim → State × Marks → Prog Q (fun _ => Out) Bool) (B : Inner) : Prog Q (fun _ => Out) Bool :=
  sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t =>
    (B A).serve (looping C H F) (State.start A t, fun _ => none) >>= fun r => last r.1 r.2
theorem guess_le (B : Inner) : lazy (fun _ => unif Out) (rounded C left right (sampled left) B) (fun _ => none) true ≤
    lazy (fun _ => unif Out) (sample (unif Key) >>= fun nu => rounded C left right (guarded nu left) B) (fun _ => none) true +
      .ofReal (1 / 2 ^ 256) := by
  refine (lazy_le _ _ (sample (unif Key) >>= fun nu => rounded C left right (guarded nu left) B) (pure false) 1
    (.ofReal (1 / 2 ^ 256)) fun g => ?_).trans (by rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero])
  refine le_trans ?_ (add_le_add le_self_add le_rfl)
  simp only [one_mul, rounded, Core.fixed_sample, bind_true, fixed_run, val]
  rw [avg_swap (unif Key), ← avg_const (unif Mat) (.ofReal _), ← Core.avg_add]
  refine avg_le_avg fun A _ => ?_
  rw [avg_swap (unif Key), ← avg_const (unif (Vec 6 Fq)) (.ofReal _), ← Core.avg_add]
  refine avg_le_avg fun t _ => ?_
  rw [avg_swap (unif Key), ← avg_const (lawWith _ (B A) _) (.ofReal _), ← Core.avg_add]
  exact avg_le_avg fun r _ => guess_last g r.1 r.2
theorem placed (T : Tools) (B : Inner) : lazy (fun _ => unif Out) (rounded C left right (guarded nu left) B) (fun _ => none) =
    lazy (fun _ => unif Out) (rounded C (hashAt nu) (freshAt nu) (guarded nu (hashAt nu)) B) fun _ => none := by
  rw [← T.tables.1 _ Bytes _ (fun _ => Out) (fun _ => Out) _ (fun _ => unif Out) (place nu) (fun _ => id) _
    (place_injective nu) fun _ => PMF.map_id _]
  simp only [rounded, Hop.via_bind, via_sample, Hop.via_serve, via_looping, via_guarded]; rfl
theorem solve_le (B : Inner) : lazy (fun _ => unif Out) (sample (unif Key) >>= fun nu =>
    rounded C (hashAt nu) (freshAt nu) (guarded nu (hashAt nu)) B) (fun _ => none) true ≤ lazy (fun _ => unif Out)
    (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> ((toSis C).run B i >>= checkSis i.1 i.2))
    (fun _ => none) true := by
  refine (lazy_le _ _ (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> ((toSis C).run B i >>= checkSis i.1 i.2))
    (pure false) 1 0 fun G => ?_).trans (by rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero, add_zero])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [one_mul, Core.fixed_sample, Core.fixed_sample, Reprogram.unif_prod]
  simp only [rounded, solver_run, LawfulMonad.bind_assoc, _root_.map_bind, Core.fixed_sample, bind_true]
  rw [avg_swap (unif Key)]
  refine avg_le_avg fun A _ => ?_
  rw [avg_swap (unif Key)]
  refine avg_le_avg fun t _ => avg_le_avg fun nu _ => ?_
  rw [fixed_run, fixed_run G _ fun o s => solverLast o s >>= fun x => (fun b : Prop => decide b) <$> checkSis A t x]
  refine val_le_rel (fun s s' => s' = (nu, s) ∧ Marked G nu A t s) (fun o s _ e => ?_) (fun x s _ F F' e i => ?_) _ _ _
    ⟨rfl, rfl, rfl, fun _ => ⟨fun c => (c rfl).elim, nofun⟩⟩
  · rw [e.1, ← _root_.map_bind]; exact solve_last nu G o e.2
  · rw [e.1, solverHost, fixed_map, avg_map]
    exact avg_le_avg fun r hr => i r.1 r.2 _ ⟨rfl, looping_marked G nu C x e.2 r hr⟩
end End
open Classical Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Firm.End in
theorem solves (T : Tools) : Solves := fun C B => by
  have e : lazy (fun _ => unif Out) (sample (unif Key) >>= fun nu => rounded C left Firm.End.right (guarded nu left) B) (fun _ => none) =
      lazy (fun _ => unif Out) (sample (unif Key) >>= fun nu =>
        rounded C (hashAt nu) (freshAt nu) (guarded nu (hashAt nu)) B) fun _ => none :=
    congrArg (unif Key).bind (funext fun nu => placed C nu T B)
  have := (guess_le C B).trans (add_le_add ((congrArg (· true) e).trans_le (solve_le C B)) le_rfl)
  rw [tabled, rounds, chance_on, Core.sis_eq, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) this
end Moulin.Proof.Firm
