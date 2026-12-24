import Common.Hops.Proof.On
import Shared.Games.Ring.Code
import Moulin.Proof.Gauss.Core.Dom
import Moulin.Proof.Gauss.Core.Key
import Moulin.Proof.Gauss.Core.Sis
import Moulin.Proof.Gauss.Core.SisKeep
import Moulin.Proof.Lines.Chain.Plan
import Moulin.Proof.Lines.Chain.TopBuilt
open Common Common.Hop Shared.Gauss
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box
open Common (Game)
open Shared.Gauss.Core (muOf highOf checkSis Solved eval_recompute eval_verify noDraw_recompute noDraw_verify noDraw_check pure_le length_muOf support_fixed leaves_mono sis_eq odds_real odds_unif)
open Common (length_take48)
open scoped ENNReal
attribute [local irreducible] least moved first
variable {β : Type} (C : Caps)

def run (last : Claim → State → Common.P β) (p : Prog Ask Ask.Reply Claim) (s : State) : Common.P β :=
  p.serve (reply (simulate C)) s >>= fun r => last r.1 r.2
def plain (k : Mat → PMF (Vec 6 Fq)) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let t ← sample (k A); pure (A, State.start A t)) (reply (simulate C)) ending
theorem plain_eq (k B) : (plain C k).chance B = (((unif Mat).bind fun A => (k A).bind fun t =>
    lazy (fun _ => unif Out) (run C ending (B A) (.start A t)) fun _ => none) true).toReal := by
  rw [plain, chance_on]; rfl
theorem toKey_law (B : Inner) (i : Mat × Vec 6 Fq) : fixed (fun _ => ()) ((toKey C).run B i) =
    lazy (fun _ => unif Out) (run C ending (B i.1) (.start i.1 i.2)) fun _ => none := by
  rw [Layer.run, fixed_aside]
  refine congrArg (lazy _ · _) ?_
  change raise ((B i.1).serve (toKey C).host (.start i.1 i.2) >>= fun r => (toKey C).last r.1 r.2) = _
  refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans ?_) (funext fun r => raise_lower _))
  exact congrArg (Prog.serve · _ _) (funext fun x => funext fun s => raise_lower _)
theorem unguard (B : Inner) : (core C .first true).chance B ≤ (plain C fun A => keyLaw.map (Common.image A)).chance B := by
  refine on_le _ (fun _ σ s => σ.2 = s) (fun g F F' u => ?_) (fun g x σ s F F' e u => ?_) (fun g a σ s e => ?_) B
  · simp only [Core.fixed_sample, fixed_pure, PMF.bind_map, comp_def, avg_bind, avg_pure]
    exact avg_le_avg fun A _ => avg_le_avg fun s _ => u _ _ _ rfl
  · subst e; rw [fixed_map, avg_map]; exact avg_le_avg fun r _ => u _ _ _ rfl
  · subst e; rw [fixed_map, map_true, ← avg_true]
    have one (b d : Bool) : indB (b && d) ≤ indB b := by cases b <;> cases d <;> simp [indB]
    exact avg_le_avg fun b _ => one ..
theorem to_key (B : Inner) : (plain C fun A => keyLaw.map (Common.image A)).chance B ≤
    (plain C fun _ => unif _).chance B + mlwe ((toKey C).run B) := by
  rw [mlwe, odds_real, odds_unif, plain_eq, plain_eq]
  simp only [toKey_law]
  exact Core.le_add_abs _ _

def lastSis (o : Claim) (s : State) : Common.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := match s.named, o.1 with
  | some n, some f => (fun x => (x.1, x.2.1, f.2.z)) <$> recompute (read s.set) (s.pk n.2) f.1 f.2
  | _, _ => pure ([], 0, 0)
structure Solving (A : Mat) (t : Vec 6 Fq) (s : State) : Prop where
  A : s.A = A
  T : s.T = t
  set : ∀ x, s.set x ≠ none → ∃ mu ∈ s.tries.mus, mu.length = 64 ∧ ∃ w, x = mu ++ w1Encode w
theorem reply_solving {A t} (x) (s : State) (h : Solving A t s) : Leaves (fun v => Solving A t v.2) (reply (simulate C) x s) := by
  refine leaves_mono (reply_grows C x s) fun v ⟨a, b, g⟩ => ⟨a.trans h.A, b.trans h.T, fun y hy => ?_⟩
  rcases g with ⟨c, d⟩ | ⟨-, mu, r, A, wt, o, l, c, d⟩ <;> dsimp only at c d <;> rw [c] <;> rw [d] at hy
  · exact h.set y hy
  · rcases put_ne hy with e | ⟨j, rfl⟩
    · obtain ⟨m, hm, e⟩ := h.set y e; exact ⟨m, List.mem_cons_of_mem _ hm, e⟩
    · exact ⟨mu, List.mem_cons_self, l, _, rfl⟩
variable (g : Bytes → Out)
theorem noDraw_read (c : Cover) (y : Bytes) : NoDraw (read c y) := by
  unfold read; cases c y; exacts [noDraw_call _, trivial]
theorem noDraw_digest (c : Cover) (k m) : NoDraw (digest (read c) k m) :=
  noDraw_bind (noDraw_read ..) fun _ => noDraw_bind (noDraw_read ..) fun _ => trivial
theorem eval_read {c : Cover} {y : Bytes} (h : c y = none) : Hop.eval g (read c y) = g y := by rw [read, h]; rfl
theorem last_le {A t} (o) {s : State} (h : Solving A t s) (no : ¬ ∃ x, Finds A t x) : fixed g (ending o s) true ≤
    fixed g ((fun b : Prop => decide b) <$> (lastSis o s >>= checkSis A t)) true := by
  have miss : decide (∃ x ∈ o.2, Finds s.A s.T x) = false := decide_eq_false fun ⟨x, _, e⟩ => no ⟨x, h.A ▸ h.T ▸ e⟩
  unfold ending lastSis
  cases s.named with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  | some n =>
    cases o.1 with
    | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by rw [miss]; decide)) zero_le
    | some f =>
      simp only [Option.elim, miss, Bool.or_false, forges]
      refine (congrArg (· true) (fixed_eval g ?a)).trans_le (le_of_le_of_eq ?_ (congrArg (· true) (fixed_eval g ?b)).symm)
      case a => exact noDraw_bind (noDraw_bind (noDraw_verify (noDraw_read _) _ _ _) fun _ =>
        noDraw_bind (noDraw_digest ..) fun _ => trivial) fun _ => trivial
      case b => exact noDraw_map _ (noDraw_bind (noDraw_map _ (noDraw_recompute (noDraw_read _) _ _ _)) fun _ => noDraw_check A t _)
      refine pure_le ?_
      have e : Hop.eval g (digest (read s.set) (s.pk n.2) f.1) = muOf (fun x => Hop.eval g (read s.set x)) (s.pk n.2) f.1 := by
        simp only [digest, eval_bind, eval_pure]; rfl
      simp only [eval_map, eval_bind, eval_pure, eval_verify, eval_recompute, checkSis, eval_call, decide_eq_true_eq, e]
      generalize hm : muOf _ _ _ = mu
      generalize hw : highOf _ _ _ = w
      rintro ⟨ok, new⟩
      have len : mu.length = 64 := (congrArg List.length hm).symm.trans (length_muOf _ _ _)
      have free : s.set (mu ++ w1Encode w) = none := by
        by_contra c
        obtain ⟨m, a, l, w', e⟩ := h.set _ c
        exact new ((List.append_inj e (len.trans l.symm)).1 ▸ a)
      have short : s.set f.2.ct = none := by
        by_contra c
        obtain ⟨m, -, l, w', e⟩ := h.set _ c
        have := (congrArg List.length ok.2).trans (length_take48 _)
        rw [e, List.length_append, l] at this; omega
      rw [eval_read g free] at ok
      refine ⟨len, ok.1.le.trans (by norm_num), ?_⟩
      rw [← ok.2, ← hw, ← h.T, ← h.A, ← eval_read g short]
      exact solves' s.A s.T f.2.z f.2.h _
theorem run_le {A t} (no : ¬ ∃ x, Finds A t x) (p : Prog Ask Ask.Reply Claim) {s : State} (h : Solving A t s) :
    fixed g (run C ending p s) true ≤
      fixed g (run C (fun o s => (fun b : Prop => decide b) <$> (lastSis o s >>= checkSis A t)) p s) true := by
  refine (fixed_run g _ _ p s).trans_le (le_of_le_of_eq ?_ (fixed_run g _ (fun o s => (fun b : Prop => decide b) <$>
    (lastSis o s >>= checkSis A t)) p s).symm)
  refine val_le_rel (fun s s' => s = s' ∧ Solving A t s) (fun o s _ e => e.1 ▸ last_le g o e.2 no)
    (fun x s _ E E' e i => ?_) p s s ⟨rfl, h⟩
  obtain ⟨rfl, e⟩ := e
  exact avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, support_fixed g (reply_solving C x s e) r hr⟩
theorem toSis_run (B : Inner) (i : Mat × Vec 6 Fq) : (toSis C).run B i = run C lastSis (B i.1) (.start i.1 i.2) := by
  have e (p : Common.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : aside (toSis C).ν (upper p) = p := by
    rw [show (toSis C).ν = fun _ => pure () from funext fun e => e.elim]; exact Core.aside_upper p
  rw [← e (run ..)]
  refine congrArg (aside (toSis C).ν) ?_
  change (B i.1).serve (toSis C).host (.start i.1 i.2) >>= (fun r => (toSis C).last r.1 r.2) = upper (run ..)
  unfold run upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem avg_some {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) (S : Finset α) (h : ∀ x, E x → x ∈ S) :
    avg (unif α) (fun t => if E t then 1 else 0) ≤ .ofReal (#S / Fintype.card α) := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), div_eq_mul_inv,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast card_le_card fun t ht => h t (mem_filter.1 ht).2) _
def boxed (n b : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-b : ℤ) b
theorem card_box (n b : ℕ) : #(boxed n b) = (2 * b + 1) ^ n := by
  rw [boxed, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]; congr 1; omega
theorem mem_box {n b : ℕ} {v : Fin n → ℤ} (h : size v ≤ b) : v ∈ boxed n b :=
  Fintype.mem_piFinset.2 fun i => by
    have := (Finset.le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h; rw [mem_Icc]; omega
attribute [irreducible] boxed
theorem card_vec (n m : ℕ) [NeZero m] (i : Fintype (Fin n → ZMod m)) : @Fintype.card _ i = m ^ n := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem ratio_le {a b c k l m n : ℕ} (h : a ≤ b) (h' : b = (2 * 4 + 1) ^ k * (2 * 4 + 1) ^ l) (e : c = m ^ n) :
    (a : ℝ) / c ≤ 9 ^ k * 9 ^ l / m ^ n := by
  subst e; rw [Nat.cast_pow]; exact div_le_div_of_nonneg_right (by exact_mod_cast h.trans h'.le) (by positivity)
theorem few_keys (A : Mat) : avg (unif (Vec 6 Fq)) (fun t => if ∃ x, Finds A t x then 1 else 0) ≤ .ofReal eKey := by
  refine (avg_some (fun t => ∃ x, Finds A t x) ((boxed (5 * 256) 4 ×ˢ boxed (6 * 256) 4).image (Common.image A))
    fun t ⟨x, a, b⟩ => mem_image.2 ⟨x, mem_product.2 ⟨mem_box a.1, mem_box a.2⟩, b⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  refine ratio_le card_image_le ((card_product ..).trans (congrArg₂ _ (card_box ..) (card_box ..))) (card_vec ..)
theorem to_sis (B : Inner) : (plain C fun _ => unif _).chance B ≤ selfTarget ((toSis C).run B) + eKey := by
  have k : 0 ≤ eKey := div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) (pow_nonneg (Nat.cast_nonneg _) _)
  rw [plain, chance_on, sis_eq, ← ENNReal.toReal_ofReal k, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) ?_
  refine (lazy_le _ _ (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> ((toSis C).run B i >>= checkSis i.1 i.2))
    (pure false) 1 (.ofReal eKey) fun g => ?_).trans
    (by rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero])
  rw [one_mul]
  refine le_trans ?_ (add_le_add le_self_add le_rfl)
  change fixed g (sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t => run C ending (B A) (.start A t)) true ≤ _
  rw [Core.fixed_sample, Core.fixed_sample, Reprogram.unif_prod, bind_true, bind_true,
    ← avg_const (unif Mat) (.ofReal eKey), ← Core.avg_add]
  refine avg_le_avg fun A _ => le_trans ?_ (add_le_add le_rfl (few_keys A))
  rw [Core.fixed_sample, bind_true, bind_true, ← Core.avg_add]
  refine avg_le_avg fun t _ => ?_
  split_ifs with no
  · exact (PMF.coe_le_one _ _).trans le_add_self
  · rw [add_zero, toSis_run]
    refine (run_le C g no _ ⟨rfl, rfl, fun _ h => (h rfl).elim⟩).trans (le_of_eq ?_)
    unfold run
    rw [LawfulMonad.bind_assoc, _root_.map_bind]
theorem ends : Ends := fun C B => by linarith [unguard C B, to_key C B, to_sis C B]
end Moulin.Proof.Lines.Chain
